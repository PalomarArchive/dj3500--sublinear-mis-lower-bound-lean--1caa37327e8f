module

public import GreedyMIS.Concentration
import Mathlib.Tactic

/-!
# Centering the actual finite conditional drift

The conditional mean on a zero-weight history fiber is defined to be zero.
This convention still gives zero weighted residual on every fiber.
-/

open scoped BigOperators
open Classical

@[expose] public section

namespace GreedyMIS.Concentration

noncomputable section

variable {Ω H : Type*} [Fintype Ω]

/-- Conditional expectation on the fiber of the observed history. -/
def conditionalMean (p : Ω → ℝ) (history : Ω → H) (Y : Ω → ℝ) (h : H) : ℝ :=
  (∑ ω ∈ historyFiber history h, p ω * Y ω) / ∑ ω ∈ historyFiber history h, p ω

theorem conditionalMean_indicator (p : Ω → ℝ) (history : Ω → H) (A : Ω → Prop) (h : H) :
    conditionalMean p history (indicator A) h =
      eventProb p (fun ω => history ω = h ∧ A ω) / eventProb p (fun ω => history ω = h) := by
  simp only [conditionalMean, historyFiber, eventProb_eq_sum_filter, indicator, mul_ite, mul_one,
    mul_zero, ← Finset.sum_filter, Finset.filter_filter]
  congr 1
  exact Finset.sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl

theorem centeredGiven_sub_conditionalMean {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (history : Ω → H) (Y : Ω → ℝ) :
    CenteredGiven p history (fun ω => Y ω - conditionalMean p history Y (history ω)) := by
  intro h
  have he : (∑ ω ∈ historyFiber history h, p ω * (Y ω - conditionalMean p history Y (history ω))) =
      ∑ ω ∈ historyFiber history h, p ω * (Y ω - conditionalMean p history Y h) := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [show history ω = h from (Finset.mem_filter.mp hω).2]
  rw [he]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, conditionalMean]
  by_cases hm : (∑ ω ∈ historyFiber history h, p ω) = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hp ω)).mp hm
    rw [Finset.sum_eq_zero (fun ω hω => by rw [hz ω hω, zero_mul]), hm]
    simp
  · field_simp [hm]
    simp

theorem abs_conditionalMean_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (history : Ω → H)
    {Y : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (hY : ∀ ω, |Y ω| ≤ a) (h : H) :
    |conditionalMean p history Y h| ≤ a := by
  let s := historyFiber history h
  have hm : 0 ≤ ∑ ω ∈ s, p ω := Finset.sum_nonneg fun ω _ => hp ω
  change |(∑ ω ∈ s, p ω * Y ω) / ∑ ω ∈ s, p ω| ≤ a
  rcases hm.eq_or_lt with hz | hm
  · rw [← hz, div_zero, abs_zero]
    exact ha
  · rw [abs_div, abs_of_nonneg hm.le, div_le_iff₀ hm]
    calc
      _ ≤ ∑ ω ∈ s, |p ω * Y ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω ∈ s, p ω * a := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hp ω)]
        exact mul_le_mul_of_nonneg_left (hY ω) (hp ω)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- Subtracting the actual drift costs a factor of two in the increment bound. -/
theorem abs_sub_conditionalMean_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (history : Ω → H)
    {Y : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (hY : ∀ ω, |Y ω| ≤ a) (ω : Ω) :
    |Y ω - conditionalMean p history Y (history ω)| ≤ 2 * a := by
  have h := abs_sub_le (Y ω) (0 : ℝ) (conditionalMean p history Y (history ω))
  rw [sub_zero, zero_sub, abs_neg] at h
  rw [two_mul]
  exact h.trans (add_le_add (hY ω) (abs_conditionalMean_le hp history ha hY (history ω)))

/-- The change at a step minus its conditional expectation before that step. -/
def centeredStep {Hist : ℕ → Type*} (p : Ω → ℝ) (history : (j : ℕ) → Ω → Hist j)
    (Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  Y j ω - conditionalMean p (history j) (Y j) (history j ω)

theorem prefix_centeredStep_eq {Hist : ℕ → Type*} (p : Ω → ℝ)
    (history : (j : ℕ) → Ω → Hist j) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    prefixSum (centeredStep p history Y) m ω =
      prefixSum Y m ω - ∑ j ∈ Finset.range m, conditionalMean p (history j) (Y j) (history j ω) := by
  simp only [prefixSum, centeredStep, Finset.sum_sub_distrib]

/-- Concentration of the discrepancy between the running changes and actual
conditional drifts, assuming this running discrepancy is recovered from the past. -/
theorem maximal_drift_error_tail_le {Hist : ℕ → Type*} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1)
    (Y : ℕ → Ω → ℝ) (history : (j : ℕ) → Ω → Hist j) (read : (j : ℕ) → Hist j → ℝ)
    {n : ℕ} {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hread : ∀ j < n, ∀ ω, read j (history j ω) = prefixSum (centeredStep p history Y) j ω)
    (hbound : ∀ j < n, ∀ ω, |Y j ω| ≤ a) :
    eventProb p (fun ω => ∃ m ≤ n, w ≤ |prefixSum (centeredStep p history Y) m ω|) ≤
      2 * (n : ℝ) * Real.exp (-w ^ 2 / (2 * (n : ℝ) * (2 * a) ^ 2)) :=
  maximal_prefix_abs_tail_le_of_history hp hnorm _ history read (by positivity) hw hread
    (fun j _ => centeredGiven_sub_conditionalMean hp (history j) (Y j))
    (fun j hj => abs_sub_conditionalMean_le hp (history j) ha.le (hbound j hj))

/-- The paper's drift error bound after substituting `n * a² = 1/d` and
the threshold `L / sqrt d`. -/
theorem maximal_drift_error_tail_le_paper {Hist : ℕ → Type*} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1)
    (Y : ℕ → Ω → ℝ) (history : (j : ℕ) → Ω → Hist j) (read : (j : ℕ) → Hist j → ℝ)
    {n : ℕ} {a d L : ℝ} (ha : 0 < a) (hd : 0 < d) (hL : 0 < L)
    (hscale : (n : ℝ) * a ^ 2 = 1 / d)
    (hread : ∀ j < n, ∀ ω, read j (history j ω) = prefixSum (centeredStep p history Y) j ω)
    (hbound : ∀ j < n, ∀ ω, |Y j ω| ≤ a) :
    eventProb p (fun ω => ∃ m ≤ n, L / Real.sqrt d ≤ |prefixSum (centeredStep p history Y) m ω|) ≤
      2 * (n : ℝ) * Real.exp (-L ^ 2 / 8) := by
  have hden : 2 * (n : ℝ) * (2 * a) ^ 2 = 8 / d := by
    calc
      _ = 8 * ((n : ℝ) * a ^ 2) := by ring
      _ = _ := by rw [hscale]; ring
  have hopt : -(L / Real.sqrt d) ^ 2 / (2 * (n : ℝ) * (2 * a) ^ 2) = -L ^ 2 / 8 := by
    rw [div_pow, Real.sq_sqrt hd.le, hden]
    field_simp [hd.ne']
  rw [← hopt]
  exact maximal_drift_error_tail_le hp hnorm Y history read ha (div_pos hL (Real.sqrt_pos.2 hd))
    hread hbound

end
end GreedyMIS.Concentration
