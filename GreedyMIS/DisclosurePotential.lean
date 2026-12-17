module

public import GreedyMIS.Disclosure

@[expose] public section

namespace GreedyMIS.Disclosure

noncomputable section

open Finset

private theorem weighted_square_delta_le {R delta : Bool → ℝ} {z c M V : ℝ}
    (hR : ∀ y, 0 ≤ R y) (hnorm : R true + R false = 1) (hc₀ : 0 ≤ c) (hc₃ : c ≤ 3)
    (hM : |binaryMean R delta| ≤ M) (hV₀ : 0 ≤ V) (hV : ∀ y, |delta y| ≤ V) :
    c * (binaryMean R (fun y => (z + delta y) ^ 2) - z ^ 2) ≤ 6 * |z| * M + 3 * V ^ 2 := by
  have hsquare (y : Bool) : delta y ^ 2 ≤ V ^ 2 := by
    rw [← sq_abs (delta y)]
    exact (sq_le_sq₀ (abs_nonneg _) hV₀).mpr (hV y)
  have hsecond : binaryMean R (fun y => delta y ^ 2) ≤ V ^ 2 := by
    unfold binaryMean
    have h := add_le_add (mul_le_mul_of_nonneg_left (hsquare true) (hR true))
      (mul_le_mul_of_nonneg_left (hsquare false) (hR false))
    rwa [← add_mul, hnorm, one_mul] at h
  have hfirst : 2 * z * binaryMean R delta ≤ 2 * |z| * M := by
    calc
      _ ≤ |2 * z * binaryMean R delta| := le_abs_self _
      _ = 2 * |z| * |binaryMean R delta| := by simp [abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
  have heq : binaryMean R (fun y => (z + delta y) ^ 2) - z ^ 2 =
      2 * z * binaryMean R delta + binaryMean R (fun y => delta y ^ 2) := by
    unfold binaryMean
    linear_combination z ^ 2 * hnorm
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans hM
  rw [heq]
  calc
    _ ≤ c * (2 * |z| * M + V ^ 2) := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hc₀
    _ ≤ 3 * (2 * |z| * M + V ^ 2) := mul_le_mul_of_nonneg_right hc₃ (by positivity)
    _ = _ := by ring

private theorem sum_geom_le_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ' r, ← mul_sum, pow_zero]
    linarith [mul_le_mul_of_nonneg_left ih hr]

private theorem sum_geom_pos_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ range n, r ^ (j + 1) ≤ 2 * r := by
  simp only [pow_succ' r, ← mul_sum]
  simpa only [mul_comm 2 r] using mul_le_mul_of_nonneg_left (sum_geom_le_two hr hr' n) hr

namespace Path

variable {p : Path} {t : ℝ} {m : ℕ}
variable {d : p.Derivatives t m} {θ L : ℝ} {terminal : ℕ → Bool}

/-- Expected field-only increase in potential on strict hidden ancestors.
The coefficients are those after the load change, fixed before the outcome. -/
def Derivatives.potentialFieldIncrease (d : p.Derivatives t m) (s : Bool) (c : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range m, c (j + 1) * (binaryMean (p.law (m + 1) s t)
    (fun y => (d.fieldDot (j + 1) + p.change y (j + 1) t) ^ 2) - d.fieldDot (j + 1) ^ 2)

theorem Bounds.potentialFieldIncrease_le (h : Bounds d θ L terminal) (s : Bool) (c : ℕ → ℝ)
    (hc : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ c j ∧ c j ≤ 3) :
    d.potentialFieldIncrease s c ≤ (1920 / L) * d.energy (L * θ) L terminal := by
  let r := 2 / L
  let E := d.energy (L * θ) L terminal
  let B := Real.sqrt E
  have hr : 0 ≤ r := div_nonneg (by norm_num) h.L_pos.le
  have hr' : r ≤ 1 / 2 := h.rate_le_half
  have hρ := mul_nonneg h.L_pos.le h.theta_nonneg
  have hE : 0 ≤ E := d.energy_nonneg hρ L terminal
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = E := Real.sq_sqrt hE
  have hpoint (j : ℕ) (hj : j ∈ range m) :
      c (j + 1) * (binaryMean (p.law (m + 1) s t)
        (fun y => (d.fieldDot (j + 1) + p.change y (j + 1) t) ^ 2) - d.fieldDot (j + 1) ^ 2) ≤
      (384 * r ^ (j + 1) + 192 * (r ^ 2) ^ (j + 1)) * E := by
    let k := j + 1
    have hjm : j + 1 ≤ m := Nat.succ_le_of_lt (mem_range.mp hj)
    have hf := d.fieldDot_le_sqrt_energy hρ L terminal hjm
    have hu := h.mean_change_bound s hjm
    have hv (y : Bool) := h.change_bound y (show j + 1 ≤ m + 1 by omega)
    have hpow : (2 * θ) ^ k = r ^ k * (L * θ) ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp [r]
      field_simp [h.L_pos.ne']
    have hfirst : |d.fieldDot k| * (64 * (2 * θ) ^ k * B) ≤ 64 * r ^ k * E := by
      calc
        _ = (64 * r ^ k * B) * ((L * θ) ^ k * |d.fieldDot k|) := by rw [hpow]; ring
        _ ≤ (64 * r ^ k * B) * B := mul_le_mul_of_nonneg_left hf (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_two, hBsq]
    have hsecond : (8 * r ^ k * B) ^ 2 = 64 * (r ^ 2) ^ k * E := by
      calc
        _ = 64 * (r ^ k) ^ 2 * B ^ 2 := by ring
        _ = _ := by rw [hBsq, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    have hsq := weighted_square_delta_le (z := d.fieldDot k)
      (fun y => p.law_nonneg (m + 1) s t y) (p.law_normalized (m + 1) s t)
      (hc k (by omega) hjm).1 (hc k (by omega) hjm).2 hu
      (by positivity : 0 ≤ 8 * r ^ k * B) hv
    calc
      _ ≤ 6 * |d.fieldDot k| * (64 * (2 * θ) ^ k * B) + 3 * (8 * r ^ k * B) ^ 2 := hsq
      _ ≤ _ := by rw [hsecond]; nlinarith only [hfirst]
  have h₁ := sum_geom_pos_le hr hr' m
  have hr₂ : r ^ 2 ≤ 1 / 2 := by nlinarith
  have h₂ := sum_geom_pos_le (sq_nonneg r) hr₂ m
  have hsq_le : 2 * r ^ 2 ≤ r := by nlinarith
  unfold Derivatives.potentialFieldIncrease
  calc
    _ ≤ ∑ j ∈ range m, (384 * r ^ (j + 1) + 192 * (r ^ 2) ^ (j + 1)) * E :=
      sum_le_sum hpoint
    _ = (384 * (∑ j ∈ range m, r ^ (j + 1)) +
          192 * (∑ j ∈ range m, (r ^ 2) ^ (j + 1))) * E := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (960 * r) * E := mul_le_mul_of_nonneg_right (by linarith) hE
    _ = _ := by unfold r E; ring

/-- Removing the disclosed node and charging each strict ancestor its load increment. -/
def Derivatives.loadCharge (d : p.Derivatives t m) (ρ : ℝ) (load : ℕ → ℝ) : ℝ :=
  (3 - load 0) * d.fieldDot 0 ^ 2 +
    ∑ j ∈ range m, ρ ^ (2 * (j + 1)) * d.fieldDot (j + 1) ^ 2

theorem Derivatives.fieldEnergy_le_loadCharge (d : p.Derivatives t m) (ρ : ℝ) (load : ℕ → ℝ)
    (hx : load 0 ≤ 2) : d.fieldEnergy ρ ≤ d.loadCharge ρ load := by
  unfold fieldEnergy loadCharge
  rw [sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, one_mul]
  have hd := mul_le_mul_of_nonneg_right (show 1 ≤ 3 - load 0 from by linarith) (sq_nonneg (d.fieldDot 0))
  linarith

/-- The expected local potential drift is minus the field-energy charge up to
an error of order `1 / L`. The assumptions on loads guarantee nonnegative
remaining coefficients of at most three. -/
theorem Bounds.potential_drift (h : Bounds d θ L terminal) (s : Bool) (load : ℕ → ℝ)
    (hx : load 0 ≤ 2)
    (ha : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ load j ∧ load j + (L * θ) ^ (2 * j) ≤ 3) :
    d.potentialFieldIncrease s (fun j => 3 - (load j + (L * θ) ^ (2 * j))) -
      d.loadCharge (L * θ) load ≤
      -d.fieldEnergy (L * θ) + (1920 / L) * d.energy (L * θ) L terminal := by
  have hcoeff (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      0 ≤ 3 - (load j + (L * θ) ^ (2 * j)) ∧ 3 - (load j + (L * θ) ^ (2 * j)) ≤ 3 := by
    obtain ⟨hl, hu⟩ := ha j hj hjm
    have hρ := mul_nonneg h.L_pos.le h.theta_nonneg
    have hn := pow_nonneg hρ (2 * j)
    constructor <;> linarith
  linarith [h.potentialFieldIncrease_le s _ hcoeff, d.fieldEnergy_le_loadCharge (L * θ) load hx]

end Path

/-- Terminal links can only lie at height `j` when the disclosed level plus
`j` reaches `k - 1`. Charge the resulting link energy to the disclosed level. -/
theorem linkEnergy_le_of_terminal_levels (m k i : ℕ) {ρ ω : ℝ} (L : ℝ) (terminal : ℕ → Bool)
    (hρ : 0 ≤ ρ) (hω : 0 < ω) (hω₁ : ω ≤ 1) (hr : ρ / ω ≤ 1 / 2)
    (hlevel : ∀ j ≤ m, terminal j = true → k - 1 ≤ i + j) :
    Path.linkEnergy m ρ L terminal ≤ 2 * L ^ 2 * (ω ^ (2 * (k - 1)) / ω ^ (2 * i)) := by
  let W := ω ^ (2 * (k - 1)) / ω ^ (2 * i)
  let r := (ρ / ω) ^ 2
  have hW : 0 ≤ W := by unfold W; positivity
  have hr₀ : 0 ≤ ρ / ω := by positivity
  have hr₂ : r ≤ 1 / 2 := by unfold r; nlinarith
  have hpoint (j : ℕ) (hj : j ∈ range (m + 1)) :
      ρ ^ (2 * j) * indicator (terminal j) ≤ r ^ j * W := by
    cases hterm : terminal j with
    | false => simp only [indicator, Bool.false_eq_true, ite_false, mul_zero]; positivity
    | true =>
      have hlev := hlevel j (Nat.le_of_lt_succ (mem_range.mp hj)) hterm
      have hpow : ω ^ (2 * (i + j)) ≤ ω ^ (2 * (k - 1)) :=
        pow_le_pow_of_le_one hω.le hω₁ (by omega)
      have hratio : ω ^ (2 * j) ≤ W := by
        apply (le_div_iff₀ (pow_pos hω _)).mpr
        rw [mul_comm, ← pow_add, ← Nat.mul_add]
        exact hpow
      have hsplit : ρ ^ (2 * j) = r ^ j * ω ^ (2 * j) := by
        unfold r
        rw [← pow_mul, ← mul_pow, div_mul_cancel₀ _ hω.ne']
      simpa [hterm, indicator, hsplit] using
        mul_le_mul_of_nonneg_left hratio (pow_nonneg (sq_nonneg _) j)
  unfold Path.linkEnergy
  calc
    _ ≤ L ^ 2 * ∑ j ∈ range (m + 1), r ^ j * W :=
      mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (sq_nonneg L)
    _ = L ^ 2 * (∑ j ∈ range (m + 1), r ^ j) * W := by rw [← sum_mul, mul_assoc]
    _ ≤ L ^ 2 * 2 * W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_geom_le_two (sq_nonneg _) hr₂ _) (sq_nonneg L)) hW
    _ = _ := by unfold W; ring

/-- Once local drifts have been averaged over the fixed past, their finite sum
absorbs the total field energy. `Φ`, `D`, and `J` may be unconditional means. -/
theorem sum_energy_le_two_links (n : ℕ) (Φ D J : ℕ → ℝ) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (h₀ : Φ 0 = 0) (hn : 0 ≤ Φ n)
    (hE : ∀ i < n, 0 ≤ D i + J i)
    (hdrift : ∀ i < n, Φ (i + 1) - Φ i ≤ -D i + ε * (D i + J i)) :
    ∑ i ∈ range n, (D i + J i) ≤ 2 * ∑ i ∈ range n, J i := by
  have htel (k : ℕ) : ∑ i ∈ range k, (Φ (i + 1) - Φ i) = Φ k - Φ 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have hsum : ∑ i ∈ range n, (Φ (i + 1) - Φ i) ≤
      ∑ i ∈ range n, (-D i + (1 / 2) * (D i + J i)) := by
    refine sum_le_sum fun i hi => (hdrift i (mem_range.mp hi)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hε (hE i (mem_range.mp hi)))
  rw [htel, h₀, sub_zero, sum_add_distrib, sum_neg_distrib, ← mul_sum,
    sum_add_distrib] at hsum
  rw [sum_add_distrib]
  linarith

end

end GreedyMIS.Disclosure
