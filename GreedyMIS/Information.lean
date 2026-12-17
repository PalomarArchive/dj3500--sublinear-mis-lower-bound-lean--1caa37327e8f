module

public import GreedyMIS.FiniteLaw
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Conditional scores and testing along a differentiable family of finite laws. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.FiniteLaw

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- In a positive-mass outcome, `score a` is the derivative of the log mass.
The product formulation also allows outcomes which are identically impossible. -/
def HasScore (P : ℝ → FiniteLaw α) (h : ℝ) (score : α → ℝ) : Prop :=
  ∀ a, HasDerivAt (fun x => (P x).mass a) ((P h).mass a * score a) h

def information (P : FiniteLaw α) (score : α → ℝ) : ℝ :=
  P.expect (fun a => (score a) ^ 2)

theorem HasScore.expect_zero {P : ℝ → FiniteLaw α} {h : ℝ} {score : α → ℝ}
    (hs : HasScore P h score) : (P h).expect score = 0 := by
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset α)) (fun a _ => hs a)
  have hd' : HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((P h).expect score) h := by
    simpa only [(P _).total, expect] using hd
  rw [← hd'.deriv, deriv_const]

theorem HasScore.joint {P : ℝ → FiniteLaw α} {K : ℝ → α → FiniteLaw β} {h : ℝ}
    {s : α → ℝ} {t : α → β → ℝ} (hs : HasScore P h s)
    (ht : ∀ a, HasScore (fun x => K x a) h (t a)) :
    HasScore (fun x => (P x).joint (K x)) h (fun ab => s ab.1 + t ab.1 ab.2) := by
  intro ab
  convert (hs ab.1).mul (ht ab.1 ab.2) using 1
  · rfl
  · dsimp [FiniteLaw.joint]
    ring

theorem information_joint (P : FiniteLaw α) (K : α → FiniteLaw β)
    (s : α → ℝ) (t : α → β → ℝ) (ht : ∀ a, (K a).expect (t a) = 0) :
    (P.joint K).information (fun ab => s ab.1 + t ab.1 ab.2) =
      P.information s + P.expect (fun a => (K a).information (t a)) := by
  rw [information, expect_joint]
  simp only [information, ← expect_add]
  congr 1
  funext a
  have he : (fun b => (s a + t a b) ^ 2) =
      fun b => (s a ^ 2 + 2 * s a * t a b) + t a b ^ 2 := by funext b; ring
  simp [he, expect_add, expect_mul, ht]

theorem HasScore.information_joint {P : ℝ → FiniteLaw α} {K : ℝ → α → FiniteLaw β}
    {h : ℝ} (s : α → ℝ) {t : α → β → ℝ}
    (ht : ∀ a, HasScore (fun x => K x a) h (t a)) :
    ((P h).joint (K h)).information (fun ab => s ab.1 + t ab.1 ab.2) =
      (P h).information s + (P h).expect (fun a => (K h a).information (t a)) :=
  FiniteLaw.information_joint _ _ _ _ fun a => (ht a).expect_zero

theorem HasScore.prob_derivative {P : ℝ → FiniteLaw α} {h : ℝ} {s : α → ℝ}
    (hs : HasScore P h s) (E : α → Prop) :
    HasDerivAt (fun x => (P x).prob E) ((P h).expect fun a => s a * (if E a then 1 else 0)) h := by
  unfold prob expect
  simpa only [mul_assoc] using HasDerivAt.fun_sum (u := (Finset.univ : Finset α))
    (fun a _ => (hs a).mul_const (if E a then 1 else 0))

theorem abs_expect_signed_score_le (P : FiniteLaw α) (s : α → ℝ) (b : α → ℝ)
    (hb : ∀ a, b a ^ 2 ≤ 1) :
    |P.expect (fun a => s a * b a)| ≤ Real.sqrt (P.information s) := by
  let f := fun a => Real.sqrt (P.mass a) * b a
  let g := fun a => Real.sqrt (P.mass a) * s a
  have hf : ∀ a, f a ^ 2 = P.mass a * b a ^ 2 := by
    intro a
    simp [f, mul_pow, Real.sq_sqrt (P.nonneg a)]
  have hg : ∀ a, g a ^ 2 = P.mass a * s a ^ 2 := by
    intro a
    simp [g, mul_pow, Real.sq_sqrt (P.nonneg a)]
  have hfg : ∀ a, f a * g a = P.mass a * (s a * b a) := by
    intro a
    calc
      f a * g a = (Real.sqrt (P.mass a)) ^ 2 * (s a * b a) := by unfold f g; ring
      _ = _ := by rw [Real.sq_sqrt (P.nonneg a)]
  have hf_le : ∑ a, f a ^ 2 ≤ 1 := by
    rw [← P.expect_const (1 : ℝ)]
    simpa only [hf, expect] using P.expect_mono (f := fun a => b a ^ 2) (g := fun _ => 1) hb
  have hs : P.information s = ∑ a, g a ^ 2 := by simp only [information, expect, hg]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [← hs] at hCS
  simp only [hfg] at hCS
  change (P.expect (fun a => s a * b a)) ^ 2 ≤ _ at hCS
  have hI : 0 ≤ P.information s :=
    Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (sq_nonneg (s a))
  exact Real.abs_le_sqrt (hCS.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf_le hI))

theorem abs_event_score_le (P : FiniteLaw α) (s : α → ℝ) (hs : P.expect s = 0) (E : α → Prop) :
    |P.expect (fun a => s a * (if E a then 1 else 0))| ≤ Real.sqrt (P.information s) / 2 := by
  let indicator : α → ℝ := fun a => if E a then 1 else 0
  let sign : α → ℝ := fun a => if E a then 1 else -1
  have hd a : s a * sign a = 2 * (s a * indicator a) - s a := by
    by_cases h : E a
    · simp [h, indicator, sign]; ring
    · simp [h, indicator, sign]
  have hB := abs_expect_signed_score_le P s sign (fun a => by
    by_cases h : E a <;> norm_num [sign, h])
  simp only [hd, expect_sub, expect_mul, hs, sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    at hB
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rwa [mul_comm])

/-- The mean-value form of the TV bound used in the paper: a uniform Fisher bound
controls every test over the whole parameter interval. -/
theorem abs_prob_sub_le_of_information (P : ℝ → FiniteLaw α) (s : ℝ → α → ℝ)
    {H I : ℝ} (hH : 0 ≤ H) (hScore : ∀ h ∈ Set.Icc 0 H, HasScore P h (s h))
    (hInfo : ∀ h ∈ Set.Icc 0 H, (P h).information (s h) ≤ I) (E : α → Prop) :
    |(P H).prob E - (P 0).prob E| ≤ Real.sqrt I / 2 * H := by
  let dp := fun x => (P x).expect (fun a => s x a * (if E a then 1 else 0))
  have hd : ∀ x ∈ Set.Icc 0 H,
      HasDerivWithinAt (fun x => (P x).prob E) (dp x) (Set.Icc 0 H) x :=
    fun x hx => ((hScore x hx).prob_derivative E).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico 0 H, ‖dp x‖ ≤ Real.sqrt I / 2 := by
    intro x hx
    have hxc : x ∈ Set.Icc 0 H := ⟨hx.1, hx.2.le⟩
    rw [Real.norm_eq_abs]
    exact (abs_event_score_le (P x) (s x) (hScore x hxc).expect_zero E).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hInfo x hxc)) (by norm_num))
  simpa only [Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hbound H ⟨hH, le_rfl⟩

end
end GreedyMIS.FiniteLaw
