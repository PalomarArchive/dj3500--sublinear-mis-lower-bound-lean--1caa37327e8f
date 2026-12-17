module

public import GreedyMIS.ConcentrationGraphPromise
public import GreedyMIS.Rates
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Polynomially small failure of the input promise for the actual block laws. -/

open Filter
open scoped BigOperators Topology

@[expose] public section

namespace GreedyMIS

noncomputable section

variable {n k : ℕ}

private theorem single_type_exponent_le {L r : ℝ} (hL : 2 ≤ L) (hr : 0 < r) (hr₁ : r ≤ 1) :
    let m := ⌈6 * L / r⌉₊
    (m : ℝ) * L - (m.choose 2 : ℝ) * r ≤ -18 * L := by
  dsimp only
  let m := ⌈6 * L / r⌉₊
  change (m : ℝ) * L - (m.choose 2 : ℝ) * r ≤ _
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hm : 6 * L ≤ (m : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hm₁ : 6 * L ≤ (m : ℝ) := hm.trans (by simpa using mul_le_mul_of_nonneg_left hr₁ hm₀)
  have hm₂ : (12 : ℝ) ≤ m := by linarith
  have hmargin : 5 * L ≤ ((m : ℝ) - 1) * r := by nlinarith
  rw [Nat.cast_choose_two]
  nlinarith [mul_le_mul_of_nonneg_left hmargin hm₀,
    mul_le_mul_of_nonneg_right hm₂ (show 0 ≤ L by linarith)]

private theorem opposite_type_exponent_le {L p : ℝ} (hL : 2 ≤ L) (hp : 0 < p) (hp₁ : p ≤ 1) :
    let m := ⌈10 * L / p⌉₊
    (2 * (m : ℝ)) * L - ((m : ℝ) * m) * p ≤ -18 * L := by
  dsimp only
  let m := ⌈10 * L / p⌉₊
  change (2 * (m : ℝ)) * L - ((m : ℝ) * m) * p ≤ _
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hm : 10 * L ≤ (m : ℝ) * p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hm₁ : 10 * L ≤ (m : ℝ) := hm.trans (by simpa using mul_le_mul_of_nonneg_left hp₁ hm₀)
  have hm₂ : (3 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hm hm₀,
    mul_le_mul_of_nonneg_right hm₂ (show 0 ≤ L by linarith)]

namespace BlockParameters

variable (B : BlockParameters k)

theorem capFailureBound_le_poly (hn : 0 < n) (hL : B.L = Real.log n)
    (hp : 0 < B.p) (hk : (k : ℝ) + 1 ≤ n) :
    B.capFailureBound n ≤ 3 * (n : ℝ) * Real.exp (-18 * B.L) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL₀ : 0 < B.L := by linarith [B.log_ge_two]
  have hpow (m : ℕ) : (n : ℝ) ^ m = Real.exp ((m : ℝ) * B.L) := by
    rw [hL, Real.exp_nat_mul, Real.exp_log hn']
  have htype (i : Level k) : B.typeWitnessBound n i (B.typeWitnessSize i) ≤ Real.exp (-18 * B.L) := by
    have hc : 0 < within B.L k i := by unfold within; split <;> positivity
    have hc₁ : within B.L k i ≤ 1 := by
      simpa [kernel] using (kernel_mem_Icc B.log_ge_two B.theta_nonneg B.theta_le_one
        B.h_nonneg B.h_le_one (i, false) (i, false)).2
    have hr : 0 < B.p * within B.L k i := mul_pos hp hc
    have hr₁ : B.p * within B.L k i ≤ 1 :=
      (mul_le_mul_of_nonneg_left hc₁ hp.le).trans (by simpa using B.p_le_one)
    rw [typeWitnessBound, hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa [typeWitnessSize, sub_eq_add_neg, neg_mul] using single_type_exponent_le B.log_ge_two hr hr₁
  have hcross : B.oppositeWitnessBound n B.oppositeWitnessSize ≤ Real.exp (-18 * B.L) := by
    rw [oppositeWitnessBound, hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    simpa [oppositeWitnessSize, sub_eq_add_neg, neg_mul] using
      opposite_type_exponent_le B.log_ge_two hp B.p_le_one
  calc
    _ ≤ (∑ _τ : Kind k, Real.exp (-18 * B.L)) + ∑ _i : Level k, Real.exp (-18 * B.L) :=
      add_le_add (Finset.sum_le_sum fun τ _ => htype τ.1) (Finset.sum_le_sum fun _ _ => hcross)
    _ = 3 * ((k : ℝ) + 1) * Real.exp (-18 * B.L) := by simp [Kind, Level]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

end BlockParameters

namespace ValidScales

private theorem level_card_le_vertices (S : ValidScales n k) (hn : 0 < n) : (k : ℝ) + 1 ≤ n := by
  let L := Real.log n
  have hL : 0 ≤ L := by linarith [S.log_ge_two]
  have hl : (1 / 2 : ℝ) ≤ Real.log L := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) S.log_ge_two, Real.log_two_gt_d9]
  have hs : Real.sqrt (L / Real.log L) ≤ L := by
    have hd : L / Real.log L ≤ L ^ 2 := by
      refine (div_le_iff₀ (by linarith)).mpr ?_
      calc
        L ≤ L ^ 2 * (1 / 2 : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right S.log_ge_two hL]
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (sq_nonneg L)
    simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt hd
  calc
    _ ≤ L + 1 := add_le_add (S.levels.2.trans hs) le_rfl
    _ ≤ Real.exp L := Real.add_one_le_exp _
    _ = _ := Real.exp_log (by exact_mod_cast hn)

theorem graphLaw_prob_not_promised_le_poly (S : ValidScales n k) (hn : 4 ≤ n)
    (hd : 72 * Real.log n ≤ degreeScale n) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k)) :
    (S.block hh).graphLaw.prob (fun G : Graph n => ¬ Promised G) ≤ (n : ℝ) ^ (-16 : ℝ) := by
  let B := S.block hh
  let L := Real.log n
  let d := degreeScale n
  have hn₀ : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : (4 : ℝ) * n ≤ (n : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hn₄ hn'.le
  have hd₀ : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hdegree : (Real.exp 1 / 4) ^ d ≤ Real.exp (-18 * L) := by
    have hlog : Real.log (Real.exp 1 / 4) ≤ -(1 / 4 : ℝ) := by
      rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      linarith [Real.log_two_gt_d9]
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hlog hd₀).trans (by linarith)
  calc
    _ ≤ B.capFailureBound n + (n : ℝ) * (Real.exp 1 / 4) ^ d :=
      B.graphLaw_prob_not_promised_le_of_allowed hn₀ rfl rfl S.levels
    _ ≤ 3 * (n : ℝ) * Real.exp (-18 * L) + (n : ℝ) * Real.exp (-18 * L) :=
      add_le_add (B.capFailureBound_le_poly hn₀ rfl S.hit_pos (S.level_card_le_vertices hn₀))
        (mul_le_mul_of_nonneg_left hdegree hn'.le)
    _ = (4 * (n : ℝ)) * Real.exp (-18 * L) := by ring
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-18 * L) := mul_le_mul_of_nonneg_right hn₂ (Real.exp_nonneg _)
    _ = Real.exp (L * (-16)) := by
      have h₂ : (n : ℝ) ^ (2 : ℕ) = Real.exp (2 * L) := by
        have he := (Real.exp_nat_mul L 2).symm
        simpa [L, Real.exp_log hn'] using he
      rw [h₂, ← Real.exp_add]
      congr 1
      ring
    _ = _ := (Real.rpow_def_of_pos hn' _).symm

end ValidScales

/-- Uniform polynomial failure bound for the input promise at all sufficiently
large sizes and every allowed level count and interpolation parameter. -/
theorem eventually_graphLaw_prob_not_promised_le_poly :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k)),
      (S.block hh).graphLaw.prob (fun G : Graph n => ¬ Promised G) ≤ (n : ℝ) ^ (-16 : ℝ) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    tendsto_log_of_vertices.eventually_ge_atTop 2592] with n hn hL k S h hh
  let L := Real.log n
  have hL₀ : 0 ≤ L := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdegree : 72 * L ≤ degreeScale n := by
    have hexp : L / 6 ≤ Real.exp (L / 6) := by linarith [Real.add_one_le_exp (L / 6)]
    calc
      _ ≤ (L / 6) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hL hL₀]
      _ ≤ Real.exp (L / 6) ^ 2 := pow_le_pow_left₀ (by positivity) hexp _
      _ = Real.exp (L / 3) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ = _ := by rw [degreeScale, Real.rpow_def_of_pos hn']; congr 1; dsimp [L]; ring
  exact S.graphLaw_prob_not_promised_le_poly hn hdegree hh

end
end GreedyMIS
