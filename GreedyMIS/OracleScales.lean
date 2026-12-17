module

public import GreedyMIS.Rates
public import GreedyMIS.OracleFamily
import Mathlib.Tactic

/-! Uniform analytic budgets for the information argument. -/

@[expose] public section

open Filter

namespace GreedyMIS

noncomputable section

def disclosureRho (n k : ℕ) : ℝ := Real.log n * theta n k

def disclosureOmega (n k : ℕ) : ℝ := Real.log n * disclosureRho n k

def informationScale (n k : ℕ) : ℝ :=
  Real.log n ^ 2 * (hitRate n * queryBudget n k / ratio n k) *
    disclosureOmega n k ^ (2 * (k - 1))

theorem disclosureOmega_eq (n k : ℕ) :
    disclosureOmega n k = Real.log n ^ 12 * ratio n k := by
  unfold disclosureOmega disclosureRho theta
  ring

structure OracleScales (n k : ℕ) : Prop where
  valid : ValidScales n k
  log_large : 3840 ≤ Real.log n
  rho_pos : 0 < disclosureRho n k
  omega_lt_one : disclosureOmega n k < 1
  theta_small : 2 * theta n k ≤ 1 / Real.log n

theorem OracleScales.omega_pos {n k : ℕ} (S : OracleScales n k) : 0 < disclosureOmega n k :=
  mul_pos (by linarith [S.log_large]) S.rho_pos

theorem OracleScales.rho_lt_one {n k : ℕ} (S : OracleScales n k) : disclosureRho n k < 1 :=
  (le_mul_of_one_le_left S.rho_pos.le (by linarith [S.log_large])).trans_lt S.omega_lt_one

theorem OracleScales.theta_pos {n k : ℕ} (S : OracleScales n k) : 0 < theta n k := by
  unfold theta
  exact mul_pos (pow_pos (by linarith [S.log_large]) _) S.valid.ratio_pos

theorem OracleScales.theta_lt_half {n k : ℕ} (S : OracleScales n k) : theta n k < 1 / 2 := by
  have hl : (1 / Real.log n) < 1 := (div_lt_iff₀ (by linarith [S.log_large])).mpr
    (by linarith [S.log_large])
  linarith [S.theta_small]

theorem eventually_oracleScales :
    ∀ᶠ n : ℕ in atTop, ∀ k (_S : ValidScales n k), OracleScales n k := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_log_of_vertices.eventually_ge_atTop 3840,
    tendsto_log_ratio_of_vertices.eventually_lt_const (show (0 : ℝ) < 1 / 7056 by norm_num)]
    with n hn hL hr k S
  let L := Real.log n
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < Real.log L := Real.log_pos (by linarith)
  have hu : 84 ≤ Real.sqrt (L / Real.log L) := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 84) (by positivity)).mpr
    apply (le_div_iff₀ hl₀).mpr
    have h := (div_lt_iff₀ hL₀).mp hr
    change Real.log L < _ at h
    norm_num
    linarith
  have hs := ratio_le_inv_log_pow (m := 14) hn (by linarith) S.levels (by norm_num; exact hu)
  refine ⟨S, hL, mul_pos hL₀ (mul_pos (pow_pos hL₀ _) S.ratio_pos), ?_, ?_⟩
  · rw [disclosureOmega_eq]
    have h := mul_le_mul_of_nonneg_left hs (pow_nonneg hL₀.le 12)
    refine h.trans_lt ?_
    change L ^ 12 * (L ^ 14)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hL₀ 14), one_mul]
    exact pow_lt_pow_right₀ (show 1 < L by linarith) (by decide)
  · unfold theta
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ L ^ 10 by positivity)
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    change 2 * (L ^ 10 * (L ^ 14)⁻¹) ≤ 1 / L
    have hpow : (2 : ℝ) ≤ L ^ 3 := by
      exact (by norm_num : (2 : ℝ) ≤ 2 ^ 3).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
    field_simp [hL₀.ne']
    exact hpow

theorem alternative_sq_informationScale {n k : ℕ} (S : ValidScales n k) (hn : 0 < n) :
    alternative n k ^ 2 * informationScale n k ≤ 1 / Real.log n ^ 2 := by
  unfold informationScale
  rw [disclosureOmega_eq]
  have h := queryBudget_information_scale (k := k) hn (by have := S.levels.1; omega)
    (by linarith [S.log_ge_two])
  simpa only [mul_assoc] using h

theorem infoScale_to_testRate {n k : ℕ} (S : ValidScales n k) (hn : 0 < n) (C : ℝ) (hC : 0 ≤ C) :
    Real.sqrt (C * informationScale n k) / 2 * alternative n k ≤ Real.sqrt C / (2 * Real.log n) := by
  have hL : 0 < Real.log n := by linarith [S.log_ge_two]
  have hI : 0 ≤ informationScale n k := by
    have hp := S.hit_pos
    have hr := S.ratio_pos
    have hω : 0 < disclosureOmega n k := by rw [disclosureOmega_eq]; positivity
    unfold informationScale
    positivity
  have hba := alternative_sq_informationScale S hn
  have hb : (Real.sqrt (C * informationScale n k) * alternative n k) ^ 2 ≤
      (Real.sqrt C / Real.log n) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hC hI), Real.sq_sqrt hC]
    have he := mul_le_mul_of_nonneg_left hba hC
    simpa only [mul_assoc, mul_comm (informationScale n k), mul_one_div] using he
  have hs := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg C) hL.le)] at hs
  rw [show Real.sqrt C / (2 * Real.log n) = (Real.sqrt C / Real.log n) / 2 by ring]
  linarith

end
end GreedyMIS
