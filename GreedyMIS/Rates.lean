module

public import GreedyMIS.BlockModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Identities for the query budget and optimization over the number of levels. -/

@[expose] public section

open Filter
open scoped Topology

namespace GreedyMIS

noncomputable section

theorem ratio_last {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ratio n k ^ k = (n : ℝ) ^ (-1 / 6 : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [ratio, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  field_simp

theorem preciseRate_eq_budget_expression {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    preciseRate n k = (hitRate n ^ 2)⁻¹ * ratio n k ^ 3 / (Real.log n) ^ (24 * k) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hD : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hnr.le]
    congr 1
    norm_num
  have hs : ((n : ℝ) ^ (-1 / (6 * k) : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (-1 / (2 * k) : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-1 / (6 * k) : ℝ)), ← Real.rpow_mul hnr.le]
    congr 1
    push_cast
    field_simp
    ring
  unfold preciseRate hitRate degreeScale ratio
  rw [inv_pow, inv_inv, ← pow_mul]
  change _ = _ ^ (4 : ℕ) * _ ^ (3 : ℕ) / _
  rw [hD, hs, ← Real.rpow_add hnr, sub_eq_add_neg, neg_div]

theorem preciseRate_le_twice_queryBudget {n k : ℕ} (h : 2 ≤ preciseRate n k) :
    preciseRate n k ≤ 2 * (queryBudget n k : ℝ) := by
  have hf := Nat.lt_floor_add_one (preciseRate n k)
  change preciseRate n k < (queryBudget n k : ℝ) + 1 at hf
  linarith

theorem degree_sq_ratio_terminal {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    degreeScale n ^ 2 * ratio n k ^ (4 * k) = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Nat.mul_comm 4 k, pow_mul, ratio_last hn hk, degreeScale]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_natCast ((n : ℝ) ^ (-1 / 6 : ℝ)),
    ← Real.rpow_mul hn'.le, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
  norm_num

theorem information_scale_identity {L d s : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) :
    (L ^ 10 * s ^ k) ^ 2 * L ^ 2 * (d ^ 2 * s ^ 2 / L ^ (24 * k)) *
        (L ^ 12 * s) ^ (2 * (k - 1)) = d ^ 2 * s ^ (4 * k) / L ^ 2 := by
  have hLexp : 24 * k = 24 * (k - 1) + 24 := by omega
  have hSexp : k * 2 + 2 + 2 * (k - 1) = 4 * k := by omega
  have hLden :
      (L ^ 20 * L ^ 2 * L ^ (24 * (k - 1))) / L ^ (24 * k) = 1 / L ^ 2 := by
    rw [hLexp, pow_add L (24 * (k - 1)) 24, ← pow_add L 20 2]
    rw [show L ^ (24 : ℕ) = L ^ (20 + 2 : ℕ) * L ^ (2 : ℕ) by rw [← pow_add]]
    field_simp [hL.ne']
  calc
    _ = (L ^ 20 * L ^ 2 * L ^ (24 * (k - 1)) / L ^ (24 * k)) *
        (d ^ 2 * (s ^ (k * 2) * s ^ 2 * s ^ (2 * (k - 1)))) := by
      rw [mul_pow, mul_pow, ← pow_mul L, ← pow_mul s, ← pow_mul L]
      rw [show 12 * (2 * (k - 1)) = 24 * (k - 1) by omega]
      ring
    _ = _ := by
      rw [hLden, ← pow_add s, ← pow_add s, hSexp]
      ring

theorem queryBudget_information_scale {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < Real.log n) :
    alternative n k ^ 2 * Real.log n ^ 2 * (hitRate n * queryBudget n k / ratio n k) *
        ((Real.log n) ^ 12 * ratio n k) ^ (2 * (k - 1)) ≤ 1 / Real.log n ^ 2 := by
  let d := degreeScale n
  let L := Real.log n
  let s := ratio n k
  have hd : 0 < d := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hp : 0 < hitRate n := inv_pos.mpr (pow_pos hd 2)
  have hq : (queryBudget n k : ℝ) ≤ (hitRate n ^ 2)⁻¹ * s ^ 3 / L ^ (24 * k) := by
    rw [← preciseRate_eq_budget_expression hn hk]
    exact Nat.floor_le (by unfold preciseRate; positivity)
  have ht : hitRate n * queryBudget n k / s ≤ d ^ 2 * s ^ 2 / L ^ (24 * k) := by
    calc
      _ ≤ hitRate n * ((hitRate n ^ 2)⁻¹ * s ^ 3 / L ^ (24 * k)) / s := by gcongr
      _ = _ := by
        have hpd : hitRate n = (d ^ 2)⁻¹ := rfl
        rw [hpd, inv_pow, inv_inv]
        field_simp [hd.ne', hs.ne']
  change (L ^ 10 * s ^ k) ^ 2 * L ^ 2 * (hitRate n * queryBudget n k / s) *
    (L ^ 12 * s) ^ (2 * (k - 1)) ≤ _
  calc
    _ ≤ (L ^ 10 * s ^ k) ^ 2 * L ^ 2 * (d ^ 2 * s ^ 2 / L ^ (24 * k)) *
        (L ^ 12 * s) ^ (2 * (k - 1)) := by gcongr
    _ = 1 / L ^ 2 := by rw [information_scale_identity hL hk, degree_sq_ratio_terminal hn hk]

structure ValidScales (n k : ℕ) : Prop where
  levels : allowedLevelCount n k
  log_ge_two : 2 ≤ Real.log n
  hit_pos : 0 < hitRate n
  hit_le_one : hitRate n ≤ 1
  ratio_pos : 0 < ratio n k
  ratio_le_half : ratio n k ≤ 1 / 2
  theta_le_one : theta n k ≤ 1

theorem ratio_le_inv_log_pow {n k m : ℕ} (hn : 0 < n) (hL : 1 < Real.log n)
    (hk : allowedLevelCount n k) (hm : 6 * (m : ℝ) ≤ Real.sqrt (Real.log n / Real.log (Real.log n))) :
    ratio n k ≤ ((Real.log n) ^ m)⁻¹ := by
  let L := Real.log n
  let l := Real.log L
  let u := Real.sqrt (L / l)
  have hl : 0 < l := Real.log_pos hL
  have hL₀ : 0 < L := by linarith
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from by have := hk.1; omega)
  have he : (m : ℝ) * l ≤ L / (6 * k) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (m : ℝ) * l * (6 * k) = (6 * (m : ℝ) * k) * l := by ring
      _ ≤ u ^ 2 * l := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hm hk.2 hkr.le (Real.sqrt_nonneg _)) hl.le
      _ = L := by rw [show u ^ 2 = L / l from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold ratio
  rw [Real.rpow_def_of_pos hn']
  have hExp : (L ^ m)⁻¹ = Real.exp (-(m : ℝ) * l) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL₀]
  change Real.exp (L * (-1 / (6 * k))) ≤ (L ^ m)⁻¹
  rw [hExp, Real.exp_le_exp, neg_div, mul_neg, neg_mul, neg_le_neg_iff]
  simpa only [div_eq_mul_inv, one_mul] using he

theorem ValidScales.alternative_nonneg {n k : ℕ} (S : ValidScales n k) :
    0 ≤ alternative n k :=
  mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _) (pow_nonneg S.ratio_pos.le _)

theorem ValidScales.alternative_le_theta {n k : ℕ} (S : ValidScales n k) :
    alternative n k ≤ theta n k := by
  unfold alternative theta
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk : 0 < k := by have := S.levels.1; omega
  have he : ratio n k ^ k = ratio n k ^ k.pred * ratio n k := by
    rw [← pow_succ, show k.pred + 1 = k from Nat.succ_pred_eq_of_pos hk]
  rw [he]
  exact mul_le_of_le_one_left S.ratio_pos.le (pow_le_one₀ S.ratio_pos.le (by linarith [S.ratio_le_half]))

def ValidScales.block {n k : ℕ} (S : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k)) :
    BlockParameters k where
  L := Real.log n
  p := hitRate n
  s := ratio n k
  θ := theta n k
  h := h
  log_ge_two := S.log_ge_two
  p_nonneg := S.hit_pos.le
  p_le_one := S.hit_le_one
  ratio_nonneg := S.ratio_pos.le
  ratio_le_half := S.ratio_le_half
  theta_nonneg := S.alternative_nonneg.trans S.alternative_le_theta
  theta_le_one := S.theta_le_one
  h_nonneg := hh.1
  h_le_one := hh.2.trans (S.alternative_le_theta.trans S.theta_le_one)

theorem tendsto_log_of_vertices : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_ratio_of_vertices :
    Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_of_vertices

theorem eventually_validScales :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k → ValidScales n k := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_log_of_vertices.eventually_ge_atTop 2,
    tendsto_log_ratio_of_vertices.eventually_lt_const (show (0 : ℝ) < 1 / 3600 by norm_num)]
    with n hn hL hs k hk
  let L := Real.log n
  have hL' : 1 < L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL₀ : 0 < L := by linarith
  have hl : 0 < Real.log L := Real.log_pos hL'
  have hu : 60 ≤ Real.sqrt (L / Real.log L) := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 60) (by positivity)).mpr
    apply (le_div_iff₀ hl).mpr
    have h := (div_lt_iff₀ hL₀).mp hs
    change Real.log L < _ at h
    norm_num
    linarith
  have hp : (1 : ℝ) ≤ degreeScale n := by
    apply Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hratio := ratio_le_inv_log_pow (m := 10) hn hL' hk (by norm_num; exact hu)
  refine ⟨hk, hL, inv_pos.mpr (pow_pos (by linarith) 2), inv_le_one_of_one_le₀ (one_le_pow₀ hp),
    Real.rpow_pos_of_pos hn' _, ?_, ?_⟩
  · refine hratio.trans ((inv_le_comm₀ (pow_pos hL₀ _) (by norm_num)).mpr ?_)
    norm_num
    exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 10) (pow_le_pow_left₀ (by norm_num) hL 10)
  · unfold theta
    exact (mul_le_mul_of_nonneg_left hratio (pow_nonneg hL₀.le _)).trans_eq (mul_inv_cancel₀ (ne_of_gt (pow_pos hL₀ _)))

def optimizedLevelCount (n : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.log n / Real.log (Real.log n))⌋₊

theorem optimizedLevelCount_rates {n : ℕ} (hn : 0 < n) (hL : 4 ≤ Real.log n)
    (hlog : Real.log (Real.log n) / Real.log n ≤ 1 / 2500) :
    allowedLevelCount n (optimizedLevelCount n) ∧
      nearOptimalRate n ≤ preciseRate n (optimizedLevelCount n) ∧
      2 ≤ preciseRate n (optimizedLevelCount n) := by
  let L := Real.log n
  let l := Real.log L
  let u := Real.sqrt (L / l)
  let v := Real.sqrt (L * l)
  let k := optimizedLevelCount n
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < l := Real.log_pos (by linarith)
  have hu₀ : 0 < u := Real.sqrt_pos_of_pos (div_pos hL₀ hl₀)
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = L / l := Real.sq_sqrt (by positivity)
  have hu : 50 ≤ u := by
    change 50 ≤ Real.sqrt (L / l)
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 50) (by positivity)).mpr
    apply (le_div_iff₀ hl₀).mpr
    have h := (div_le_iff₀ hL₀).mp hlog
    change l ≤ _ at h
    norm_num
    linarith
  have huv : u * l = v := by
    unfold u v
    rw [Real.sqrt_div hL₀.le, Real.sqrt_mul hL₀.le]
    have hsl : 0 < Real.sqrt l := Real.sqrt_pos_of_pos hl₀
    rw [← Real.mul_self_sqrt hl₀.le] at ⊢
    rw [show Real.sqrt (Real.sqrt l * Real.sqrt l) = Real.sqrt l from Real.sqrt_mul_self hsl.le]
    field_simp
  have huv' : u * v = L := by
    calc
      u * v = u ^ 2 * l := by rw [← huv]; ring
      _ = L := by rw [hu_sq, div_mul_cancel₀ _ hl₀.ne']
  have hk : (k : ℝ) ≤ u := Nat.floor_le hu₀.le
  have hk₂ : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from by omega)
  have hf : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hhalf : u ≤ 2 * (k : ℝ) := by linarith
  have hterm₁ : L / (2 * k : ℝ) ≤ v := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← huv']
    simpa only [mul_comm v] using mul_le_mul_of_nonneg_right hhalf hv₀
  have hterm₂ : 24 * (k : ℝ) * l ≤ 24 * v := by
    rw [← huv]
    linarith [mul_le_mul_of_nonneg_right hk hl₀.le]
  have hterm : L / (2 * k : ℝ) + 24 * (k : ℝ) * l ≤ 25 * v := by linarith
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (Real.log n) ^ (24 * k) = Real.exp (24 * k * l) := by
    change L ^ (24 * k) = _
    calc
      L ^ (24 * k) = Real.exp l ^ (24 * k) := by rw [show Real.exp l = L from Real.exp_log hL₀]
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hExp : preciseRate n k = Real.exp (L * (4 / 3) - (L / (2 * k) + 24 * k * l)) := by
    unfold preciseRate
    rw [Real.rpow_def_of_pos hpos, hpow, ← Real.exp_sub]
    change Real.exp (L * (4 / 3 - 1 / (2 * k)) - 24 * k * l) = _
    congr 1
    ring
  have hNear : nearOptimalRate n = Real.exp (L * (4 / 3) - 25 * v) := by
    unfold nearOptimalRate
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 1
    change L * (4 / 3) + -25 * v = _
    ring
  have hle : nearOptimalRate n ≤ preciseRate n k := by
    rw [hExp, hNear]
    apply Real.exp_le_exp.mpr
    linarith
  refine ⟨⟨hk₂, hk⟩, hle, ?_⟩
  have hloss : 50 * v ≤ L := by
    rw [← huv']
    exact mul_le_mul_of_nonneg_right hu hv₀
  exact (by linarith [Real.add_one_le_exp (L * (4 / 3) - 25 * v)] :
    2 ≤ Real.exp (L * (4 / 3) - 25 * v)).trans (hNear ▸ hle)

theorem eventually_optimizedLevelCount_rates :
    ∀ᶠ n : ℕ in atTop, allowedLevelCount n (optimizedLevelCount n) ∧
      nearOptimalRate n ≤ preciseRate n (optimizedLevelCount n) ∧
      2 ≤ preciseRate n (optimizedLevelCount n) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_log_of_vertices.eventually_ge_atTop 4,
    tendsto_log_ratio_of_vertices.eventually_lt_const (show (0 : ℝ) < 1 / 2500 by norm_num)]
    with n hn hL hr
  exact optimizedLevelCount_rates hn hL hr.le

end
end GreedyMIS
