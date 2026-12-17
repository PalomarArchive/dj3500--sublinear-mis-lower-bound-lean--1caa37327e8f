module

public import GreedyMIS.Rates
public import GreedyMIS.ScanDynamicsBlockers
import Mathlib.Tactic

/-! Uniform numerical scales for the deterministic greedy scan. -/

@[expose] public section

open Filter

namespace GreedyMIS

noncomputable section

def paperScanZ (n k i : ℕ) : ℝ :=
  if i = 0 then 1 - positiveMassSum (ratio n k) k else ratio n k ^ i

def paperScanC (n k i : ℕ) : ℝ :=
  if i = k then (Real.log n ^ 6)⁻¹ else (Real.log n ^ 2)⁻¹

theorem paperScanZ_fin (n k : ℕ) (i : Level k) :
    paperScanZ n k i.val = levelMass (ratio n k) i := rfl

theorem paperScanC_fin (n k : ℕ) (i : Level k) :
    paperScanC n k i.val = within (Real.log n) k i := rfl

theorem paperScanZ_posLevel (n k : ℕ) {i : ℕ} (hi : 0 < i) :
    paperScanZ n k i = ratio n k ^ i := by simp [paperScanZ, hi.ne']

def paperScanError (n k i : ℕ) : ℝ :=
  15 * (hitRate n ^ 2 * queryBudget n k) * paperScanZ n k i +
    Real.log n / Real.sqrt (degreeScale n)

def paperScanSignal (n k i : ℕ) : ℝ :=
  cross (Real.log n) * largestCoupling (theta n k) (alternative n k) k i

def paperScanGapFactor : ℝ := Real.exp (-4) / 128

def paperScanGap (n k i : ℕ) : ℝ := paperScanGapFactor * paperScanSignal n k i

theorem paperScanGapFactor_pos : 0 < paperScanGapFactor := by
  unfold paperScanGapFactor
  positivity

theorem paperScanGapFactor_le_one : paperScanGapFactor ≤ 1 := by
  have h : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  unfold paperScanGapFactor
  linarith

/-- Single vertex threshold, uniform over every admissible choice of `k`. -/
structure PaperScanScales (n k : ℕ) : Prop where
  n_pos : 0 < n
  valid : ValidScales n k
  log_budget : 65536 ≤ paperScanGapFactor * Real.log n
  ratio_small : ratio n k ≤ (Real.log n ^ 12)⁻¹

theorem eventually_paperScanScales :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k → PaperScanScales n k := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_validScales,
    tendsto_log_of_vertices.eventually_ge_atTop (65536 / paperScanGapFactor),
    tendsto_log_ratio_of_vertices.eventually_lt_const (show (0 : ℝ) < 1 / 5184 by norm_num)]
    with n hn hv hL hratio k hk
  have hL₁ : 1 < Real.log n := by linarith [(hv k hk).log_ge_two]
  have hloglog : 0 < Real.log (Real.log n) := Real.log_pos hL₁
  have hL₀ : 0 < Real.log n := by linarith
  have hbig : 72 ≤ Real.sqrt (Real.log n / Real.log (Real.log n)) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg hL₀.le hloglog.le), le_div_iff₀ hloglog]
    have h := (div_lt_iff₀ hL₀).mp hratio
    norm_num
    linarith
  exact ⟨hn, hv k hk, by
    simpa [mul_comm] using (div_le_iff₀ paperScanGapFactor_pos).mp hL,
    ratio_le_inv_log_pow hn hL₁ hk (by norm_num; exact hbig)⟩

namespace PaperScanScales

variable {n k : ℕ} (S : PaperScanScales n k)

include S

theorem k_pos : 0 < k := by have := S.valid.levels.1; omega

theorem log_pos : 0 < Real.log n := by linarith [S.valid.log_ge_two]

theorem log_large : 65536 ≤ Real.log n :=
  S.log_budget.trans (mul_le_of_le_one_left S.log_pos.le paperScanGapFactor_le_one)

theorem log_one : 1 ≤ Real.log n := by linarith [S.log_large]

theorem degree_pos : 0 < degreeScale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast S.n_pos) _

theorem ratio_le_inv_pow {m : ℕ} (hm : m ≤ 12) :
    ratio n k ≤ (Real.log n ^ m)⁻¹ :=
  S.ratio_small.trans ((inv_le_inv₀ (pow_pos S.log_pos _) (pow_pos S.log_pos _)).mpr
    (pow_le_pow_right₀ S.log_one hm))

theorem inv_log_pow_le_inv {m : ℕ} (hm : 1 ≤ m) :
    (Real.log n ^ m)⁻¹ ≤ (Real.log n)⁻¹ := by
  apply (inv_le_inv₀ (pow_pos S.log_pos _) S.log_pos).mpr
  simpa only [pow_one] using pow_le_pow_right₀ S.log_one hm

theorem inv_log_le {x : ℝ} (hx : 0 < x) (h : x ≤ Real.log n) :
    (Real.log n)⁻¹ ≤ x⁻¹ :=
  (inv_le_inv₀ S.log_pos hx).mpr h

theorem log_mul_ratio_le : Real.log n * ratio n k ≤ (Real.log n)⁻¹ := by
  calc
    _ ≤ Real.log n * (Real.log n ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (S.ratio_le_inv_pow (by norm_num)) S.log_pos.le
    _ = _ := by field_simp [S.log_pos.ne']

theorem z_nonneg (i : ℕ) : 0 ≤ paperScanZ n k i := by
  unfold paperScanZ
  split
  · exact sub_nonneg.mpr (positiveMassSum_le_one S.valid.ratio_pos.le S.valid.ratio_le_half k)
  · exact pow_nonneg S.valid.ratio_pos.le _

theorem z_le_one (i : ℕ) : paperScanZ n k i ≤ 1 := by
  unfold paperScanZ
  split
  · have h : 0 ≤ positiveMassSum (ratio n k) k := by
      unfold positiveMassSum
      exact Finset.sum_nonneg fun _ _ => pow_nonneg S.valid.ratio_pos.le _
    linarith
  · exact pow_le_one₀ S.valid.ratio_pos.le (by linarith [S.valid.ratio_le_half])

theorem z_pos {i : ℕ} (hi : 0 < i) : 0 < paperScanZ n k i := by
  rw [paperScanZ_posLevel n k hi]
  exact pow_pos S.valid.ratio_pos _

theorem z_le_ratio {i : ℕ} (hi : 0 < i) : paperScanZ n k i ≤ ratio n k := by
  rw [paperScanZ_posLevel n k hi]
  exact pow_le_of_le_one S.valid.ratio_pos.le (by linarith [S.valid.ratio_le_half]) hi.ne'

theorem ratio_pow_last_le_z {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    ratio n k ^ k ≤ paperScanZ n k i := by
  rw [paperScanZ_posLevel n k hi]
  exact pow_le_pow_of_le_one S.valid.ratio_pos.le (by linarith [S.valid.ratio_le_half]) hik

omit S in theorem z_succ {i : ℕ} (hi : 0 < i) :
    paperScanZ n k (i + 1) = paperScanZ n k i * ratio n k := by
  rw [paperScanZ_posLevel n k (by omega), paperScanZ_posLevel n k hi, pow_succ]

theorem z_zero_lower : 3 / 4 ≤ paperScanZ n k 0 := by
  have hs : ratio n k ≤ 1 / 8 := (S.ratio_le_inv_pow (m := 1) (by norm_num)).trans (by
    rw [pow_one]
    exact (S.inv_log_le (x := 8) (by norm_num) (by linarith [S.log_large])).trans_eq (by norm_num))
  unfold paperScanZ
  rw [ite_eq_left rfl]
  cases k with
  | zero => norm_num [positiveMassSum]
  | succ k =>
    rw [positiveMassSum_succ]
    have h := mul_le_mul_of_nonneg_left
      (show 1 + positiveMassSum (ratio n (k + 1)) k ≤ 2 by
        linarith [positiveMassSum_le_one S.valid.ratio_pos.le S.valid.ratio_le_half k])
      S.valid.ratio_pos.le
    linarith

theorem terminal_sq : degreeScale n * (ratio n k ^ k) ^ 2 = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  rw [ratio_last S.n_pos S.k_pos, degreeScale, ← Real.rpow_natCast,
    ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
  norm_num

theorem sqrt_degree_mul_terminal : Real.sqrt (degreeScale n) * ratio n k ^ k = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  rw [ratio_last S.n_pos S.k_pos, Real.sqrt_eq_rpow, degreeScale, ← Real.rpow_mul hn.le,
    ← Real.rpow_add hn]
  norm_num

theorem div_sqrt_degree : Real.log n / Real.sqrt (degreeScale n) =
    Real.log n * ratio n k ^ k := by
  have h : Real.sqrt (degreeScale n) ≠ 0 := (Real.sqrt_pos_of_pos S.degree_pos).ne'
  field_simp [h]
  linear_combination -(Real.log n) * S.sqrt_degree_mul_terminal

theorem hit_eq_terminal : hitRate n = (ratio n k ^ k) ^ 4 := by
  have h : degreeScale n ^ 2 * (ratio n k ^ k) ^ 4 = 1 := by
    convert congrArg (fun x : ℝ => x ^ 2) S.terminal_sq using 1 <;> ring
  unfold hitRate
  calc
    _ = (degreeScale n ^ 2)⁻¹ * 1 := by ring
    _ = (degreeScale n ^ 2)⁻¹ * (degreeScale n ^ 2 * (ratio n k ^ k) ^ 4) := by rw [h]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ S.degree_pos.ne'), one_mul]

theorem hit_le_half : hitRate n ≤ 1 / 2 := by
  have ht := (S.ratio_pow_last_le_z (i := 1) (by norm_num) S.k_pos).trans
    ((S.z_le_ratio (i := 1) (by norm_num)).trans S.valid.ratio_le_half)
  rw [S.hit_eq_terminal]
  exact (pow_le_pow_left₀ (pow_nonneg S.valid.ratio_pos.le _) ht _).trans (by norm_num)

theorem vertex_mul_hit : (n : ℝ) * hitRate n = degreeScale n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  unfold hitRate degreeScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le]
  nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn]
  norm_num

theorem vertex_mul_hit_terminal_sq :
    hitRate n * (n : ℝ) * (paperScanZ n k k) ^ 2 = 1 := by
  rw [mul_comm (hitRate n) (n : ℝ), S.vertex_mul_hit, paperScanZ_posLevel n k S.k_pos,
    S.terminal_sq]

theorem c_nonneg (i : ℕ) : 0 ≤ paperScanC n k i := by
  unfold paperScanC
  split <;> exact inv_nonneg.mpr (pow_nonneg S.log_pos.le _)

theorem c_le_half (i : ℕ) : paperScanC n k i ≤ 1 / 2 := by
  have h := S.inv_log_le (x := 2) (by norm_num) S.valid.log_ge_two
  unfold paperScanC
  split <;> exact (S.inv_log_pow_le_inv (by norm_num)).trans (h.trans_eq (by norm_num))

theorem query_scaled_le : hitRate n ^ 2 * queryBudget n k ≤ ratio n k ^ 3 := by
  have hq : (queryBudget n k : ℝ) ≤
      (hitRate n ^ 2)⁻¹ * ratio n k ^ 3 / Real.log n ^ (24 * k) := by
    rw [← preciseRate_eq_budget_expression S.n_pos S.k_pos]
    exact Nat.floor_le (by unfold preciseRate; positivity)
  calc
    _ ≤ hitRate n ^ 2 * ((hitRate n ^ 2)⁻¹ * ratio n k ^ 3 / Real.log n ^ (24 * k)) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = ratio n k ^ 3 / Real.log n ^ (24 * k) := by
      rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ S.valid.hit_pos.ne'), one_mul]
    _ ≤ _ := div_le_self (pow_nonneg S.valid.ratio_pos.le _) (one_le_pow₀ S.log_one)

theorem query_scaled_le_one : hitRate n ^ 2 * queryBudget n k ≤ 1 :=
  S.query_scaled_le.trans (pow_le_one₀ S.valid.ratio_pos.le (by linarith [S.valid.ratio_le_half]))

theorem error_le_of_pos {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    paperScanError n k i ≤ 16 * Real.log n * paperScanZ n k i := by
  unfold paperScanError
  rw [S.div_sqrt_degree]
  have he₁ := mul_le_mul_of_nonneg_right S.query_scaled_le_one (S.z_nonneg i)
  have he₂ := mul_le_mul_of_nonneg_left (S.ratio_pow_last_le_z hi hik) S.log_pos.le
  have he₃ := mul_le_mul_of_nonneg_right S.log_one (S.z_nonneg i)
  linarith

theorem error_zero_le : paperScanError n k 0 ≤ 1 / 4 := by
  have h16 : 16 * (Real.log n)⁻¹ ≤ 1 / 4 := by
    have h := S.inv_log_le (x := 64) (by norm_num) (by linarith [S.log_large])
    norm_num at h
    linarith
  have hq := S.query_scaled_le.trans
    (pow_le_of_le_one S.valid.ratio_pos.le (by linarith [S.valid.ratio_le_half]) (by norm_num : 3 ≠ 0))
  have hq' := mul_le_mul_of_nonneg_right hq (S.z_nonneg 0)
  have hq'' := mul_le_of_le_one_right S.valid.ratio_pos.le (S.z_le_one 0)
  have hnoise := mul_le_mul_of_nonneg_left
    ((S.ratio_pow_last_le_z (i := 1) (by norm_num) S.k_pos).trans
      (S.z_le_ratio (i := 1) (by norm_num))) S.log_pos.le
  unfold paperScanError
  rw [S.div_sqrt_degree]
  have hs := S.log_mul_ratio_le
  have hs' := S.ratio_le_inv_pow (m := 1) (by norm_num)
  rw [pow_one] at hs'
  linarith

theorem gamma_nonneg {h : ℝ} (hh : 0 ≤ h) (i : ℕ) :
    0 ≤ largestCoupling (theta n k) h k i := by
  unfold largestCoupling
  split
  · exact hh
  · exact mul_nonneg (pow_nonneg S.log_pos.le _) S.valid.ratio_pos.le

theorem gamma_le_one {h : ℝ} (hh : h ≤ alternative n k) (i : ℕ) :
    largestCoupling (theta n k) h k i ≤ 1 := by
  unfold largestCoupling
  split
  · exact hh.trans (S.valid.alternative_le_theta.trans S.valid.theta_le_one)
  · exact S.valid.theta_le_one

theorem signal_eq (i : ℕ) :
    paperScanSignal n k i =
      Real.log n ^ 6 * (if i = k then ratio n k ^ k else ratio n k) := by
  unfold paperScanSignal cross largestCoupling alternative theta
  split <;> field_simp [S.log_pos.ne']

theorem signal_pos (i : ℕ) : 0 < paperScanSignal n k i := by
  rw [S.signal_eq]
  exact mul_pos (pow_pos S.log_pos _) (by split <;> positivity [S.valid.ratio_pos])

theorem signal_lower {i : ℕ} (hi : 0 < i) :
    Real.log n ^ 6 * paperScanZ n k i ≤ paperScanSignal n k i := by
  rw [S.signal_eq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg S.log_pos.le _)
  split
  · next h => rw [h, paperScanZ_posLevel n k S.k_pos]
  · exact S.z_le_ratio hi

end PaperScanScales

end

end GreedyMIS
