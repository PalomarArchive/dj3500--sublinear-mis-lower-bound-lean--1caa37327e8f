module

public import GreedyMIS.ScanDynamicsScalesTiming
import Mathlib.Tactic

/-! Numerical hypotheses of the deterministic amplification and seed lemmas. -/

@[expose] public section

namespace GreedyMIS

noncomputable section

def paperScanTarget (n k i : ℕ) : ℝ :=
  if i < k then 100 * Real.log n else Real.log n ^ 5

namespace PaperScanScales

variable {n k : ℕ} (S : PaperScanScales n k)

include S

local notation "Lₙ" => Real.log n
local notation "pₙ" => hitRate n
local notation "aₙ" => cross (Real.log n)
local notation "zₙ" => paperScanZ n k
local notation "Tₙ" => paperScanDeadline n k
local notation "Uₙ" => paperScanU n k
local notation "Eₙ" => paperScanExposure n k
local notation "bₙ" => paperScanSignal n k
local notation "eₙ" => paperScanError n k
local notation "gₙ" => paperScanGap n k

private theorem error_le_inv {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    eₙ i ≤ 16 * Lₙ⁻¹ := by
  have h := (mul_le_mul_of_nonneg_left (S.z_le_ratio hi) S.log_pos.le).trans S.log_mul_ratio_le
  linarith [S.error_le_of_pos hi hik, mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 16)]

private theorem error_le_inv_mul_signal {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    eₙ i ≤ (16 * Lₙ⁻¹) * bₙ i := by
  have h : Lₙ ^ 2 * zₙ i ≤ bₙ i :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ S.log_one (by norm_num : 2 ≤ 6))
      (S.z_nonneg i)).trans (S.signal_lower hi)
  calc
    _ ≤ 16 * Lₙ * zₙ i := S.error_le_of_pos hi hik
    _ = (16 * Lₙ⁻¹) * (Lₙ ^ 2 * zₙ i) := by field_simp [S.log_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h
      (mul_nonneg (by norm_num) (inv_nonneg.mpr S.log_pos.le))

private theorem prior_cap_plus_le : 12 * Lₙ ^ 3 + 1 / 16 ≤ 13 * Lₙ ^ 3 := by
  linarith [one_le_pow₀ (n := 3) S.log_one]

theorem external_budget : 4 * aₙ * (12 * Lₙ ^ 3 + 1 / 16) ≤ 1 / 2 := by
  have h := S.inv_log_le (x := 104) (by norm_num) (by linarith [S.log_large])
  calc
    _ ≤ 4 * aₙ * (13 * Lₙ ^ 3) :=
      mul_le_mul_of_nonneg_left S.prior_cap_plus_le (mul_nonneg (by norm_num) S.cross_nonneg)
    _ = 52 * Lₙ⁻¹ := by unfold cross; field_simp [S.log_pos.ne']; ring
    _ ≤ _ := by norm_num at h; linarith

theorem look_ahead_budget {i : ℕ} (hi : 0 < i) (hik : i < k) :
    pₙ * (Tₙ i : ℝ) * zₙ (i + 1) + eₙ (i + 1) ≤ 1 / 16 := by
  have hx := S.intermediate_next_exposure_le hi hik
  have he := S.error_le_inv (i := i + 1) (by omega) (by omega)
  have hL := S.inv_log_le (x := 288) (by norm_num) (by linarith [S.log_large])
  unfold paperScanExposure at hx
  linarith [S.cross_le_inv]

private theorem unit_budget {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    pₙ * (Uₙ i : ℝ) * zₙ i + eₙ i ≤ 2 := by
  have hu := (S.unit_scaled_bounds hi).2
  have hL := S.inv_log_le (x := 17) (by norm_num) (by linarith [S.log_large])
  unfold paperScanExposure at hu
  linarith [S.hit_z_le_cross hi, S.cross_le_inv, S.error_le_inv hi hik]

private theorem gap_budget {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    gₙ i + eₙ i + (Tₙ (i - 1) : ℝ) *
        (pₙ * zₙ i / 2 * (4 * bₙ i * (12 * Lₙ ^ 3 + 1 / 16))) ≤
      ((Uₙ i - Tₙ (i - 1) : ℕ) : ℝ) * (pₙ * zₙ i / 4 * Real.exp (-4) * (bₙ i / 8)) := by
  have hB := (S.signal_pos i).le
  have hstart := S.start_scaled_le hi hik
  have hearly : (Tₙ (i - 1) : ℝ) *
      (pₙ * zₙ i / 2 * (4 * bₙ i * (12 * Lₙ ^ 3 + 1 / 16))) ≤ (52 * Lₙ⁻¹) * bₙ i := by
    calc
      _ = 2 * (Eₙ i (Tₙ (i - 1)) * (12 * Lₙ ^ 3 + 1 / 16)) * bₙ i := by
        unfold paperScanExposure
        ring
      _ ≤ 2 * ((2 * aₙ) * (13 * Lₙ ^ 3)) * bₙ i := by
        apply mul_le_mul_of_nonneg_right _ hB
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hstart S.prior_cap_plus_le (by positivity [S.log_pos])
          (mul_nonneg (by norm_num) S.cross_nonneg)
      _ = _ := by unfold cross; field_simp [S.log_pos.ne']; ring
  have hc : 68 * Lₙ⁻¹ ≤ paperScanGapFactor := by
    rw [← div_eq_mul_inv, div_le_iff₀ S.log_pos]
    linarith [S.log_budget]
  calc
    _ ≤ gₙ i + (16 * Lₙ⁻¹) * bₙ i + (52 * Lₙ⁻¹) * bₙ i :=
      add_le_add (add_le_add le_rfl (S.error_le_inv_mul_signal hi hik)) hearly
    _ = (paperScanGapFactor + 68 * Lₙ⁻¹) * bₙ i := by unfold paperScanGap; ring
    _ ≤ (2 * paperScanGapFactor) * bₙ i := mul_le_mul_of_nonneg_right (by linarith) hB
    _ ≤ (4 * paperScanGapFactor * Eₙ i (Uₙ i - Tₙ (i - 1))) * bₙ i := by
      apply mul_le_mul_of_nonneg_right _ hB
      nlinarith [mul_le_mul_of_nonneg_left (S.unit_sub_start_scaled hi hik)
        paperScanGapFactor_pos.le]
    _ = _ := by unfold paperScanGapFactor paperScanExposure; ring

private theorem self_budget {i : ℕ} (hik : i ≤ k) :
    paperScanC n k i * paperScanTarget n k i ≤ 1 / 4 := by
  unfold paperScanC paperScanTarget
  by_cases h : i = k
  · rw [ite_eq_left h, ite_eq_right (show ¬i < k by omega)]
    calc
      _ = Lₙ⁻¹ := by field_simp [S.log_pos.ne']
      _ ≤ _ := (S.inv_log_le (x := 4) (by norm_num) (by linarith [S.log_large])).trans_eq
        (by norm_num)
  · rw [ite_eq_right h, ite_eq_left (lt_of_le_of_ne hik h)]
    have h' := S.inv_log_le (x := 400) (by norm_num) (by linarith [S.log_large])
    calc
      _ = 100 * Lₙ⁻¹ := by field_simp [S.log_pos.ne']
      _ ≤ _ := by norm_num at h'; linarith

private theorem count_budget {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    paperScanTarget n k i + eₙ i ≤
      ((Tₙ i - Uₙ i : ℕ) : ℝ) * (pₙ * zₙ i / 8 * gₙ i) := by
  let base : ℝ := if i = k then Lₙ ^ 5 else Lₙ
  let capacity : ℝ := if i = k then Lₙ ^ 6 else Lₙ ^ 2
  have hbase : 0 ≤ base := by unfold base; split <;> positivity [S.log_pos]
  have hcapacity : Lₙ * base = capacity := by
    unfold base capacity
    split <;> ring
  have he : eₙ i ≤ 16 * Lₙ :=
    (S.error_le_of_pos hi hik).trans (mul_le_of_le_one_right (by positivity [S.log_pos]) (S.z_le_one i))
  have ht : paperScanTarget n k i + eₙ i ≤ 116 * base := by
    by_cases h : i = k
    · have hL : Lₙ ≤ Lₙ ^ 5 := by
        simpa only [pow_one] using pow_le_pow_right₀ S.log_one (by norm_num : 1 ≤ 5)
      unfold paperScanTarget base
      rw [ite_eq_right (show ¬i < k by omega), ite_eq_left h]
      linarith [pow_nonneg S.log_pos.le 5]
    · unfold paperScanTarget base
      rw [ite_eq_left (lt_of_le_of_ne hik h), ite_eq_right h]
      linarith
  have hB := (S.signal_pos i).le
  have h16 : 0 ≤ paperScanGapFactor / 16 := by positivity [paperScanGapFactor_pos]
  calc
    _ ≤ 116 * base := ht
    _ ≤ (paperScanGapFactor / 16 * Lₙ) * base :=
      mul_le_mul_of_nonneg_right (by linarith [S.log_budget]) hbase
    _ = paperScanGapFactor / 16 * capacity := by rw [← hcapacity]; ring
    _ ≤ paperScanGapFactor / 16 * (Eₙ i (Tₙ i) * bₙ i) :=
      mul_le_mul_of_nonneg_left (S.stop_signal_exposure hi hik) h16
    _ = paperScanGapFactor / 8 * (Eₙ i (Tₙ i) / 2 * bₙ i) := by ring
    _ ≤ paperScanGapFactor / 8 * (Eₙ i (Tₙ i - Uₙ i) * bₙ i) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (S.stop_sub_unit_scaled hi hik) hB)
      (by positivity [paperScanGapFactor_pos])
    _ = _ := by unfold paperScanExposure paperScanGap; ring

/-- Every field of the finite-time amplification budget for the paper's parameters. -/
theorem two_sided_budget {i : ℕ} (hi : 0 < i) (hik : i ≤ k) (A : ScanLevel pₙ)
    (hz : A.z = zₙ i) (hc : A.c = paperScanC n k i) :
    ScanTwoSidedBudget A (eₙ i) aₙ (12 * Lₙ ^ 3)
      (largestCoupling (theta n k) (alternative n k) k i) (gₙ i) (paperScanTarget n k i)
      (Tₙ (i - 1)) (Uₙ i) (Tₙ i) := by
  refine ⟨S.start_le_unit hi hik, S.unit_le_stop hi hik,
    mul_pos paperScanGapFactor_pos (S.signal_pos i), ?_, ?_, ?_, ?_⟩
  · simpa only [hz] using S.unit_budget hi hik
  · rw [hz]
    convert S.gap_budget hi hik using 1 <;> unfold paperScanSignal <;> ring
  · rw [hc]
    exact S.self_budget hik
  · simpa only [hz] using S.count_budget hi hik

private theorem seed_avoidance_bounds :
    let q := pₙ * (paperScanC n k 0 + 2 * aₙ)
    0 ≤ q ∧ q ≤ 1 / 2 ∧ 1 / 2 ≤ zₙ 0 * (1 - q) ^ Tₙ 0 := by
  let q := pₙ * (paperScanC n k 0 + 2 * aₙ)
  change 0 ≤ q ∧ q ≤ 1 / 2 ∧ 1 / 2 ≤ zₙ 0 * (1 - q) ^ Tₙ 0
  have hC : paperScanC n k 0 ≤ Lₙ⁻¹ := by
    unfold paperScanC
    split <;> exact S.inv_log_pow_le_inv (by norm_num)
  have hcost : 0 ≤ paperScanC n k 0 + 2 * aₙ := by
    linarith [S.c_nonneg 0, S.cross_nonneg]
  have hcost' : paperScanC n k 0 + 2 * aₙ ≤ 3 * Lₙ⁻¹ := by linarith [S.cross_le_inv]
  have hq : 0 ≤ q := mul_nonneg S.valid.hit_pos.le hcost
  have hL := S.inv_log_le (x := 48) (by norm_num) (by linarith [S.log_large])
  have hq' : q ≤ 1 / 2 := by
    have h := (mul_le_of_le_one_left hcost S.valid.hit_le_one).trans hcost'
    change q ≤ 3 * Lₙ⁻¹ at h
    linarith
  have hT : pₙ * (Tₙ 0 : ℝ) ≤ 2 := by linarith [S.seed_scaled_bounds.2, S.valid.hit_le_one]
  have hbudget : q * (Tₙ 0 : ℝ) ≤ 1 / 8 := by
    calc
      _ = (pₙ * (Tₙ 0 : ℝ)) * (paperScanC n k 0 + 2 * aₙ) := by unfold q; ring
      _ ≤ 2 * (3 * Lₙ⁻¹) := mul_le_mul hT hcost' hcost (by norm_num)
      _ ≤ _ := by linarith
  have hpow : 3 / 4 ≤ (1 - q) ^ Tₙ 0 := by
    have hp := scan_avoidance_lower hq hq' hbudget
    linarith [Real.add_one_le_exp (-2 * (1 / 8 : ℝ))]
  refine ⟨hq, hq', le_trans ?_ (mul_le_mul S.z_zero_lower hpow (by norm_num) (S.z_nonneg 0))⟩
  norm_num

/-- Seed the induction directly from the one-sign rate lower bound. -/
theorem seeded_lead (A : ScanLevel pₙ) (hz : A.z = zₙ 0) (hc : A.c = paperScanC n k 0)
    (rate₀ : ℕ → ℝ) (hzero : ∀ t, A.counts t false = 0)
    (herr : ScanPrefixError n (eₙ 0) A.mass (fun t => pₙ * rate₀ t))
    (hrate : ∀ t < n, A.z * (1 - pₙ * (A.c + 2 * aₙ)) ^ t ≤ rate₀ t) :
    ∀ m, Tₙ 0 ≤ m → 1 / 4 ≤ A.lead m := by
  obtain ⟨h0, h1, hfloor⟩ := S.seed_avoidance_bounds
  rw [← hc] at h0 h1 hfloor
  rw [← hz] at hfloor
  have hstop := S.deadline_le_n (i := 0) (Nat.zero_le k)
  refine A.seed_lead_of_avoidance (start := Tₙ 0) rate₀ hstop hzero herr h0 (by linarith)
    (fun t ht => hrate t (ht.trans_le hstop)) ?_
  have hmul := mul_le_mul S.seed_scaled_bounds.1 hfloor (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (mul_nonneg S.valid.hit_pos.le (Nat.cast_nonneg _))
  linarith [S.error_zero_le]

end PaperScanScales

end

end GreedyMIS
