module

public import GreedyMIS.ScanDynamicsScales
import Mathlib.Tactic

/-!
# Deadlines and exposure estimates

The intermediate deadline rounds `1/(p zᵢ₊₁ L⁴)` directly rather than rounding
`1/(p zᵢ₊₁)` first. The proof uses the resulting one-position rounding bound.
-/

@[expose] public section

namespace GreedyMIS

noncomputable section

def paperScanU (n k i : ℕ) : ℕ := ⌈1 / (hitRate n * paperScanZ n k i)⌉₊

def paperScanDeadline (n k i : ℕ) : ℕ :=
  if i = 0 then ⌈1 / hitRate n⌉₊
  else if i = k then n
  else ⌈cross (Real.log n) / (hitRate n * paperScanZ n k (i + 1))⌉₊

def paperScanExposure (n k i m : ℕ) : ℝ := hitRate n * paperScanZ n k i * (m : ℝ)

theorem paperScanDeadline_zero (n k : ℕ) :
    paperScanDeadline n k 0 = ⌈1 / hitRate n⌉₊ := by simp [paperScanDeadline]

theorem paperScanDeadline_last (n k : ℕ) (hk : 0 < k) : paperScanDeadline n k k = n := by
  simp [paperScanDeadline, hk.ne']

private theorem scan_ceil_exposure {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r ≤ a * (⌈r / a⌉₊ : ℝ) ∧ a * (⌈r / a⌉₊ : ℝ) ≤ r + a := by
  have hl := mul_le_mul_of_nonneg_left (Nat.le_ceil (r / a)) ha.le
  have hu := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hr ha.le)).le ha.le
  have he : a * (r / a) = r := by field_simp
  constructor <;> linarith

private theorem paperScanExposure_sub (n k i : ℕ) {u v : ℕ} (h : u ≤ v) :
    paperScanExposure n k i (v - u) = paperScanExposure n k i v - paperScanExposure n k i u := by
  unfold paperScanExposure
  rw [Nat.cast_sub h]
  ring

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

theorem cross_nonneg : 0 ≤ aₙ := inv_nonneg.mpr (pow_nonneg S.log_pos.le _)

theorem cross_le_inv : aₙ ≤ Lₙ⁻¹ := S.inv_log_pow_le_inv (by norm_num)

theorem cross_le_quarter : aₙ ≤ 1 / 4 :=
  S.cross_le_inv.trans ((S.inv_log_le (x := 4) (by norm_num) (by linarith [S.log_large])).trans_eq
    (by norm_num))

theorem hit_mul_cross_le : pₙ * aₙ ≤ 1 / 4 :=
  (mul_le_of_le_one_left S.cross_nonneg S.valid.hit_le_one).trans S.cross_le_quarter

theorem hit_z_le_cross {i : ℕ} (hi : 0 < i) : pₙ * zₙ i ≤ aₙ :=
  (mul_le_of_le_one_left (S.z_nonneg i) S.valid.hit_le_one).trans
    ((S.z_le_ratio hi).trans (S.ratio_le_inv_pow (by norm_num)))

theorem seed_scaled_bounds : 1 ≤ pₙ * (Tₙ 0 : ℝ) ∧ pₙ * (Tₙ 0 : ℝ) ≤ 1 + pₙ := by
  simpa only [paperScanDeadline_zero] using
    scan_ceil_exposure S.valid.hit_pos (r := 1) zero_le_one

theorem unit_scaled_bounds {i : ℕ} (hi : 0 < i) :
    1 ≤ Eₙ i (Uₙ i) ∧ Eₙ i (Uₙ i) ≤ 1 + pₙ * zₙ i := by
  simpa only [paperScanExposure, paperScanU] using
    scan_ceil_exposure (mul_pos S.valid.hit_pos (S.z_pos hi)) (r := 1) zero_le_one

theorem unit_scaled_le_two {i : ℕ} (hi : 0 < i) : Eₙ i (Uₙ i) ≤ 2 := by
  linarith [(S.unit_scaled_bounds hi).2, S.hit_z_le_cross hi, S.cross_le_quarter]

theorem interior_scaled_bounds {i : ℕ} (hi : 0 < i) (hik : i < k) :
    aₙ ≤ Eₙ (i + 1) (Tₙ i) ∧ Eₙ (i + 1) (Tₙ i) ≤ aₙ + pₙ * zₙ (i + 1) := by
  simpa [paperScanExposure, paperScanDeadline, hi.ne', hik.ne] using
    scan_ceil_exposure (mul_pos S.valid.hit_pos (S.z_pos (i := i + 1) (by omega))) S.cross_nonneg

/-- Rounding only once moves an intermediate deadline by at most one position. -/
theorem deadline_near_paper {i : ℕ} (hi : 0 < i) (hik : i < k) :
    Tₙ i ≤ ⌈(Uₙ (i + 1) : ℝ) / Lₙ ^ 4⌉₊ ∧
      ⌈(Uₙ (i + 1) : ℝ) / Lₙ ^ 4⌉₊ ≤ Tₙ i + 1 := by
  let x : ℝ := 1 / (pₙ * zₙ (i + 1))
  have hx : 0 ≤ x := div_nonneg zero_le_one
    (mul_nonneg S.valid.hit_pos.le (S.z_nonneg (i + 1)))
  have hT : Tₙ i = ⌈x / Lₙ ^ 4⌉₊ := by
    simp only [paperScanDeadline, ite_eq_right hi.ne', ite_eq_right hik.ne]
    congr 1
    unfold x cross
    field_simp [S.log_pos.ne', S.valid.hit_pos.ne', (S.z_pos (i := i + 1) (by omega)).ne']
  have hl : x ≤ (Uₙ (i + 1) : ℝ) := Nat.le_ceil x
  have hu : (Uₙ (i + 1) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have hp := pow_nonneg S.log_pos.le (4 : ℕ)
  rw [hT]
  refine ⟨Nat.ceil_mono (div_le_div_of_nonneg_right hl hp), Nat.ceil_le.mpr ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  have h := div_le_div_of_nonneg_right hu hp
  rw [add_div, one_div] at h
  linarith [Nat.le_ceil (x / Lₙ ^ 4), inv_le_one_of_one_le₀ (one_le_pow₀ (n := 4) S.log_one)]

theorem intermediate_next_exposure_le {i : ℕ} (hi : 0 < i) (hik : i < k) :
    Eₙ (i + 1) (Tₙ i) ≤ 2 * aₙ := by
  linarith [(S.interior_scaled_bounds hi hik).2, S.hit_z_le_cross (i := i + 1) (by omega)]

theorem start_scaled_le {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    Eₙ i (Tₙ (i - 1)) ≤ 2 * aₙ := by
  by_cases h : i = 1
  · subst i
    have hT : pₙ * (Tₙ 0 : ℝ) ≤ 2 := by linarith [S.seed_scaled_bounds.2, S.valid.hit_le_one]
    have hz : zₙ 1 ≤ aₙ := (S.z_le_ratio (by norm_num)).trans (S.ratio_le_inv_pow (by norm_num))
    calc
      Eₙ 1 (Tₙ (1 - 1)) = (pₙ * (Tₙ 0 : ℝ)) * zₙ 1 := by
        simp only [Nat.sub_self, paperScanExposure]
        ring
      _ ≤ 2 * zₙ 1 := mul_le_mul_of_nonneg_right hT (S.z_nonneg 1)
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by norm_num)
  · have hh : i - 1 + 1 = i := by omega
    have hx := S.intermediate_next_exposure_le (i := i - 1) (by omega) (by omega)
    rwa [hh] at hx

theorem terminal_scaled_identity : Eₙ k (Tₙ k) * zₙ k = 1 := by
  rw [paperScanDeadline_last n k S.k_pos]
  unfold paperScanExposure
  linear_combination S.vertex_mul_hit_terminal_sq

theorem terminal_scaled_ge_four : 4 ≤ Eₙ k (Tₙ k) := by
  have hz : zₙ k ≤ 1 / 4 := (S.z_le_ratio S.k_pos).trans
    ((S.ratio_le_inv_pow (m := 4) (by norm_num)).trans S.cross_le_quarter)
  apply (mul_le_mul_iff_left₀ (S.z_pos S.k_pos)).mp
  rw [S.terminal_scaled_identity]
  linarith

theorem interior_exposure_mul_ratio {i : ℕ} (hi : 0 < i) (hik : i < k) :
    aₙ ≤ ratio n k * Eₙ i (Tₙ i) := by
  calc
    _ ≤ Eₙ (i + 1) (Tₙ i) := (S.interior_scaled_bounds hi hik).1
    _ = _ := by
      unfold paperScanExposure
      rw [z_succ hi]
      ring

theorem stop_scaled_ge_four {i : ℕ} (hi : 0 < i) (hik : i ≤ k) : 4 ≤ Eₙ i (Tₙ i) := by
  by_cases hk' : i = k
  · simpa only [hk'] using S.terminal_scaled_ge_four
  have hr : ratio n k * 4 ≤ aₙ := by
    calc
      _ ≤ Lₙ * ratio n k := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right
          (show (4 : ℝ) ≤ Lₙ by linarith [S.log_large]) S.valid.ratio_pos.le
      _ ≤ Lₙ * (Lₙ ^ 5)⁻¹ :=
        mul_le_mul_of_nonneg_left (S.ratio_le_inv_pow (by norm_num)) S.log_pos.le
      _ = _ := by unfold cross; field_simp [S.log_pos.ne']
  exact (mul_le_mul_iff_right₀ S.valid.ratio_pos).mp
    (hr.trans (S.interior_exposure_mul_ratio hi (lt_of_le_of_ne hik hk')))

theorem start_le_unit {i : ℕ} (hi : 0 < i) (hik : i ≤ k) : Tₙ (i - 1) ≤ Uₙ i := by
  have he : Eₙ i (Tₙ (i - 1)) ≤ Eₙ i (Uₙ i) := by
    linarith [S.start_scaled_le hi hik, S.cross_le_quarter, (S.unit_scaled_bounds hi).1]
  unfold paperScanExposure at he
  exact_mod_cast (mul_le_mul_iff_right₀ (mul_pos S.valid.hit_pos (S.z_pos hi))).mp he

theorem unit_le_stop {i : ℕ} (hi : 0 < i) (hik : i ≤ k) : Uₙ i ≤ Tₙ i := by
  have he : Eₙ i (Uₙ i) ≤ Eₙ i (Tₙ i) := by
    linarith [S.unit_scaled_le_two hi, S.stop_scaled_ge_four hi hik]
  unfold paperScanExposure at he
  exact_mod_cast (mul_le_mul_iff_right₀ (mul_pos S.valid.hit_pos (S.z_pos hi))).mp he

theorem unit_sub_start_scaled {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    1 / 2 ≤ Eₙ i (Uₙ i - Tₙ (i - 1)) := by
  rw [paperScanExposure_sub n k i (S.start_le_unit hi hik)]
  linarith [S.start_scaled_le hi hik, S.cross_le_quarter, (S.unit_scaled_bounds hi).1]

theorem stop_sub_unit_scaled {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    Eₙ i (Tₙ i) / 2 ≤ Eₙ i (Tₙ i - Uₙ i) := by
  rw [paperScanExposure_sub n k i (S.unit_le_stop hi hik)]
  linarith [S.unit_scaled_le_two hi, S.stop_scaled_ge_four hi hik]

theorem deadline_le_n {i : ℕ} (hi : i ≤ k) : Tₙ i ≤ n := by
  by_cases he : i = k
  · rw [he, paperScanDeadline_last n k S.k_pos]
  have hterminal : 4 ≤ Eₙ k n := by
    simpa only [paperScanDeadline_last n k S.k_pos] using S.terminal_scaled_ge_four
  by_cases hzero : i = 0
  · subst i
    have he : Eₙ k n ≤ pₙ * (n : ℝ) := by
      calc
        _ = pₙ * (n : ℝ) * zₙ k := by unfold paperScanExposure; ring
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg S.valid.hit_pos.le (Nat.cast_nonneg _))
          (S.z_le_one k)
    have hc : pₙ * (Tₙ 0 : ℝ) ≤ pₙ * (n : ℝ) := by
      linarith [S.seed_scaled_bounds.2, S.valid.hit_le_one]
    exact_mod_cast (mul_le_mul_iff_right₀ S.valid.hit_pos).mp hc
  · have hip : 0 < i := Nat.pos_of_ne_zero hzero
    have hik : i < k := lt_of_le_of_ne hi he
    have hh : Eₙ k n ≤ Eₙ (i + 1) n := by
      unfold paperScanExposure
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ S.valid.hit_pos.le
      rw [paperScanZ_posLevel n k S.k_pos]
      exact S.ratio_pow_last_le_z (by omega) (by omega)
    have hx : Eₙ (i + 1) (Tₙ i) ≤ Eₙ (i + 1) n := by
      linarith [S.intermediate_next_exposure_le hip hik, S.cross_le_quarter]
    unfold paperScanExposure at hx
    exact_mod_cast (mul_le_mul_iff_right₀
      (mul_pos S.valid.hit_pos (S.z_pos (i := i + 1) (by omega)))).mp hx

theorem stop_signal_exposure {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    (if i = k then Lₙ ^ 6 else Lₙ ^ 2) ≤ Eₙ i (Tₙ i) * paperScanSignal n k i := by
  rw [S.signal_eq]
  by_cases h : i = k
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have he := S.terminal_scaled_identity
    rw [paperScanZ_posLevel n k S.k_pos] at he
    have hh : Eₙ k (Tₙ k) * (Lₙ ^ 6 * ratio n k ^ k) = Lₙ ^ 6 := by
      linear_combination Lₙ ^ 6 * he
    exact hh.ge
  · rw [ite_eq_right h, ite_eq_right h]
    calc
      _ = Lₙ ^ 6 * aₙ := by unfold cross; field_simp [S.log_pos.ne']
      _ ≤ Lₙ ^ 6 * (ratio n k * Eₙ i (Tₙ i)) := mul_le_mul_of_nonneg_left
        (S.interior_exposure_mul_ratio hi (lt_of_le_of_ne hik h)) (pow_nonneg S.log_pos.le _)
      _ = _ := by ring

end PaperScanScales

end

end GreedyMIS
