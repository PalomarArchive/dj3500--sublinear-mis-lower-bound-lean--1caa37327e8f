module

public import GreedyMIS.ScanDynamicsScalesBudgets
import Mathlib.Tactic

/-! Instantiate the deterministic scan with the parameters of the block model. -/

@[expose] public section

open Filter
open scoped BigOperators

namespace GreedyMIS

noncomputable section

/-- External-rate identity for a scan on either of the paper's block laws.
It is the bridge from the conditional scan exposure to the numerical argument. -/
def PaperScanKernelMatch {n k : ℕ} (S : PaperScanScales n k) (h : ℝ)
    (hh : h ∈ Set.Icc 0 (alternative n k)) (A : ℕ → ScanLevel (hitRate n)) : Prop :=
  ∀ i, 0 < i → i ≤ k → (A i).blockers =
    scanStageBlockers A (cross (Real.log n)) (largestCoupling (theta n k) h k)
      (S.gamma_nonneg hh.1) (S.gamma_le_one hh.2) k i

namespace PaperScanScales

variable {n k : ℕ} (S : PaperScanScales n k)

include S

local notation "Lₙ" => Real.log n
local notation "pₙ" => hitRate n
local notation "aₙ" => cross (Real.log n)
local notation "zₙ" => paperScanZ n k
local notation "Tₙ" => paperScanDeadline n k
local notation "Uₙ" => paperScanU n k
local notation "eₙ" => paperScanError n k
local notation "gₙ" => paperScanGap n k

/-- On the null, the scaled total is at most an absolute constant times
`k (log n)^3` for every trajectory satisfying the caps and drift errors. -/
theorem null_scaled_count (A : ℕ → ScanLevel pₙ)
    (hz : (A k).z = zₙ k)
    (hD : PaperScanKernelMatch S 0 ⟨le_rfl, S.valid.alternative_nonneg⟩ A)
    (hgap : ScanPrefixError n (eₙ k) (A k).gap (A k).gapDrift)
    (hlead : ScanPrefixError n (eₙ k) (A k).lead (A k).leadDrift)
    (hcap : ∀ i < k, (A i).mass n ≤ 12 * Lₙ ^ 3)
    (hminor : (A k).minor n ≤ 10 * Lₙ) :
    ∑ i ∈ Finset.range (k + 1), (A i).mass n ≤ 77 * (k : ℝ) * Lₙ ^ 3 := by
  have hsym (t : ℕ) (_ : t < n) : (A k).blockers t true = (A k).blockers t false := by
    rw [hD k S.k_pos le_rfl]
    unfold scanStageBlockers scanNextNeighbor
    rw [ite_eq_right (lt_irrefl k)]
    exact scanExternal_null pₙ aₙ _ (by simp [ScanNeighbor.ofLevel, largestCoupling]) t
  have hscale : pₙ * (n : ℝ) * (A k).z ^ 2 = 1 := by
    rw [hz, S.vertex_mul_hit_terminal_sq]
  have hr : 0 ≤ pₙ ^ 2 * queryBudget n k := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have he : eₙ k ≤ 15 * (pₙ ^ 2 * queryBudget n k * (A k).z + Lₙ * (A k).z) := by
    rw [paperScanError, S.div_sqrt_degree, hz, paperScanZ_posLevel n k S.k_pos]
    linarith [mul_nonneg S.log_pos.le (pow_nonneg S.valid.ratio_pos.le k)]
  have hz1 : (A k).z ≤ 1 := by rw [hz]; exact S.z_le_one k
  have hb := scan_null_scaled_bound A hsym hgap hlead hminor hcap hscale
    hz1 hr (S.query_scaled_le_one.trans S.log_one) (by norm_num : (0 : ℝ) ≤ 15) he
  have hL : Lₙ ≤ Lₙ ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ S.log_one (by norm_num : 1 ≤ 3)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast S.k_pos
  have hlk : Lₙ ≤ (k : ℝ) * Lₙ ^ 3 :=
    hL.trans (le_mul_of_one_le_left (pow_nonneg S.log_pos.le _) hk)
  linarith

/-- On the alternative, the seeded lead passes through all positive levels.
The timing and exposure budgets are discharged, including the final gain. -/
theorem alternative_passage (A : ℕ → ScanLevel pₙ)
    (hz : ∀ i ≤ k, (A i).z = zₙ i) (hc : ∀ i ≤ k, (A i).c = paperScanC n k i)
    (hD : PaperScanKernelMatch S (alternative n k) ⟨S.valid.alternative_nonneg, le_rfl⟩ A)
    (rate₀ : ℕ → ℝ) (hzero : ∀ t, (A 0).counts t false = 0)
    (hseedError : ScanPrefixError n (eₙ 0) (A 0).mass (fun t => pₙ * rate₀ t))
    (hseedRate : ∀ t < n, (A 0).z * (1 - pₙ * ((A 0).c + 2 * aₙ)) ^ t ≤ rate₀ t)
    (hgap : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (eₙ i) (A i).gap (A i).gapDrift)
    (hmass : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (eₙ i) (A i).mass (A i).massDrift)
    (hcap : ∀ i < k, ∀ m ≤ n, (A i).mass m ≤ 12 * Lₙ ^ 3)
    (hminor : ∀ i, 0 < i → i < k → ∀ m ≤ n, (A i).minor m ≤ 10 * Lₙ) :
    (∀ i < k, ∀ m, Tₙ i ≤ m → m ≤ n → 1 / 4 ≤ (A i).lead m) ∧
      (∀ i, 0 < i → i < k → 100 * Lₙ ≤ (A i).mass (Tₙ i)) ∧ Lₙ ^ 5 ≤ (A k).mass n := by
  let gamma := largestCoupling (theta n k) (alternative n k) k
  have hmono (i : ℕ) (_ : 0 < i) (hi : i < k) : gamma (i + 1) ≤ gamma i := by
    unfold gamma largestCoupling
    rw [ite_eq_right hi.ne]
    split
    · exact S.valid.alternative_le_theta
    · exact le_rfl
  have hseed := S.seeded_lead (A 0) (hz 0 (Nat.zero_le k)) (hc 0 (Nat.zero_le k))
    rate₀ hzero hseedError hseedRate
  refine scan_alternative_two_sided A S.k_pos Tₙ Uₙ eₙ gamma gₙ S.log_one S.cross_nonneg
    S.hit_mul_cross_le (S.gamma_nonneg S.valid.alternative_nonneg) (S.gamma_le_one le_rfl) hmono hD
    (fun _ hi => S.deadline_le_n hi) (paperScanDeadline_last n k S.k_pos)
    (fun m hm _ => hseed m hm) hgap hmass hcap hminor ?_ S.external_budget ?_
  · intro i hi hik
    rw [hz (i + 1) (by omega)]
    exact S.look_ahead_budget hi hik
  · intro i hi hik
    exact S.two_sided_budget hi hik (A i) (hz i hik) (hc i hik)

end PaperScanScales

/-- The scaled last count is bounded by the scaled total. -/
theorem last_scan_mass_le_total {p : ℝ} (A : ℕ → ScanLevel p) (n k : ℕ) :
    (A k).mass n ≤ ∑ i ∈ Finset.range (k + 1), (A i).mass n := by
  exact Finset.single_le_sum
    (f := fun i => (A i).mass n)
    (fun i _ => mul_nonneg (A i).p_pos.le (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- The null bound fits beneath the paper's `L⁴` cutoff after any fixed
approximation factor, uniformly over the allowed numbers of levels. -/
theorem eventually_paperScan_count_cut {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k →
      A * (77 * (k : ℝ) * Real.log n ^ 3) ≤ Real.log n ^ 4 := by
  filter_upwards [tendsto_log_of_vertices.eventually_ge_atTop (Real.exp 1),
    tendsto_log_of_vertices.eventually_ge_atTop ((77 * A) ^ 2)] with n hlog hAlog k hk
  have hL : 0 < Real.log n := (Real.exp_pos 1).trans_le hlog
  have hl : 1 ≤ Real.log (Real.log n) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog
  have hk' : (k : ℝ) ≤ Real.sqrt (Real.log n) :=
    hk.2.trans (Real.sqrt_le_sqrt (div_le_self hL.le hl))
  have hA' : 77 * A ≤ Real.sqrt (Real.log n) :=
    (Real.le_sqrt (by positivity) hL.le).mpr hAlog
  have h := mul_le_mul hA' hk' (Nat.cast_nonneg (α := ℝ) k) (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt hL.le] at h
  calc
    _ = ((77 * A) * k) * Real.log n ^ 3 := by ring
    _ ≤ Real.log n * Real.log n ^ 3 := mul_le_mul_of_nonneg_right h (pow_nonneg hL.le _)
    _ = _ := by ring

end

end GreedyMIS
