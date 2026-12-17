module

public import GreedyMIS.Indistinguishability
public import GreedyMIS.MeanSeparation
import Mathlib.Tactic

/-! The query lower bound on promised inputs and its uniform-order mean variant. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace GreedyMIS

universe u

theorem ExpectedLowerBound.mono {n : ℕ} {A δ b b' : ℝ} {target : Graph n → Output n → ℝ}
    (h : ExpectedLowerBound.{u} n A δ b target) (hb : b' ≤ b) :
    ExpectedLowerBound.{u} n A δ b' target := by
  intro Ω _ μ _ T hT
  obtain ⟨G, hG, hcost⟩ := h Ω μ T hT
  exact ⟨G, hG, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb) hcost⟩

theorem eventually_testing_error {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 100 / Real.log n + 4 * (n : ℝ) ^ (-12 : ℝ) < δ := by
  have h₁ : Tendsto (fun n : ℕ => 100 / Real.log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_log_of_vertices).const_mul (100 : ℝ)
  have h₂ : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-12 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 12)).comp
        tendsto_natCast_atTop_atTop).const_mul (4 : ℝ)
  exact (by simpa only [add_zero] using h₁.add h₂ :
    Tendsto (fun n : ℕ => 100 / Real.log n + 4 * (n : ℝ) ^ (-12 : ℝ)) atTop (𝓝 0)).eventually_lt_const hδ

theorem eventually_preciseRate_ge_two :
    ∀ᶠ n : ℕ in atTop, ∀ k (_S : ValidScales n k), 2 ≤ preciseRate n k := by
  filter_upwards [eventually_hit_level_ge_log_mul 1] with n H k S
  have hm := H k S (Fin.last k)
  have hz := levelMass_le_one S.ratio_pos.le S.ratio_le_half (Fin.last k)
  have hq : (0 : ℝ) ≤ queryBudget n k := Nat.cast_nonneg _
  have hp := mul_le_of_le_one_left hq S.hit_le_one
  have ht := mul_le_of_le_one_right (mul_nonneg S.hit_pos.le hq) hz
  have hf : (queryBudget n k : ℝ) ≤ preciseRate n k :=
    Nat.floor_le (by unfold preciseRate; positivity)
  linarith [S.log_ge_two]

/-- The quantitative \(k\)-dependent rate from the main theorem. The threshold
in `n` is uniform in every allowed level count, and success is only required
on the graph promise in the paper. -/
theorem ordered_query_lower_bound_explicit {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k →
      ExpectedLowerBound.{u} n A δ (δ / 4 * preciseRate n k) orderedTarget := by
  have hA₀ : 0 ≤ A := by linarith
  filter_upwards [eventually_validScales, eventually_paper_chosen_order_separation,
    Oracle.eventually_fixed_test_bound, eventually_preciseRate_ge_two,
    eventually_paperScan_count_cut hA₀, eventually_testing_error hδ]
    with n hV hSep hInfo hRate hCut hErr k hk
  let S := hV k hk
  let H := hSep k S
  let D := paperTestingPair S hA₀ (hCut k hk) H.null_good H.alt_good (hInfo k S)
  intro Ω _ μ _ T hSuccess
  exact ordered_explicit_rate_of_testing_pair D (hRate k S) hδ hδ' hErr μ T hSuccess

/-- The paper's main worst-case expected-query lower bound. In particular
`nearOptimalRate n` is `n^(4/3) * exp (-25 * sqrt(log n * log(log n)))`. -/
theorem ordered_query_lower_bound {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ExpectedLowerBound.{u} n A δ (δ / 4 * nearOptimalRate n) orderedTarget := by
  filter_upwards [ordered_query_lower_bound_explicit.{u} hA hδ hδ',
    eventually_optimizedLevelCount_rates] with n H hR
  exact (H (optimizedLevelCount n) hR.1).mono (mul_le_mul_of_nonneg_left hR.2.1 (by positivity))

/-- The quantitative query lower bound also holds when the target is the
mean greedy count over a uniform order. -/
theorem mean_query_lower_bound_explicit {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k →
      ExpectedLowerBound.{u} n A δ (δ / 4 * preciseRate n k) meanTarget := by
  have hA₀ : 0 ≤ A := by linarith
  filter_upwards [eventually_validScales,
    Oracle.eventually_fixed_test_bound, eventually_preciseRate_ge_two,
    eventually_paper_mean_thresholds hA₀, eventually_testing_error hδ]
    with n hV hInfo hRate hCut hErr k hk
  let S := hV k hk
  let H := hCut k S
  let D := paperMeanTestingPair S H.1 hA₀ H.2.2 H.2.1 (hInfo k S)
  intro Ω _ μ _ T hSuccess
  exact explicit_rate_of_testing_pair D (hRate k S) hδ hδ' hErr μ T T.meanTarget_measurable hSuccess

theorem mean_query_lower_bound {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ExpectedLowerBound.{u} n A δ (δ / 4 * nearOptimalRate n) meanTarget := by
  filter_upwards [mean_query_lower_bound_explicit.{u} hA hδ hδ',
    eventually_optimizedLevelCount_rates] with n H hR
  exact (H (optimizedLevelCount n) hR.1).mono (mul_le_mul_of_nonneg_left hR.2.1 (by positivity))

/-- Multiplying an estimate by `B` converts two-sided factor `B` to
one-sided factor `B²`, without changing the order or making a query. -/
theorem inFactor_rescale_iff {B count estimate : ℝ} (hB : 0 < B) :
    inFactor (B ^ 2) count (B * estimate) ↔ count / B ≤ estimate ∧ estimate ≤ B * count := by
  unfold inFactor
  rw [div_le_iff₀ hB, mul_comm estimate B, pow_two, mul_assoc, mul_le_mul_iff_right₀ hB]

end GreedyMIS
