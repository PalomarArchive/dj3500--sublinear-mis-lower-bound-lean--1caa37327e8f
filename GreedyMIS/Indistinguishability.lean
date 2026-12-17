module

public import GreedyMIS.OracleBudget
public import GreedyMIS.AdaptiveHitsScales
import Mathlib.Tactic

/-! Indistinguishability of all ordinary tests at the paper's query budget. -/

@[expose] public section

open Filter
open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters

variable {n k : ℕ}

theorem hitRate_sq_queryBudget_le_one (S : OracleScales n k) (hn : 0 < n) :
    hitRate n * (hitRate n * queryBudget n k) ≤ 1 := by
  let p := hitRate n
  let s := ratio n k
  let L := Real.log n
  have hp := S.valid.hit_pos
  have hs := S.valid.ratio_pos
  have hL : 1 ≤ L := by linarith [S.log_large]
  have hd : 1 ≤ L ^ (24 * k) := one_le_pow₀ hL
  have hq : (queryBudget n k : ℝ) ≤ (p ^ 2)⁻¹ * s ^ 3 / L ^ (24 * k) := by
    rw [← preciseRate_eq_budget_expression hn (show 0 < k from by have := S.valid.levels.1; omega)]
    exact Nat.floor_le (by unfold preciseRate; positivity)
  change p * (p * queryBudget n k) ≤ 1
  calc
    _ ≤ p * (p * ((p ^ 2)⁻¹ * s ^ 3 / L ^ (24 * k))) := by gcongr
    _ = s ^ 3 / L ^ (24 * k) := by field_simp [show p ≠ 0 from hp.ne']
    _ ≤ 1 := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr
      (by rw [one_mul]; exact (pow_le_one₀ hs.le (by linarith [S.valid.ratio_le_half])).trans hd)

theorem disclosureRho_div_omega (S : OracleScales n k) :
    disclosureRho n k / disclosureOmega n k = 1 / Real.log n := by
  unfold disclosureOmega
  have hL : Real.log n ≠ 0 := by linarith [S.log_large]
  field_simp [hL, S.rho_pos.ne']

theorem two_ratio_le_omega (S : OracleScales n k) : 2 * ratio n k ≤ disclosureOmega n k := by
  rw [disclosureOmega_eq]
  apply mul_le_mul_of_nonneg_right _ S.valid.ratio_pos.le
  exact (by norm_num : (2 : ℝ) ≤ 2 ^ 12).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [S.log_large]) _)

theorem information_le_budget (S : OracleScales n k) (hn : 0 < n) (T : Tree n Bool)
    (hT : T.depth ≤ queryBudget n k)
    (hmean : ∀ i : Level k, 1 ≤ hitRate n * queryBudget n k * levelMass (ratio n k) i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (alternative n k)) :
    (levelLaw (paperBase S.valid)).expect (fun l =>
      let E := paperExperiment S.valid (T.withoutRepeats []) l
      (E.leafLaw t).information (E.leafScore t)) ≤ 26000 * informationScale n k := by
  let B := paperBase S.valid
  let P := B.signedWorldLaw (n := n) t
  let W := T.withoutRepeats []
  let ω := disclosureOmega n k
  let ρ := disclosureRho n k
  let L := Real.log n
  let M := 256 * L ^ 2 * ω ^ (2 * (k - 1))
  let pw := (hitRate n) * queryBudget n k
  let z := ratio n k
  have hnr : W.NorepeatFrom ∅ := by simpa [W] using T.withoutRepeats_norepeatFrom []
  have htθ : |t| ≤ theta n k := (abs_of_nonneg ht.1).trans_le (ht.2.trans S.valid.alternative_le_theta)
  have hp0 : 0 ≤ pw := mul_nonneg S.valid.hit_pos.le (Nat.cast_nonneg _)
  have hL0 : 1 ≤ L := by linarith [S.log_large]
  have hM : 0 ≤ M := by
    have := S.omega_pos
    unfold M ω
    positivity
  have hsum : (levelLaw B).expect (fun l =>
        let E := paperExperiment S.valid W l
        (E.leafLaw t).information (E.leafScore t)) ≤
      M * expectedAcrossLevels P ρ W (fun l => Label.disclosureWeight l ω) +
        4 * expectedAcrossLevels P ρ W terminalProductReward := by
    rw [← signedWorldLaw_map_levels B t]
    unfold FiniteLaw.expect expectedAcrossLevels
    simp only [FiniteLaw.mass_map_eq_prob]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    have hn0 := P.prob_nonneg (hasOracleLevels l)
    change P.prob (hasOracleLevels l) * _ ≤ _
    by_cases h : 0 < P.prob (hasOracleLevels l)
    · have hlevels : 0 < (levelLaw B).mass l := by
        rw [← signedWorldLaw_map_levels B t, FiniteLaw.mass_map_eq_prob]
        exact h
      have h' := mul_le_mul_of_nonneg_left (paperExperiment_info_le_paid S W hnr l htθ hlevels) hn0
      exact h'.trans_eq (by
        let E := hasOracleLevels l
        let A := paperScript W l
        let d := A.expectedReward P (promoted (Label.disclosureWeight l ω)) E
        let r := A.expectedReward P (promoted (terminalProductReward l)) E
        change P.prob E * (M * d + 4 * r) = M * (P.prob E * d) + 4 * (P.prob E * r)
        ring)
    · have hz := le_antisymm (le_of_not_gt h) hn0
      simp [hz]
  obtain ⟨hd, ho⟩ := expect_signedWorldLaw_acrossLevels_cached_total_terminal_le B T hT S.valid.levels.1
    (ρ := ρ) (L := L) (ω := ω) ht.1 (ht.2.trans (S.valid.alternative_le_theta.trans S.theta_lt_half.le))
    S.valid.ratio_pos (two_ratio_le_omega S) S.omega_lt_one.le (by linarith [S.log_large])
    (disclosureRho_div_omega S) (hitRate_sq_queryBudget_le_one S hn) hmean
  have hscale : pw * ω ^ (2 * (k - 1)) ≤ informationScale n k := by
    have hpw : pw ≤ pw / z := (le_div_iff₀ S.valid.ratio_pos).mpr
      (mul_le_of_le_one_right hp0 (by linarith [S.valid.ratio_le_half]))
    have hpw' : pw / z ≤ L ^ 2 * (pw / z) :=
      le_mul_of_one_le_left (div_nonneg hp0 S.valid.ratio_pos.le) (one_le_pow₀ hL0)
    exact mul_le_mul_of_nonneg_right (hpw.trans hpw') (pow_nonneg S.omega_pos.le _)
  change (levelLaw B).expect _ ≤ _
  refine hsum.trans ?_
  have hd' := mul_le_mul_of_nonneg_left hd hM
  have ho' := mul_le_mul_of_nonneg_left ho (show (0 : ℝ) ≤ 4 by norm_num)
  have hd'' : M * (100 * pw / z) = 25600 * informationScale n k := by
    unfold M informationScale
    change _ = 25600 * (L ^ 2 * (pw / z) * ω ^ (2 * (k - 1)))
    ring
  have hI : 0 ≤ informationScale n k := (mul_nonneg hp0 (pow_nonneg S.omega_pos.le _)).trans hscale
  change M * expectedAcrossLevels P ρ W _ + 4 * expectedAcrossLevels P ρ W _ ≤ _
  change M * expectedAcrossLevels P ρ W _ ≤ M * (100 * pw / z) at hd'
  rw [hd''] at hd'
  change 4 * expectedAcrossLevels P ρ W _ ≤ 4 * (16 * pw * ω ^ (2 * (k - 1))) at ho'
  linarith [mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 64 by norm_num)]

/-- Every fixed adjacency test within the query budget has acceptance
probabilities differing by at most `100 / log n` in the hard laws. -/
theorem fixed_test_bound (S : OracleScales n k) (hn : 0 < n) (T : Tree n Bool)
    (hT : T.depth ≤ queryBudget n k)
    (hmean : ∀ i : Level k, 1 ≤ hitRate n * queryBudget n k * levelMass (ratio n k) i) :
    |(altGraphLaw S.valid).prob (fun G => T.eval G = true) -
        (nullGraphLaw S.valid).prob (fun G => T.eval G = true)| ≤ 100 / Real.log n := by
  let W := T.withoutRepeats []
  have hnr : W.NorepeatFrom ∅ := by simpa [W] using T.withoutRepeats_norepeatFrom []
  have he (G : Graph n) : W.eval G = T.eval G := T.eval_withoutRepeats G [] (by simp)
  have h := graphTest_le_of_average_information S hn W 26000 (by norm_num)
    (fun t ht l => paperExperiment_differentiates S W hnr l
      ((abs_of_nonneg ht.1).trans_le (ht.2.trans S.valid.alternative_le_theta)))
    (fun t ht => information_le_budget S hn T hT hmean ht)
  simp only [he] at h
  refine h.trans ?_
  rw [show Real.sqrt 26000 / (2 * Real.log n) = (Real.sqrt 26000 / 2) / Real.log n by ring]
  apply (div_le_div_iff_of_pos_right (show 0 < Real.log n by linarith [S.log_large])).mpr
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  norm_num
  exact (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 200)).mpr (by norm_num)

theorem eventually_fixed_test_bound :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) (T : Tree n Bool), T.depth ≤ queryBudget n k →
      |(altGraphLaw S).prob (fun G => T.eval G = true) -
        (nullGraphLaw S).prob (fun G => T.eval G = true)| ≤ 100 / Real.log n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_oracleScales,
    eventually_hit_level_ge_log_mul 1] with n hn hS hM k S T hT
  exact fixed_test_bound (hS k S) hn T hT
    (fun i => (by linarith [S.log_ge_two] : (1 : ℝ) ≤ 1 * Real.log n).trans (hM k S i))

end
end GreedyMIS.Oracle
