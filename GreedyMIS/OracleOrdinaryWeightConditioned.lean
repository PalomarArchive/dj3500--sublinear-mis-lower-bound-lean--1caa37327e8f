module

public import GreedyMIS.OracleOrdinaryWeightExpectation
public import GreedyMIS.OracleInvariantAccounting
import Mathlib.Tactic

/-! Relating pointwise-compiled rewards to the level-conditioned scripts used
in the information estimate. -/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {α : Type*}

theorem ordinaryRevealReward_eq_label (levels : Vertex n → Level k) (ω : ℝ) :
    ordinaryRevealReward levels ω = Label.ordinaryWeight levels ω := by
  funext l
  cases he : l.operation with
  | reveal v extra =>
    cases extra <;> simp [ordinaryRevealReward, Label.ordinaryWeight, revealReward, countReward,
      Disclosure.Load.weight, disclosureWeight, he]
  | product e fresh noisy =>
    cases fresh <;> cases noisy <;>
      simp [ordinaryRevealReward, Label.ordinaryWeight, revealReward, countReward, he]
  | done | hit | keep =>
    simp [ordinaryRevealReward, Label.ordinaryWeight, revealReward, countReward, he]

/-- Initial history that fixes the levels but not the signs or pair coins. -/
def hasOracleLevels (levels : Vertex n → Level k) (w : BlockParameters.OracleWorld n k) : Prop :=
  (fun v => (w.1 v).1) = levels

def expectedAcrossLevels (P : FiniteLaw (BlockParameters.OracleWorld n k)) (ρ : ℝ) (T : Tree n α)
    (reward : (Vertex n → Level k) → Label n → ℝ) : ℝ :=
  ∑ levels : (Vertex n → Level k), P.prob (hasOracleLevels levels) *
    (enhance levels ρ T State.empty).expectedReward P (fun l _ _ => reward levels l)
      (hasOracleLevels levels)

/-- Averaging over the revealed level histories is exactly the expectation of
the program compiled separately on each actual sampled world. -/
theorem expectedAcrossLevels_eq_expect (P : FiniteLaw (BlockParameters.OracleWorld n k))
    (ρ : ℝ) (T : Tree n α) (reward : (Vertex n → Level k) → Label n → ℝ) :
    expectedAcrossLevels P ρ T reward =
      P.expect (fun w => (enhance (fun v => (w.1 v).1) ρ T State.empty).rewards
        (reward (fun v => (w.1 v).1)) w) := by
  unfold expectedAcrossLevels
  simp_rw [Script.expectedReward_eq_expect_rewards]
  have hsum (X : (Vertex n → Level k) → BlockParameters.OracleWorld n k → ℝ) :
      P.expect (fun w => ∑ i, X i w) = ∑ i, P.expect (X i) :=
    Concentration.expect_sum P.mass _ _
  rw [← hsum]
  apply congrArg P.expect
  funext w
  rw [Finset.sum_eq_single (fun v => (w.1 v).1)]
  · simp [hasOracleLevels]
  · intro l _ hl
    rw [ite_eq_right (fun h => hl h.symm)]
  · simp

theorem expectedAcrossLevels_ordinary_eq (P : FiniteLaw (BlockParameters.OracleWorld n k))
    (ρ ω : ℝ) (T : Tree n α) :
    expectedAcrossLevels P ρ T (fun levels => Label.ordinaryWeight levels ω) =
      P.expect (ordinaryRewardsOn ρ ω T) := by
  rw [expectedAcrossLevels_eq_expect]
  apply congrArg P.expect
  funext w
  change _ = (enhance (fun v => (w.1 v).1) ρ T State.empty).rewards
    (ordinaryRevealReward (fun v => (w.1 v).1) ω) w
  rw [ordinaryRevealReward_eq_label]

theorem expectedAcrossLevels_terminal_eq (P : FiniteLaw (BlockParameters.OracleWorld n k))
    (ρ : ℝ) (T : Tree n α) :
    expectedAcrossLevels P ρ T terminalProductReward = P.expect (terminalRewardsOn ρ T) :=
  expectedAcrossLevels_eq_expect P ρ T terminalProductReward

theorem expectedAcrossLevels_disclosures_le (P : FiniteLaw (BlockParameters.OracleWorld n k))
    {ρ ω L : ℝ} (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) (hL : 2 ≤ L) (hρω : ρ / ω = 1 / L)
    (T : Tree n α) (hnr : T.NorepeatFrom ∅) :
    expectedAcrossLevels P ρ T (fun levels => Label.disclosureWeight levels ω) ≤
      2 * expectedAcrossLevels P ρ T (fun levels => Label.ordinaryWeight levels ω) := by
  rw [expectedAcrossLevels_eq_expect, expectedAcrossLevels_eq_expect, ← P.expect_mul]
  exact P.expect_mono (fun w => compiled_disclosureWeight_le_two_ordinaryWeight hω₀ hω₁ hL hρω T hnr w)

/-- Ordinary and terminal rewards in the form used by the information proof:
weighted sums of conditional expected rewards after initially revealing the levels. -/
theorem expect_signedWorldLaw_acrossLevels_cached_ordinary_terminal_le
    (B : BlockParameters k) (T : Tree n α) {q : ℕ} (hq : T.depth ≤ q) (hk : 2 ≤ k)
    (ρ ω h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 2) (hs : 0 < B.s) (hω : 2 * B.s ≤ ω)
    (hr : B.p * (B.p * q) ≤ 1) (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    expectedAcrossLevels (B.signedWorldLaw h) ρ (T.withoutRepeats [])
        (fun levels => Label.ordinaryWeight levels ω) ≤ 50 * (B.p * q) / B.s ∧
      expectedAcrossLevels (B.signedWorldLaw h) ρ (T.withoutRepeats [])
        terminalProductReward ≤ 16 * (B.p * q) * ω ^ (2 * (k - 1)) := by
  rw [expectedAcrossLevels_ordinary_eq, expectedAcrossLevels_terminal_eq]
  exact expect_signedWorldLaw_cached_ordinary_terminal_le B T hq hk ρ ω h hh₀ hh₁ hs hω hr hmean

/-- Level-conditioned total disclosure and terminal rewards, including the
factor of two for overload disclosures on a certified cached tree. -/
theorem expect_signedWorldLaw_acrossLevels_cached_total_terminal_le
    (B : BlockParameters k) (T : Tree n α) {q : ℕ} (hq : T.depth ≤ q) (hk : 2 ≤ k)
    {L ρ ω h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 2) (hs : 0 < B.s) (hω : 2 * B.s ≤ ω)
    (hω₁ : ω ≤ 1) (hL : 2 ≤ L) (hρω : ρ / ω = 1 / L)
    (hr : B.p * (B.p * q) ≤ 1) (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    expectedAcrossLevels (B.signedWorldLaw h) ρ (T.withoutRepeats [])
        (fun levels => Label.disclosureWeight levels ω) ≤ 100 * (B.p * q) / B.s ∧
      expectedAcrossLevels (B.signedWorldLaw h) ρ (T.withoutRepeats [])
        terminalProductReward ≤ 16 * (B.p * q) * ω ^ (2 * (k - 1)) := by
  obtain ⟨ho, ht⟩ :=
    expect_signedWorldLaw_acrossLevels_cached_ordinary_terminal_le B T hq hk ρ ω h hh₀ hh₁ hs hω hr hmean
  have hnr : (T.withoutRepeats []).NorepeatFrom ∅ := by
    simpa using T.withoutRepeats_norepeatFrom []
  have hω₀ : 0 < ω := by linarith
  refine ⟨(expectedAcrossLevels_disclosures_le (B.signedWorldLaw h)
    hω₀ hω₁ hL hρω _ hnr).trans ?_, ht⟩
  exact (mul_le_mul_of_nonneg_left ho (by norm_num)).trans_eq (by ring)

end
end GreedyMIS.Oracle
