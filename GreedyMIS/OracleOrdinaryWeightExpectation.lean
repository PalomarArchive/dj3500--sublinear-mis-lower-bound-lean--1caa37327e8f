module

public import GreedyMIS.OracleOrdinaryWeight
public import GreedyMIS.OracleFamily
public import GreedyMIS.AdaptiveHitsScales
import Mathlib.Tactic

/-! Expected reward bounds for the actual oracle and its interpolation laws. -/

open Filter
open scoped BigOperators Classical Topology

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {α : Type*}

/-- Ordinary disclosure reward, compiling the oracle using the levels of the
sampled world. -/
def ordinaryRewardsOn (ρ ω : ℝ) (T : Tree n α) (w : BlockParameters.OracleWorld n k) : ℝ :=
  let levels := fun v => (w.1 v).1
  (enhance levels ρ T State.empty).rewards (ordinaryRevealReward levels ω) w

/-- Number of terminal-level old noisy product reads on the actual run. -/
def terminalRewardsOn (ρ : ℝ) (T : Tree n α) (w : BlockParameters.OracleWorld n k) : ℝ :=
  let levels := fun v => (w.1 v).1
  (enhance levels ρ T State.empty).rewards (terminalProductReward levels) w

theorem expect_oracleWorldLaw_ordinaryReward_le (B : BlockParameters k) (T : Tree n α)
    {q : ℕ} (hq : T.depth ≤ q) (hk : 1 ≤ k)
    (hN : ∀ G, ((T.transcript G).map Prod.fst).Nodup)
    (ρ ω : ℝ) (hs : 0 < B.s) (hω : 2 * B.s ≤ ω)
    (hr : B.p * (B.p * q) ≤ 1) (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    B.oracleWorldLaw.expect (ordinaryRewardsOn ρ ω T) ≤ 50 * (B.p * q) / B.s := by
  let P := B.oracleWorldLaw (n := n)
  let F (w : World n k) := ordinaryWeightBound ω (oneLevel hk) w T q
  have hω₀ : 0 ≤ ω := by linarith
  calc
    _ ≤ P.expect (F ∘ BlockParameters.OracleWorld.forget) := P.expect_mono (fun w =>
      rewards_ordinaryReveal_le ω ρ hω₀ w T hq _ rfl (hN w.forget.graph))
    _ = B.worldLaw.expect F := by
      rw [← FiniteLaw.expect_map]
      exact congrArg (fun Q : FiniteLaw (World n k) => Q.expect F) B.oracleWorldLaw_forget
    _ ≤ _ := expect_ordinaryWeightBound_le B T hq _ rfl hs hω hr hmean

theorem expect_oracleWorldLaw_terminalReward_le (B : BlockParameters k) (T : Tree n α)
    {q : ℕ} (hq : T.depth ≤ q) (hk : 2 ≤ k)
    (hN : ∀ G, ((T.transcript G).map Prod.fst).Nodup)
    (ρ ω : ℝ) (hω : B.s ≤ ω)
    (hr : B.p * (B.p * q) ≤ 1) (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    B.oracleWorldLaw.expect (terminalRewardsOn ρ T) ≤
      16 * (B.p * q) * ω ^ (2 * (k - 1)) := by
  let P := B.oracleWorldLaw (n := n)
  let F (w : World n k) := terminalCountBound (by omega : 1 ≤ k) w T q
  calc
    _ ≤ P.expect (F ∘ BlockParameters.OracleWorld.forget) := P.expect_mono (fun w =>
      rewards_terminalProduct_le ρ w T hq hk (hN w.forget.graph))
    _ = B.worldLaw.expect F := by
      rw [← FiniteLaw.expect_map]
      exact congrArg (fun Q : FiniteLaw (World n k) => Q.expect F) B.oracleWorldLaw_forget
    _ ≤ _ := expect_terminalCountBound_le B T hq hk (ω := ω) hω hr hmean

/-- Uniform reward bounds at every nonnegative interpolation parameter up to
one half. The strategy is the ordinary tree; only reward accounting observes
the oracle's extra reads. -/
theorem expect_signedWorldLaw_ordinary_terminal_le (B : BlockParameters k) (T : Tree n α)
    {q : ℕ} (hq : T.depth ≤ q) (hk : 2 ≤ k)
    (hN : ∀ G, ((T.transcript G).map Prod.fst).Nodup)
    (ρ ω h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 2) (hs : 0 < B.s) (hω : 2 * B.s ≤ ω)
    (hr : B.p * (B.p * q) ≤ 1) (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    (B.signedWorldLaw h).expect (ordinaryRewardsOn ρ ω T) ≤ 50 * (B.p * q) / B.s ∧
      (B.signedWorldLaw h).expect (terminalRewardsOn ρ T) ≤
        16 * (B.p * q) * ω ^ (2 * (k - 1)) := by
  have hω' : B.s ≤ ω := by linarith
  rw [B.signed_worldLaw_at hk h hh₀ hh₁]
  exact ⟨expect_oracleWorldLaw_ordinaryReward_le _ T hq (by omega) hN ρ ω hs hω hr hmean,
    expect_oracleWorldLaw_terminalReward_le _ T hq hk hN ρ ω hω' hr hmean⟩

/-- The same bounds for the cached ordinary tree, which preserves evaluation
while never querying a pair twice. -/
theorem expect_signedWorldLaw_cached_ordinary_terminal_le (B : BlockParameters k) (T : Tree n α)
    {q : ℕ} (hq : T.depth ≤ q) (hk : 2 ≤ k)
    (ρ ω h : ℝ) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1 / 2) (hs : 0 < B.s) (hω : 2 * B.s ≤ ω)
    (hr : B.p * (B.p * q) ≤ 1) (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    (B.signedWorldLaw h).expect (ordinaryRewardsOn ρ ω (T.withoutRepeats [])) ≤
        50 * (B.p * q) / B.s ∧
      (B.signedWorldLaw h).expect (terminalRewardsOn ρ (T.withoutRepeats [])) ≤
        16 * (B.p * q) * ω ^ (2 * (k - 1)) :=
  expect_signedWorldLaw_ordinary_terminal_le B (T.withoutRepeats [])
    ((T.depth_withoutRepeats_le []).trans hq) hk (fun G => (T.withoutRepeats_nodup_disjoint G []).1)
    ρ ω h hh₀ hh₁ hs hω hr hmean

private theorem paperBudget_scaled_le_one (S : ValidScales n k) (hn : 0 < n) :
    hitRate n * (hitRate n * queryBudget n k) ≤ 1 := by
  let p := hitRate n
  let s := ratio n k
  let L := Real.log n
  have hk : 0 < k := by have := S.levels.1; omega
  have hL : 0 < L := by linarith [S.log_ge_two]
  have hp : 0 < p := S.hit_pos
  have hs := S.ratio_pos
  have hprec : 0 ≤ preciseRate n k := by
    unfold preciseRate
    change 0 ≤ (n : ℝ) ^ _ / L ^ _
    positivity
  calc
    _ = p ^ 2 * queryBudget n k := by dsimp [p]; ring
    _ ≤ p ^ 2 * preciseRate n k := mul_le_mul_of_nonneg_left (Nat.floor_le hprec) (by positivity)
    _ = s ^ 3 / L ^ (24 * k) := by
      rw [preciseRate_eq_budget_expression hn hk]
      change p ^ 2 * ((p ^ 2)⁻¹ * s ^ 3 / L ^ (24 * k)) = _
      field_simp [hp.ne', hL.ne']
    _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact (pow_le_one₀ hs.le (by linarith [S.ratio_le_half])).trans
        (one_le_pow₀ (by linarith [S.log_ge_two])))

/-- Specialization to the paper's `p,q,s,ρ,ω`, with the cache already applied. -/
theorem eventually_signedWorldLaw_cached_ordinary_terminal_le (Out : ℕ → Type*) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) {h₀ : ℝ}
      (hh : h₀ ∈ Set.Icc 0 (alternative n k)) (T : Tree n (Out n)),
      T.depth ≤ queryBudget n k → ∀ h ∈ Set.Icc (0 : ℝ) (1 / 2),
      let ρ := Real.log n * theta n k
      let ω := Real.log n ^ 12 * ratio n k
      ((S.block hh).signedWorldLaw h).expect (ordinaryRewardsOn ρ ω (T.withoutRepeats [])) ≤
          50 * (hitRate n * queryBudget n k) / ratio n k ∧
        ((S.block hh).signedWorldLaw h).expect (terminalRewardsOn ρ (T.withoutRepeats [])) ≤
          16 * (hitRate n * queryBudget n k) * ω ^ (2 * (k - 1)) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_hit_level_ge_log_mul 1]
    with n hn hm k S h₀ hh T hT h hx
  have hω : 2 * ratio n k ≤ Real.log n ^ 12 * ratio n k :=
    mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 2 ^ 12).trans
        (pow_le_pow_left₀ (by norm_num) S.log_ge_two 12)) S.ratio_pos.le
  have hz (i : Level k) : 1 ≤ hitRate n * queryBudget n k * levelMass (ratio n k) i :=
    (by linarith [S.log_ge_two] : (1 : ℝ) ≤ 1 * Real.log n).trans (hm k S i)
  exact expect_signedWorldLaw_cached_ordinary_terminal_le (S.block hh) T hT S.levels.1
    _ _ h hx.1 hx.2 S.ratio_pos hω (paperBudget_scaled_le_one S hn) hz

end
end GreedyMIS.Oracle
