module

public import GreedyMIS.OracleInvariant
public import GreedyMIS.OracleAccounting
import Mathlib.Tactic

/-! Expected reward bounds for certified runs of the actual oracle. -/

@[expose] public section

open scoped Classical

namespace GreedyMIS.Script

variable {Ω Label α : Type*}

theorem rewardRun_eq_rewards (S : Script Ω Label α) (r : Label → ℝ)
    (E : Ω → Prop) (w : Ω) :
    S.rewardRun (fun l _ _ => r l) E w = S.rewards r w := by
  induction S generalizing E with
  | finish => rfl
  | inspect l read next ih => simp only [rewardRun, rewards, ih]

variable [Fintype Ω]

theorem expectedReward_eq_expect_rewards (S : Script Ω Label α) (P : FiniteLaw Ω)
    (r : Label → ℝ) (E : Ω → Prop) :
    P.prob E * S.expectedReward P (fun l _ _ => r l) E =
      P.expect (fun w => if E w then S.rewards r w else 0) := by
  simpa only [rewardRun_eq_rewards] using S.expectedReward_eq P (fun l _ _ => r l) E

theorem expectedReward_le_mul_of_rewards (S : Script Ω Label α) (P : FiniteLaw Ω)
    (r s : Label → ℝ) {E : Ω → Prop} (hE : 0 < P.prob E) (c : ℝ)
    (h : ∀ w, E w → S.rewards r w ≤ c * S.rewards s w) :
    S.expectedReward P (fun l _ _ => r l) E ≤ c * S.expectedReward P (fun l _ _ => s l) E := by
  apply (mul_le_mul_iff_right₀ hE).mp
  calc
    P.prob E * S.expectedReward P (fun l _ _ => r l) E =
        P.expect (fun w => if E w then S.rewards r w else 0) :=
      S.expectedReward_eq_expect_rewards P r E
    _ ≤ P.expect (fun w => c * (if E w then S.rewards s w else 0)) := by
      apply P.expect_mono
      intro w
      by_cases hw : E w
      · simpa only [ite_eq_left hw] using h w hw
      · simp [hw]
    _ = P.prob E * (c * S.expectedReward P (fun l _ _ => s l) E) := by
      rw [P.expect_mul, ← S.expectedReward_eq_expect_rewards P s E]
      ring

end GreedyMIS.Script

namespace GreedyMIS.Oracle

variable {n k : ℕ} {α : Type*} {levels : Vertex n → Level k} {ρ : ℝ}

theorem Program.rewardRun_disclosureWeight (P : Program n k α) (levels : Vertex n → Level k)
    (ω : ℝ) (E : BlockParameters.OracleWorld n k → Prop) (w : BlockParameters.OracleWorld n k) :
    P.rewardRun (fun l _ _ => Label.disclosureWeight levels ω l) E w =
      ((P.disclosures w).map fun r => Disclosure.Load.weight ω (levels r.source).val).sum :=
  (P.rewardRun_eq_rewards _ E w).trans (P.rewards_disclosureWeight w levels ω)

theorem Program.rewardRun_ordinaryWeight (P : Program n k α) (levels : Vertex n → Level k)
    (ω : ℝ) (E : BlockParameters.OracleWorld n k → Prop) (w : BlockParameters.OracleWorld n k) :
    P.rewardRun (fun l _ _ => Label.ordinaryWeight levels ω l) E w =
      ((P.disclosures w).map fun r => if r.extra then 0 else
        Disclosure.Load.weight ω (levels r.source).val).sum :=
  (P.rewardRun_eq_rewards _ E w).trans (P.rewards_ordinaryWeight w levels ω)

theorem Certified.rewardRun_eq_loadTrace {phase : Phase n} {s : State n} {P : Program n k α}
    (h : Certified levels ρ phase s P) (E : BlockParameters.OracleWorld n k → Prop)
    (w : BlockParameters.OracleWorld n k) (ω : ℝ) :
    P.rewardRun (fun l _ _ => Label.disclosureWeight levels ω l) E w =
        (h.timeline w).toLoadTrace.totalWeight ω ∧
      P.rewardRun (fun l _ _ => Label.ordinaryWeight levels ω l) E w =
        (h.timeline w).toLoadTrace.ordinaryWeight ω := by
  simp only [Script.rewardRun_eq_rewards]
  exact h.rewards_eq_loadTrace w ω

/-- The pathwise disclosure bound integrates under any finite law on actual
oracle worlds, including conditioning on an event of positive mass. -/
theorem compiled_expectedDisclosureWeight_le_of_pos {ω L : ℝ}
    (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) (hL : 2 ≤ L) (hρω : ρ / ω = 1 / L)
    (T : Tree n α) (hnr : T.NorepeatFrom ∅) (law : FiniteLaw (BlockParameters.OracleWorld n k))
    {E : BlockParameters.OracleWorld n k → Prop} (hE : 0 < law.prob E) :
    let P := enhance levels ρ T State.empty
    P.expectedReward law (fun l _ _ => Label.disclosureWeight levels ω l) E ≤
      2 * P.expectedReward law (fun l _ _ => Label.ordinaryWeight levels ω l) E := by
  exact (enhance levels ρ T State.empty).expectedReward_le_mul_of_rewards law _ _ hE 2
    (fun w _ => compiled_disclosureWeight_le_two_ordinaryWeight hω₀ hω₁ hL hρω T hnr w)

theorem compiled_expectedDisclosureWeight_le {ω L : ℝ}
    (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) (hL : 2 ≤ L) (hρω : ρ / ω = 1 / L)
    (T : Tree n α) (hnr : T.NorepeatFrom ∅) (law : FiniteLaw (BlockParameters.OracleWorld n k)) :
    let P := enhance levels ρ T State.empty
    P.expectedReward law (fun l _ _ => Label.disclosureWeight levels ω l) (fun _ => True) ≤
      2 * P.expectedReward law (fun l _ _ => Label.ordinaryWeight levels ω l) (fun _ => True) :=
  compiled_expectedDisclosureWeight_le_of_pos hω₀ hω₁ hL hρω T hnr law
    (by simpa only [FiniteLaw.prob_true] using zero_lt_one (α := ℝ))

end GreedyMIS.Oracle
