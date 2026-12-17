module

public import GreedyMIS.Script
import Mathlib.Tactic

/-! Expected reward and potential bookkeeping for an adaptive observation
script, including zero-mass histories and paths of unequal lengths. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Script

noncomputable section

variable {Ω Label α : Type*} [Fintype Ω]

abbrev Reward (Ω Label : Type*) := Label → (Ω → Prop) → (Ω → Bool) → ℝ

def rewardRun (r : Reward Ω Label) : Script Ω Label α → (Ω → Prop) → Ω → ℝ
  | .finish _ _, _, _ => 0
  | .inspect label read next, E, ω =>
    r label E read + (next (read ω)).rewardRun r (fun x => E x ∧ read x = read ω) ω

def expectedReward (P : FiniteLaw Ω) (r : Reward Ω Label) : Script Ω Label α → (Ω → Prop) → ℝ
  | .finish _ _, _ => 0
  | .inspect label read next, E =>
    let Q := P.conditionalRead E read
    r label E read +
      Q.mass false * (next false).expectedReward P r (fun ω => E ω ∧ read ω = false) +
      Q.mass true * (next true).expectedReward P r (fun ω => E ω ∧ read ω = true)

theorem expectedReward_add (S : Script Ω Label α) (P : FiniteLaw Ω) (r s : Reward Ω Label)
    (E : Ω → Prop) :
    S.expectedReward P (fun l E read => r l E read + s l E read) E =
      S.expectedReward P r E + S.expectedReward P s E := by
  induction S generalizing E with
  | finish => simp [expectedReward]
  | inspect label read next ih =>
    simp only [expectedReward, ih]
    ring

theorem expectedReward_mul (S : Script Ω Label α) (P : FiniteLaw Ω)
    (r : Reward Ω Label) (c : ℝ) (E : Ω → Prop) :
    S.expectedReward P (fun l E read => c * r l E read) E = c * S.expectedReward P r E := by
  induction S generalizing E with
  | finish => simp [expectedReward]
  | inspect label read next ih =>
    simp only [expectedReward, ih]
    ring

theorem expectedReward_le (S : Script Ω Label α) (P : FiniteLaw Ω)
    (r s : Reward Ω Label) (E : Ω → Prop)
    (h : S.checks (fun l E read => r l E read ≤ s l E read) E) :
    S.expectedReward P r E ≤ S.expectedReward P s E := by
  induction S generalizing E with
  | finish => rfl
  | inspect label read next ih =>
    let Q := P.conditionalRead E read
    exact add_le_add (add_le_add h.1 (mul_le_mul_of_nonneg_left (ih false _ (h.2 false)) (Q.nonneg false)))
      (mul_le_mul_of_nonneg_left (ih true _ (h.2 true)) (Q.nonneg true))

theorem expectedReward_eq (S : Script Ω Label α) (P : FiniteLaw Ω) (r : Reward Ω Label)
    (E : Ω → Prop) :
    P.prob E * S.expectedReward P r E =
      P.expect (fun ω => if E ω then S.rewardRun r E ω else 0) := by
  induction S generalizing E with
  | finish => simp [expectedReward, rewardRun]
  | inspect label read next ih =>
    let Q := P.conditionalRead E read
    let R := r label E read
    let E' := fun b ω => E ω ∧ read ω = b
    have hsplit :
        (fun ω => if E ω then (inspect label read next).rewardRun r E ω else 0) =
          fun ω => @ite ℝ (E ω) (Classical.propDecidable _) R 0 +
            @ite ℝ (E ω) (Classical.propDecidable _)
              ((next (read ω)).rewardRun r (E' (read ω)) ω) 0 := by
      funext ω
      by_cases h : E ω <;> simp [h, rewardRun, R, E']
    rw [hsplit, FiniteLaw.expect_add, FiniteLaw.expect_restrict_const,
      FiniteLaw.expect_restrict_read P E read (fun b ω => (next b).rewardRun r (E' b) ω)]
    change P.prob E * (R + Q.mass false * (next false).expectedReward P r (E' false) +
      Q.mass true * (next true).expectedReward P r (E' true)) = _
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]
    rw [P.conditionalRead_mul_history E read true, P.conditionalRead_mul_history E read false]
    change _ + P.prob (E' false) * (next false).expectedReward P r (E' false) +
      P.prob (E' true) * (next true).expectedReward P r (E' true) = _
    rw [ih false (E' false), ih true (E' true)]
    ring

theorem cumulative_information_eq_expectedReward (S : Script Ω Label α) (P : ℝ → FiniteLaw Ω)
    (score : Label → (Ω → Prop) → (Ω → Bool) → ℝ → Bool → ℝ) (t : ℝ) (E : Ω → Prop) :
    (S.experiment P score E).cumulative t (fun Q s => (Q t).information (s t)) =
      S.expectedReward (P t)
        (fun label E read => ((P t).conditionalRead E read).information (score label E read t)) E := by
  induction S generalizing E with
  | finish => rfl
  | inspect label read next ih => simp only [experiment, Experiment.cumulative, expectedReward, ih, conditional]

def expectedFinal (P : FiniteLaw Ω) (value : Label → ℝ) : Script Ω Label α → (Ω → Prop) → ℝ
  | .finish l _, _ => value l
  | .inspect _ read next, E =>
    let Q := P.conditionalRead E read
    Q.mass false * (next false).expectedFinal P value (fun ω => E ω ∧ read ω = false) +
      Q.mass true * (next true).expectedFinal P value (fun ω => E ω ∧ read ω = true)

def potentialChecks (P : FiniteLaw Ω) (φ : Label → ℝ) (r : Reward Ω Label) :
    Script Ω Label α → (Ω → Prop) → Prop
  | .finish l _, _ => 0 ≤ φ l
  | .inspect l read next, E =>
    let Q := P.conditionalRead E read
    Q.mass false * φ (next false).startLabel + Q.mass true * φ (next true).startLabel ≤
      φ l + r l E read ∧
      ∀ b, (next b).potentialChecks P φ r (fun ω => E ω ∧ read ω = b)

theorem final_potential_bounds (S : Script Ω Label α) (P : FiniteLaw Ω) (φ : Label → ℝ)
    (r : Reward Ω Label) (E : Ω → Prop) (h : S.potentialChecks P φ r E) :
    0 ≤ S.expectedFinal P φ E ∧
      S.expectedFinal P φ E ≤ φ S.startLabel + S.expectedReward P r E := by
  induction S generalizing E with
  | finish label out =>
    exact ⟨h, by simp [expectedFinal, startLabel, expectedReward]⟩
  | inspect label read next ih =>
    let Q := P.conditionalRead E read
    obtain ⟨hf0, hf⟩ := ih false _ (h.2 false)
    obtain ⟨ht0, ht⟩ := ih true _ (h.2 true)
    refine ⟨add_nonneg (mul_nonneg (Q.nonneg false) hf0) (mul_nonneg (Q.nonneg true) ht0), ?_⟩
    unfold startLabel expectedFinal expectedReward
    have hf' := mul_le_mul_of_nonneg_left hf (Q.nonneg false)
    have ht' := mul_le_mul_of_nonneg_left ht (Q.nonneg true)
    dsimp [Q] at hf' ht'
    linarith only [hf', ht', h.1]

theorem expectedReward_zero (S : Script Ω Label α) (P : FiniteLaw Ω) (E : Ω → Prop) :
    S.expectedReward P (fun _ _ _ => 0) E = 0 := by
  induction S generalizing E with
  | finish => rfl
  | inspect label read next ih => simp [expectedReward, ih]

theorem energy_absorption (S : Script Ω Label α) (P : FiniteLaw Ω) (φ : Label → ℝ)
    (D J : Reward Ω Label) (E : Ω → Prop) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h₀ : φ S.startLabel = 0)
    (hnonneg : S.checks (fun l E read => 0 ≤ D l E read + J l E read) E)
    (h : S.potentialChecks P φ (fun l E read => -D l E read + ε * (D l E read + J l E read)) E) :
    S.expectedReward P (fun l E read => D l E read + J l E read) E ≤ 2 * S.expectedReward P J E := by
  have hg := S.expectedReward_le P _ _ E hnonneg
  rw [expectedReward_zero] at hg
  have hφ := S.final_potential_bounds P φ _ E h
  have h0 := hφ.1.trans hφ.2
  have hneg : S.expectedReward P (fun l E read => -D l E read) E =
      -S.expectedReward P D E := by
    simpa only [neg_one_mul] using S.expectedReward_mul P D (-1) E
  rw [h₀, zero_add, expectedReward_add, hneg, expectedReward_mul] at h0
  have hεmul := mul_le_mul_of_nonneg_right hε hg
  rw [expectedReward_add] at *
  linarith

end
end GreedyMIS.Script
