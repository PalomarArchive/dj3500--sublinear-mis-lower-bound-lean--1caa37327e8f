module

public import GreedyMIS.OracleInvariantProgram
public import GreedyMIS.OracleAccounting
import Mathlib.Tactic

/-! A local drift inequality on certified advances yields a script potential bound. -/

@[expose] public section

namespace GreedyMIS.Oracle

variable {n k : ℕ} {α : Type*}

/-- Local obligations can use the history and its active query. The history
invariant is handed to all successor branches after each actual read. -/
structure LocalPotential (levels : Vertex n → Level k) (ρ : ℝ)
    (law : FiniteLaw (BlockParameters.OracleWorld n k)) (φ : State n → ℝ)
    (r : Script.Reward (BlockParameters.OracleWorld n k) (Label n))
    (I : Phase n → State n → (BlockParameters.OracleWorld n k → Prop) → Prop) : Prop where
  passive : ∀ {phase s t E}, s.Silent t → s.Passive t → I phase s E →
    I phase t E ∧ φ t = φ s
  finish : ∀ {s E}, Label.Valid levels ρ ⟨s, .done⟩ → I none s E → 0 ≤ φ s
  advance : ∀ {phase s op E}, Label.Valid levels ρ ⟨s, op⟩ → op.PhaseLegal levels s phase →
    I phase s E →
    let Q := law.conditionalRead E (readOf op)
    Q.mass false * φ (op.advance levels ρ s false) + Q.mass true * φ (op.advance levels ρ s true)
      ≤ φ s + r ⟨s, op⟩ E (readOf op) ∧
      ∀ b, I (op.nextPhase phase b) (op.advance levels ρ s b) (fun w => E w ∧ readOf op w = b)

variable {levels : Vertex n → Level k} {ρ : ℝ} {phase : Phase n} {s : State n}
  {S : Program n k α} {law : FiniteLaw (BlockParameters.OracleWorld n k)} {φ : State n → ℝ}
  {r : Script.Reward (BlockParameters.OracleWorld n k) (Label n)}
  {I : Phase n → State n → (BlockParameters.OracleWorld n k → Prop) → Prop}

theorem Certified.potentialChecks (h : Certified levels ρ phase s S)
    (drift : LocalPotential levels ρ law φ r I) {E : BlockParameters.OracleWorld n k → Prop}
    (hI : I phase s E) :
    φ S.startLabel.state = φ s ∧ S.potentialChecks law (φ ∘ Label.state) r E := by
  induction h generalizing E with
  | silent step passive _ ih =>
    obtain ⟨ht, he⟩ := drift.passive step passive hI
    obtain ⟨hstart, hcheck⟩ := ih ht
    exact ⟨hstart.trans he, hcheck⟩
  | finish good =>
    exact ⟨rfl, drift.finish good hI⟩
  | @inspect phase s op next good hphase _ ih =>
    have hstep := drift.advance good hphase hI
    have hnext (b : Bool) := ih b (hstep.2 b)
    refine ⟨rfl, ?_⟩
    change (law.conditionalRead E (readOf op)).mass false * φ (next false).startLabel.state +
      (law.conditionalRead E (readOf op)).mass true * φ (next true).startLabel.state ≤
      φ s + r ⟨s, op⟩ E (readOf op) ∧ _
    rw [(hnext false).1, (hnext true).1]
    exact ⟨hstep.1, fun b => (hnext b).2⟩

theorem Certified.expected_potential_bounds (h : Certified levels ρ phase s S)
    (drift : LocalPotential levels ρ law φ r I) {E : BlockParameters.OracleWorld n k → Prop}
    (hI : I phase s E) :
    0 ≤ S.expectedFinal law (φ ∘ Label.state) E ∧
      S.expectedFinal law (φ ∘ Label.state) E ≤ φ s + S.expectedReward law r E := by
  obtain ⟨hstart, hcheck⟩ := h.potentialChecks drift hI
  simpa only [Function.comp_apply, hstart] using S.final_potential_bounds law _ r E hcheck

end GreedyMIS.Oracle
