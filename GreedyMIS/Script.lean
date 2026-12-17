module

public import GreedyMIS.Sequential
public import GreedyMIS.OracleCoins
import Mathlib.Tactic

/-! Read-only observation scripts on a pre-sampled finite space. The
probability of a history is computed without resampling the input. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)

theorem expect_restrict_zero {E : Ω → Prop} (h : P.prob E = 0) (f : Ω → ℝ) :
    P.expect (fun ω => if E ω then f ω else 0) = 0 := by
  have hz (ω : Ω) (he : E ω) : P.mass ω = 0 := by
    have hle : P.prob (· = ω) ≤ P.prob E := P.prob_mono (fun x hx => hx ▸ he)
    rw [P.prob_singleton, h] at hle
    exact le_antisymm hle (P.nonneg ω)
  unfold expect
  apply Finset.sum_eq_zero
  intro ω _
  by_cases he : E ω <;> simp [he, hz]

theorem prob_partition_bool (E : Ω → Prop) (read : Ω → Bool) :
    P.prob (fun ω => E ω ∧ read ω = false) + P.prob (fun ω => E ω ∧ read ω = true) =
      P.prob E := by
  simp only [prob, ← expect_add]
  congr 1
  funext ω
  by_cases h : E ω
  · by_cases hr : read ω = true
    · simp [h, hr]
    · have hf : read ω = false := Bool.eq_false_of_not_eq_true hr
      simp [h, hf]
  · simp [h]

/-- Conditional law for a read at a fixed history. On a zero-mass history its
value is immaterial, and the law is the point mass at `false`. -/
def conditionalRead (E : Ω → Prop) (read : Ω → Bool) : FiniteLaw Bool := by
  by_cases h : P.prob E = 0
  · exact point false
  · have hp : 0 < P.prob E := lt_of_le_of_ne (P.prob_nonneg E) (Ne.symm h)
    exact ⟨fun b => P.prob (fun ω => E ω ∧ read ω = b) / P.prob E,
      fun b => div_nonneg (P.prob_nonneg _) hp.le,
      by rw [Fintype.sum_bool, ← add_div, add_comm, P.prob_partition_bool, div_self h]⟩

theorem conditionalRead_mass_pos_history {E : Ω → Prop} (read : Ω → Bool) (b : Bool)
    (h : P.prob E ≠ 0) :
    (P.conditionalRead E read).mass b = P.prob (fun ω => E ω ∧ read ω = b) / P.prob E := by
  simp [conditionalRead, h]

theorem conditionalRead_mul_history (E : Ω → Prop) (read : Ω → Bool) (b : Bool) :
    P.prob E * (P.conditionalRead E read).mass b = P.prob (fun ω => E ω ∧ read ω = b) := by
  by_cases h : P.prob E = 0
  · have hz := P.prob_mono (E := fun ω => E ω ∧ read ω = b) (F := E) fun _ hh => hh.1
    rw [h, zero_mul]
    exact le_antisymm (P.prob_nonneg _) (h ▸ hz)
  · rw [conditionalRead_mass_pos_history _ _ _ h]
    field_simp

theorem expect_restrict_read (E : Ω → Prop) (read : Ω → Bool) (f : Bool → Ω → ℝ) :
    P.expect (fun ω => if E ω then f (read ω) ω else 0) =
      P.expect (fun ω => @ite ℝ (E ω ∧ read ω = false) (Classical.propDecidable _) (f false ω) 0) +
      P.expect (fun ω => @ite ℝ (E ω ∧ read ω = true) (Classical.propDecidable _) (f true ω) 0) := by
  rw [← expect_add]
  congr 1
  funext ω
  by_cases h : E ω
  · by_cases hr : read ω = true
    · simp [h, hr]
    · have hf : read ω = false := Bool.eq_false_of_not_eq_true hr
      simp [h, hf]
  · simp [h]

end FiniteLaw

inductive Script (Ω Label α : Type*) where
  | finish (label : Label) (out : α)
  | inspect (label : Label) (read : Ω → Bool) (next : Bool → Script Ω Label α)

namespace Script

variable {Ω Label α : Type*}

def run : Script Ω Label α → Ω → α
  | .finish _ out, _ => out
  | .inspect _ read next, ω => (next (read ω)).run ω

def rewards (reward : Label → ℝ) : Script Ω Label α → Ω → ℝ
  | .finish _ _, _ => 0
  | .inspect label read next, ω => reward label + (next (read ω)).rewards reward ω

def endLabel : Script Ω Label α → Ω → Label
  | .finish l _, _ => l
  | .inspect _ read next, ω => (next (read ω)).endLabel ω

def startLabel : Script Ω Label α → Label
  | .finish l _ | .inspect l _ _ => l

def checks (predicate : Label → (Ω → Prop) → (Ω → Bool) → Prop) :
    Script Ω Label α → (Ω → Prop) → Prop
  | .finish _ _, _ => True
  | .inspect label read next, E =>
    predicate label E read ∧ ∀ b, (next b).checks predicate (fun ω => E ω ∧ read ω = b)

variable [Fintype Ω]

def conditional (P : ℝ → FiniteLaw Ω) (E : Ω → Prop) (read : Ω → Bool) :
    ℝ → FiniteLaw Bool := fun h => (P h).conditionalRead E read

def experiment (P : ℝ → FiniteLaw Ω)
    (score : Label → (Ω → Prop) → (Ω → Bool) → ℝ → Bool → ℝ) :
    Script Ω Label α → (Ω → Prop) → Experiment α
  | .finish _ out, _ => .finish out
  | .inspect label read next, E => .sample (conditional P E read) (score label E read)
    (fun b => experiment P score (next b) (fun ω => E ω ∧ read ω = b))

theorem experiment_differentiates (S : Script Ω Label α) (P : ℝ → FiniteLaw Ω)
    (score : Label → (Ω → Prop) → (Ω → Bool) → ℝ → Bool → ℝ) (h : ℝ) (E : Ω → Prop)
    (hc : S.checks (fun l E read => FiniteLaw.HasScore (conditional P E read) h (score l E read h)) E) :
    (S.experiment P score E).Differentiates h := by
  induction S generalizing E with
  | finish l out => trivial
  | inspect label read next ih =>
    exact ⟨hc.1, ih false _ (hc.2 false), ih true _ (hc.2 true)⟩

theorem expect_experiment (S : Script Ω Label α) (P : ℝ → FiniteLaw Ω)
    (score : Label → (Ω → Prop) → (Ω → Bool) → ℝ → Bool → ℝ)
    (h : ℝ) (E : Ω → Prop) (f : α → ℝ) :
    (P h).prob E *
      ((S.experiment P score E).leafLaw h).expect (f ∘ (S.experiment P score E).output) =
      (P h).expect (fun ω => if E ω then f (S.run ω) else 0) := by
  induction S generalizing E with
  | finish label out =>
    have hconst : (f ∘ (experiment P score (.finish label out) E).output) = fun _ => f out := rfl
    rw [hconst, FiniteLaw.expect_const]
    exact (mul_comm _ _).trans ((P h).expect_restrict_const E (f out)).symm
  | inspect label read next ih =>
    let F (b : Bool) := experiment P score (next b) (fun ω => E ω ∧ read ω = b)
    let Q := (P h).conditionalRead E read
    have hrec (b : Bool) := ih b (fun ω => E ω ∧ read ω = b)
    calc
      _ = (P h).prob E * (Q.mass false * ((F false).leafLaw h).expect (f ∘ (F false).output) +
          Q.mass true * ((F true).leafLaw h).expect (f ∘ (F true).output)) := by
        congr 1
        change (Q.choose ((F false).leafLaw h) ((F true).leafLaw h)).expect _ = _
        exact Q.expect_choose _ _ _
      _ = _ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, (P h).conditionalRead_mul_history E read false,
          (P h).conditionalRead_mul_history E read true]
        change _ * ((F false).leafLaw h).expect _ + _ * ((F true).leafLaw h).expect _ = _
        rw [hrec false, hrec true]
        exact ((P h).expect_restrict_read E read (fun b ω => f ((next b).run ω))).symm

theorem prob_experiment (S : Script Ω Label α) (P : ℝ → FiniteLaw Ω)
    (score : Label → (Ω → Prop) → (Ω → Bool) → ℝ → Bool → ℝ) (h : ℝ) (E : α → Prop) :
    ((S.experiment P score (fun _ => True)).leafLaw h).prob
        (E ∘ (S.experiment P score (fun _ => True)).output) =
      (P h).prob (E ∘ S.run) := by
  have h' := S.expect_experiment P score h (fun _ => True)
    (fun a => @ite ℝ (E a) (Classical.propDecidable _) 1 0)
  rw [FiniteLaw.prob_true, one_mul] at h'
  simpa only [ite_true, FiniteLaw.prob, Function.comp_def] using h'

end Script
end
end GreedyMIS
