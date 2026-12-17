module

public import GreedyMIS.OracleFamily
public import GreedyMIS.OracleMachine
import Mathlib.Tactic

/-! Factorization of the probability of a fixed oracle history. Pair conditions
are independent conditional on the original types, even when the script chose
which pair to inspect using earlier outcomes. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters

variable {n k : ℕ}

structure Cylinder (n k : ℕ) where
  types : (Vertex n → Kind k) → Prop
  pair : Query n → OraclePair → Prop

namespace Cylinder

def levels (l : Vertex n → Level k) : Cylinder n k :=
  ⟨fun τ => ∀ v, (τ v).1 = l v, fun _ _ => True⟩

def holds (C : Cylinder n k) (w : OracleWorld n k) : Prop :=
  C.types w.1 ∧ ∀ e, C.pair e (w.2 e)

def conditionType (C : Cylinder n k) (E : (Vertex n → Kind k) → Prop) : Cylinder n k :=
  {C with types := fun τ => C.types τ ∧ E τ}

def conditionPair (C : Cylinder n k) (e : Query n) (E : OraclePair → Prop) : Cylinder n k :=
  {C with pair := Function.update C.pair e (fun x => C.pair e x ∧ E x)}

theorem matches_conditionType (C : Cylinder n k) (E : (Vertex n → Kind k) → Prop)
    (w : OracleWorld n k) :
    (C.conditionType E).holds w ↔ C.holds w ∧ E w.1 := by
  unfold conditionType holds
  tauto

theorem matches_conditionPair (C : Cylinder n k) (e : Query n) (E : OraclePair → Prop)
    (w : OracleWorld n k) :
    (C.conditionPair e E).holds w ↔ C.holds w ∧ E (w.2 e) := by
  constructor
  · rintro ⟨ht, hp⟩
    have he : C.pair e (w.2 e) ∧ E (w.2 e) := by
      simpa only [conditionPair, Function.update_self] using hp e
    refine ⟨⟨ht, ?_⟩, he.2⟩
    intro q
    by_cases h : q = e
    · subst q; exact he.1
    · simpa only [conditionPair, Function.update_of_ne h] using hp q
  · rintro ⟨⟨ht, hp⟩, he⟩
    refine ⟨ht, ?_⟩
    intro q
    by_cases h : q = e
    · subst q
      simpa only [conditionPair, Function.update_self] using (show C.pair e (w.2 e) ∧ E (w.2 e) from ⟨hp e, he⟩)
    · simpa only [conditionPair, Function.update_of_ne h] using hp q

def observe (C : Cylinder n k) (op : Operation n) (b : Bool) : Cylinder n k :=
  match op with
  | .done => C.conditionType fun _ => false = b
  | .hit e => C.conditionPair e fun obs => obs.1 = b
  | .product e _ _ => C.conditionPair e fun obs => obs.2.1 = b
  | .keep e => C.conditionPair e fun obs => obs.2.2 = b
  | .reveal v _ => C.conditionType fun τ => (τ v).2 = b

theorem matches_observe (C : Cylinder n k) (op : Operation n) (b : Bool) (w : OracleWorld n k) :
    (C.observe op b).holds w ↔ C.holds w ∧ readOf op w = b := by
  cases op <;> simp only [observe, matches_conditionType, matches_conditionPair, readOf]

def typeWeight (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (τ : Vertex n → Kind k) : ℝ :=
  if C.types τ then ∏ e, (B.signedPairLaw τ e t).prob (C.pair e) else 0

def expectation (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (f : (Vertex n → Kind k) → ℝ) : ℝ :=
  B.typeAssignmentLaw.expect (fun τ => C.typeWeight B t τ * f τ)

theorem expectation_eq (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (f : (Vertex n → Kind k) → ℝ) :
    C.expectation B t f = (B.signedWorldLaw t).expect (fun w => if C.holds w then f w.1 else 0) := by
  unfold expectation signedWorldLaw
  rw [FiniteLaw.expect_joint]
  congr 1
  funext τ
  by_cases h : C.types τ
  · rw [typeWeight, ite_eq_left h]
    have hF : (fun b : Query n → OraclePair => @ite ℝ (C.holds (τ, b)) (Classical.propDecidable _) (f τ) 0) =
        fun b => @ite ℝ (∀ e ∈ (Finset.univ : Finset (Query n)), C.pair e (b e))
          (Classical.propDecidable _) (f τ) 0 := by
      funext b
      have he : C.holds (τ, b) ↔ ∀ e ∈ (Finset.univ : Finset (Query n)), C.pair e (b e) :=
        by simp [holds, h]
      by_cases hh : C.holds (τ, b)
      · rw [ite_eq_left hh, ite_eq_left (he.mp hh)]
      · rw [ite_eq_right hh, ite_eq_right (mt he.mpr hh)]
    rw [hF, FiniteLaw.expect_restrict_const, FiniteLaw.prob_pi_all_coords, mul_comm]
  · rw [typeWeight, ite_eq_right h, zero_mul]
    have he (b : Query n → OraclePair) : ¬ C.holds (τ, b) := fun hm => h hm.1
    simp only [ite_eq_right (he _), FiniteLaw.expect_const]

theorem mass_eq (B : BlockParameters k) (C : Cylinder n k) (t : ℝ) :
    C.expectation B t (fun _ => 1) = (B.signedWorldLaw t).prob C.holds :=
  C.expectation_eq B t _

theorem typeWeight_conditionType (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (E : (Vertex n → Kind k) → Prop) (τ : Vertex n → Kind k) :
    (C.conditionType E).typeWeight B t τ = if E τ then C.typeWeight B t τ else 0 := by
  by_cases h : E τ <;> simp [conditionType, typeWeight, h]

theorem typeWeight_conditionPair (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (e : Query n) (E : OraclePair → Prop) (τ : Vertex n → Kind k)
    {val : ℝ} (hval : (B.signedPairLaw τ e t).prob (fun a => C.pair e a ∧ E a) =
      (B.signedPairLaw τ e t).prob (C.pair e) * val) :
    (C.conditionPair e E).typeWeight B t τ = C.typeWeight B t τ * val := by
  unfold typeWeight conditionPair
  by_cases h : C.types τ
  · rw [ite_eq_left h, ite_eq_left h]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    have he : ∏ q ∈ Finset.univ.erase e,
          (B.signedPairLaw τ q t).prob (Function.update C.pair e (fun a => C.pair e a ∧ E a) q) =
        ∏ q ∈ Finset.univ.erase e, (B.signedPairLaw τ q t).prob (C.pair q) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [he]
    simp only [Function.update_self, hval]
    ring
  · simp [h]

theorem expectation_conditionPair (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (e : Query n) (E : OraclePair → Prop) (f val : (Vertex n → Kind k) → ℝ)
    (hval : ∀ τ, C.types τ →
      (B.signedPairLaw τ e t).prob (fun a => C.pair e a ∧ E a) =
      (B.signedPairLaw τ e t).prob (C.pair e) * val τ) :
    (C.conditionPair e E).expectation B t f = C.expectation B t (fun τ => val τ * f τ) := by
  unfold expectation
  congr 1
  funext τ
  by_cases h : C.types τ
  · rw [C.typeWeight_conditionPair B t e E τ (hval τ h), mul_assoc]
  · simp [typeWeight, conditionPair, h]

theorem expectation_conditionType (B : BlockParameters k) (C : Cylinder n k) (t : ℝ)
    (E : (Vertex n → Kind k) → Prop) (f : (Vertex n → Kind k) → ℝ) :
    (C.conditionType E).expectation B t f =
      C.expectation B t (fun τ => if E τ then f τ else 0) := by
  unfold expectation
  congr 1
  funext τ
  rw [C.typeWeight_conditionType]
  by_cases h : E τ <;> simp [h]

end Cylinder

end
end Oracle

namespace BlockParameters

noncomputable section

variable {n k : ℕ}

def triple (a b c : Option Bool) (x : OraclePair) : Prop :=
  (∀ h, a = some h → x.1 = h) ∧ (∀ y, b = some y → x.2.1 = y) ∧
    (∀ r, c = some r → x.2.2 = r)

theorem signedPairLaw_hit (B : BlockParameters k) (τ : Vertex n → Kind k) (e : Query n)
    (t : ℝ) (b : Bool) :
    (B.signedPairLaw τ e t).prob (fun x => x.1 = b) =
      (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass b := by
  simp only [signedPairLaw, FiniteLaw.prob_joint]
  change (FiniteLaw.bernoulli _ _ _).expect (fun x =>
    (B.signedObservation τ e t).prob (fun _ => x = b)) = _
  have he (x : Bool) : (B.signedObservation τ e t).prob (fun _ => x = b) =
      @ite ℝ (x = b) (Classical.propDecidable _) 1 0 := by
    by_cases h : x = b <;> simp [h]
  simp only [he]
  exact FiniteLaw.prob_singleton _ _

theorem signedPairLaw_hit_and (B : BlockParameters k) (τ : Vertex n → Kind k) (e : Query n)
    (t : ℝ) (b : Bool) (E : Bool × Bool → Prop) :
    (B.signedPairLaw τ e t).prob (fun x => x.1 = b ∧ E x.2) =
    (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass b *
      (B.signedObservation τ e t).prob E := by
  unfold signedPairLaw
  rw [FiniteLaw.prob_joint_and _ _ (· = b) (fun _ => E), FiniteLaw.expect_restrict_const,
    FiniteLaw.prob_singleton, mul_comm]

end
end BlockParameters
end GreedyMIS
