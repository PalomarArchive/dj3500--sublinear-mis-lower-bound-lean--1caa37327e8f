module

public import GreedyMIS.OraclePosterior
import Mathlib.Tactic

/-! Conditional likelihoods for each kind of read in the passive oracle. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

theorem prob_joint_left (P : FiniteLaw α) (Q : α → FiniteLaw β) (E : α → Prop) :
    (P.joint Q).prob (fun a => E a.1) = P.prob E := by
  rw [prob_joint]
  unfold prob
  congr 1
  funext a
  by_cases h : E a <;> simp only [h, ↓reduceIte, expect_const]

theorem prob_joint_left_singleton (P : FiniteLaw α) (Q : α → FiniteLaw β) (a : α)
    (E : β → Prop) :
    (P.joint Q).prob (fun ab => ab.1 = a ∧ E ab.2) = P.mass a * (Q a).prob E := by
  rw [prob_joint_and P Q (· = a) (fun _ => E)]
  simp [expect, mul_ite, mul_zero]

end FiniteLaw

namespace Oracle

open BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

def Cylinder.TracksLevels (C : Cylinder n k) (l : Vertex n → Level k) : Prop :=
  ∀ τ, C.types τ → ∀ v, (τ v).1 = l v

def Cylinder.PairOnly (C : Cylinder n k) (e : Query n) (E : OraclePair → Prop) : Prop :=
  ∀ a, C.pair e a ↔ E a

theorem Cylinder.levels_tracks (l : Vertex n → Level k) : (Cylinder.levels l).TracksLevels l :=
  fun _ h => h

theorem Cylinder.tracks_observe {C : Cylinder n k} {l : Vertex n → Level k}
    (h : C.TracksLevels l) (op : Operation n) (b : Bool) : (C.observe op b).TracksLevels l := by
  intro τ hτ
  cases op <;> first | exact h τ hτ.1 | exact h τ hτ

theorem Cylinder.pairOnly_conditionPair_same {C : Cylinder n k} {e : Query n}
    {E : OraclePair → Prop} (h : C.PairOnly e E) (D : OraclePair → Prop) :
    (C.conditionPair e D).PairOnly e (fun x => E x ∧ D x) := by
  intro x
  simp only [conditionPair, Function.update_self, h x]

theorem Cylinder.pairOnly_conditionPair_other {C : Cylinder n k} {e q : Query n} {E : OraclePair → Prop}
    (h : C.PairOnly e E) (hne : e ≠ q) (D : OraclePair → Prop) :
    (C.conditionPair q D).PairOnly e E := by
  intro x
  simpa only [conditionPair, Function.update_of_ne hne] using h x

theorem Cylinder.pairOnly_conditionType {C : Cylinder n k} {e : Query n} {E : OraclePair → Prop}
    (h : C.PairOnly e E) (D : (Vertex n → Kind k) → Prop) :
    (C.conditionType D).PairOnly e E := h

theorem Cylinder.PairOnly.prob_eq {C : Cylinder n k} {e : Query n} {E : OraclePair → Prop}
    (h : C.PairOnly e E) (P : FiniteLaw OraclePair) : P.prob (C.pair e) = P.prob E :=
  P.prob_congr h

theorem Cylinder.PairOnly.prob_and_eq {C : Cylinder n k} {e : Query n} {E : OraclePair → Prop}
    (h : C.PairOnly e E) (P : FiniteLaw OraclePair) (D : OraclePair → Prop) :
    P.prob (fun a => C.pair e a ∧ D a) = P.prob (fun a => E a ∧ D a) :=
  P.prob_congr (fun a => and_congr_left' (h a))

theorem hit_expectation {C : Cylinder n k} {e : Query n}
    (hc : C.PairOnly e (fun _ => True)) (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.hit e) b).expectation B t f =
      C.expectation B t (fun τ => (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass b * f τ) := by
  apply C.expectation_conditionPair
  intro τ _
  rw [hc.prob_and_eq, hc.prob_eq]
  simp only [true_and, FiniteLaw.prob_true, one_mul]
  exact signedPairLaw_hit _ _ _ _ _

theorem product_expectation {C : Cylinder n k} {e : Query n} (hc : C.PairOnly e (fun x => x.1 = true))
    (fresh : Option (Vertex n)) (noisy b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.product e fresh noisy) b).expectation B t f =
      C.expectation B t (fun τ => (B.signedObservation τ e t).prob (fun a => a.1 = b) * f τ) := by
  apply C.expectation_conditionPair
  intro τ _
  rw [hc.prob_and_eq, hc.prob_eq]
  rw [signedPairLaw_hit_and B τ e t true (fun a => a.1 = b), signedPairLaw_hit]

theorem product_expectation_noisy {C : Cylinder n k} {e : Query n} (hc : C.PairOnly e (fun x => x.1 = true))
    {l : Vertex n → Level k} (hlevels : C.TracksLevels l)
    (hpos : positiveNeighbor (l e.left) (l e.right)) (fresh : Option (Vertex n))
    (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.product e fresh true) b).expectation B t f =
      C.expectation B t (fun τ =>
        productMass (B.signedCoupling (max (l e.left).val (l e.right).val) t)
          (τ e.left).2 (τ e.right).2 b * f τ) := by
  apply C.expectation_conditionPair
  intro τ hτ
  have hl := hlevels τ hτ e.left
  have hr := hlevels τ hτ e.right
  have hpos' : positiveNeighbor (τ e.left).1 (τ e.right).1 := by rwa [hl, hr]
  rw [hc.prob_and_eq, hc.prob_eq]
  rw [signedPairLaw_hit_and B τ e t true (fun a => a.1 = b), signedPairLaw_hit]
  congr 1
  simp only [signedObservation, ite_eq_left hpos']
  rw [FiniteLaw.prob_joint_left _ _ (· = b), FiniteLaw.prob_singleton]
  simp only [productLaw, hl, hr]

theorem product_expectation_exact {C : Cylinder n k} {e : Query n} (hc : C.PairOnly e (fun x => x.1 = true))
    {l : Vertex n → Level k} (hlevels : C.TracksLevels l)
    (hpos : ¬ positiveNeighbor (l e.left) (l e.right)) (fresh : Option (Vertex n))
    (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.product e fresh false) b).expectation B t f =
      C.expectation B t (fun τ => if signMul (τ e.left).2 (τ e.right).2 = b then f τ else 0) := by
  rw [product_expectation B hc]
  unfold Cylinder.expectation
  congr 1
  funext τ
  by_cases h : C.types τ
  · have hl := hlevels τ h e.left
    have hr := hlevels τ h e.right
    have hpos' : ¬ positiveNeighbor (τ e.left).1 (τ e.right).1 := by rwa [hl, hr]
    simp only [signedObservation, edgeObservation, ite_eq_right hpos']
    rw [FiniteLaw.prob_joint_left _ _ (· = b), FiniteLaw.prob_singleton]
    simp only [FiniteLaw.point]
    simp [eq_comm (a := b), ite_mul]
  · simp [Cylinder.typeWeight, h]

theorem keep_expectation_after_product {C : Cylinder n k} {e : Query n} {y : Bool}
    (hc : C.PairOnly e (fun x => x.1 = true ∧ x.2.1 = y))
    (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.keep e) b).expectation B t f =
      C.expectation B t (fun τ =>
        (if positiveNeighbor (τ e.left).1 (τ e.right).1 then
          (retentionAfterProduct (cross B.L) (by unfold cross; positivity) B.twice_cross_le_one y).mass b
        else (B.retentionLaw τ e).mass b) * f τ) := by
  apply C.expectation_conditionPair
  intro τ _
  rw [hc.prob_and_eq, hc.prob_eq]
  simp only [and_assoc]
  rw [signedPairLaw_hit_and B τ e t true (fun a => a.1 = y ∧ a.2 = b),
    signedPairLaw_hit_and B τ e t true (fun a => a.1 = y)]
  have hlocal (P : FiniteLaw Bool) (Q : Bool → FiniteLaw Bool) :
      (P.joint Q).prob (fun a => a.1 = y ∧ a.2 = b) =
        (P.joint Q).prob (fun a => a.1 = y) * (Q y).mass b := by
    rw [FiniteLaw.prob_joint_left _ _ (· = y), FiniteLaw.prob_joint_left_singleton P Q y (· = b),
      FiniteLaw.prob_singleton, FiniteLaw.prob_singleton]
  unfold signedObservation
  split
  · rw [ite_eq_left ‹positiveNeighbor _ _›, hlocal, mul_assoc]
  · rw [ite_eq_right ‹¬ positiveNeighbor _ _›]
    simp only [edgeObservation, ite_eq_right ‹¬ positiveNeighbor _ _›, hlocal, mul_assoc]

theorem keep_expectation_plain {C : Cylinder n k} {e : Query n} (hc : C.PairOnly e (fun x => x.1 = true))
    {l : Vertex n → Level k} (hlevels : C.TracksLevels l)
    (hnon : ¬ positiveNeighbor (l e.left) (l e.right))
    (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.keep e) b).expectation B t f =
      C.expectation B t (fun τ => (B.retentionLaw τ e).mass b * f τ) := by
  apply C.expectation_conditionPair
  intro τ hτ
  have hl := hlevels τ hτ e.left
  have hr := hlevels τ hτ e.right
  have hnon' : ¬ positiveNeighbor (τ e.left).1 (τ e.right).1 := by rwa [hl, hr]
  rw [hc.prob_and_eq, hc.prob_eq]
  rw [signedPairLaw_hit_and B τ e t true (fun a => a.2 = b), signedPairLaw_hit]
  simp only [signedObservation, edgeObservation, ite_eq_right hnon', FiniteLaw.prob_joint,
    FiniteLaw.prob_singleton, FiniteLaw.expect_const]

def exactRetention (i : Level k) (y : Bool) : FiniteLaw Bool :=
  let c := if y then within B.L k i else 1
  have hc : 0 ≤ c ∧ c ≤ 1 := by
    change 0 ≤ (if y then within B.L k i else 1) ∧ (if y then within B.L k i else 1) ≤ 1
    have h := kernel_mem_Icc (k := k) B.log_ge_two B.theta_nonneg B.theta_le_one B.h_nonneg B.h_le_one
      (i, true) (i, true)
    cases y
    · exact ⟨zero_le_one, le_rfl⟩
    · simpa [kernel] using h
  FiniteLaw.bernoulli c hc.1 hc.2

theorem keep_expectation_after_exact {C : Cylinder n k} {e : Query n} {y : Bool}
    (hc : C.PairOnly e (fun x => x.1 = true ∧ x.2.1 = y))
    {l : Vertex n → Level k} (hlevels : C.TracksLevels l) (hSame : l e.left = l e.right)
    (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.keep e) b).expectation B t f =
      C.expectation B t (fun τ => (exactRetention B (l e.left) y).mass b * f τ) := by
  apply C.expectation_conditionPair
  intro τ hτ
  have hl := hlevels τ hτ e.left
  have hr := hlevels τ hτ e.right
  have hs : (τ e.left).1 = (τ e.right).1 := hl.trans (hSame.trans hr.symm)
  have hnon : ¬ positiveNeighbor (τ e.left).1 (τ e.right).1 := by
    intro hp
    rw [hs] at hp
    rcases hp.2.2 with h | h <;> omega
  rw [hc.prob_and_eq, hc.prob_eq]
  simp only [and_assoc]
  rw [signedPairLaw_hit_and B τ e t true (fun a => a.1 = y ∧ a.2 = b),
    signedPairLaw_hit_and B τ e t true (fun a => a.1 = y), mul_assoc]
  congr 1
  simp only [signedObservation, edgeObservation, ite_eq_right hnon]
  rw [FiniteLaw.prob_joint_left _ _ (· = y), FiniteLaw.prob_joint_left_singleton _ _ y (· = b),
    FiniteLaw.prob_singleton]
  simp only [FiniteLaw.prob_singleton]
  let y' := signMul (τ e.left).2 (τ e.right).2
  change (FiniteLaw.point y').mass y * _ = (FiniteLaw.point y').mass y * _
  by_cases hy : y = y'
  · have hK : pairKernel B.L B.θ B.h τ e = (if y then within B.L k (l e.left) else 1) := by
      rw [show pairKernel B.L B.θ B.h τ e = kernel B.L B.θ B.h (τ e.left) (τ e.right) from
        (congrArg _ e.pair_left_right.symm).trans (pairKernel_pair _ _ _ _ _ _ _)]
      rw [kernel, ite_eq_left hs, hl, hy]
      dsimp only [y']
      apply if_congr (by simp [signMul])
      · rfl
      · rfl
    suffices he : B.retentionLaw τ e = exactRetention B (l e.left) y by rw [he]
    apply FiniteLaw.eq_bool_of_true_mass_eq
    exact hK
  · simp [FiniteLaw.point, hy]

end Oracle
end
end GreedyMIS
