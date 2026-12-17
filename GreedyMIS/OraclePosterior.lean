module

public import GreedyMIS.OracleHistory
public import GreedyMIS.DisclosureForest
import Mathlib.Tactic

/-! The sign posterior invariant, expressed with unnormalized link products so
that it also has an exact meaning on zero-mass histories. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace Disclosure.Forest

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weight_update_known (F : Forest V) (K : Known V) (x : V) (y : Bool)
    (hx : K x = none) (t : ℝ) (a : Assignment V) :
    F.weight (observe K x y) t a = F.weight K t a * pin x y a := by
  rw [F.weight_eq, F.weight_eq]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  have hr :
      (∏ v ∈ Finset.univ.erase x, knownFactor (observe K x y) v a * F.edge v t a) =
        ∏ v ∈ Finset.univ.erase x, knownFactor K v a * F.edge v t a := by
    apply Finset.prod_congr rfl
    intro v hv
    simp only [knownFactor, observe, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hr]
  simp only [knownFactor, hx, observe, Function.update_self, one_mul]
  ring

theorem weight_congr_parent_beta (F G : Forest V) (K : Known V)
    (hp : F.parent = G.parent) (hb : F.beta = G.beta) (t : ℝ) (a : Assignment V) :
    F.weight K t a = G.weight K t a := by
  simp only [weight_eq, edge, edgeTo, link, hp, hb]

theorem weight_eq_zero_of_not_agrees (F : Forest V) (K : Known V) (t : ℝ)
    {a : Assignment V} (h : ¬ Agrees K a) : F.weight K t a = 0 := by
  unfold Agrees at h
  push Not at h
  obtain ⟨v, y, hv, ha⟩ := h
  exact F.scopedWeight_eq_zero_of_mismatch (by simp [nodes]) hv ha

theorem weight_fresh_update (F : Forest V) (K : Known V) (x : V)
    (hp : F.parent x = none) (hc : ∀ v, F.parent v ≠ some x) (hk : K x = none)
    (t : ℝ) (a : Assignment V) (b : Bool) :
    F.weight K t (Function.update a x b) = F.weight K t a := by
  simp only [weight_eq]
  apply Finset.prod_congr rfl
  intro v _
  by_cases hv : v = x
  · subst v
    simp [knownFactor, hk, edge, edgeTo, hp]
  · cases h : F.parent v with
    | none => simp [knownFactor, pin, Function.update_of_ne hv, edge, edgeTo, h]
    | some p =>
      have hpx : p ≠ x := fun he => hc v (he ▸ h)
      simp [knownFactor, pin, Function.update_of_ne hv, Function.update_of_ne hpx, edge, edgeTo, h, link]

theorem weight_insert_link (F G : Forest V) (K : Known V) (x p : V) (β : ℝ → ℝ)
    (hp : F.parent x = none) (hG : G.parent = Function.update F.parent x (some p))
    (hβ : G.beta = Function.update F.beta x β) (t : ℝ) (a : Assignment V) :
    G.weight K t a = F.weight K t a * (1 + β t * sign (a p) * sign (a x)) := by
  simp only [weight_eq]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  have hr :
      (∏ v ∈ Finset.univ.erase x, knownFactor K v a * G.edge v t a) =
      ∏ v ∈ Finset.univ.erase x, knownFactor K v a * F.edge v t a := by
    apply Finset.prod_congr rfl
    intro v hv
    simp only [edge, edgeTo, link, hG, hβ, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hr]
  simp only [edge, edgeTo, link, hG, hβ, Function.update_self, hp, mul_one]
  ring

end Disclosure.Forest

namespace Oracle

open _root_.GreedyMIS.BlockParameters

variable {n k : ℕ}

def typeOfSigns (l : Vertex n → Level k) (s : SignAssignment (Vertex n)) : Vertex n → Kind k :=
  fun v => (l v, s v)

def knownAtLevelZero (l : Vertex n → Level k) : Disclosure.Known (Vertex n) :=
  fun v => if (l v).val = 0 then some true else none

def State.pinned (s : State n) (l : Vertex n → Level k) : Disclosure.Known (Vertex n) :=
  fun v => if (l v).val = 0 then some true else s.known v

def State.coeff (s : State n) (B : BlockParameters k) (v : Vertex n) (t : ℝ) : ℝ :=
  match s.incoming v with
  | none => 0
  | some e => sign e.positive * B.signedCoupling e.level t

def State.forest (s : State n) (B : BlockParameters k)
    (h : ∀ {v p}, s.parent v = some p → s.stamp p < s.stamp v) :
    Disclosure.Forest (Vertex n) :=
  ⟨s.parent, s.stamp, s.coeff B, h⟩

theorem State.forest_validAt (s : State n) (B : BlockParameters k)
    (h : ∀ {v p}, s.parent v = some p → s.stamp p < s.stamp v) (hθ : B.θ ≤ 1 / 2) (t : ℝ) :
    (s.forest B h).ValidAt t := by
  intro v
  change |s.coeff B v t| < 1
  unfold coeff
  split
  · norm_num
  · rw [abs_mul, sign_abs, one_mul]
    exact (B.signedCoupling_abs_le_half _ _ hθ).trans_lt (by norm_num)

theorem State.coeff_le_theta (s : State n) (B : BlockParameters k) (t : ℝ)
    (ht : |t| ≤ B.θ) (hθ : B.θ ≤ 1 / 2) (v : Vertex n) :
    |s.coeff B v t| ≤ B.θ := by
  unfold coeff
  split
  · simpa using B.theta_nonneg
  · rw [abs_mul, sign_abs, one_mul]
    unfold signedCoupling
    split
    · rw [clipCoupling_eq (ht.trans hθ)]
      exact ht
    · rw [abs_of_nonneg B.theta_nonneg]

/-- The conditional sign distribution is a push-forward of the forest
product. The multiplicative scalar is irrelevant for conditional probabilities. -/
def Represents (B : BlockParameters k) (l : Vertex n → Level k) (A : SignAliases (Vertex n))
    (F : Disclosure.Forest (Vertex n)) (K : Disclosure.Known (Vertex n)) (C : Cylinder n k) : Prop :=
  ∀ t, ∃ c : ℝ, ∀ f : (Vertex n → Kind k) → ℝ,
    C.expectation B t f = c * ∑ a, F.weight K t a * f (typeOfSigns l (A.actual a))

theorem State.emptyRank (n : ℕ) {v p : Vertex n} : (State.empty : State n).parent v = some p →
    (State.empty : State n).stamp p < (State.empty : State n).stamp v := by
  simp [State.empty, State.parent]

theorem represents_levels (B : BlockParameters k) (l : Vertex n → Level k) :
    Represents B l SignAliases.identity ((State.empty : State n).forest B (State.emptyRank n))
      (knownAtLevelZero l) (Cylinder.levels l) := by
  intro t
  let base (v : Vertex n) := if (l v).val = 0 then levelMass B.s (l v) else levelMass B.s (l v) / 2
  let c := ∏ v, base v
  let F : Disclosure.Forest (Vertex n) := State.empty.forest B (State.emptyRank n)
  let K := knownAtLevelZero l
  let E := Equiv.arrowProdEquivProdArrow (Vertex n) (fun _ => Level k) (fun _ => Bool)
  have hm (a : SignAssignment (Vertex n)) :
      B.typeAssignmentLaw.mass (typeOfSigns l a) = c * F.weight K t a := by
    rw [F.weight_eq]
    unfold c BlockParameters.typeAssignmentLaw
    simp only [FiniteLaw.pi]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    dsimp only [kindLaw, typeOfSigns, F, Disclosure.Forest.edge, Disclosure.Forest.edgeTo,
      State.forest, State.empty, State.parent, Option.map, mul_one]
    by_cases h : (l v).val = 0
    · have h' : l v = 0 := Fin.ext h
      cases hv : a v <;>
        simp [kindMass, base, K, knownAtLevelZero, Disclosure.Forest.knownFactor, Disclosure.pin, h', hv]
    · have h' : l v ≠ 0 := fun he => h (congrArg Fin.val he)
      simp [kindMass, base, K, knownAtLevelZero, Disclosure.Forest.knownFactor, h, h']
  refine ⟨c, fun f => ?_⟩
  unfold Cylinder.expectation FiniteLaw.expect
  rw [Fintype.sum_equiv E _ (fun ab =>
    B.typeAssignmentLaw.mass (E.symm ab) *
      ((Cylinder.levels l).typeWeight B t (E.symm ab) * f (E.symm ab)))
    (fun τ => by rw [E.symm_apply_apply])]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have ht (ls : Vertex n → Level k) (a : Vertex n → Bool) :
      (Cylinder.levels l).types (E.symm (ls, a)) ↔ ls = l := by
    change (∀ v, ls v = l v) ↔ ls = l
    exact funext_iff.symm
  have hw (ls : Vertex n → Level k) (a : Vertex n → Bool) :
      (Cylinder.levels l).typeWeight B t (E.symm (ls, a)) =
        @ite ℝ (ls = l) (Classical.propDecidable _) 1 0 := by
    by_cases h : ls = l
    · rw [ite_eq_left h, Cylinder.typeWeight, ite_eq_left ((ht ls a).mpr h)]
      simp [Cylinder.levels]
    · rw [ite_eq_right h, Cylinder.typeWeight, ite_eq_right (mt (ht ls a).mp h)]
  simp only [hw, ite_mul, one_mul, zero_mul, mul_ite, Finset.sum_ite_irrel]
  simp only [mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro a _
  change B.typeAssignmentLaw.mass (typeOfSigns l a) * f (typeOfSigns l a) =
    c * (F.weight K t a * f (typeOfSigns l (SignAliases.identity.actual a)))
  have ha : SignAliases.identity.actual a = a := by funext v; simp [SignAliases.actual, SignAliases.identity]
  rw [hm, ha, mul_assoc]

namespace Represents

variable {B : BlockParameters k} {l : Vertex n → Level k} {A : SignAliases (Vertex n)}
  {F G : Disclosure.Forest (Vertex n)} {K : Disclosure.Known (Vertex n)} {C C' : Cylinder n k}

theorem congrForest (h : Represents B l A F K C) (hp : F.parent = G.parent)
    (hb : F.beta = G.beta) : Represents B l A G K C := by
  intro t
  obtain ⟨c, hc⟩ := h t
  exact ⟨c, fun f => by simpa only [F.weight_congr_parent_beta G K hp hb] using hc f⟩

theorem scale (h : Represents B l A F K C)
    (hC : ∀ t, ∃ d : ℝ, ∀ f, C'.expectation B t f = d * C.expectation B t f) :
    Represents B l A F K C' := by
  intro t
  obtain ⟨c, hc⟩ := h t
  obtain ⟨d, hd⟩ := hC t
  exact ⟨d * c, fun f => by rw [hd f, hc f, mul_assoc]⟩

theorem scale_on_agrees (h : Represents B l A F K C)
    (val : ℝ → (Vertex n → Kind k) → ℝ) (d : ℝ → ℝ)
    (hd : ∀ t a, Disclosure.Forest.Agrees K a →
      val t (typeOfSigns l (A.actual a)) = d t)
    (hC : ∀ t f, C'.expectation B t f = C.expectation B t (fun τ => val t τ * f τ)) :
    Represents B l A F K C' := by
  intro t
  obtain ⟨c, hc⟩ := h t
  refine ⟨c * d t, fun f => ?_⟩
  rw [hC, hc, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Disclosure.Forest.Agrees K a
  · rw [hd t a ha]
    ring
  · simp [F.weight_eq_zero_of_not_agrees K t ha]

theorem expectation_const_on_agrees (h : Represents B l A F K C)
    {t : ℝ} (val : (Vertex n → Kind k) → ℝ) (d : ℝ)
    (hd : ∀ a, Disclosure.Forest.Agrees K a →
      val (typeOfSigns l (A.actual a)) = d) (f : (Vertex n → Kind k) → ℝ) :
    C.expectation B t (fun τ => val τ * f τ) = d * C.expectation B t f := by
  obtain ⟨c, hc⟩ := h t
  rw [hc, hc f, mul_left_comm d c]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Disclosure.Forest.Agrees K a
  · rw [hd a ha]
    ring
  · simp [F.weight_eq_zero_of_not_agrees K t ha]

theorem read_mass (h : Represents B l A F K C) (op : Operation n) (b : Bool)
    (t : ℝ) (hE : 0 < (B.signedWorldLaw t).prob C.holds)
    (val : (Vertex n → Kind k) → ℝ)
    (hv : (C.observe op b).expectation B t (fun _ => 1) = C.expectation B t val) :
    ((B.signedWorldLaw t).conditionalRead C.holds (readOf op)).mass b =
      (∑ a, F.weight K t a * val (typeOfSigns l (A.actual a))) / (∑ a, F.weight K t a) := by
  obtain ⟨c, hc⟩ := h t
  rw [FiniteLaw.conditionalRead_mass_pos_history _ _ _ hE.ne',
    ← (B.signedWorldLaw t).prob_congr (C.matches_observe op b), ← C.mass_eq B t,
    ← (C.observe op b).mass_eq B t, hv, hc val, hc (fun _ => 1)]
  have hc' : c ≠ 0 := by
    intro he
    have hh := hc (fun _ => 1)
    rw [C.mass_eq, he, zero_mul] at hh
    exact hE.ne' hh
  simp only [mul_one, mul_div_mul_left _ _ hc']

theorem reveal (h : Represents B l A F K C) (x : Vertex n) (y : Bool)
    (hx : K x = none) (hr : A.rep x = x) (ho : A.offset x = true) :
    Represents B l A F (Disclosure.Forest.observe K x y)
      (C.conditionType fun τ => (τ x).2 = y) := by
  intro t
  obtain ⟨c, hc⟩ := h t
  refine ⟨c, fun f => ?_⟩
  rw [C.expectation_conditionType, hc]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [F.weight_update_known K x y hx]
  have ha : (typeOfSigns l (A.actual a) x).2 = a x := by simp [typeOfSigns, SignAliases.actual, hr, ho]
  rw [ha]
  by_cases he : a x = y <;> simp [he, Disclosure.pin]

theorem exactProduct (h : Represents B l A F K C) (x v : Vertex n) (y : Bool)
    (hx : K x = none) (hFresh : A.Fresh x) (hne : v ≠ x)
    (hp : F.parent x = none) (hchild : ∀ v, F.parent v ≠ some x)
    (hC : ∀ t f, C'.expectation B t f =
      C.expectation B t (fun τ => if signMul (τ x).2 (τ v).2 = y then f τ else 0)) :
    Represents B l (A.absorb x v y) F (Disclosure.Forest.observe K x true) C' := by
  intro t
  obtain ⟨c, hc⟩ := h t
  refine ⟨c, fun f => ?_⟩
  rw [hC, hc]
  congr 1
  let e := A.absorbEquiv x v hFresh hne y
  apply Fintype.sum_equiv e
  intro a
  rw [F.weight_update_known K x true hx]
  have hw : F.weight K t (e a) = F.weight K t a := F.weight_fresh_update K x hp hchild hx t a _
  rw [hw]
  have hmatch : e a x = true ↔ signMul (A.actual a x) (A.actual a v) = y :=
    A.absorbEquiv_exact_iff x v hFresh hne y a
  by_cases hm : signMul (A.actual a x) (A.actual a v) = y
  · have hh : (A.absorb x v y).actual (e a) = A.actual a :=
      A.actual_absorb_comp x v hFresh hne y a hm
    simp only [typeOfSigns, hm, Disclosure.pin, ite_eq_left (hmatch.mpr hm), ↓reduceIte, mul_one, hh]
  · simp only [typeOfSigns, hm, Disclosure.pin, ite_eq_right (mt hmatch.mp hm), ↓reduceIte,
      mul_zero, zero_mul]

theorem noisyProduct (h : Represents B l A F K C) (x v : Vertex n) (γ : ℝ → ℝ) (y : Bool)
    (hFresh : A.Fresh x) (hp : F.parent x = none)
    (hG : G.parent = Function.update F.parent x (some (A.rep v)))
    (hβ : G.beta = Function.update F.beta x (fun t => sign (signMul y (A.offset v)) * γ t))
    (hC : ∀ t f, C'.expectation B t f =
      C.expectation B t (fun τ => productMass (γ t) (τ x).2 (τ v).2 y * f τ)) :
    Represents B l A G K C' := by
  intro t
  obtain ⟨c, hc⟩ := h t
  refine ⟨c / 2, fun f => ?_⟩
  rw [hC, hc, div_eq_mul_inv c, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [F.weight_insert_link G K x (A.rep v) _ hp hG hβ]
  have hsign (b : Bool) : Disclosure.sign b = sign b := by cases b <;> rfl
  simp only [typeOfSigns, SignAliases.actual, hFresh.1, hFresh.2.1, show sign true = 1 from rfl,
    hsign, sign_signMul, productMass]
  ring

end Represents

end Oracle
end
end GreedyMIS
