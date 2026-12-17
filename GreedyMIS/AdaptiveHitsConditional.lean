module

public import GreedyMIS.AdaptiveHits
public import GreedyMIS.ConcentrationGraph
import Mathlib.Tactic

/-! Conditional hit and type calculations on finite prefix cylinders. -/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS

open Concentration

noncomputable section

namespace FiniteLaw

variable {Ω ι : Type*} [Fintype Ω] (P : FiniteLaw Ω)

/-- Unnormalized expectation restricted to a history cylinder. -/
def cylinderExpect (E : Ω → Prop) (X : Ω → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter E, P.mass x * X x

theorem cylinderExpect_eq (E : Ω → Prop) (X : Ω → ℝ) :
    P.cylinderExpect E X = P.expect (fun x => if E x then X x else 0) := by
  simp only [cylinderExpect, expect, Finset.sum_filter, mul_ite, mul_zero]

theorem cylinderExpect_congr {E : Ω → Prop} {X Y : Ω → ℝ}
    (h : ∀ x, E x → X x = Y x) : P.cylinderExpect E X = P.cylinderExpect E Y :=
  Finset.sum_congr rfl fun x hx => by rw [h x (Finset.mem_filter.mp hx).2]

theorem cylinderExpect_mono {E : Ω → Prop} {X Y : Ω → ℝ}
    (h : ∀ x, E x → X x ≤ Y x) : P.cylinderExpect E X ≤ P.cylinderExpect E Y :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (Finset.mem_filter.mp hx).2)
    (P.nonneg _)

theorem cylinderExpect_add (E : Ω → Prop) (X Y : Ω → ℝ) :
    P.cylinderExpect E (fun x => X x + Y x) = P.cylinderExpect E X + P.cylinderExpect E Y := by
  simp only [cylinderExpect, mul_add, Finset.sum_add_distrib]

theorem cylinderExpect_mul (E : Ω → Prop) (c : ℝ) (X : Ω → ℝ) :
    P.cylinderExpect E (fun x => c * X x) = c * P.cylinderExpect E X := by
  simp only [cylinderExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cylinderExpect_const (E : Ω → Prop) (c : ℝ) :
    P.cylinderExpect E (fun _ => c) = c * P.prob E := by
  rw [cylinderExpect_eq, prob, ← P.expect_mul]
  congr 1
  funext x
  by_cases hx : E x <;> simp [hx]

theorem cylinderExpect_indicator (E F : Ω → Prop) :
    P.cylinderExpect E (indicator F) = P.prob (fun x => E x ∧ F x) := by
  rw [cylinderExpect_eq, prob]
  congr 1
  funext x
  by_cases h : E x <;> simp [indicator, h]

theorem cylinderExpect_sum (E : Ω → Prop) (s : Finset ι) (X : ι → Ω → ℝ) :
    P.cylinderExpect E (fun x => ∑ i ∈ s, X i x) = ∑ i ∈ s, P.cylinderExpect E (X i) := by
  simp only [cylinderExpect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Sum a cylinder estimate over the equivalence classes of a finite history. -/
theorem expect_le_of_cylinder_le (R : Ω → Ω → Prop) (hR : Equivalence R)
    (X Y : Ω → ℝ) (h : ∀ a, P.cylinderExpect (R a) X ≤ P.cylinderExpect (R a) Y) :
    P.expect X ≤ P.expect Y := by
  let S : Setoid Ω := ⟨R, hR⟩
  let f := Quotient.mk S
  have hmem (x : Ω) (hx : x ∈ Finset.univ) : f x ∈ Finset.univ.image f :=
    Finset.mem_image_of_mem f hx
  unfold expect
  rw [← Finset.sum_fiberwise_of_maps_to hmem (fun x => P.mass x * X x),
    ← Finset.sum_fiberwise_of_maps_to hmem (fun x => P.mass x * Y x)]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
  have he : (Finset.univ.filter fun x => f x = f a) = Finset.univ.filter (R a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hR.symm (Quotient.exact hx), fun hx => Quotient.sound (hR.symm hx)⟩
  change (∑ x ∈ Finset.univ.filter (fun x => f x = f a), P.mass x * X x) ≤
    ∑ x ∈ Finset.univ.filter (fun x => f x = f a), P.mass x * Y x
  rw [he]
  exact h a

theorem expect_eq_of_cylinder_eq (R : Ω → Ω → Prop) (hR : Equivalence R)
    (X Y : Ω → ℝ) (h : ∀ a, P.cylinderExpect (R a) X = P.cylinderExpect (R a) Y) :
    P.expect X = P.expect Y :=
  le_antisymm (P.expect_le_of_cylinder_le R hR X Y (fun a => (h a).le))
    (P.expect_le_of_cylinder_le R hR Y X (fun a => (h a).ge))

end FiniteLaw

variable {n k : ℕ} {α : Type*}

/-- The accepted hit event of an optional, predictably selected query. -/
def selectedHit (select : World n k → Option (Query n)) (x : World n k) : Prop :=
  match select x with
  | none => False
  | some e => x.2.1 e = true

namespace BlockParameters

variable (B : BlockParameters k)

theorem prob_matches_fresh_level (M : ExposureMask n) (w : World n k) (v : Vertex n)
    (hv : v ∉ M.types) (i : Level k) :
    B.worldLaw.prob (fun x => M.Matches w x ∧ (x.1 v).1 = i) =
      levelMass B.s i * B.worldLaw.prob (M.Matches w) := by
  let P := B.worldLaw (n := n)
  have hsplit : P.prob (fun x => M.Matches w x ∧ (x.1 v).1 = i) =
      ∑ b : Bool, P.prob (fun x => M.Matches w x ∧ x.1 v = (i, b)) := by
    rw [Fintype.sum_bool]
    unfold FiniteLaw.prob
    rw [← P.expect_add]
    congr 1
    funext x
    rcases hx : x.1 v with ⟨j, b⟩
    cases b <;> simp [hx]
  rw [hsplit]
  simp only [P, B.prob_matches_fresh_type M w v hv, ← Finset.sum_mul]
  congr 1
  rw [Fintype.sum_bool]
  by_cases hi : i.val = 0 <;> simp [kindMass, hi]

/-- Joint factorization of a new hit and the level of a fresh vertex. -/
theorem prob_matches_fresh_hit_level (M : ExposureMask n) (w : World n k) (e : Query n)
    (he : e ∉ M.hits) (v : Vertex n) (hv : v ∉ M.types) (i : Level k) :
    B.worldLaw.prob (fun x => M.Matches w x ∧ x.2.1 e = true ∧ (x.1 v).1 = i) =
      B.p * levelMass B.s i * B.worldLaw.prob (M.Matches w) := by
  let P := B.worldLaw (n := n)
  let M' : ExposureMask n := { M with hits := insert e M.hits }
  let w' : World n k := (w.1, Function.update w.2.1 e true, w.2.2)
  have hbit (q : Query n) (hq : q ∈ M.hits) : w'.2.1 q = w.2.1 q :=
    Function.update_of_ne (show q ≠ e from by rintro rfl; exact he hq) _ _
  have hmatch (x : World n k) : M'.Matches w' x ↔ M.Matches w x ∧ x.2.1 e = true := by
    change ((_ ∧ (∀ q ∈ insert e M.hits, x.2.1 q = w'.2.1 q) ∧ _) ↔ _)
    constructor
    · rintro ⟨ht, hh, hk⟩
      refine ⟨⟨ht, fun q hq => (hh q (Finset.mem_insert_of_mem hq)).trans (hbit q hq), hk⟩, ?_⟩
      simpa [w'] using hh e (Finset.mem_insert_self _ _)
    · rintro ⟨⟨ht, hh, hk⟩, h⟩
      refine ⟨ht, ?_, hk⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa [w'] using h
      · rw [hbit q hq, hh q hq]
  have hp : P.prob (fun x => M.Matches w x ∧ x.2.1 e = true ∧ (x.1 v).1 = i) =
      P.prob (fun x => M'.Matches w' x ∧ (x.1 v).1 = i) :=
    P.prob_congr (fun x => by rw [hmatch]; exact and_assoc.symm)
  rw [hp]
  change B.worldLaw.prob (fun x => M'.Matches w' x ∧ (x.1 v).1 = i) = _
  rw [B.prob_matches_fresh_level M' w' v hv i, B.worldLaw.prob_congr hmatch,
    B.prob_matches_fresh_hit M w e he true]
  simp [FiniteLaw.bernoulli]
  ring

/-- On a cylinder, a predictably selected unexposed query hits with probability `p`. -/
theorem cylinderExpect_selectedHit (M : ExposureMask n) (w : World n k)
    (select : World n k → Option (Query n))
    (hselect : ∀ x, M.Matches w x → select x = select w)
    (hfresh : ∀ e, select w = some e → e ∉ M.hits) :
    B.worldLaw.cylinderExpect (M.Matches w) (indicator (selectedHit select)) =
      (if (select w).isSome then B.p else 0) * B.worldLaw.prob (M.Matches w) := by
  rw [FiniteLaw.cylinderExpect_indicator]
  cases he : select w with
  | none =>
    rw [B.worldLaw.prob_congr (F := fun _ => False)]
    · simp
    · intro x
      exact ⟨fun ⟨hx, h⟩ => by simp [selectedHit, hselect x hx, he] at h, False.elim⟩
  | some e =>
    have h (x : World n k) :
        (M.Matches w x ∧ selectedHit select x) ↔ M.Matches w x ∧ x.2.1 e = true := by
      exact and_congr_right (fun hx => by simp [selectedHit, hselect x hx, he])
    rw [B.worldLaw.prob_congr h, B.prob_matches_fresh_hit M w e (hfresh e he) true]
    simp [FiniteLaw.bernoulli]

theorem cylinderExpect_newHit (T : Tree n α) (w : World n k) (m : ℕ) :
    B.worldLaw.cylinderExpect ((w.prefixMask T m).Matches w)
        (indicator (fun x => x.newHit T m)) =
      (if (w.freshQuery T m).isSome then B.p else 0) *
        B.worldLaw.prob ((w.prefixMask T m).Matches w) :=
  B.cylinderExpect_selectedHit _ _ (fun x => x.freshQuery T m)
    (fun _ hx => w.freshQuery_eq_of_prefixMatches T hx)
    (fun _ he => w.freshQuery_not_mem T he)

theorem cylinderExpect_newTouchedLevel (T : Tree n α) (w : World n k) (m : ℕ) (i : Level k) :
    B.worldLaw.cylinderExpect ((w.prefixMask T m).Matches w)
        (fun x => if x.newHit T m then (x.pendingLevelCount T m i : ℝ) else 0) =
      (w.pendingVertices T m).card * (B.p * levelMass B.s i) *
        B.worldLaw.prob ((w.prefixMask T m).Matches w) := by
  let P := B.worldLaw (n := n)
  let C := (w.prefixMask T m).Matches w
  let U := w.pendingVertices T m
  have hcongr (x : World n k) (hx : C x) :
      (if x.newHit T m then (x.pendingLevelCount T m i : ℝ) else 0) =
        ∑ v ∈ U, indicator (fun x => x.newHit T m ∧ (x.1 v).1 = i) x := by
    unfold World.pendingLevelCount
    rw [w.pendingVertices_eq_of_prefixMatches T hx]
    by_cases h : x.newHit T m
    · simp only [h, true_and, ite_true, indicator, Finset.natCast_card_filter]
      exact Finset.sum_congr rfl fun v _ => by by_cases hi : (x.1 v).1 = i <;> simp [hi]
    · simp [indicator, h]
  have hprob (v : Vertex n) (hv : v ∈ U) :
      P.prob (fun x => C x ∧ x.newHit T m ∧ (x.1 v).1 = i) =
        B.p * levelMass B.s i * P.prob C := by
    cases he : w.freshQuery T m with
    | none => simp [U, World.pendingVertices, he] at hv
    | some e =>
      have h (x : World n k) :
          (C x ∧ x.newHit T m ∧ (x.1 v).1 = i) ↔ C x ∧ x.2.1 e = true ∧ (x.1 v).1 = i :=
        and_congr_right fun hx => by simp [World.newHit, w.freshQuery_eq_of_prefixMatches T hx, he]
      rw [P.prob_congr h]
      exact B.prob_matches_fresh_hit_level _ _ e (w.freshQuery_not_mem T he) v
        (w.mem_pendingVertices_not_exposed T hv) i
  change P.cylinderExpect C _ = (U.card : ℝ) * (B.p * levelMass B.s i) * P.prob C
  rw [P.cylinderExpect_congr hcongr, P.cylinderExpect_sum]
  simp only [P.cylinderExpect_indicator]
  calc
    _ = ∑ _v ∈ U, B.p * levelMass B.s i * P.prob C :=
      Finset.sum_congr rfl hprob
    _ = _ := by simp [mul_assoc]

end BlockParameters
end
end GreedyMIS
