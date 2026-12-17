module

public import GreedyMIS.Exposure
public import GreedyMIS.ConcentrationGraph

/-! Conditional independence of fresh edge stages after cylinder exposure. -/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators
open Classical

noncomputable section

namespace FiniteLaw

private theorem scan_law_ext {X : Type*} [Fintype X] {P Q : FiniteLaw X}
    (h : ∀ x, P.mass x = Q.mass x) : P = Q := by
  cases P
  cases Q
  cases funext h
  rfl

private theorem prob_pi_and_on_disjoint {ι X : Type*} [Fintype ι] [Fintype X]
    [DecidableEq ι] (P : ι → FiniteLaw X) {J S : Finset ι} (hJS : Disjoint J S)
    (A E : ι → X → Prop) :
    (pi P).prob (fun x => (∀ i ∈ J, A i (x i)) ∧ ∀ i ∈ S, E i (x i)) =
      (pi P).prob (fun x => ∀ i ∈ J, A i (x i)) * ∏ i ∈ S, (P i).prob (E i) := by
  let F : ι → X → Prop := fun i x => if i ∈ J then A i x else E i x
  have hEv (x : ι → X) :
      ((∀ i ∈ J, A i (x i)) ∧ ∀ i ∈ S, E i (x i)) ↔ ∀ i ∈ J ∪ S, F i (x i) := by
    constructor
    · rintro ⟨hA, hE⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · simpa [F, hi] using hA i hi
      · have hi' : i ∉ J := fun hj => Finset.disjoint_left.mp hJS hj hi
        simpa [F, hi'] using hE i hi
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa [F, hi] using h i (Finset.mem_union_left _ hi)
      · have hi' : i ∉ J := fun hj => Finset.disjoint_left.mp hJS hj hi
        simpa [F, hi'] using h i (Finset.mem_union_right _ hi)
  rw [(pi P).prob_congr hEv, prob_pi_all_coords P (J ∪ S) F, prob_pi_all_coords P J A,
    Finset.prod_union hJS]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [F, hi]
  · exact Finset.prod_congr rfl fun i hi => by
      have hi' : i ∉ J := fun hj => Finset.disjoint_left.mp hJS hj hi
      simp [F, hi']

end FiniteLaw

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

private def scanStagesLaw (τ : Vertex n → Kind k) (e : Query n) : FiniteLaw (Bool × Bool) :=
  (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).joint fun _ => B.retentionLaw τ e

private theorem scanStages_to_graphs (τ : Vertex n → Kind k) :
    (FiniteLaw.pi (B.scanStagesLaw τ)).map
        (Equiv.arrowProdEquivProdArrow (Query n) (fun _ => Bool) (fun _ => Bool)) =
      (B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw τ)) := by
  apply FiniteLaw.scan_law_ext
  intro a
  let e := Equiv.arrowProdEquivProdArrow (Query n) (fun _ => Bool) (fun _ => Bool)
  have hm : ((FiniteLaw.pi (B.scanStagesLaw τ)).map e).mass a =
      (FiniteLaw.pi (B.scanStagesLaw τ)).mass (e.symm a) := by
    simp [FiniteLaw.map, ← Equiv.eq_symm_apply]
  rw [hm]
  simp only [e, scanStagesLaw, hitGraphLaw, FiniteLaw.pi, FiniteLaw.joint,
    Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]

private theorem scanStages_absent (τ : Vertex n → Kind k) (e : Query n) :
    (B.scanStagesLaw τ e).prob (fun b => (b.1 && b.2) = false) =
      1 - B.p * pairKernel B.L B.θ B.h τ e := by
  rw [scanStagesLaw, FiniteLaw.prob_joint, FiniteLaw.expect, Fintype.sum_bool]
  simp only [Bool.false_and, Bool.true_and, FiniteLaw.prob_true, FiniteLaw.prob_singleton]
  simp only [FiniteLaw.bernoulli, retentionLaw, Bool.false_eq_true, ↓reduceIte, mul_one]
  ring

private theorem scanStages_prob_cylinder_absences (τ : Vertex n → Kind k)
    (M : ExposureMask n) (w : World n k) (S : Finset (Query n))
    (hS : Disjoint (M.hits ∪ M.kept) S) :
    ((B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw τ))).prob
        (fun a => ((∀ e ∈ M.hits, a.1 e = w.2.1 e) ∧ (∀ e ∈ M.kept, a.2 e = w.2.2 e)) ∧
          ∀ e ∈ S, (a.1 e && a.2 e) = false) =
      ((B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw τ))).prob
        (fun a => (∀ e ∈ M.hits, a.1 e = w.2.1 e) ∧ (∀ e ∈ M.kept, a.2 e = w.2.2 e)) *
          ∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h τ e) := by
  let A (e : Query n) (b : Bool × Bool) :=
    (e ∈ M.hits → b.1 = w.2.1 e) ∧ (e ∈ M.kept → b.2 = w.2.2 e)
  have hA (a : Query n → Bool × Bool) :
      ((∀ e ∈ M.hits, (a e).1 = w.2.1 e) ∧ (∀ e ∈ M.kept, (a e).2 = w.2.2 e)) ↔
        ∀ e ∈ M.hits ∪ M.kept, A e (a e) := by
    constructor
    · rintro ⟨h, hk⟩ e _
      exact ⟨h e, hk e⟩
    · intro h
      exact ⟨fun e he => (h e (Finset.mem_union_left _ he)).1 he,
        fun e he => (h e (Finset.mem_union_right _ he)).2 he⟩
  rw [← B.scanStages_to_graphs τ, FiniteLaw.prob_map, FiniteLaw.prob_map]
  change (FiniteLaw.pi (B.scanStagesLaw τ)).prob
     (fun a => ((∀ e ∈ M.hits, (a e).1 = w.2.1 e) ∧ (∀ e ∈ M.kept, (a e).2 = w.2.2 e)) ∧
       ∀ e ∈ S, ((a e).1 && (a e).2) = false) =
    (FiniteLaw.pi (B.scanStagesLaw τ)).prob
      (fun a => (∀ e ∈ M.hits, (a e).1 = w.2.1 e) ∧ (∀ e ∈ M.kept, (a e).2 = w.2.2 e)) * _
  simp only [hA]
  rw [FiniteLaw.prob_pi_and_on_disjoint (B.scanStagesLaw τ) hS A
    (fun _ b => (b.1 && b.2) = false)]
  simp only [B.scanStages_absent]

/-- In a cylinder, first specify one fresh type and then require absence
on any set of fresh pairs whose endpoints are now known. The unnormalized
identity also holds for cylinders of zero mass. -/
theorem prob_matches_fresh_type_absences (M : ExposureMask n) (w : World n k)
    (v : Vertex n) (hv : v ∉ M.types) (τ : Kind k) (S : Finset (Query n))
    (hFresh : Disjoint (M.hits ∪ M.kept) S)
    (hTypes : ∀ e ∈ S, ∀ u ∈ e.val, u ∈ insert v M.types) :
    B.worldLaw.prob (fun x => (M.Matches w x ∧ x.1 v = τ) ∧ ∀ e ∈ S, x.graph e = false) =
      kindMass B.s τ * (∏ e ∈ S, (1 - B.p *
        pairKernel B.L B.θ B.h (Function.update w.1 v τ) e)) * B.worldLaw.prob (M.Matches w) := by
  let P := B.typeAssignmentLaw (n := n)
  let K := fun σ : Vertex n → Kind k =>
    (B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw σ))
  let E := fun σ : Vertex n → Kind k => (∀ u ∈ M.types, σ u = w.1 u) ∧ σ v = τ
  let H := fun a : Graph n × Graph n =>
    (∀ e ∈ M.hits, a.1 e = w.2.1 e) ∧ (∀ e ∈ M.kept, a.2 e = w.2.2 e)
  let F := fun a : Graph n × Graph n => ∀ e ∈ S, (a.1 e && a.2 e) = false
  let r := ∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h (Function.update w.1 v τ) e)
  have h1 : B.worldLaw.prob
      (fun x => (M.Matches w x ∧ x.1 v = τ) ∧ ∀ e ∈ S, x.graph e = false) =
      (P.joint K).prob (fun x => E x.1 ∧ H x.2 ∧ F x.2) := by
    apply FiniteLaw.prob_congr
    intro x
    simp only [E, H, F, ExposureMask.Matches, World.graph]
    tauto
  have h2 : B.worldLaw.prob (fun x => M.Matches w x ∧ x.1 v = τ) =
      (P.joint K).prob (fun x => E x.1 ∧ H x.2) := by
    apply FiniteLaw.prob_congr
    intro x
    simp only [E, H, ExposureMask.Matches]
    tauto
  have hK (σ : Vertex n → Kind k) (hσ : E σ) :
      (K σ).prob (fun a => H a ∧ F a) = (K σ).prob H * r := by
    rw [B.scanStages_prob_cylinder_absences σ M w S hFresh]
    congr 1
    apply Finset.prod_congr rfl
    intro e he
    congr 2
    apply pairKernel_eq_of_types_eq
    intro u hu
    by_cases h : u = v
    · rw [h, Function.update_self, hσ.2]
    · rw [Function.update_of_ne h]
      exact hσ.1 u ((Finset.mem_insert.mp (hTypes e he u hu)).resolve_left h)
  calc
    _ = r * B.worldLaw.prob (fun x => M.Matches w x ∧ x.1 v = τ) := by
      rw [h1, h2, FiniteLaw.prob_joint_and P K E (fun _ a => H a ∧ F a),
        FiniteLaw.prob_joint_and P K E (fun _ a => H a), ← P.expect_mul]
      congr 1
      funext σ
      by_cases hσ : E σ
      · rw [ite_eq_left hσ, ite_eq_left hσ, hK σ hσ, mul_comm]
      · rw [ite_eq_right hσ, ite_eq_right hσ, mul_zero]
    _ = _ := by
      rw [B.prob_matches_fresh_type M w v hv τ]
      unfold r
      ring

end BlockParameters
end
end GreedyMIS
