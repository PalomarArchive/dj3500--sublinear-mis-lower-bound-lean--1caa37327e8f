module

public import GreedyMIS.BlockModel
public import GreedyMIS.ConcentrationCaps
import Mathlib.Tactic

/-!
# Concentration for the block-model graph

Given the types, the final edges are independent Bernoulli variables with
parameters equal to the hit probability times the retention kernel.
-/

open Classical
open scoped BigOperators

@[expose] public section

namespace GreedyMIS

open Concentration

noncomputable section

namespace FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

theorem prob_eq_eventProb (P : FiniteLaw α) (E : α → Prop) :
    P.prob E = eventProb P.mass E := rfl

private theorem eq_of_mass_eq_for_graph {P Q : FiniteLaw α}
    (h : ∀ a, P.mass a = Q.mass a) : P = Q := by
  cases P
  cases Q
  cases funext h
  rfl

private theorem graph_map_mass_eq_prob (P : FiniteLaw α) (f : α → β) (b : β) :
    (P.map f).mass b = P.prob (fun a => f a = b) := by
  simp only [map, prob, expect, mul_ite, mul_one, mul_zero]

private theorem graph_map_equiv_mass (P : FiniteLaw α) (f : α ≃ β) (b : β) :
    (P.map f).mass b = P.mass (f.symm b) := by
  simp [map, ← Equiv.eq_symm_apply]

theorem prob_pi_all_coords {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, FiniteLaw (X i)) (s : Finset ι) (A : ∀ i, X i → Prop) :
    (pi P).prob (fun x => ∀ i ∈ s, A i (x i)) = ∏ i ∈ s, (P i).prob (A i) :=
  eventProb_productWeight_all (fun i => (P i).total) s A

theorem prob_pi_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, FiniteLaw (X i)) (i : ι) (A : ∀ i, X i → Prop) :
    (pi P).prob (fun x => A i (x i)) = (P i).prob (A i) := by
  simpa using prob_pi_all_coords P {i} A

theorem independentEvents_pi_coords {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, FiniteLaw (X i)) (A : ∀ i, X i → Prop) :
    IndependentEvents (pi P).mass (fun i x => A i (x i)) :=
  independentEvents_productWeight (fun i => (P i).total) A

theorem prob_exists_fintype_le {ι : Type*} [Fintype ι] (P : FiniteLaw α) (E : ι → α → Prop) :
    P.prob (fun a => ∃ i, E i a) ≤ ∑ i, P.prob (E i) := by
  simpa only [prob_eq_eventProb, Finset.mem_univ, true_and] using
    eventProb_exists_finset_le P.nonneg Finset.univ E

private theorem graph_bernoulli_false (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulli p hp hp').prob (fun b => b = false) = 1 - p := by
  simp [prob, expect, bernoulli]

private theorem graph_bernoulli_true (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulli p hp hp').prob (fun b => b = true) = p := by
  simp [prob, expect, bernoulli]

private theorem graph_bernoulli_and (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (b : Bool) :
    ((bernoulli p hp hp').joint (fun _ => bernoulli q hq hq')).prob
        (fun a => (a.1 && a.2) = b) = if b then p * q else 1 - p * q := by
  rw [prob_joint, expect, Fintype.sum_bool]
  cases b with
  | false =>
    have hf : (bernoulli q hq hq').prob (fun a => (true && a) = false) = 1 - q :=
      graph_bernoulli_false q hq hq'
    rw [hf]
    simp [bernoulli]
    ring
  | true =>
    have ht : (bernoulli q hq hq').prob (fun a => (true && a) = true) = q :=
      graph_bernoulli_true q hq hq'
    rw [ht]
    simp [bernoulli]

end FiniteLaw

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

def typeAssignmentLaw : FiniteLaw (Vertex n → Kind k) :=
  FiniteLaw.pi (fun _ : Vertex n => kindLaw k B.ratio_nonneg B.ratio_le_half)

def hitGraphLaw : FiniteLaw (Graph n) :=
  FiniteLaw.pi (fun _ : Query n => FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one)

/-- Bernoulli law of a particular final edge given the types. -/
def finalEdgeLaw (types : Vertex n → Kind k) (e : Query n) : FiniteLaw Bool :=
  let hw := pairKernel_mem_Icc B.log_ge_two B.theta_nonneg B.theta_le_one B.h_nonneg B.h_le_one
    types e
  FiniteLaw.bernoulli (B.p * pairKernel B.L B.θ B.h types e) (mul_nonneg B.p_nonneg hw.1)
    (calc
      B.p * pairKernel B.L B.θ B.h types e ≤ B.p * 1 :=
        mul_le_mul_of_nonneg_left hw.2 B.p_nonneg
      _ ≤ 1 := by simpa using B.p_le_one)

/-- Graph law when the type assignment is held fixed, even for assignments
of zero probability under the type law. -/
def fixedGraphLaw (types : Vertex n → Kind k) : FiniteLaw (Graph n) :=
  FiniteLaw.pi (B.finalEdgeLaw types)

private def edgeStagesLaw (types : Vertex n → Kind k) (e : Query n) : FiniteLaw (Bool × Bool) :=
  (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).joint (fun _ => B.retentionLaw types e)

private theorem edgeStages_to_graphs (types : Vertex n → Kind k) :
    (FiniteLaw.pi (B.edgeStagesLaw types)).map
        (Equiv.arrowProdEquivProdArrow (Query n) (fun _ => Bool) (fun _ => Bool)) =
      (B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw types)) := by
  apply FiniteLaw.eq_of_mass_eq_for_graph
  intro a
  rw [FiniteLaw.graph_map_equiv_mass]
  simp only [edgeStagesLaw, hitGraphLaw, FiniteLaw.pi, FiniteLaw.joint,
    Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]

theorem fixedGraphLaw_eq_two_stage (types : Vertex n → Kind k) :
    B.fixedGraphLaw types =
      ((B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw types))).map
        (fun a e => a.1 e && a.2 e) := by
  apply FiniteLaw.eq_of_mass_eq_for_graph
  intro G
  rw [← B.edgeStages_to_graphs types, FiniteLaw.graph_map_mass_eq_prob, FiniteLaw.prob_map]
  rw [FiniteLaw.prob_congr _ (F := fun x : Query n → Bool × Bool =>
    ∀ e ∈ Finset.univ, ((x e).1 && (x e).2) = G e)]
  · rw [FiniteLaw.prob_pi_all_coords _ _ (fun e (a : Bool × Bool) => (a.1 && a.2) = G e)]
    change (∏ e, (B.finalEdgeLaw types e).mass (G e)) =
      ∏ e : Query n, (B.edgeStagesLaw types e).prob (fun a => (a.1 && a.2) = G e)
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold finalEdgeLaw edgeStagesLaw retentionLaw
    exact (FiniteLaw.graph_bernoulli_and B.p _ B.p_nonneg B.p_le_one _ _ (G e)).symm
  · intro x
    simp [Equiv.arrowProdEquivProdArrow, funext_iff]

/-- Integrating the fixed-type graph law recovers the joint probability of the
type assignment and graph in the original world law. -/
theorem worldLaw_prob_types_graph (E : (Vertex n → Kind k) → Graph n → Prop) :
    B.worldLaw.prob (fun w : World n k => E w.1 w.graph) =
      B.typeAssignmentLaw.expect (fun types => (B.fixedGraphLaw types).prob (E types)) := by
  rw [worldLaw, FiniteLaw.prob_joint]
  congr 1
  funext types
  rw [B.fixedGraphLaw_eq_two_stage, FiniteLaw.prob_map]
  rfl

theorem worldLaw_prob_assignment_graph (types : Vertex n → Kind k) (E : Graph n → Prop) :
    B.worldLaw.prob (fun w : World n k => w.1 = types ∧ E w.graph) =
      B.typeAssignmentLaw.mass types * (B.fixedGraphLaw types).prob E := by
  rw [B.worldLaw_prob_types_graph (fun t G => t = types ∧ E G), FiniteLaw.expect]
  have h (t : Vertex n → Kind k) :
      (B.fixedGraphLaw t).prob (fun G => t = types ∧ E G) =
        if t = types then (B.fixedGraphLaw t).prob E else 0 := by
    by_cases ht : t = types <;> simp [ht]
  simp [h, mul_ite]

theorem worldLaw_conditional_graph_prob (types : Vertex n → Kind k) (E : Graph n → Prop)
    (h : B.typeAssignmentLaw.mass types ≠ 0) :
    B.worldLaw.prob (fun w : World n k => w.1 = types ∧ E w.graph) /
      B.worldLaw.prob (fun w : World n k => w.1 = types) = (B.fixedGraphLaw types).prob E := by
  have ht := B.worldLaw_prob_assignment_graph types (fun _ => True)
  simp only [and_true, FiniteLaw.prob_true, mul_one] at ht
  rw [ht, B.worldLaw_prob_assignment_graph, mul_comm, mul_div_cancel_right₀ _ h]

theorem fixedGraphLaw_prob_absence (types : Vertex n → Kind k) (e : Query n) :
    (B.fixedGraphLaw types).prob (fun G => G e = false) =
      1 - B.p * pairKernel B.L B.θ B.h types e := by
  rw [fixedGraphLaw, FiniteLaw.prob_pi_coord _ e (fun _ b => b = false)]
  unfold finalEdgeLaw
  exact FiniteLaw.graph_bernoulli_false _ _ _

theorem fixedGraphLaw_prob_absences (types : Vertex n → Kind k) (S : Finset (Query n)) :
    (B.fixedGraphLaw types).prob (fun G => ∀ e ∈ S, G e = false) =
      ∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h types e) := by
  rw [fixedGraphLaw, FiniteLaw.prob_pi_all_coords _ S (fun _ b => b = false)]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold finalEdgeLaw
  exact FiniteLaw.graph_bernoulli_false _ _ _

theorem worldLaw_conditional_absences (types : Vertex n → Kind k) (S : Finset (Query n))
    (h : B.typeAssignmentLaw.mass types ≠ 0) :
    B.worldLaw.prob (fun w : World n k => w.1 = types ∧ ∀ e ∈ S, w.graph e = false) /
      B.worldLaw.prob (fun w : World n k => w.1 = types) =
        ∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h types e) :=
  (B.worldLaw_conditional_graph_prob types (fun G => ∀ e ∈ S, G e = false) h).trans
    (B.fixedGraphLaw_prob_absences types S)

end BlockParameters

/-- Absence extends to all unordered pairs by treating diagonal pairs as absent. -/
def graphAbsent {n : ℕ} (e : Sym2 (Vertex n)) (G : Graph n) : Prop :=
  ∀ h : ¬ e.IsDiag, G ⟨e, h⟩ = false

theorem graphAbsent_query {n : ℕ} (e : Query n) (G : Graph n) :
    graphAbsent e.val G ↔ G e = false :=
  ⟨fun h => h e.property, fun h _ => h⟩

private theorem indepSet_absent {n : ℕ} {G : Graph n} {I : Finset (Vertex n)}
    (hI : G.simple.IsIndepSet (I : Set (Vertex n))) {u v : Vertex n}
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) : graphAbsent (Sym2.mk u v) G := by
  apply (graphAbsent_query (pair u v hne) G).mpr
  cases h : G (pair u v hne) with
  | false => rfl
  | true => exact (hI hu hv hne ⟨hne, h⟩).elim

def typeSlice {n k : ℕ} (types : Vertex n → Kind k) (I : Finset (Vertex n)) (τ : Kind k) :
    Finset (Vertex n) :=
  I.filter fun v => types v = τ

@[simp] theorem mem_typeSlice {n k : ℕ} (types : Vertex n → Kind k) (I : Finset (Vertex n))
    (τ : Kind k) (v : Vertex n) : v ∈ typeSlice types I τ ↔ v ∈ I ∧ types v = τ := by
  simp [typeSlice]

/-- Number of vertices of one type in a vertex set. -/
def typeCount {n k : ℕ} (types : Vertex n → Kind k) (I : Finset (Vertex n)) (τ : Kind k) : ℕ :=
  (typeSlice types I τ).card

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

theorem fixedGraphLaw_independent_absentEdges (types : Vertex n → Kind k) :
    IndependentEvents (B.fixedGraphLaw types).mass (graphAbsent (n := n)) := by
  intro S
  let P := B.fixedGraphLaw types
  let U : Finset (Query n) := Finset.univ.filter (fun e => e.val ∈ S)
  let emb : Query n ↪ Sym2 (Vertex n) := ⟨Subtype.val, Subtype.val_injective⟩
  have hU (e : Query n) : e ∈ U ↔ e.val ∈ S := by simp [U]
  have hmap : U.map emb = S.filter (fun e => ¬ e.IsDiag) := by
    ext e
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hU q).mp hq, q.property⟩
    · rintro ⟨he, hdiag⟩
      exact ⟨⟨e, hdiag⟩, (hU _).mpr he, rfl⟩
  have hcongr (e : Query n) :
      P.prob (graphAbsent e.val) = P.prob (fun G => G e = false) :=
    P.prob_congr (graphAbsent_query e)
  change P.prob (fun G => ∀ e ∈ S, graphAbsent e G) = ∏ e ∈ S, P.prob (graphAbsent e)
  calc
    _ = P.prob (fun G => ∀ e ∈ U, G e = false) := by
      apply P.prob_congr
      intro G
      constructor
      · exact fun h e he => (graphAbsent_query e G).mp (h e.val ((hU e).mp he))
      · exact fun h e he hdiag => h ⟨e, hdiag⟩ ((hU _).mpr he)
    _ = ∏ e ∈ U, P.prob (fun G => G e = false) :=
      FiniteLaw.independentEvents_pi_coords (B.finalEdgeLaw types) (fun _ b => b = false) U
    _ = ∏ e ∈ U.map emb, P.prob (graphAbsent e) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun e _ => (hcongr e).symm
    _ = _ := by
      rw [hmap, Finset.prod_filter]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h : ¬ e.IsDiag
      · simp [h]
      · rw [ite_eq_right h]
        exact ((P.prob_congr (F := fun _ => True) (fun _ => ⟨fun _ => trivial,
          fun _ hd => (h hd).elim⟩)).trans P.prob_true).symm

theorem fixedGraphLaw_prob_graphAbsent_pair (types : Vertex n → Kind k) {u v : Vertex n}
    (hne : u ≠ v) :
    (B.fixedGraphLaw types).prob (graphAbsent (Sym2.mk u v)) =
      1 - B.p * kernel B.L B.θ B.h (types u) (types v) := by
  change (B.fixedGraphLaw types).prob (graphAbsent (pair u v hne).val) = _
  rw [(B.fixedGraphLaw types).prob_congr (graphAbsent_query (pair u v hne)),
    B.fixedGraphLaw_prob_absence, pairKernel_pair]

def typeWitnessBound (n : ℕ) (i : Level k) (m : ℕ) : ℝ :=
  (n : ℝ) ^ m * Real.exp (-(m.choose 2 : ℝ) * (B.p * within B.L k i))

def oppositeWitnessBound (n : ℕ) (m : ℕ) : ℝ :=
  (n : ℝ) ^ (2 * m) * Real.exp (-((m * m : ℕ) : ℝ) * B.p)

/-- The \(n^m \exp(-pc_i\binom m2)\) bound for a type count in any independent set. -/
theorem fixedGraphLaw_prob_large_typeCount_le (types : Vertex n → Kind k) (τ : Kind k) (m : ℕ) :
    (B.fixedGraphLaw types).prob (fun G => ∃ I : Finset (Vertex n),
      G.simple.IsIndepSet (I : Set (Vertex n)) ∧ m ≤ typeCount types I τ) ≤
      B.typeWitnessBound n τ.1 m := by
  let P := B.fixedGraphLaw types
  have hprob (e : Sym2 (Vertex n)) (he : e ∈ withinEdges (typeClass types τ)) :
      eventProb P.mass (graphAbsent e) ≤ 1 - B.p * within B.L k τ.1 := by
    simp only [withinEdges, Finset.mem_image, Finset.mem_offDiag] at he
    obtain ⟨⟨u, v⟩, ⟨hu, hv, hne⟩, rfl⟩ := he
    have htu : types u = τ := by simpa [typeClass] using hu
    have htv : types v = τ := by simpa [typeClass] using hv
    rw [← FiniteLaw.prob_eq_eventProb]
    change (B.fixedGraphLaw types).prob (graphAbsent (Sym2.mk u v)) ≤ _
    rw [B.fixedGraphLaw_prob_graphAbsent_pair types (u := u) (v := v) hne, htu, htv]
    simp [kernel]
  have h := eventProb_large_independent_type_le P.nonneg
    (B.fixedGraphLaw_independent_absentEdges types) types τ m (B.p * within B.L k τ.1) hprob
  refine (P.prob_mono (F := fun G => ∃ J ⊆ typeClass types τ, m ≤ J.card ∧
    IsIndependent graphAbsent J G) ?_).trans ?_
  · intro G
    rintro ⟨I, hI, hm⟩
    refine ⟨typeSlice types I τ, ?_, hm, ?_⟩
    · intro u hu
      simpa [typeClass] using ((mem_typeSlice types I τ u).mp hu).2
    · exact fun u hu v hv hne =>
        indepSet_absent hI ((mem_typeSlice types I τ u).mp hu).1
          ((mem_typeSlice types I τ v).mp hv).1 hne
  · simpa only [FiniteLaw.prob_eq_eventProb, typeWitnessBound, Fintype.card_fin] using h

/-- The \(n^{2m}\exp(-pm^2)\) bound for the smaller of the two sign counts in
any independent set at one level. -/
theorem fixedGraphLaw_prob_large_sign_min_le (types : Vertex n → Kind k) (i : Level k) (m : ℕ) :
    (B.fixedGraphLaw types).prob (fun G => ∃ I : Finset (Vertex n),
      G.simple.IsIndepSet (I : Set (Vertex n)) ∧
        m ≤ min (typeCount types I (i, false)) (typeCount types I (i, true))) ≤
      B.oppositeWitnessBound n m := by
  let P := B.fixedGraphLaw types
  have hprob (e : Sym2 (Vertex n))
      (he : e ∈ crossEdges (typeClass types (i, false)) (typeClass types (i, true))) :
      eventProb P.mass (graphAbsent e) ≤ 1 - B.p := by
    simp only [crossEdges, Finset.mem_image, Finset.mem_product] at he
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := he
    have htu : types u = (i, false) := by simpa [typeClass] using hu
    have htv : types v = (i, true) := by simpa [typeClass] using hv
    have hne : u ≠ v := by
      rintro rfl
      exact Bool.false_ne_true (congrArg Prod.snd (htu.symm.trans htv))
    rw [← FiniteLaw.prob_eq_eventProb]
    change (B.fixedGraphLaw types).prob (graphAbsent (Sym2.mk u v)) ≤ _
    rw [B.fixedGraphLaw_prob_graphAbsent_pair types hne, htu, htv]
    simp [kernel]
  have hne : (i, false) ≠ (i, true) := by simp
  have h := eventProb_large_cross_free_types_le P.nonneg
    (B.fixedGraphLaw_independent_absentEdges types) types hne m B.p hprob
  refine (P.prob_mono (F := fun G => ∃ a ⊆ typeClass types (i, false),
    ∃ b ⊆ typeClass types (i, true), m ≤ a.card ∧ m ≤ b.card ∧
      HasNoCrossEdge graphAbsent a b G) ?_).trans ?_
  · intro G
    rintro ⟨I, hI, hm⟩
    obtain ⟨hm₀, hm₁⟩ := le_min_iff.mp hm
    have hsub (τ : Kind k) : typeSlice types I τ ⊆ typeClass types τ := by
      intro u hu
      simpa [typeClass] using ((mem_typeSlice types I τ u).mp hu).2
    refine ⟨_, hsub (i, false), _, hsub (i, true), hm₀, hm₁, ?_⟩
    intro u hu v hv
    obtain ⟨hu, htu⟩ := (mem_typeSlice types I (i, false) u).mp hu
    obtain ⟨hv, htv⟩ := (mem_typeSlice types I (i, true) v).mp hv
    exact indepSet_absent hI hu hv (fun he => hne (htu.symm.trans ((congrArg types he).trans htv)))
  · simpa only [FiniteLaw.prob_eq_eventProb, oppositeWitnessBound, Fintype.card_fin] using h

theorem worldLaw_prob_large_typeCount_le (τ : Kind k) (m : ℕ) :
    B.worldLaw.prob (fun w : World n k => ∃ I : Finset (Vertex n),
      w.graph.simple.IsIndepSet (I : Set (Vertex n)) ∧ m ≤ typeCount w.1 I τ) ≤
      B.typeWitnessBound n τ.1 m := by
  rw [B.worldLaw_prob_types_graph (fun t G => ∃ I : Finset (Vertex n),
      G.simple.IsIndepSet (I : Set (Vertex n)) ∧ m ≤ typeCount t I τ),
    ← (B.typeAssignmentLaw (n := n)).expect_const (B.typeWitnessBound n τ.1 m)]
  exact FiniteLaw.expect_mono _ (fun t => B.fixedGraphLaw_prob_large_typeCount_le t τ m)

theorem worldLaw_prob_large_sign_min_le (i : Level k) (m : ℕ) :
    B.worldLaw.prob (fun w : World n k => ∃ I : Finset (Vertex n),
      w.graph.simple.IsIndepSet (I : Set (Vertex n)) ∧
        m ≤ min (typeCount w.1 I (i, false)) (typeCount w.1 I (i, true))) ≤
      B.oppositeWitnessBound n m := by
  rw [B.worldLaw_prob_types_graph (fun t G => ∃ I : Finset (Vertex n),
      G.simple.IsIndepSet (I : Set (Vertex n)) ∧
        m ≤ min (typeCount t I (i, false)) (typeCount t I (i, true))),
    ← (B.typeAssignmentLaw (n := n)).expect_const (B.oppositeWitnessBound n m)]
  exact FiniteLaw.expect_mono _ (fun t => B.fixedGraphLaw_prob_large_sign_min_le t i m)

/-- The two inequalities in the paper's independent-set caps. -/
def HasIndependentSetCaps (types : Vertex n → Kind k) (G : Graph n) : Prop :=
  ∀ I : Finset (Vertex n), G.simple.IsIndepSet (I : Set (Vertex n)) → ∀ i : Level k,
    B.p * ((typeCount types I (i, false) : ℝ) + (typeCount types I (i, true) : ℝ)) ≤
      12 * B.L / within B.L k i ∧
    B.p * (min (typeCount types I (i, false)) (typeCount types I (i, true)) : ℕ) ≤ 10 * B.L

def typeWitnessSize (i : Level k) : ℕ :=
  ⌈6 * B.L / (B.p * within B.L k i)⌉₊

def oppositeWitnessSize : ℕ :=
  ⌈10 * B.L / B.p⌉₊

def capFailureBound (n : ℕ) : ℝ :=
  (∑ τ : Kind k, B.typeWitnessBound n τ.1 (B.typeWitnessSize τ.1)) +
    ∑ _i : Level k, B.oppositeWitnessBound n B.oppositeWitnessSize

private theorem hasIndependentSetCaps_of_small_counts (hp : 0 < B.p)
    {types : Vertex n → Kind k} {G : Graph n}
    (hkind : ∀ τ (I : Finset (Vertex n)), G.simple.IsIndepSet (I : Set (Vertex n)) →
      typeCount types I τ < B.typeWitnessSize τ.1)
    (hcross : ∀ i (I : Finset (Vertex n)), G.simple.IsIndepSet (I : Set (Vertex n)) →
      min (typeCount types I (i, false)) (typeCount types I (i, true)) < B.oppositeWitnessSize) :
    B.HasIndependentSetCaps types G := by
  intro I hI i
  have hL : 0 < B.L := by linarith [B.log_ge_two]
  have hc : 0 < within B.L k i := by unfold within; split <;> positivity
  have hi (b : Bool) : B.p * (typeCount types I (i, b) : ℝ) < 6 * B.L / within B.L k i := by
    have h : (typeCount types I (i, b) : ℝ) < 6 * B.L / (B.p * within B.L k i) :=
      Nat.lt_ceil.mp (hkind (i, b) I hI)
    calc
      _ < B.p * (6 * B.L / (B.p * within B.L k i)) := mul_lt_mul_of_pos_left h hp
      _ = 6 * B.L / within B.L k i := by field_simp [hp.ne', hc.ne']
  refine ⟨?_, ?_⟩
  · have hs := add_lt_add (hi false) (hi true)
    rw [← add_div, show 6 * B.L + 6 * B.L = 12 * B.L by ring] at hs
    simpa only [mul_add] using hs.le
  · rw [mul_comm B.p]
    exact ((lt_div_iff₀ hp).mp (Nat.lt_ceil.mp (hcross i I hI))).le

/-- Unconditional finite failure bound for the paper's two caps simultaneously. -/
theorem worldLaw_prob_not_independentSetCaps_le (hp : 0 < B.p) :
    B.worldLaw.prob (fun w : World n k => ¬ B.HasIndependentSetCaps w.1 w.graph) ≤
      B.capFailureBound n := by
  let P := B.worldLaw (n := n)
  let E (τ : Kind k) (w : World n k) : Prop :=
    ∃ I : Finset (Vertex n), w.graph.simple.IsIndepSet (I : Set (Vertex n)) ∧
      B.typeWitnessSize τ.1 ≤ typeCount w.1 I τ
  let F (i : Level k) (w : World n k) : Prop :=
    ∃ I : Finset (Vertex n), w.graph.simple.IsIndepSet (I : Set (Vertex n)) ∧
      B.oppositeWitnessSize ≤ min (typeCount w.1 I (i, false)) (typeCount w.1 I (i, true))
  have hsub (w : World n k) (hw : ¬ B.HasIndependentSetCaps w.1 w.graph) :
      (∃ τ, E τ w) ∨ ∃ i, F i w := by
    by_cases hE : ∃ τ, E τ w
    · exact Or.inl hE
    · apply Or.inr
      by_contra hF
      apply hw
      exact B.hasIndependentSetCaps_of_small_counts hp
        (fun τ I hI => lt_of_not_ge (fun h => hE ⟨τ, I, hI, h⟩))
        (fun i I hI => lt_of_not_ge (fun h => hF ⟨i, I, hI, h⟩))
  refine (P.prob_mono hsub).trans ((P.prob_or_le _ _).trans (add_le_add ?_ ?_))
  · exact (P.prob_exists_fintype_le E).trans (Finset.sum_le_sum fun τ _ =>
      B.worldLaw_prob_large_typeCount_le (n := n) τ (B.typeWitnessSize τ.1))
  · exact (P.prob_exists_fintype_le F).trans (Finset.sum_le_sum fun i _ =>
      B.worldLaw_prob_large_sign_min_le (n := n) i B.oppositeWitnessSize)

end BlockParameters
end
end GreedyMIS
