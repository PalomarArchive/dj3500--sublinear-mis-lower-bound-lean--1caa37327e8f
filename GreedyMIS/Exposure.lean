module

public import GreedyMIS.BlockModel
import Mathlib.Tactic

/-! Deferred exposure for the two-stage law; the choices of queries may be adaptive. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

variable {n k : ℕ}

structure ExposureMask (n : ℕ) where
  types : Finset (Vertex n)
  hits : Finset (Query n)
  kept : Finset (Query n)
  keptTypes : ∀ e ∈ kept, ∀ v ∈ e.val, v ∈ types

def ExposureMask.Matches (M : ExposureMask n) (w x : World n k) : Prop :=
  (∀ v ∈ M.types, x.1 v = w.1 v) ∧
    (∀ e ∈ M.hits, x.2.1 e = w.2.1 e) ∧
    (∀ e ∈ M.kept, x.2.2 e = w.2.2 e)

theorem pairKernel_eq_of_types_eq (L θ h : ℝ) (τ ν : Vertex n → Kind k) (e : Query n)
    (he : ∀ v ∈ e.val, τ v = ν v) : pairKernel L θ h τ e = pairKernel L θ h ν e := by
  rcases e with ⟨e, he'⟩
  induction e using Sym2.ind with
  | h u v =>
    change kernel L θ h (τ u) (τ v) = kernel L θ h (ν u) (ν v)
    rw [he u (by simp), he v (by simp)]

def World.queried {α : Type*} (w : World n k) (T : Tree n α) : Finset (Query n) :=
  ((T.transcript w.graph).map Prod.fst).toFinset

theorem World.mem_queried {α : Type*} (w : World n k) (T : Tree n α) (e : Query n) :
    e ∈ w.queried T ↔ ∃ b, (e, b) ∈ T.transcript w.graph := by
  simp only [queried, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨q, b⟩, h, rfl⟩
    exact ⟨b, h⟩
  · rintro ⟨b, h⟩
    exact ⟨(e, b), h, rfl⟩

def World.queryMask {α : Type*} (w : World n k) (T : Tree n α) : ExposureMask n where
  types := Finset.univ.filter fun v => ∃ e ∈ w.queried T, w.2.1 e = true ∧ v ∈ e.val
  hits := w.queried T
  kept := (w.queried T).filter fun e => w.2.1 e = true
  keptTypes e he v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact ⟨e, he.1, he.2, hv⟩

/-- Once a transcript has been fixed, matching the transcript and its deferred
revelations is a cylinder on types, hit bits, and retention bits. -/
theorem World.matches_queryMask_iff {α : Type*} (w x : World n k) (T : Tree n α) :
    (w.queryMask T).Matches w x ↔
      T.transcript x.graph = T.transcript w.graph ∧
      (∀ e ∈ (w.queryMask T).hits, x.2.1 e = w.2.1 e) ∧
      (∀ v ∈ (w.queryMask T).types, x.1 v = w.1 v) := by
  constructor
  · rintro ⟨ht, hh, hk⟩
    refine ⟨(T.transcript_eq_iff w.graph x.graph).mpr ?_, hh, ht⟩
    intro e b heb
    have he := (w.mem_queried T e).mpr ⟨b, heb⟩
    have hw := (T.transcript_eq_iff w.graph w.graph).mp rfl e b heb
    rw [← hw]
    have hh' := hh e he
    unfold graph
    rw [hh']
    cases h : w.2.1 e
    · rfl
    · have hkeep := hk e (Finset.mem_filter.mpr ⟨he, h⟩)
      rw [hkeep]
  · rintro ⟨hhist, hh, ht⟩
    refine ⟨ht, hh, ?_⟩
    intro e he
    obtain ⟨he', hhit⟩ := Finset.mem_filter.mp he
    obtain ⟨b, hb⟩ := (w.mem_queried T e).mp he'
    have hw := (T.transcript_eq_iff w.graph w.graph).mp rfl e b hb
    have hx := (T.transcript_eq_iff w.graph x.graph).mp hhist e b hb
    rw [← hw] at hx
    simp only [graph, hh e he', hhit, Bool.true_and] at hx
    exact hx

theorem BlockParameters.prob_matches (B : BlockParameters k) (M : ExposureMask n) (w : World n k) :
    B.worldLaw.prob (M.Matches w) =
      (∏ v ∈ M.types, kindMass B.s (w.1 v)) *
      (∏ e ∈ M.hits, (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass (w.2.1 e)) *
      (∏ e ∈ M.kept, (B.retentionLaw w.1 e).mass (w.2.2 e)) := by
  let ET := fun τ : Vertex n → Kind k => ∀ v ∈ M.types, τ v = w.1 v
  let EH := fun b : Graph n => ∀ e ∈ M.hits, b e = w.2.1 e
  let EK := fun b : Graph n => ∀ e ∈ M.kept, b e = w.2.2 e
  let P := FiniteLaw.pi (fun _ : Vertex n => kindLaw k B.ratio_nonneg B.ratio_le_half)
  let H := FiniteLaw.pi (fun _ : Query n => FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one)
  let K := fun τ : Vertex n → Kind k => FiniteLaw.pi (B.retentionLaw τ)
  change (P.joint (fun τ => H.joint fun _ => K τ)).prob
    (fun x => ET x.1 ∧ EH x.2.1 ∧ EK x.2.2) = _
  rw [FiniteLaw.prob_joint_and P (fun τ => H.joint fun _ => K τ) ET
    (fun _ (b : Graph n × Graph n) => EH b.1 ∧ EK b.2)]
  have hH (τ : Vertex n → Kind k) :
      (H.joint (fun _ => K τ)).prob (fun b => EH b.1 ∧ EK b.2) = H.prob EH * (K τ).prob EK := by
    rw [FiniteLaw.prob_joint_and H (fun _ : Graph n => K τ) EH (fun _ => EK),
      FiniteLaw.expect_restrict_const, mul_comm]
  have hK τ (hτ : ET τ) : (K τ).prob EK = (K w.1).prob EK := by
    simp only [K, EK, FiniteLaw.prob_pi_cylinder]
    apply Finset.prod_congr rfl
    intro e he
    have hke := pairKernel_eq_of_types_eq B.L B.θ B.h τ w.1 e
      (fun v hv => hτ v (M.keptTypes e he v hv))
    simp [BlockParameters.retentionLaw, FiniteLaw.bernoulli, hke]
  have hfactor :
      P.expect (fun τ => @ite ℝ (ET τ) (Classical.propDecidable _)
        ((H.joint (fun _ => K τ)).prob (fun b => EH b.1 ∧ EK b.2)) 0) =
        (H.prob EH * (K w.1).prob EK) * P.prob ET := by
    rw [← FiniteLaw.expect_restrict_const P ET _]
    congr 1
    funext τ
    by_cases h : ET τ
    · rw [ite_eq_left h, ite_eq_left h, hH, hK τ h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hfactor, mul_comm (H.prob EH * (K w.1).prob EK)]
  simp only [ET, EH, EK, P, H, K, FiniteLaw.prob_pi_cylinder, kindLaw, mul_assoc]

/-- An unexposed vertex still has its original type distribution, even when the
mask is selected by a transcript. This states the factorization before dividing
by the mass of the history, so it also applies to null histories. -/
theorem BlockParameters.prob_matches_fresh_type (B : BlockParameters k) (M : ExposureMask n)
    (w : World n k) (v : Vertex n) (hv : v ∉ M.types) (τ : Kind k) :
    B.worldLaw.prob (fun x => M.Matches w x ∧ x.1 v = τ) =
      kindMass B.s τ * B.worldLaw.prob (M.Matches w) := by
  let w' : World n k := (Function.update w.1 v τ, w.2)
  let M' : ExposureMask n := { M with
    types := insert v M.types
    keptTypes := fun e he u hu => Finset.mem_insert_of_mem (M.keptTypes e he u hu) }
  have ht (u : Vertex n) (hu : u ∈ M.types) : w'.1 u = w.1 u := by
    change Function.update w.1 v τ u = w.1 u
    exact Function.update_of_ne (show u ≠ v from fun he => hv (he ▸ hu)) _ _
  have hE (x : World n k) : M'.Matches w' x ↔ M.Matches w x ∧ x.1 v = τ := by
    change ((∀ u ∈ insert v M.types, x.1 u = w'.1 u) ∧ _) ↔ _
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨fun u hu => (h0 u (Finset.mem_insert_of_mem hu)).trans (ht u hu), h1, h2⟩, ?_⟩
      simpa [w'] using h0 v (Finset.mem_insert_self _ _)
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      refine ⟨?_, h1, h2⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simpa [w'] using h3
      · rw [ht u hu, h0 u hu]
  rw [← (B.worldLaw.prob_congr hE), B.prob_matches, B.prob_matches]
  have hType : (∏ u ∈ M.types, kindMass B.s (w'.1 u)) =
      ∏ u ∈ M.types, kindMass B.s (w.1 u) :=
    Finset.prod_congr rfl fun u hu => congrArg (kindMass B.s) (ht u hu)
  have hKeep : (∏ e ∈ M.kept, (B.retentionLaw w'.1 e).mass (w.2.2 e)) =
      ∏ e ∈ M.kept, (B.retentionLaw w.1 e).mass (w.2.2 e) := by
    apply Finset.prod_congr rfl
    intro e he
    have heq := pairKernel_eq_of_types_eq B.L B.θ B.h w'.1 w.1 e
      (fun u hu => ht u (M.keptTypes e he u hu))
    simp [BlockParameters.retentionLaw, FiniteLaw.bernoulli, heq]
  change (∏ u ∈ insert v M.types, kindMass B.s (w'.1 u)) * _ *
    (∏ e ∈ M.kept, (B.retentionLaw w'.1 e).mass (w.2.2 e)) = _
  rw [Finset.prod_insert hv, hType, hKeep, show w'.1 v = τ by simp [w']]
  simp only [mul_assoc]
  rfl

private theorem matches_insert_update {ι α : Type*} [DecidableEq ι] (J : Finset ι)
    {i : ι} (hi : i ∉ J) (w x : ι → α) (a : α) :
    (∀ j ∈ insert i J, x j = Function.update w i a j) ↔
      (∀ j ∈ J, x j = w j) ∧ x i = a := by
  have hw (j : ι) (hj : j ∈ J) : Function.update w i a j = w j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  constructor
  · intro h
    refine ⟨fun j hj => ?_, by simpa using h i (Finset.mem_insert_self _ _)⟩
    rw [← hw j hj]
    exact h j (Finset.mem_insert_of_mem hj)
  · rintro ⟨h0, h1⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using h1
    · rw [hw j hj, h0 j hj]

theorem BlockParameters.prob_matches_fresh_hit (B : BlockParameters k) (M : ExposureMask n)
    (w : World n k) (e : Query n) (he : e ∉ M.hits) (b : Bool) :
    B.worldLaw.prob (fun x => M.Matches w x ∧ x.2.1 e = b) =
      (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass b * B.worldLaw.prob (M.Matches w) := by
  let w' : World n k := (w.1, Function.update w.2.1 e b, w.2.2)
  let M' : ExposureMask n := { M with hits := insert e M.hits }
  have hE (x : World n k) : M'.Matches w' x ↔ M.Matches w x ∧ x.2.1 e = b := by
    simp only [ExposureMask.Matches, M', w', matches_insert_update M.hits he]
    tauto
  rw [← B.worldLaw.prob_congr hE, B.prob_matches, B.prob_matches]
  change _ * (∏ j ∈ insert e M.hits,
    (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass (Function.update w.2.1 e b j)) * _ = _
  rw [Finset.prod_insert he, Function.update_self]
  have hMass (j : Query n) (hj : j ∈ M.hits) : Function.update w.2.1 e b j = w.2.1 j :=
    Function.update_of_ne (show j ≠ e from fun h => he (h ▸ hj)) _ _
  have hRest :
      (∏ j ∈ M.hits, (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass
        (Function.update w.2.1 e b j)) =
      ∏ j ∈ M.hits, (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass (w.2.1 j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hMass j hj]
  rw [hRest]
  change _ * (_ * _) * _ = _ * (_ * _ * _)
  ring

theorem BlockParameters.prob_matches_fresh_retention (B : BlockParameters k) (M : ExposureMask n)
    (w : World n k) (e : Query n) (he : e ∉ M.kept)
    (hEndpoints : ∀ v ∈ e.val, v ∈ M.types) (b : Bool) :
    B.worldLaw.prob (fun x => M.Matches w x ∧ x.2.2 e = b) =
      (B.retentionLaw w.1 e).mass b * B.worldLaw.prob (M.Matches w) := by
  let w' : World n k := (w.1, w.2.1, Function.update w.2.2 e b)
  let M' : ExposureMask n := { M with
    kept := insert e M.kept
    keptTypes := fun j hj v hv => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hEndpoints v hv
      · exact M.keptTypes j hj v hv }
  have hE (x : World n k) : M'.Matches w' x ↔ M.Matches w x ∧ x.2.2 e = b := by
    simp only [ExposureMask.Matches, M', w', matches_insert_update M.kept he]
    tauto
  rw [← B.worldLaw.prob_congr hE, B.prob_matches, B.prob_matches]
  change _ * _ * (∏ j ∈ insert e M.kept,
    (B.retentionLaw w.1 j).mass (Function.update w.2.2 e b j)) = _
  rw [Finset.prod_insert he, Function.update_self]
  have hRest :
      (∏ j ∈ M.kept, (B.retentionLaw w.1 j).mass (Function.update w.2.2 e b j)) =
      ∏ j ∈ M.kept, (B.retentionLaw w.1 j).mass (w.2.2 j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ e from fun h => he (h ▸ hj))]
  rw [hRest]
  change _ * _ * (_ * _) = _ * (_ * _ * _)
  ring

end
end GreedyMIS
