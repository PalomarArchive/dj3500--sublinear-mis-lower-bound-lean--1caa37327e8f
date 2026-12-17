module

public import GreedyMIS.Exposure
import Mathlib.Tactic

/-!
# Prefix exposure for the ordinary adaptive query tree

Each prefix has the mask from `Exposure`. Its output is the next query, not
its answer. Repeated queries do not change the exposed coordinates or counts.
-/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS

variable {n k : ℕ} {α : Type*}

namespace Tree

/-- Run at most `m` queries and report the next query, if one is scheduled. -/
def queryPrefix (T : Tree n α) (m : ℕ) : Tree n (Option (Query n)) :=
  match T, m with
  | .stop _, _ => .stop none
  | .ask e _, 0 => .stop (some e)
  | .ask e next, m + 1 => .ask e (fun b => (next b).queryPrefix m)

theorem transcript_queryPrefix (T : Tree n α) (G : Graph n) (m : ℕ) :
    (T.queryPrefix m).transcript G = (T.transcript G).take m := by
  induction T generalizing m with
  | stop _ => simp [queryPrefix, transcript]
  | ask e next ih =>
    cases m <;> simp [queryPrefix, transcript, ih]

theorem eval_queryPrefix (T : Tree n α) (G : Graph n) (m : ℕ) :
    (T.queryPrefix m).eval G = ((T.transcript G)[m]?).map Prod.fst := by
  induction T generalizing m with
  | stop _ => simp [queryPrefix, eval, transcript]
  | ask e next ih =>
    cases m <;> simp [queryPrefix, eval, transcript, ih]

end Tree

namespace World

noncomputable section

variable (w : World n k) (T : Tree n α)

def prefixMask (m : ℕ) : ExposureMask n :=
  w.queryMask (T.queryPrefix m)

def nextQuery (m : ℕ) : Option (Query n) :=
  (T.queryPrefix m).eval w.graph

/-- The next query, unless it has already been asked. -/
def freshQuery (m : ℕ) : Option (Query n) :=
  match w.nextQuery T m with
  | none => none
  | some e => if e ∈ (w.prefixMask T m).hits then none else some e

def queryHitCount : ℕ := (w.queryMask T).kept.card

def touchedLevel (i : Level k) : Finset (Vertex n) :=
  (w.queryMask T).types.filter (fun v => (w.1 v).1 = i)

def touchedCount (i : Level k) : ℕ := (w.touchedLevel T i).card

def prefixHitCount (m : ℕ) : ℕ := w.queryHitCount (T.queryPrefix m)

def prefixTouchedCount (m : ℕ) (i : Level k) : ℕ := w.touchedCount (T.queryPrefix m) i

def newHit (m : ℕ) : Prop :=
  match w.freshQuery T m with
  | none => False
  | some e => w.2.1 e = true

/-- Endpoints that would be touched for the first time if the next query hits.
This set is fixed before the new hit is revealed. -/
def pendingVertices (m : ℕ) : Finset (Vertex n) :=
  match w.freshQuery T m with
  | none => ∅
  | some e => e.val.toFinset \ (w.prefixMask T m).types

def pendingLevelCount (m : ℕ) (i : Level k) : ℕ :=
  ((w.pendingVertices T m).filter fun v => (w.1 v).1 = i).card

theorem mem_queryMask_types (v : Vertex n) :
    v ∈ (w.queryMask T).types ↔ ∃ e ∈ (w.queryMask T).hits, w.2.1 e = true ∧ v ∈ e.val := by
  simp [queryMask]

theorem queryMask_kept_eq : (w.queryMask T).kept =
    (w.queryMask T).hits.filter (fun e => w.2.1 e = true) := rfl

theorem mem_queryMask_kept (e : Query n) :
    e ∈ (w.queryMask T).kept ↔ e ∈ (w.queryMask T).hits ∧ w.2.1 e = true := by
  simp [queryMask]

theorem mem_prefixMask_types (m : ℕ) (v : Vertex n) :
    v ∈ (w.prefixMask T m).types ↔
      ∃ e ∈ (w.prefixMask T m).hits, w.2.1 e = true ∧ v ∈ e.val :=
  w.mem_queryMask_types (T.queryPrefix m) v

theorem prefixMask_kept_eq (m : ℕ) : (w.prefixMask T m).kept =
    (w.prefixMask T m).hits.filter (fun e => w.2.1 e = true) := rfl

theorem mem_touchedLevel (i : Level k) (v : Vertex n) :
    v ∈ w.touchedLevel T i ↔ v ∈ (w.queryMask T).types ∧ (w.1 v).1 = i := by
  simp [touchedLevel]

theorem queryMask_types_card_le_twice_hits :
    (w.queryMask T).types.card ≤ 2 * w.queryHitCount T := by
  have h : (w.queryMask T).types = (w.queryMask T).kept.biUnion (fun e => e.val.toFinset) := by
    ext v
    simp only [mem_queryMask_types, Finset.mem_biUnion, mem_queryMask_kept, Sym2.mem_toFinset]
    aesop
  rw [h]
  refine Finset.card_biUnion_le.trans_eq ?_
  calc
    _ = ∑ _e ∈ (w.queryMask T).kept, (2 : ℕ) :=
      Finset.sum_congr rfl fun e _ => Sym2.card_toFinset_of_not_isDiag _ e.property
    _ = _ := by simp [queryHitCount, mul_comm]

theorem touchedCount_le (i : Level k) : w.touchedCount T i ≤ n := by
  simpa only [touchedCount, Fintype.card_fin] using Finset.card_le_univ (w.touchedLevel T i)

theorem touchedCount_le_types (i : Level k) :
    w.touchedCount T i ≤ (w.queryMask T).types.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem ExposureMask.eq_of_fields {M M' : ExposureMask n}
    (ht : M.types = M'.types) (hh : M.hits = M'.hits) (hk : M.kept = M'.kept) :
    M = M' := by
  cases M
  cases M'
  simp_all

private theorem queried_ask (e : Query n) (next : Bool → Tree n α) :
    w.queried (.ask e next) = insert e (w.queried (next (w.graph e))) := by
  simp [queried, Tree.transcript]

theorem prefixMask_hits_succ (m : ℕ) :
    (w.prefixMask T (m + 1)).hits =
      match w.nextQuery T m with
      | none => (w.prefixMask T m).hits
      | some e => insert e (w.prefixMask T m).hits := by
  change w.queried (T.queryPrefix (m + 1)) =
    match (T.queryPrefix m).eval w.graph with
    | none => w.queried (T.queryPrefix m)
    | some e => insert e (w.queried (T.queryPrefix m))
  induction T generalizing m with
  | stop _ => simp [Tree.queryPrefix, Tree.eval]
  | ask q next ih =>
    cases m with
    | zero =>
      have h₀ : w.queried ((next (w.graph q)).queryPrefix 0) = ∅ := by
        cases next (w.graph q) <;> simp [Tree.queryPrefix, queried, Tree.transcript]
      simp only [Tree.queryPrefix, Tree.eval, queried_ask, h₀]
      simp [queried, Tree.transcript]
    | succ m =>
      simp only [Tree.queryPrefix, Tree.eval, queried_ask]
      rw [ih (w.graph q) m]
      split <;> simp [Finset.insert_comm]

theorem prefixMask_hits_succ_fresh (m : ℕ) :
    (w.prefixMask T (m + 1)).hits =
      match w.freshQuery T m with
      | none => (w.prefixMask T m).hits
      | some e => insert e (w.prefixMask T m).hits := by
  rw [prefixMask_hits_succ, freshQuery]
  split
  · rfl
  · rename_i e _
    by_cases h : e ∈ (w.prefixMask T m).hits <;> simp [h]

theorem freshQuery_not_mem {m : ℕ} {e : Query n} (h : w.freshQuery T m = some e) :
    e ∉ (w.prefixMask T m).hits := by
  unfold freshQuery at h
  split at h
  · simp at h
  · rename_i q _
    by_cases hq : q ∈ (w.prefixMask T m).hits
    · simp [hq] at h
    · simp [hq] at h
      subst e
      exact hq

theorem freshQuery_mem_succ {m : ℕ} {e : Query n} (h : w.freshQuery T m = some e) :
    e ∈ (w.prefixMask T (m + 1)).hits := by
  simp [prefixMask_hits_succ_fresh, h]

theorem prefixMask_hits_mono : Monotone (fun m => (w.prefixMask T m).hits) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [prefixMask_hits_succ]
  split
  · exact le_rfl
  · exact Finset.subset_insert _ _

theorem prefixMask_hits_subset (m : ℕ) :
    (w.prefixMask T m).hits ⊆ (w.queryMask T).hits := by
  intro e he
  obtain ⟨b, hb⟩ := (w.mem_queried (T.queryPrefix m) e).mp he
  rw [T.transcript_queryPrefix] at hb
  exact (w.mem_queried T e).mpr ⟨b, List.mem_of_mem_take hb⟩

theorem prefixMask_types_subset (m : ℕ) :
    (w.prefixMask T m).types ⊆ (w.queryMask T).types := by
  intro v hv
  obtain ⟨e, he, hh, hv⟩ := (w.mem_prefixMask_types T m v).mp hv
  exact (w.mem_queryMask_types T v).mpr ⟨e, w.prefixMask_hits_subset T m he, hh, hv⟩

theorem prefixMask_eq_queryMask_of_depth {m : ℕ} (hm : T.depth ≤ m) :
    w.prefixMask T m = w.queryMask T := by
  have hlen : (T.transcript w.graph).length ≤ m :=
    (T.transcript_length_eq_cost w.graph).le.trans ((T.cost_le_depth w.graph).trans hm)
  have hq : w.queried (T.queryPrefix m) = w.queried T := by
    simp [queried, T.transcript_queryPrefix, List.take_of_length_le hlen]
  apply ExposureMask.eq_of_fields <;> simp [prefixMask, queryMask, hq]

theorem nextQuery_eq_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) : x.nextQuery T m = w.nextQuery T m :=
  (T.queryPrefix m).eval_eq_of_transcript_eq ((w.matches_queryMask_iff x (T.queryPrefix m)).mp h).1

theorem prefixMask_eq_of_matches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) : x.prefixMask T m = w.prefixMask T m := by
  obtain ⟨htr, hh, _⟩ := (w.matches_queryMask_iff x (T.queryPrefix m)).mp h
  have hq : x.queried (T.queryPrefix m) = w.queried (T.queryPrefix m) := by simp [queried, htr]
  apply ExposureMask.eq_of_fields
  · ext v
    simp only [mem_prefixMask_types]
    change (∃ e ∈ x.queried (T.queryPrefix m), x.2.1 e = true ∧ v ∈ e.val) ↔ _
    rw [hq]
    simp only [queryMask] at hh
    exact exists_congr fun e => and_congr_right fun he => by rw [hh e he]
  · exact hq
  · ext e
    simp only [prefixMask, mem_queryMask_kept]
    change (e ∈ x.queried (T.queryPrefix m) ∧ x.2.1 e = true) ↔ _
    rw [hq]
    exact and_congr_right (fun he => by rw [hh e he])

theorem prefixMatches_equivalence (T : Tree n α) (m : ℕ) :
    Equivalence (fun w x : World n k => (w.prefixMask T m).Matches w x) where
  refl w := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  symm {w x} h := by
    rw [w.prefixMask_eq_of_matches T h]
    exact ⟨fun v hv => (h.1 v hv).symm, fun e he => (h.2.1 e he).symm,
      fun e he => (h.2.2 e he).symm⟩
  trans {w x y} hx hy := by
    rw [w.prefixMask_eq_of_matches T hx] at hy
    exact ⟨fun v hv => (hy.1 v hv).trans (hx.1 v hv),
      fun e he => (hy.2.1 e he).trans (hx.2.1 e he),
      fun e he => (hy.2.2 e he).trans (hx.2.2 e he)⟩

theorem freshQuery_eq_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) : x.freshQuery T m = w.freshQuery T m := by
  simp only [freshQuery, w.nextQuery_eq_of_prefixMatches T h, w.prefixMask_eq_of_matches T h]

theorem pendingVertices_eq_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) :
    x.pendingVertices T m = w.pendingVertices T m := by
  simp only [pendingVertices, w.freshQuery_eq_of_prefixMatches T h, w.prefixMask_eq_of_matches T h]

theorem prefixHitCount_eq_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) :
    x.prefixHitCount T m = w.prefixHitCount T m :=
  congrArg (fun M : ExposureMask n => M.kept.card) (w.prefixMask_eq_of_matches T h)

theorem prefixTouchedCount_eq_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) (i : Level k) :
    x.prefixTouchedCount T m i = w.prefixTouchedCount T m i := by
  change ((x.prefixMask T m).types.filter (fun v => (x.1 v).1 = i)).card =
    ((w.prefixMask T m).types.filter (fun v => (w.1 v).1 = i)).card
  rw [w.prefixMask_eq_of_matches T h]
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]
  exact and_congr_right fun hv => by rw [h.1 v hv]

theorem mem_pendingVertices_not_exposed {m : ℕ} {v : Vertex n} (hv : v ∈ w.pendingVertices T m) :
    v ∉ (w.prefixMask T m).types := by
  unfold pendingVertices at hv
  split at hv
  · simp at hv
  · exact (Finset.mem_sdiff.mp hv).2

theorem card_pendingVertices_le (m : ℕ) : (w.pendingVertices T m).card ≤ 2 := by
  unfold pendingVertices
  split
  · simp
  · rename_i e _
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq
      (Sym2.card_toFinset_of_not_isDiag _ e.property)

theorem pendingLevelCount_le (m : ℕ) (i : Level k) : w.pendingLevelCount T m i ≤ 2 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (w.card_pendingVertices_le T m)

@[simp] theorem prefixHitCount_zero : w.prefixHitCount T 0 = 0 := by
  cases T <;> simp [prefixHitCount, queryHitCount, Tree.queryPrefix, queryMask, queried, Tree.transcript]

@[simp] theorem prefixTouchedCount_zero (i : Level k) : w.prefixTouchedCount T 0 i = 0 := by
  cases T <;> simp [prefixTouchedCount, touchedCount, touchedLevel, Tree.queryPrefix,
    queryMask, queried, Tree.transcript]

theorem prefixHitCount_succ (m : ℕ) :
    w.prefixHitCount T (m + 1) = w.prefixHitCount T m + if w.newHit T m then 1 else 0 := by
  change (w.prefixMask T (m + 1)).kept.card = (w.prefixMask T m).kept.card + _
  rw [prefixMask_kept_eq, prefixMask_kept_eq, prefixMask_hits_succ_fresh]
  cases hq : w.freshQuery T m with
  | none => simp [newHit, hq]
  | some e =>
    have hn := w.freshQuery_not_mem T hq
    by_cases hh : w.2.1 e = true <;> simp [newHit, hq, Finset.filter_insert, hh, hn]

theorem prefixMask_types_succ (m : ℕ) : (w.prefixMask T (m + 1)).types =
    (w.prefixMask T m).types ∪ if w.newHit T m then w.pendingVertices T m else ∅ := by
  ext v
  rw [mem_prefixMask_types, prefixMask_hits_succ_fresh]
  cases hq : w.freshQuery T m with
  | none => simp [newHit, hq, mem_prefixMask_types]
  | some e =>
    by_cases hh : w.2.1 e = true
    · simp only [newHit, pendingVertices, hq, hh, ite_true, Finset.mem_union, Finset.mem_sdiff,
        Sym2.mem_toFinset, Finset.mem_insert]
      constructor
      · rintro ⟨q, rfl | hq, hq', hv⟩
        · by_cases ht : v ∈ (w.prefixMask T m).types
          · exact Or.inl ht
          · exact Or.inr ⟨hv, ht⟩
        · exact Or.inl ((w.mem_prefixMask_types T m v).mpr ⟨q, hq, hq', hv⟩)
      · rintro (hv | ⟨hv, _⟩)
        · obtain ⟨q, hq, hhq, hvq⟩ := (w.mem_prefixMask_types T m v).mp hv
          exact ⟨q, Or.inr hq, hhq, hvq⟩
        · exact ⟨e, Or.inl rfl, hh, hv⟩
    · have hnot : ¬ w.newHit T m := by simpa only [newHit, hq] using hh
      simp only [ite_eq_right hnot, Finset.union_empty, Finset.mem_insert, mem_prefixMask_types]
      exact exists_congr fun q => by
        by_cases hqe : q = e
        · subst q
          simp [hh]
        · simp [hqe]

theorem prefixTouchedCount_succ (m : ℕ) (i : Level k) :
    w.prefixTouchedCount T (m + 1) i = w.prefixTouchedCount T m i +
      if w.newHit T m then w.pendingLevelCount T m i else 0 := by
  change ((w.prefixMask T (m + 1)).types.filter (fun v => (w.1 v).1 = i)).card = _
  rw [prefixMask_types_succ]
  by_cases hh : w.newHit T m
  · simp only [hh, ite_true, Finset.filter_union]
    rw [Finset.card_union_of_disjoint]
    · rfl
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      simp only [Finset.mem_filter] at hv hv'
      exact w.mem_pendingVertices_not_exposed T hv'.1 hv.1
  · simp [hh, prefixTouchedCount, touchedCount, touchedLevel, prefixMask]

end
end World
end GreedyMIS
