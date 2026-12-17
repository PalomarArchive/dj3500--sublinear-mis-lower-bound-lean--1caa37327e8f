module

public import GreedyMIS.AdaptiveHitsBounds
import Mathlib.Tactic

/-!
# Old-endpoint queries

The old-endpoint test uses only the history before the next hit coin. Its hit
expectation is `p` times its query expectation, not a conditional probability
given the final touched sets.
-/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS

open Concentration

noncomputable section

variable {n k : ℕ} {α : Type*}

namespace World

variable (w : World n k) (T : Tree n α)

/-- Both endpoints were touched before step `m`, and their levels match in
one of the two orientations of the unordered query. -/
def OldEndpoints (m : ℕ) (i j : Level k) (e : Query n) : Prop :=
  ∃ u ∈ (w.prefixMask T m).types, ∃ v ∈ (w.prefixMask T m).types,
    (w.1 u).1 = i ∧ (w.1 v).1 = j ∧ e.val = Sym2.mk u v

def oldQueryAt (m : ℕ) (i j : Level k) : Option (Query n) :=
  (w.freshQuery T m).filter (fun e => decide (w.OldEndpoints T m i j e))

theorem oldQueryAt_eq_some_iff {m : ℕ} {i j : Level k} {e : Query n} :
    w.oldQueryAt T m i j = some e ↔
      w.freshQuery T m = some e ∧ w.OldEndpoints T m i j e := by
  cases he : w.freshQuery T m with
  | none => simp [oldQueryAt, he]
  | some q =>
    by_cases hqe : q = e
    · subst q
      simp [oldQueryAt, he]
    · simp [oldQueryAt, he, hqe]

theorem oldEndpoints_iff_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) (i j : Level k) (e : Query n) :
    x.OldEndpoints T m i j e ↔ w.OldEndpoints T m i j e := by
  simp only [OldEndpoints, w.prefixMask_eq_of_matches T h]
  exact exists_congr fun u => and_congr_right fun hu => exists_congr fun v =>
    and_congr_right fun hv => by rw [h.1 u hu, h.1 v hv]

theorem oldQueryAt_eq_of_prefixMatches {x : World n k} {m : ℕ}
    (h : (w.prefixMask T m).Matches w x) (i j : Level k) :
    x.oldQueryAt T m i j = w.oldQueryAt T m i j := by
  simp only [oldQueryAt, w.freshQuery_eq_of_prefixMatches T h,
    w.oldEndpoints_iff_of_prefixMatches T h]

private theorem not_mem_take_of_nodup_getElem? {β : Type*} {L : List β} (hn : L.Nodup)
    {m : ℕ} {a : β} (ha : L[m]? = some a) : a ∉ L.take m := by
  induction L generalizing m with
  | nil => simp at ha
  | cons b L ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.getElem?_cons_succ] at ha
      simp only [List.take_succ_cons, List.mem_cons]
      rintro (rfl | hm)
      · exact (List.nodup_cons.mp hn).1 (List.mem_of_getElem? ha)
      · exact ih (List.nodup_cons.mp hn).2 ha hm

theorem freshQuery_eq_nextQuery_of_nodup
    (hT : ((T.transcript w.graph).map Prod.fst).Nodup) (m : ℕ) :
    w.freshQuery T m = w.nextQuery T m := by
  cases he : w.nextQuery T m with
  | none => simp [freshQuery, he]
  | some e =>
    have hget : ((T.transcript w.graph).map Prod.fst)[m]? = some e := by
      rw [List.getElem?_map, ← T.eval_queryPrefix]
      exact he
    have hnot : e ∉ (w.prefixMask T m).hits := by
      change e ∉ (((T.queryPrefix m).transcript w.graph).map Prod.fst).toFinset
      rw [List.mem_toFinset, T.transcript_queryPrefix, List.map_take]
      exact not_mem_take_of_nodup_getElem? hT hget
    simp [freshQuery, he, hnot]

theorem oldQueryAt_eq_some_iff_of_nodup
    (hT : ((T.transcript w.graph).map Prod.fst).Nodup) {m : ℕ} {i j : Level k} {e : Query n} :
    w.oldQueryAt T m i j = some e ↔ w.nextQuery T m = some e ∧ w.OldEndpoints T m i j e := by
  rw [oldQueryAt_eq_some_iff, w.freshQuery_eq_nextQuery_of_nodup T hT]

def oldQueryCount (q : ℕ) (i j : Level k) : ℕ :=
  ∑ m ∈ Finset.range q, if (w.oldQueryAt T m i j).isSome then 1 else 0

def oldHitCount (q : ℕ) (i j : Level k) : ℕ :=
  ∑ m ∈ Finset.range q, if selectedHit (fun x => x.oldQueryAt T m i j) w then 1 else 0

private theorem crossEdges_card_le {V : Type*} (s t : Finset V) :
    (crossEdges s t).card ≤ s.card * t.card := by
  unfold crossEdges
  exact Finset.card_image_le.trans_eq (Finset.card_product s t)

/-- Each distinct old-endpoint query injects into a pair of final touched vertices. -/
theorem oldQueryCount_le (q : ℕ) (i j : Level k) :
    w.oldQueryCount T q i j ≤ w.touchedCount T i * w.touchedCount T j := by
  let S := (Finset.range q).filter fun m => (w.oldQueryAt T m i j).isSome
  let E := crossEdges (w.touchedLevel T i) (w.touchedLevel T j)
  let f (m : ℕ) := (w.oldQueryAt T m i j).map (fun e => e.val)
  have hsome (m : ℕ) (hm : m ∈ S) : ∃ e, w.oldQueryAt T m i j = some e := by
    cases he : w.oldQueryAt T m i j with
    | none => simp [S, he] at hm
    | some e => exact ⟨e, rfl⟩
  have hmap : Set.MapsTo f (S : Set ℕ) ((E.image Option.some : Finset (Option (Sym2 (Vertex n)))) :
      Set (Option (Sym2 (Vertex n)))) := by
    intro m hm
    obtain ⟨e, he⟩ := hsome m hm
    obtain ⟨u, hu, v, hv, hi, hj, heq⟩ := (w.oldQueryAt_eq_some_iff T).mp he |>.2
    have hs : e.val ∈ E := by
      simp only [E, crossEdges, Finset.mem_image, Finset.mem_product]
      exact ⟨(u, v), ⟨(w.mem_touchedLevel T i u).mpr ⟨w.prefixMask_types_subset T m hu, hi⟩,
        (w.mem_touchedLevel T j v).mpr ⟨w.prefixMask_types_subset T m hv, hj⟩⟩, heq.symm⟩
    simpa [f, he] using (Finset.mem_image_of_mem Option.some hs)
  have hno {m m' : ℕ} {e : Query n} (hlt : m < m')
      (hm : w.oldQueryAt T m i j = some e) (hm' : w.oldQueryAt T m' i j = some e) : False :=
    w.freshQuery_not_mem T ((w.oldQueryAt_eq_some_iff T).mp hm').1
      (w.prefixMask_hits_mono T (Nat.succ_le_of_lt hlt)
        (w.freshQuery_mem_succ T ((w.oldQueryAt_eq_some_iff T).mp hm).1))
  have hinj : (S : Set ℕ).InjOn f := by
    intro m hm m' hm' h
    obtain ⟨e, he⟩ := hsome m hm
    obtain ⟨e', he'⟩ := hsome m' hm'
    have heq : e = e' := Subtype.ext (Option.some.inj (by simpa [f, he, he'] using h))
    subst e'
    rcases lt_trichotomy m m' with hl | rfl | hg
    · exact (hno hl he he').elim
    · rfl
    · exact (hno hg he' he).elim
  calc
    _ = S.card := by simp [oldQueryCount, S]
    _ ≤ (E.image Option.some).card := Finset.card_le_card_of_injOn f hmap hinj
    _ = E.card := Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)
    _ ≤ _ := crossEdges_card_le _ _

end World

namespace BlockParameters

variable (B : BlockParameters k) (T : Tree n α)

private theorem worldLaw_expect_oldHit_at_eq (m : ℕ) (i j : Level k) :
    B.worldLaw.expect (indicator (selectedHit (fun w : World n k => w.oldQueryAt T m i j))) =
      B.p * B.worldLaw.expect (indicator (fun w : World n k => (w.oldQueryAt T m i j).isSome)) := by
  let P := B.worldLaw (n := n)
  let S := fun w : World n k => w.oldQueryAt T m i j
  rw [← P.expect_mul]
  refine P.expect_eq_of_cylinder_eq (fun w x => (w.prefixMask T m).Matches w x)
    (World.prefixMatches_equivalence T m) _ _ fun w => ?_
  let C := (w.prefixMask T m).Matches w
  have hst (x : World n k) (hx : C x) : S x = S w := w.oldQueryAt_eq_of_prefixMatches T hx i j
  have hfr (e : Query n) (he : S w = some e) : e ∉ (w.prefixMask T m).hits :=
    w.freshQuery_not_mem T ((w.oldQueryAt_eq_some_iff T).mp he).1
  rw [B.cylinderExpect_selectedHit _ _ S hst hfr, P.cylinderExpect_mul]
  have he : P.cylinderExpect C (indicator (fun x => (S x).isSome)) =
      P.cylinderExpect C (fun _ => if (S w).isSome then 1 else 0) :=
    P.cylinderExpect_congr (fun x hx => by simp [indicator, hst x hx])
  rw [he, P.cylinderExpect_const]
  cases S w <;> simp [P, C]

/-- Exact compensator identity for the count of distinct old-endpoint hits. -/
theorem worldLaw_expect_oldHitCount_eq (q : ℕ) (i j : Level k) :
    B.worldLaw.expect (fun w : World n k => (w.oldHitCount T q i j : ℝ)) =
      B.p * B.worldLaw.expect (fun w : World n k => (w.oldQueryCount T q i j : ℝ)) := by
  let P := B.worldLaw (n := n)
  have hH : (fun w : World n k => (w.oldHitCount T q i j : ℝ)) =
      fun w => ∑ m ∈ Finset.range q, indicator (selectedHit (fun x => x.oldQueryAt T m i j)) w := by
    funext w
    simp only [World.oldHitCount, Nat.cast_sum, indicator, apply_ite, Nat.cast_zero, Nat.cast_one]
  have hQ : (fun w : World n k => (w.oldQueryCount T q i j : ℝ)) =
      fun w => ∑ m ∈ Finset.range q, indicator (fun x => (x.oldQueryAt T m i j).isSome) w := by
    funext w
    rw [World.oldQueryCount, Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ => by
      by_cases h : (w.oldQueryAt T m i j).isSome <;> simp [indicator, h]
  have hsum (X : ℕ → World n k → ℝ) :
      B.worldLaw.expect (fun w => ∑ m ∈ Finset.range q, X m w) =
        ∑ m ∈ Finset.range q, B.worldLaw.expect (X m) := expect_sum P.mass (Finset.range q) X
  simp only [hH, hQ, hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => B.worldLaw_expect_oldHit_at_eq T m i j)

/-- The old-hit expectation is at most `p E[Nᵢ Nⱼ]` for the final touched counts. -/
theorem worldLaw_expect_oldHitCount_le (q : ℕ) (i j : Level k) :
    B.worldLaw.expect (fun w : World n k => (w.oldHitCount T q i j : ℝ)) ≤
      B.p * B.worldLaw.expect
        (fun w : World n k => (w.touchedCount T i : ℝ) * (w.touchedCount T j : ℝ)) := by
  rw [B.worldLaw_expect_oldHitCount_eq T]
  exact mul_le_mul_of_nonneg_left (B.worldLaw.expect_mono (fun w => by
    exact_mod_cast w.oldQueryCount_le T q i j)) B.p_nonneg

end BlockParameters
end
end GreedyMIS
