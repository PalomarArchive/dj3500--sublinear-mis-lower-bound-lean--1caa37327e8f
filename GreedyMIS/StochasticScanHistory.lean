module

public import GreedyMIS.Exposure
public import GreedyMIS.ConcentrationGraph

/-! The adaptive query cylinder enlarged by the entire scanned prefix. -/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators Sym2
open Classical

noncomputable section

variable {n k : ℕ} {α : Type*}

theorem scanFrom_append (G : Graph n) (I : Finset (Vertex n)) (xs ys : List (Vertex n)) :
    scanFrom G I (xs ++ ys) = scanFrom G (scanFrom G I xs) ys := by
  induction xs generalizing I with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.cons_append, scanFrom]
    split <;> apply ih

/-- Positions read up to, but not including, position `t`. -/
def scanVertices (π : Order n) (t : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter fun v => (π.symm v).val < t

@[simp] theorem mem_scanVertices {π : Order n} {t : ℕ} {v : Vertex n} :
    v ∈ scanVertices π t ↔ (π.symm v).val < t := by simp [scanVertices]

@[simp] theorem scanVertices_zero (π : Order n) : scanVertices π 0 = ∅ := by
  ext v
  simp

theorem scanVertices_mono (π : Order n) : Monotone (scanVertices π) :=
  fun _ _ hab _ hv => mem_scanVertices.mpr ((mem_scanVertices.mp hv).trans_le hab)

theorem mem_scanVertices_of_mem_take (π : Order n) {t : ℕ} {v : Vertex n}
    (hv : v ∈ (List.ofFn π).take t) : v ∈ scanVertices π t := by
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv
  rw [List.getElem_take, List.getElem_ofFn] at hjv
  subst v
  have hj' : j < t := by
    rw [List.length_take] at hj
    omega
  simpa using hj'

/-- Actual greedy acceptances at a prefix of a fixed order. -/
def greedyPrefix (G : Graph n) (π : Order n) (t : ℕ) : Finset (Vertex n) :=
  scanFrom G ∅ ((List.ofFn π).take t)

@[simp] theorem greedyPrefix_zero (G : Graph n) (π : Order n) : greedyPrefix G π 0 = ∅ := rfl

@[simp] theorem greedyPrefix_end (G : Graph n) (π : Order n) :
    greedyPrefix G π n = greedySet G π := by
  rw [greedyPrefix, greedySet, List.take_of_length_le (by simp)]

private theorem scanFrom_subset (G : Graph n) (s : Finset (Vertex n)) (xs : List (Vertex n))
    (I : Finset (Vertex n)) (hI : I ⊆ s) (hxs : ∀ v ∈ xs, v ∈ s) :
    scanFrom G I xs ⊆ s := by
  induction xs generalizing I with
  | nil => exact hI
  | cons v xs ih =>
    rw [scanFrom]
    split
    · exact ih _ (Finset.insert_subset_iff.mpr ⟨hxs _ (by simp), hI⟩)
        (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
    · exact ih _ hI (fun u hu => hxs u (List.mem_cons_of_mem _ hu))

theorem greedyPrefix_subset (G : Graph n) (π : Order n) (t : ℕ) :
    greedyPrefix G π t ⊆ scanVertices π t :=
  scanFrom_subset G _ _ _ (Finset.empty_subset _) fun _ => mem_scanVertices_of_mem_take π

theorem greedyPrefix_indep (G : Graph n) (π : Order n) (t : ℕ) :
    G.simple.IsIndepSet (greedyPrefix G π t : Set (Vertex n)) :=
  (scanFrom_properties G _ _ (by simp)).2.1

def unblocked (G : Graph n) (I : Finset (Vertex n)) (v : Vertex n) : Prop :=
  ∀ u ∈ I, ¬ G.simple.Adj u v

theorem greedyPrefix_succ (G : Graph n) (π : Order n) (t : ℕ) :
    greedyPrefix G π (t + 1) =
      if ht : t < n then
        if unblocked G (greedyPrefix G π t) (π ⟨t, ht⟩) then
          insert (π ⟨t, ht⟩) (greedyPrefix G π t)
        else greedyPrefix G π t
      else greedyPrefix G π t := by
  by_cases ht : t < n
  · have htl : t < (List.ofFn π).length := by simpa
    rw [dite_eq_left ht]
    conv_lhs =>
      rw [greedyPrefix, List.take_succ_eq_append_getElem htl, List.getElem_ofFn, scanFrom_append,
        scanFrom]
    split
    · rename_i h
      rw [ite_eq_left (show unblocked G (greedyPrefix G π t) (π ⟨t, ht⟩) from h)]
      rfl
    · rename_i h
      rw [ite_eq_right (show ¬ unblocked G (greedyPrefix G π t) (π ⟨t, ht⟩) from h)]
      rfl
  · rw [dite_eq_right ht]
    have h₁ : (List.ofFn π).length ≤ t := by simpa using Nat.le_of_not_gt ht
    have h₂ : (List.ofFn π).length ≤ t + 1 := h₁.trans (Nat.le_succ t)
    rw [greedyPrefix, greedyPrefix, List.take_of_length_le h₁, List.take_of_length_le h₂]

theorem greedyPrefix_mono (G : Graph n) (π : Order n) : Monotone (greedyPrefix G π) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [greedyPrefix_succ]
  split
  · split
    · exact Finset.subset_insert _ _
    · rfl
  · rfl

/-- Agreement on pairs internal to the scanned prefix suffices to determine
the acceptances, without any information about its future neighbors. -/
theorem greedyPrefix_eq_of_adj_eq (G G' : Graph n) (π : Order n) {t : ℕ}
    (h : ∀ u ∈ scanVertices π t, ∀ v ∈ scanVertices π t,
      G.simple.Adj u v ↔ G'.simple.Adj u v) :
    greedyPrefix G π t = greedyPrefix G' π t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [greedyPrefix_succ, greedyPrefix_succ]
    have hpre := ih fun u hu v hv => h u (scanVertices_mono π (Nat.le_succ _) hu) v
      (scanVertices_mono π (Nat.le_succ _) hv)
    by_cases ht : t < n
    · rw [dite_eq_left ht, dite_eq_left ht, hpre]
      have hV : π ⟨t, ht⟩ ∈ scanVertices π (t + 1) := by simp
      have hu (v : Vertex n) (hv : v ∈ greedyPrefix G' π t) :
          v ∈ scanVertices π (t + 1) :=
        scanVertices_mono π (Nat.le_succ _) (greedyPrefix_subset G' π t hv)
      have he : unblocked G (greedyPrefix G' π t) (π ⟨t, ht⟩) ↔
          unblocked G' (greedyPrefix G' π t) (π ⟨t, ht⟩) :=
        ⟨fun hG v hv hAdj => hG v hv ((h v (hu v hv) _ hV).mpr hAdj),
         fun hG v hv hAdj => hG v hv ((h v (hu v hv) _ hV).mp hAdj)⟩
      simp only [he]
    · rw [dite_eq_right ht, dite_eq_right ht, hpre]

def scanPairs (π : Order n) (t : ℕ) : Finset (Query n) :=
  Finset.univ.filter fun e => ∀ v ∈ e.val, v ∈ scanVertices π t

@[simp] theorem mem_scanPairs {π : Order n} {t : ℕ} {e : Query n} :
    e ∈ scanPairs π t ↔ ∀ v ∈ e.val, v ∈ scanVertices π t := by simp [scanPairs]

@[simp] theorem scanPairs_zero (π : Order n) : scanPairs π 0 = ∅ := by
  ext e
  constructor
  · intro hm
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      have h := mem_scanPairs.mp hm u (by simp)
      simp at h
  · simp

theorem scanPairs_mono (π : Order n) : Monotone (scanPairs π) :=
  fun _ _ hab _ he => mem_scanPairs.mpr fun _ hv =>
    scanVertices_mono π hab (mem_scanPairs.mp he _ hv)

@[simp] theorem endpoints_pair {u v a : Vertex n} (hne : u ≠ v) :
    a ∈ (pair u v hne).val ↔ a = u ∨ a = v := Sym2.mem_iff

namespace World

variable (T : Tree n α) (order : α → Order n)

def scanOrder (w : World n k) : Order n := order (T.eval w.graph)

def scanAccepted (w : World n k) (t : ℕ) : Finset (Vertex n) :=
  greedyPrefix w.graph (scanOrder T order w) t

def scanCounts (w : World n k) (i : Level k) : ℕ → Bool → ℕ :=
  fun t u => typeCount w.1 (scanAccepted T order w t) (i, u)

@[simp] theorem scanCounts_zero (w : World n k) (i : Level k) (u : Bool) :
    scanCounts T order w i 0 u = 0 := by
  simp [scanCounts, scanAccepted, typeCount, typeSlice]

theorem scanCounts_mono (w : World n k) (i : Level k) (u : Bool) :
    Monotone fun t => scanCounts T order w i t u :=
  fun _ _ hab => Finset.card_le_card (Finset.filter_subset_filter _
    (greedyPrefix_mono w.graph (scanOrder T order w) hab))

def scanKindAt (w : World n k) (t : ℕ) : Kind k :=
  if ht : t < n then w.1 (scanOrder T order w ⟨t, ht⟩) else (0, false)

def scanAcceptEvent (w : World n k) (t : ℕ) (τ : Kind k) : Prop :=
  if ht : t < n then unblocked w.graph (scanAccepted T order w t)
    (scanOrder T order w ⟨t, ht⟩) ∧ scanKindAt T order w t = τ else False

theorem scanCounts_succ (w : World n k) (i : Level k) (t : ℕ) (u : Bool) :
    scanCounts T order w i (t + 1) u = scanCounts T order w i t u +
      if scanAcceptEvent T order w t (i, u) then 1 else 0 := by
  have hs : scanAccepted T order w (t + 1) =
      if ht : t < n then
        if unblocked w.graph (scanAccepted T order w t) (scanOrder T order w ⟨t, ht⟩) then
          insert (scanOrder T order w ⟨t, ht⟩) (scanAccepted T order w t)
        else scanAccepted T order w t
      else scanAccepted T order w t :=
    greedyPrefix_succ _ _ _
  by_cases ht : t < n
  · rw [dite_eq_left ht] at hs
    by_cases h : unblocked w.graph (scanAccepted T order w t) (scanOrder T order w ⟨t, ht⟩)
    · have hnot : scanOrder T order w ⟨t, ht⟩ ∉ scanAccepted T order w t := by
        intro hx
        have := greedyPrefix_subset _ _ _ hx
        simp at this
      rw [ite_eq_left h] at hs
      by_cases he : w.1 (scanOrder T order w ⟨t, ht⟩) = (i, u)
      · simp [scanCounts, hs, typeCount, typeSlice, Finset.filter_insert, scanAcceptEvent,
          scanKindAt, ht, h, he, hnot]
      · simp [scanCounts, hs, typeCount, typeSlice, Finset.filter_insert, scanAcceptEvent,
          scanKindAt, ht, h, he]
    · simp [scanCounts, hs, scanAcceptEvent, ht, h]
  · simp [scanCounts, hs, scanAcceptEvent, ht]

/-- The observed query history plus type and two-stage edge data internal
to the prefix. Raw bits suffice and avoid conditioning on a disjunction. -/
def scanMask (w : World n k) (t : ℕ) : ExposureMask n where
  types := (w.queryMask T).types ∪ scanVertices (scanOrder T order w) t
  hits := (w.queryMask T).hits ∪ scanPairs (scanOrder T order w) t
  kept := (w.queryMask T).kept ∪ scanPairs (scanOrder T order w) t
  keptTypes e he v hv := by
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.mem_union_left _ ((w.queryMask T).keptTypes e he v hv)
    · exact Finset.mem_union_right _ (mem_scanPairs.mp he v hv)

@[simp] theorem scanMask_zero (w : World n k) : scanMask T order w 0 = w.queryMask T := by
  simp only [scanMask, scanVertices_zero, scanPairs_zero, Finset.union_empty]

theorem scanMask_matches_queryMask {w x : World n k} {t : ℕ}
    (h : (scanMask T order w t).Matches w x) : (w.queryMask T).Matches w x :=
  ⟨fun v hv => h.1 v (Finset.mem_union_left _ hv),
   fun e he => h.2.1 e (Finset.mem_union_left _ he),
   fun e he => h.2.2 e (Finset.mem_union_left _ he)⟩

theorem queryMask_eq_of_matches {w x : World n k} (h : (w.queryMask T).Matches w x) :
    x.queryMask T = w.queryMask T := by
  have hh := (w.matches_queryMask_iff x T).mp h
  have hq : x.queried T = w.queried T := by simp only [queried, hh.1]
  have ht : (x.queryMask T).types = (w.queryMask T).types := by
    change (Finset.univ.filter fun v => ∃ e ∈ x.queried T, x.2.1 e = true ∧ v ∈ e.val) = _
    apply Finset.filter_congr
    intro v _
    rw [hq]
    exact exists_congr fun e => and_congr_right fun he => by rw [hh.2.1 e he]
  have hk : (x.queryMask T).kept = (w.queryMask T).kept := by
    change ((x.queried T).filter fun e => x.2.1 e = true) = _
    rw [hq]
    exact Finset.filter_congr fun e he => by rw [hh.2.1 e he]
  cases hX : x.queryMask T
  cases hW : w.queryMask T
  simp only [hX, hW] at ht hk
  have hH : (x.queryMask T).hits = (w.queryMask T).hits := hq
  simp only [hX, hW] at hH
  cases ht
  cases hk
  cases hH
  rfl

theorem scanOrder_eq_of_matches {w x : World n k} {t : ℕ}
    (h : (scanMask T order w t).Matches w x) : scanOrder T order x = scanOrder T order w :=
  congrArg order ((T.eval_eq_of_transcript_eq
    ((w.matches_queryMask_iff x T).mp (scanMask_matches_queryMask T order h)).1))

theorem scanMask_eq_of_matches {w x : World n k} {t : ℕ}
    (h : (scanMask T order w t).Matches w x) : scanMask T order x t = scanMask T order w t := by
  unfold scanMask
  simp only [queryMask_eq_of_matches T (scanMask_matches_queryMask T order h),
    scanOrder_eq_of_matches T order h]

theorem scanMask_matches_mono {w x : World n k} {s t : ℕ} (hst : s ≤ t)
    (h : (scanMask T order w t).Matches w x) : (scanMask T order w s).Matches w x :=
  ⟨fun v hv => h.1 v (Finset.union_subset_union_right
      (scanVertices_mono (scanOrder T order w) hst) hv),
   fun e he => h.2.1 e (Finset.union_subset_union_right
      (scanPairs_mono (scanOrder T order w) hst) he),
   fun e he => h.2.2 e (Finset.union_subset_union_right
      (scanPairs_mono (scanOrder T order w) hst) he)⟩

/-- A history is the cylinder of worlds consistent with these observations. -/
def scanHistory (t : ℕ) (w : World n k) : Set (World n k) :=
  {x | (scanMask T order w t).Matches w x}

@[simp] theorem scanHistory_eq_iff {t : ℕ} {w x : World n k} :
    scanHistory T order t x = scanHistory T order t w ↔ (scanMask T order w t).Matches w x := by
  constructor
  · intro h
    change x ∈ scanHistory T order t w
    rw [← h]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro h
    ext y
    change (scanMask T order x t).Matches x y ↔ (scanMask T order w t).Matches w y
    rw [scanMask_eq_of_matches T order h]
    constructor <;> intro hy
    · exact ⟨fun v hv => (hy.1 v hv).trans (h.1 v hv),
        fun e he => (hy.2.1 e he).trans (h.2.1 e he),
        fun e he => (hy.2.2 e he).trans (h.2.2 e he)⟩
    · exact ⟨fun v hv => (hy.1 v hv).trans (h.1 v hv).symm,
        fun e he => (hy.2.1 e he).trans (h.2.1 e he).symm,
        fun e he => (hy.2.2 e he).trans (h.2.2 e he).symm⟩

theorem scanHistory_mono {s t : ℕ} (hst : s ≤ t) {w x : World n k}
    (h : scanHistory T order t x = scanHistory T order t w) :
    scanHistory T order s x = scanHistory T order s w :=
  (scanHistory_eq_iff T order).mpr (scanMask_matches_mono T order hst
    ((scanHistory_eq_iff T order).mp h))

theorem scanAccepted_eq_of_matches {w x : World n k} {t : ℕ}
    (h : (scanMask T order w t).Matches w x) :
    scanAccepted T order x t = scanAccepted T order w t := by
  unfold scanAccepted
  rw [scanOrder_eq_of_matches T order h]
  apply greedyPrefix_eq_of_adj_eq
  intro u hu v hv
  change (∃ hne : u ≠ v, x.graph (pair u v hne) = true) ↔
    (∃ hne : u ≠ v, w.graph (pair u v hne) = true)
  apply exists_congr
  intro hne
  have he : pair u v hne ∈ scanPairs (scanOrder T order w) t :=
    mem_scanPairs.mpr fun a ha => by rcases (endpoints_pair hne).mp ha with rfl | rfl <;> assumption
  simp only [World.graph, h.2.1 _ (Finset.mem_union_right _ he),
    h.2.2 _ (Finset.mem_union_right _ he)]

theorem scanCounts_eq_of_matches {w x : World n k} {t : ℕ}
    (h : (scanMask T order w t).Matches w x) (i : Level k) (u : Bool) :
    scanCounts T order x i t u = scanCounts T order w i t u := by
  unfold scanCounts typeCount typeSlice
  rw [scanAccepted_eq_of_matches T order h]
  congr 1
  apply Finset.filter_congr
  intro v hv
  rw [h.1 v (Finset.mem_union_right _ (greedyPrefix_subset _ _ _ hv))]

end World
end
end GreedyMIS
