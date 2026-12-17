module

public import GreedyMIS.Statement
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Basic properties of the adjacency-matrix model and of the greedy scan, whose definitions are in
`GreedyMIS.Statement`. -/

open scoped Sym2

@[expose] public section

namespace GreedyMIS

theorem scanFrom_properties {n : ℕ} (G : Graph n) (xs : List (Vertex n))
    (I : Finset (Vertex n)) (hI : G.simple.IsIndepSet (I : Set (Vertex n))) :
    I ⊆ scanFrom G I xs ∧ G.simple.IsIndepSet (scanFrom G I xs : Set (Vertex n)) ∧
      ∀ v ∈ xs, v ∈ scanFrom G I xs ∨ ∃ u ∈ scanFrom G I xs, G.simple.Adj u v := by
  induction xs generalizing I with
  | nil => simp [scanFrom, hI]
  | cons v xs ih =>
    classical
    rw [scanFrom]
    split_ifs with h
    · have hJ : G.simple.IsIndepSet (↑(insert v I) : Set (Vertex n)) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact G.simple.irrefl
        · exact fun hAdj => h b hb hAdj.symm
        · exact h a ha
        · exact hI ha hb hab
      obtain ⟨hsub, hInd, hdom⟩ := ih (insert v I) hJ
      refine ⟨fun _ hu => hsub (Finset.mem_insert_of_mem hu), hInd, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl (hsub (Finset.mem_insert_self _ _))
      · exact hdom u hu
    · obtain ⟨hsub, hInd, hdom⟩ := ih I hI
      push Not at h
      refine ⟨hsub, hInd, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨w, hw, hwv⟩ := h
        exact Or.inr ⟨w, hsub hw, hwv⟩
      · exact hdom u hu

theorem greedyCount_le {n : ℕ} (G : Graph n) (π : Order n) : greedyCount G π ≤ n := by
  simpa [greedyCount] using Finset.card_le_univ (greedySet G π)

theorem greedySet_isMIS {n : ℕ} (G : Graph n) (π : Order n) : IsMIS G (greedySet G π) := by
  have hEmpty : G.simple.IsIndepSet ((∅ : Finset (Vertex n)) : Set (Vertex n)) := by
    simp [SimpleGraph.isIndepSet_iff]
  obtain ⟨_, hInd, hdom⟩ := scanFrom_properties G (List.ofFn π) ∅ hEmpty
  refine ⟨hInd, ?_⟩
  intro S hS hsub v hv
  rcases hdom v (List.mem_ofFn.mpr (π.surjective v)) with hi | ⟨u, hu, huv⟩
  · exact hi
  · exact (hS (hsub hu) hv huv.ne huv).elim

theorem IsMIS.dominates {n : ℕ} {G : Graph n} {I : Finset (Vertex n)} (hI : IsMIS G I)
    (v : Vertex n) : v ∈ I ∨ ∃ u ∈ I, G.simple.Adj u v := by
  classical
  by_contra hv
  push Not at hv
  have hInd : G.simple.IsIndepSet (insert v (I : Set (Vertex n))) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.simple.irrefl
    · exact fun hadj => hv.2 b hb hadj.symm
    · exact hv.2 a ha
    · exact hI.1 ha hb hab
  exact hv.1 (hI.2 hInd (Set.subset_insert v _) (Set.mem_insert _ _))

theorem IsMIS.card_mul_degree_bound {n : ℕ} {G : Graph n} {I : Finset (Vertex n)}
    (hI : IsMIS G I) (D : ℝ) (hD : ∀ v, (G.simple.degree v : ℝ) ≤ D) :
    (n : ℝ) ≤ I.card * (D + 1) := by
  classical
  let closed (u : Vertex n) := insert u (G.simple.neighborFinset u)
  have hc : (Finset.univ : Finset (Vertex n)) ⊆ I.biUnion closed := by
    intro v _
    rcases IsMIS.dominates hI v with hv | ⟨u, hu, huv⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_insert_of_mem ((G.simple.mem_neighborFinset u v).mpr huv)⟩
  have hcard : n ≤ ∑ u ∈ I, (closed u).card := by
    simpa using (Finset.card_le_card hc).trans Finset.card_biUnion_le
  calc
    (n : ℝ) ≤ ∑ u ∈ I, ((closed u).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _u ∈ I, (D + 1) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hu := Finset.card_insert_le u (G.simple.neighborFinset u)
      rw [G.simple.card_neighborFinset_eq_degree] at hu
      exact (by exact_mod_cast hu : ((closed u).card : ℝ) ≤ (G.simple.degree u : ℝ) + 1).trans
        (add_le_add_left (hD u) 1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def fallback (n : ℕ) : Output n := ⟨Equiv.refl _, 0⟩

namespace Tree

variable {n : ℕ} {α β : Type*}

def depth : Tree n α → ℕ
  | stop _ => 0
  | ask _ next => max (depth (next false)) (depth (next true)) + 1

def transcript (G : Graph n) : Tree n α → List (Query n × Bool)
  | stop _ => []
  | ask e next => (e, G e) :: transcript G (next (G e))

def map (f : α → β) : Tree n α → Tree n β
  | stop out => stop (f out)
  | ask e next => ask e fun b => map f (next b)

def truncate (default : α) : ℕ → Tree n α → Tree n α
  | _, stop out => stop out
  | 0, ask _ _ => stop default
  | q + 1, ask e next => ask e fun b => truncate default q (next b)

@[simp] theorem eval_map (f : α → β) (G : Graph n) (T : Tree n α) :
    eval G (map f T) = f (eval G T) := by
  induction T with
  | stop => rfl
  | ask e next ih => exact ih (G e)

@[simp] theorem depth_map (f : α → β) (T : Tree n α) :
    depth (map f T) = depth T := by
  induction T with
  | stop => rfl
  | ask e next ih => simp [map, depth, ih]

theorem cost_le_depth (G : Graph n) (T : Tree n α) : cost G T ≤ depth T := by
  induction T with
  | stop => rfl
  | ask e next ih =>
    simp only [cost, depth, Nat.add_le_add_iff_right]
    cases h : G e
    · exact (ih false).trans (le_max_left _ _)
    · exact (ih true).trans (le_max_right _ _)

theorem eval_eq_of_transcript_eq (T : Tree n α) {G G' : Graph n}
    (h : T.transcript G = T.transcript G') : T.eval G = T.eval G' := by
  induction T with
  | stop => rfl
  | ask e next ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at h
    simp only [eval]
    have he := h.1
    rw [← he] at h ⊢
    exact ih _ h.2

theorem transcript_eq_iff (T : Tree n α) (G G' : Graph n) :
    T.transcript G' = T.transcript G ↔
      ∀ e b, (e, b) ∈ T.transcript G → G' e = b := by
  induction T with
  | stop => simp [transcript]
  | ask e next ih =>
    constructor
    · intro he q b hb
      simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at he
      have h := he.1
      rw [h] at he
      rcases List.mem_cons.mp hb with heq | ht
      · rcases (Prod.mk.injEq ..).mp heq with ⟨rfl, rfl⟩
        exact h
      · exact (ih (G e)).mp he.2 q b ht
    · intro h
      have hbit := h e (G e) (List.mem_cons_self ..)
      simp only [transcript, hbit, List.cons.injEq, true_and]
      exact (ih (G e)).mpr fun q b hm => h q b (List.mem_cons_of_mem _ hm)

theorem transcript_length_eq_cost (T : Tree n α) (G : Graph n) :
    (T.transcript G).length = T.cost G := by
  induction T with
  | stop => rfl
  | ask e next ih => simp [transcript, cost, ih]

def withoutRepeats : Tree n α → List (Query n × Bool) → Tree n α
  | stop out, _ => stop out
  | ask e next, cache =>
    match List.lookup e cache with
    | some b => withoutRepeats (next b) cache
    | none => ask e fun b => withoutRepeats (next b) ((e, b) :: cache)

theorem eval_withoutRepeats (T : Tree n α) (G : Graph n) (cache : List (Query n × Bool))
    (sound : ∀ e b, (e, b) ∈ cache → G e = b) :
    (T.withoutRepeats cache).eval G = T.eval G := by
  induction T generalizing cache with
  | stop => rfl
  | ask e next ih =>
    rw [withoutRepeats, eval]
    split
    · rename_i b hb
      obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp hb
      have hb' := sound e b (List.mem_append_right _ (List.mem_cons_self ..))
      rw [hb']
      exact ih b _ sound
    · apply ih
      intro q b hb
      rcases List.mem_cons.mp hb with heq | hm
      · cases heq
        rfl
      · exact sound q b hm

theorem depth_withoutRepeats_le (T : Tree n α) (cache : List (Query n × Bool)) :
    (T.withoutRepeats cache).depth ≤ T.depth := by
  induction T generalizing cache with
  | stop => rfl
  | ask e next ih =>
    rw [withoutRepeats, depth]
    split
    · rename_i b _
      cases b
      · exact ((ih false _).trans (le_max_left _ _)).trans (Nat.le_succ _)
      · exact ((ih true _).trans (le_max_right _ _)).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (max_le_max (ih false _) (ih true _))

theorem withoutRepeats_nodup_disjoint (T : Tree n α) (G : Graph n)
    (cache : List (Query n × Bool)) :
    let queries := ((T.withoutRepeats cache).transcript G).map Prod.fst
    queries.Nodup ∧ List.Disjoint queries (cache.map Prod.fst) := by
  induction T generalizing cache with
  | stop => simp [withoutRepeats, transcript, List.Disjoint]
  | ask e next ih =>
    dsimp only
    rw [withoutRepeats]
    split
    · exact ih _ _
    · rename_i h
      obtain ⟨hn, hd⟩ := ih (G e) ((e, G e) :: cache)
      simp only [transcript, List.map_cons, List.nodup_cons]
      refine ⟨⟨fun hm => hd hm (List.mem_cons_self ..), hn⟩, ?_⟩
      intro q hq hmem
      rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
        have hne := List.lookup_eq_none_iff.mp h p hp
        rw [heq] at hne
        simp at hne
      · exact hd hq' (List.mem_cons_of_mem _ hmem)

theorem depth_truncate_le (T : Tree n α) (default : α) (q : ℕ) :
    (T.truncate default q).depth ≤ q := by
  induction T generalizing q with
  | stop => simp [truncate, depth]
  | ask e next ih =>
    cases q with
    | zero => rfl
    | succ q => exact Nat.succ_le_succ (max_le (ih false q) (ih true q))

theorem eval_truncate_of_cost_le (T : Tree n α) (default : α) (G : Graph n) (q : ℕ)
    (h : T.cost G ≤ q) : (T.truncate default q).eval G = T.eval G := by
  induction T generalizing q with
  | stop => simp [truncate]
  | ask e next ih =>
    cases q with
    | zero => simp [cost] at h
    | succ q => exact ih (G e) q (Nat.le_of_succ_le_succ h)

theorem eval_truncate_of_lt_cost (T : Tree n α) (default : α) (G : Graph n) (q : ℕ)
    (h : q < T.cost G) : (T.truncate default q).eval G = default := by
  induction T generalizing q with
  | stop => simp [cost] at h
  | ask e next ih =>
    cases q with
    | zero => rfl
    | succ q => exact ih (G e) q (Nat.lt_of_succ_lt_succ h)

theorem eval_truncate (T : Tree n α) (default : α) (G : Graph n) (q : ℕ) :
    (T.truncate default q).eval G = if T.cost G ≤ q then T.eval G else default := by
  split_ifs with h
  · exact eval_truncate_of_cost_le _ _ _ _ h
  · exact eval_truncate_of_lt_cost _ _ _ _ (lt_of_not_ge h)

end Tree

end GreedyMIS
