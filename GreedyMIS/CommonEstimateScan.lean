module

public import GreedyMIS.StochasticScanProbability

/-! Greedy on one hidden type, with fixed-type ER waiting-time estimates. -/

@[expose] public section

namespace GreedyMIS

open Classical Concentration
open scoped BigOperators Sym2

noncomputable section

variable {n k : ℕ}

def commonRestriction (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) : Graph n :=
  fun e => if ∀ v ∈ e.val, types v = τ then G e else false

theorem commonRestriction_adj (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n)
    (u v : Vertex n) : (commonRestriction types τ G).simple.Adj u v ↔
      types u = τ ∧ types v = τ ∧ G.simple.Adj u v := by
  have h (hne : u ≠ v) : (∀ a ∈ (pair u v hne).val, types a = τ) ↔ types u = τ ∧ types v = τ := by
    refine ⟨fun hw => ⟨hw u ((endpoints_pair hne).mpr (Or.inl rfl)),
      hw v ((endpoints_pair hne).mpr (Or.inr rfl))⟩, ?_⟩
    rintro ⟨hu, hv⟩ a ha
    rcases (endpoints_pair hne).mp ha with rfl | rfl <;> assumption
  constructor
  · rintro ⟨hne, he⟩
    rw [commonRestriction] at he
    split at he
    · rename_i hty
      exact ⟨((h hne).mp hty).1, ((h hne).mp hty).2, hne, he⟩
    · contradiction
  · rintro ⟨hu, hv, hne, he⟩
    exact ⟨hne, by rw [commonRestriction, ite_eq_left ((h hne).mpr ⟨hu, hv⟩), he]⟩

/-- In the restricted graph other types are isolated; dropping their
acceptances yields the scan of the indicated type alone, in label order. -/
def commonPrefixSet (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) (t : ℕ) :
    Finset (Vertex n) :=
  typeSlice types (greedyPrefix (commonRestriction types τ G) (Equiv.refl _) t) τ

def commonPrefixCount (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) (t : ℕ) : ℕ :=
  (commonPrefixSet types τ G t).card

@[simp] theorem commonPrefixCount_zero (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    commonPrefixCount types τ G 0 = 0 := by simp [commonPrefixCount, commonPrefixSet, typeSlice]

theorem commonPrefixCount_mono (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    Monotone (commonPrefixCount types τ G) :=
  fun _ _ hab => Finset.card_le_card (Finset.filter_subset_filter _ (greedyPrefix_mono _ _ hab))

theorem commonPrefixSet_before (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n)
    {t : ℕ} {u : Vertex n} (hu : u ∈ commonPrefixSet types τ G t) : u.val < t :=
  mem_scanVertices.mp (greedyPrefix_subset _ _ _ ((mem_typeSlice _ _ _ _).mp hu).1)

theorem commonPrefixSet_type (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n)
    {t : ℕ} {u : Vertex n} (hu : u ∈ commonPrefixSet types τ G t) : types u = τ :=
  ((mem_typeSlice _ _ _ _).mp hu).2

def commonArrives (types : Vertex n → Kind k) (τ : Kind k) (t : ℕ) : Prop :=
  ∃ h : t < n, types ⟨t, h⟩ = τ

def commonAccept (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) (t : ℕ) : Prop :=
  ∃ h : t < n, types ⟨t, h⟩ = τ ∧ unblocked G (commonPrefixSet types τ G t) ⟨t, h⟩

private theorem commonUnblocked_iff (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n)
    (t : ℕ) (v : Vertex n) (hv : types v = τ) :
    unblocked (commonRestriction types τ G)
        (greedyPrefix (commonRestriction types τ G) (Equiv.refl _) t) v ↔
      unblocked G (commonPrefixSet types τ G t) v := by
  constructor
  · intro h u hu ha
    obtain ⟨huI, huT⟩ := (mem_typeSlice _ _ _ _).mp hu
    exact h u huI ((commonRestriction_adj types τ G u v).mpr ⟨huT, hv, ha⟩)
  · intro h u hu ha
    obtain ⟨huT, _, ha'⟩ := (commonRestriction_adj types τ G u v).mp ha
    exact h u ((mem_typeSlice _ _ _ _).mpr ⟨hu, huT⟩) ha'

theorem commonPrefixCount_succ (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n)
    (t : ℕ) :
    commonPrefixCount types τ G (t + 1) = commonPrefixCount types τ G t +
      if commonAccept types τ G t then 1 else 0 := by
  let R := commonRestriction types τ G
  let I := greedyPrefix R (Equiv.refl _) t
  unfold commonPrefixCount commonPrefixSet
  rw [greedyPrefix_succ]
  by_cases ht : t < n
  · rw [dite_eq_left ht]
    let v : Vertex n := ⟨t, ht⟩
    have hn : v ∉ I := fun hv => (Nat.lt_irrefl t) (mem_scanVertices.mp (greedyPrefix_subset _ _ _ hv))
    have hacc : commonAccept types τ G t ↔ types v = τ ∧ unblocked R I v := by
      constructor
      · rintro ⟨_, hτ, h⟩
        exact ⟨hτ, (commonUnblocked_iff types τ G t v hτ).mpr h⟩
      · rintro ⟨hτ, h⟩
        exact ⟨ht, hτ, (commonUnblocked_iff types τ G t v hτ).mp h⟩
    change (typeSlice types (if unblocked R I v then insert v I else I) τ).card =
      (typeSlice types I τ).card + if commonAccept types τ G t then 1 else 0
    by_cases h : unblocked R I v
    · rw [ite_eq_left h]
      by_cases hτ : types v = τ <;> simp [hacc, hτ, h, typeSlice, Finset.filter_insert, hn]
    · simp [hacc, h]
  · have hnot : ¬ commonAccept types τ G t := fun ⟨h, _⟩ => ht h
    rw [dite_eq_right ht, ite_eq_right hnot, add_zero]

private def commonObserved (t : ℕ) (G : Graph n) : Graph n :=
  fun e => if e ∈ scanPairs (Equiv.refl _) t then G e else false

private theorem commonObserved_eq_iff {t : ℕ} {G H : Graph n} :
    commonObserved t H = commonObserved t G ↔ ∀ e ∈ scanPairs (Equiv.refl _) t, H e = G e := by
  constructor
  · intro h e he
    simpa [commonObserved, he] using congrFun h e
  · intro h
    funext e
    by_cases he : e ∈ scanPairs (Equiv.refl _) t
    · simp [commonObserved, he, h e he]
    · simp [commonObserved, he]

private theorem commonPrefixSet_eq_of_observed (types : Vertex n → Kind k) (τ : Kind k)
    {t : ℕ} {G H : Graph n} (h : commonObserved t H = commonObserved t G) :
    commonPrefixSet types τ H t = commonPrefixSet types τ G t := by
  unfold commonPrefixSet
  congr 1
  apply greedyPrefix_eq_of_adj_eq
  intro u hu v hv
  simp only [commonRestriction_adj, and_congr_right_iff]
  intro _ _
  change (∃ hne : u ≠ v, H (pair u v hne) = true) ↔ ∃ hne : u ≠ v, G (pair u v hne) = true
  apply exists_congr
  intro hne
  have he : pair u v hne ∈ scanPairs (Equiv.refl _) t := mem_scanPairs.mpr fun a ha => by
    rcases (endpoints_pair hne).mp ha with rfl | rfl <;> assumption
  rw [commonObserved_eq_iff.mp h _ he]

private theorem commonCount_observed (types : Vertex n → Kind k) (τ : Kind k) (t : ℕ)
    (G : Graph n) : commonPrefixCount types τ (commonObserved t G) t = commonPrefixCount types τ G t :=
  congrArg Finset.card (commonPrefixSet_eq_of_observed types τ (commonObserved_eq_iff.mpr
    (fun e he => by simp [commonObserved, he])))

namespace BlockParameters

variable (B : BlockParameters k) (types : Vertex n → Kind k) (τ : Kind k)

def commonRetain : ℝ := 1 - B.p * within B.L k τ.1

private theorem commonProb_absences (J S : Finset (Query n)) (h : Disjoint J S) (G : Graph n) :
    (B.fixedGraphLaw types).prob (fun H => (∀ e ∈ J, H e = G e) ∧ ∀ e ∈ S, H e = false) =
      (B.fixedGraphLaw types).prob (fun H => ∀ e ∈ J, H e = G e) *
        ∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h types e) := by
  let E (e : Query n) (x : Bool) : Prop := if e ∈ J then x = G e else x = false
  have hE (H : Graph n) :
      ((∀ e ∈ J, H e = G e) ∧ ∀ e ∈ S, H e = false) ↔ ∀ e ∈ J ∪ S, E e (H e) := by
    constructor
    · rintro ⟨hJ, hS⟩ e he
      rcases Finset.mem_union.mp he with he | he
      · simpa [E, he] using hJ e he
      · have he' : e ∉ J := fun hj => Finset.disjoint_left.mp h hj he
        simpa [E, he'] using hS e he
    · intro hJS
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · simpa [E, he] using hJS e (Finset.mem_union_left _ he)
      · have he' : e ∉ J := fun hj => Finset.disjoint_left.mp h hj he
        simpa [E, he'] using hJS e (Finset.mem_union_right _ he)
  rw [(B.fixedGraphLaw types).prob_congr hE, fixedGraphLaw, FiniteLaw.prob_pi_all_coords _ _ E,
    Finset.prod_union h, FiniteLaw.prob_pi_all_coords (B.finalEdgeLaw types) J (fun e b => b = G e)]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by simp [E, he]
  · apply Finset.prod_congr rfl
    intro e he
    have he' : e ∉ J := fun hj => Finset.disjoint_left.mp h hj he
    rw [show E e = (· = false) by funext b; simp [E, he'],
      ← FiniteLaw.prob_pi_coord (B.finalEdgeLaw types) e (fun _ b => b = false)]
    exact B.fixedGraphLaw_prob_absence types e

private theorem commonProb_accept (t : ℕ) (G : Graph n) :
    (B.fixedGraphLaw types).prob (fun H => commonObserved t H = commonObserved t G ∧
      commonAccept types τ H t) =
      (B.fixedGraphLaw types).prob (fun H => commonObserved t H = commonObserved t G) *
        (if commonArrives types τ t then B.commonRetain τ ^ commonPrefixCount types τ G t else 0) := by
  let P := B.fixedGraphLaw types
  by_cases ha : commonArrives types τ t
  · obtain ⟨ht, hv⟩ := ha
    let K := commonPrefixSet types τ G t
    let π : Order n := Equiv.refl _
    let emb : {u // u ∈ K} ↪ Query n :=
      ⟨fun u => scanPairAt π (commonPrefixSet_before types τ G u.2) ht, fun u v h => by
        apply Subtype.ext
        apply Fin.ext
        simpa only [scanPairPositions_pairAt] using
          congrArg (fun e => (scanPairPositions π e).1) h⟩
    let S := K.attach.map emb
    let J := scanPairs π t
    have hdis : Disjoint J S := by
      refine Finset.disjoint_left.mpr fun e he hs => ?_
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_map.mp hs
      have hIn := (endpoints_scanPairAt π (commonPrefixSet_before types τ G hu) ht _).mpr (Or.inl rfl)
      exact Nat.lt_irrefl t (mem_scanVertices.mp (mem_scanPairs.mp he _ hIn))
    have hEv (H : Graph n) :
        (commonObserved t H = commonObserved t G ∧ commonAccept types τ H t) ↔
          (∀ e ∈ J, H e = G e) ∧ ∀ e ∈ S, H e = false := by
      rw [commonObserved_eq_iff]
      apply and_congr_right
      intro hm
      have hK := commonPrefixSet_eq_of_observed types τ (commonObserved_eq_iff.mpr hm)
      have hacc : commonAccept types τ H t ↔ unblocked H K ⟨t, ht⟩ := by
        constructor
        · rintro ⟨_, _, h⟩
          rwa [hK] at h
        · intro h
          exact ⟨ht, hv, hK ▸ h⟩
      rw [hacc]
      have hpair (u : Vertex n) (hu : u ∈ K) :
          H (emb ⟨u, hu⟩) = false ↔ ¬ H.simple.Adj u ⟨t, ht⟩ := by
        have hne : (⟨t, ht⟩ : Vertex n) ≠ u :=
          fun h => (commonPrefixSet_before types τ G hu).ne (congrArg Fin.val h).symm
        change H (pair ⟨t, ht⟩ u hne) = false ↔ _
        rw [← Bool.not_eq_true, not_congr]
        exact ⟨fun hb => (show H.simple.Adj ⟨t, ht⟩ u from ⟨hne, hb⟩).symm,
          fun ha => ha.symm.choose_spec⟩
      constructor
      · intro h e he
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_map.mp he
        exact (hpair u hu).mpr (h u hu)
      · intro h u hu
        exact (hpair u hu).mp (h _ (Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩))
    have hprod : (∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h types e)) =
        B.commonRetain τ ^ K.card := by
      rw [Finset.prod_map]
      calc
        _ = ∏ _u ∈ K.attach, B.commonRetain τ := by
          apply Finset.prod_congr rfl
          rintro ⟨u, hu⟩ _
          have huT := commonPrefixSet_type types τ G hu
          change 1 - B.p * pairKernel B.L B.θ B.h types
            (scanPairAt π (commonPrefixSet_before types τ G hu) ht) = _
          simp only [scanPairAt, pairKernel_pair, π, Equiv.refl_apply, hv, huT, kernel,
            ite_true, commonRetain]
        _ = _ := by simp
    rw [P.prob_congr hEv, B.commonProb_absences types J S hdis G, hprod]
    have hh : commonArrives types τ t := ⟨ht, hv⟩
    simp only [ite_eq_left hh, commonObserved_eq_iff]
    rfl
  · have hNo (H : Graph n) : ¬ commonAccept types τ H t := fun ⟨ht, hv, _⟩ => ha ⟨ht, hv⟩
    simp [ha, hNo, FiniteLaw.prob_false]

private theorem commonAccept_centered (t : ℕ) :
    CenteredGiven (B.fixedGraphLaw types).mass (commonObserved t)
      (fun G => indicator (fun H => commonAccept types τ H t) G -
        (if commonArrives types τ t then B.commonRetain τ ^ commonPrefixCount types τ G t else 0)) := by
  let P := B.fixedGraphLaw types
  let A (G : Graph n) := commonAccept types τ G t
  let c (G : Graph n) :=
    if commonArrives types τ t then B.commonRetain τ ^ commonPrefixCount types τ G t else 0
  intro H
  by_cases h : ∃ G, commonObserved t G = H
  · obtain ⟨G, rfl⟩ := h
    let s := historyFiber (commonObserved t) (commonObserved t G)
    have hc (X : Graph n) (hx : X ∈ s) : c X = c G := by
      have hx' : commonObserved t X = commonObserved t G := by simpa [s, historyFiber] using hx
      have hX := commonPrefixSet_eq_of_observed types τ hx'
      simp [c, commonPrefixCount, hX]
    have he : (∑ X ∈ s, P.mass X * indicator A X) = P.prob
        (fun X => commonObserved t X = commonObserved t G ∧ A X) := by
      simp only [indicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, s, historyFiber,
        Finset.filter_filter, FiniteLaw.prob_eq_eventProb, eventProb_eq_sum_filter]
      exact Finset.sum_congr (by ext X; simp only [Finset.mem_filter]) fun _ _ => rfl
    change (∑ X ∈ s, P.mass X * (indicator A X - c X)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, he]
    rw [show (∑ X ∈ s, P.mass X * c X) = ∑ X ∈ s, P.mass X * c G from
      Finset.sum_congr rfl fun X hx => by rw [hc X hx],
      ← Finset.sum_mul, B.commonProb_accept types τ t G]
    change P.prob (fun X => commonObserved t X = commonObserved t G) * c G -
      (∑ X ∈ s, P.mass X) * c G = 0
    have hs : P.prob (fun X => commonObserved t X = commonObserved t G) = ∑ X ∈ s, P.mass X := by
      rw [FiniteLaw.prob_eq_eventProb, eventProb_eq_sum_filter]
      exact Finset.sum_congr (by ext X; simp [s, historyFiber]) fun _ _ => rfl
    rw [hs, sub_self]
  · apply Finset.sum_eq_zero
    intro X hx
    exact (h ⟨X, by simpa [historyFiber] using hx⟩).elim

theorem commonExpect_succ (t : ℕ) (f : ℕ → ℝ) :
    (B.fixedGraphLaw types).expect (fun G => f (commonPrefixCount types τ G (t + 1))) =
      (B.fixedGraphLaw types).expect (fun G => f (commonPrefixCount types τ G t)) +
        if commonArrives types τ t then (B.fixedGraphLaw types).expect (fun G =>
          (f (commonPrefixCount types τ G t + 1) - f (commonPrefixCount types τ G t)) *
            B.commonRetain τ ^ commonPrefixCount types τ G t) else 0 := by
  let P := B.fixedGraphLaw types
  let X (G : Graph n) := commonPrefixCount types τ G t
  let A (G : Graph n) := commonAccept types τ G t
  let d (G : Graph n) := f (X G + 1) - f (X G)
  let c (G : Graph n) :=
    if commonArrives types τ t then B.commonRetain τ ^ X G else 0
  have hZ := (B.commonAccept_centered types τ t).expect_mul d
  have hZ' : P.expect (fun G => d G * indicator A G) = P.expect (fun G => d G * c G) := by
    change P.expect (fun G => d (commonObserved t G) * (indicator A G - c G)) = 0 at hZ
    have hz : P.expect (fun G => d G * (indicator A G - c G)) = 0 := by
      simpa only [d, X, commonCount_observed] using hZ
    simpa only [mul_sub, FiniteLaw.expect_sub, sub_eq_zero] using hz
  have hStep (G : Graph n) : f (commonPrefixCount types τ G (t + 1)) =
      f (X G) + d G * indicator A G := by
    rw [commonPrefixCount_succ]
    change f (X G + if A G then 1 else 0) = _
    by_cases h : A G <;> simp [h, d, indicator]
  change P.expect _ = P.expect _ + _
  simp_rw [hStep]
  rw [P.expect_add (fun G => f (X G)), hZ']
  by_cases h : commonArrives types τ t
  · simp [c, h, P, X, d]
  · simp [c, h, P, X, FiniteLaw.expect_const]

end BlockParameters
end
end GreedyMIS
