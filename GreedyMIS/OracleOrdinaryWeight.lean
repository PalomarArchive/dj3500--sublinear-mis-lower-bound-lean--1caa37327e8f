module

public import GreedyMIS.OracleOrdinaryWeightLocal
import Mathlib.Tactic

/-! Pathwise charging of the oracle's ordinary rewards to the actual query
prefixes. The strategy never uses the additional observations. -/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS.Oracle

open Concentration

noncomputable section

variable {n k : ℕ} {α : Type*}

private def freshPotential (levels : Vertex n → Level k) (a : Level k → ℝ)
    (S : Finset (Vertex n)) : ℝ :=
  ∑ v ∈ S, if (levels v).val = 1 then a (levels v) else 0

private theorem freshPotential_mono {levels : Vertex n → Level k} {a : Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) {S T : Finset (Vertex n)} (h : S ⊆ T) :
    freshPotential levels a S ≤ freshPotential levels a T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => by split <;> simp [ha])

private theorem freshPotential_insert (levels : Vertex n → Level k) (a : Level k → ℝ)
    (S : Finset (Vertex n)) (v : Vertex n) :
    freshPotential levels a (insert v S) =
      freshPotential levels a S +
        if v ∉ S ∧ (levels v).val = 1 then a (levels v) else 0 := by
  by_cases hv : v ∈ S
  · simp [hv, Finset.insert_eq_of_mem]
  · rw [freshPotential, Finset.sum_insert hv]
    simp [freshPotential, hv, add_comm]

private theorem freshEndpointWeight_eq_sub (levels : Vertex n → Level k) (a : Level k → ℝ)
    (s : State n) (e : Query n) : freshEndpointWeight levels a s e =
      freshPotential levels a (insert e.left (insert e.right s.touched)) -
        freshPotential levels a s.touched := by
  rw [freshPotential_insert, freshPotential_insert]
  simp only [Finset.mem_insert, e.left_ne_right, false_or, freshEndpointWeight]
  ring

private def oldPairWeight (a : Level k → ℝ) (b : Level k → Level k → ℝ)
    (i j : Level k) : ℝ :=
  if interaction i j then (a i + a j) + (if i ≠ j then b i j else 0) else 0

private theorem oldPairWeight_nonneg {a : Level k → ℝ} {b : Level k → Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (i j : Level k) :
    0 ≤ oldPairWeight a b i j := by
  unfold oldPairWeight
  split
  · exact add_nonneg (add_nonneg (ha _) (ha _)) (by split <;> simp [hb])
  · exact le_rfl

private def oldStepCharge (a : Level k → ℝ) (b : Level k → Level k → ℝ)
    (w : World n k) (root : Tree n α) (m : ℕ) : ℝ :=
  ∑ i : Level k, ∑ j : Level k,
    oldPairWeight a b i j * indicator (selectedHit (fun x => x.oldQueryAt root m i j)) w

private theorem oldStepCharge_nonneg {a : Level k → ℝ} {b : Level k → Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (w : World n k) (root : Tree n α) (m : ℕ) :
    0 ≤ oldStepCharge a b w root m :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (oldPairWeight_nonneg ha hb i j) (by unfold indicator; split <;> norm_num)

private theorem oldEndpointWeight_le_charge {a : Level k → ℝ} {b : Level k → Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (w : World n k) (root : Tree n α)
    (m : ℕ) (s : State n) (e : Query n) (ht : s.touched = (w.prefixMask root m).types)
    (he : w.freshQuery root m = some e) (hh : w.2.1 e = true) :
    oldEndpointWeight (fun v => (w.1 v).1) a (fun e => b (w.1 e.left).1 (w.1 e.right).1) s e ≤
      oldStepCharge a b w root m := by
  let i := (w.1 e.left).1
  let j := (w.1 e.right).1
  by_cases h : e.left ∈ s.touched ∧ e.right ∈ s.touched ∧ interaction i j
  · have hquery : w.oldQueryAt root m i j = some e := by
      refine (w.oldQueryAt_eq_some_iff root).mpr ⟨he, ?_⟩
      exact ⟨e.left, ht ▸ h.1, e.right, ht ▸ h.2.1, rfl, rfl,
        congrArg Subtype.val e.pair_left_right.symm⟩
    have hselected : selectedHit (fun x => x.oldQueryAt root m i j) w := by
      simp [selectedHit, hquery, hh]
    calc
      _ = oldPairWeight a b i j := by
        change (if e.left ∈ s.touched ∧ e.right ∈ s.touched ∧ interaction i j then _ else 0) = _
        rw [ite_eq_left h]
        simp [oldPairWeight, h.2.2, i, j]
      _ = oldPairWeight a b i j * indicator (selectedHit (fun x => x.oldQueryAt root m i j)) w := by
        simp [indicator, hselected]
      _ ≤ ∑ j' : Level k, oldPairWeight a b i j' *
          indicator (selectedHit (fun x => x.oldQueryAt root m i j')) w :=
        Finset.single_le_sum (f := fun j' : Level k => oldPairWeight a b i j' *
          indicator (selectedHit (fun x => x.oldQueryAt root m i j')) w) (fun j' _ =>
          mul_nonneg (oldPairWeight_nonneg ha hb i j') (by unfold indicator; split <;> norm_num))
          (Finset.mem_univ _)
      _ ≤ _ :=
        Finset.single_le_sum (f := fun i' : Level k => ∑ j' : Level k, oldPairWeight a b i' j' *
          indicator (selectedHit (fun x => x.oldQueryAt root m i' j')) w)
          (fun i' _ => Finset.sum_nonneg fun j' _ =>
            mul_nonneg (oldPairWeight_nonneg ha hb i' j') (by unfold indicator; split <;> norm_num))
          (Finset.mem_univ _)
  · change (if e.left ∈ s.touched ∧ e.right ∈ s.touched ∧ interaction i j then _ else 0) ≤ _
    rw [ite_eq_right h]
    exact oldStepCharge_nonneg ha hb w root m

private theorem prefix_touched_of_hit (w : World n k) (root : Tree n α) (m : ℕ) (e : Query n)
    (he : w.freshQuery root m = some e) (hh : w.2.1 e = true) :
    (w.prefixMask root (m + 1)).types =
      insert e.left (insert e.right (w.prefixMask root m).types) := by
  have hhit : w.newHit root m := by simp [World.newHit, he, hh]
  have hpair : e.val.toFinset = {e.left, e.right} := by
    have heq : e.val = Sym2.mk e.left e.right := congrArg Subtype.val e.pair_left_right.symm
    rw [heq, Sym2.toFinset_mk_eq]
  rw [World.prefixMask_types_succ, ite_eq_left hhit]
  ext v
  simp only [World.pendingVertices, he, hpair, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem prefix_touched_of_miss (w : World n k) (root : Tree n α) (m : ℕ) (e : Query n)
    (he : w.freshQuery root m = some e) (hh : w.2.1 e = false) :
    (w.prefixMask root (m + 1)).types = (w.prefixMask root m).types := by
  have hhit : ¬ w.newHit root m := by simp [World.newHit, he, hh]
  rw [World.prefixMask_types_succ, ite_eq_right hhit, Finset.union_empty]

private theorem rewards_count_le_tail {a : Level k → ℝ} {b : Level k → Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (ρ : ℝ) (w : BlockParameters.OracleWorld n k) (root T : Tree n α) (m q : ℕ) (s : State n)
    (hN : ((root.transcript w.forget.graph).map Prod.fst).Nodup)
    (hlen : (root.transcript w.forget.graph).length ≤ q)
    (htrace : T.transcript w.forget.graph = (root.transcript w.forget.graph).drop m)
    (htouch : s.touched = (w.forget.prefixMask root m).types)
    (hs : s.LevelPreserving (fun v => (w.1 v).1)) :
    (enhance (fun v => (w.1 v).1) ρ T s).rewards
        (countReward (fun v => (w.1 v).1) a (fun e => b (w.1 e.left).1 (w.1 e.right).1)) w ≤
      freshPotential (fun v => (w.1 v).1) a (w.forget.queryMask root).types -
        freshPotential (fun v => (w.1 v).1) a s.touched +
          ∑ l ∈ Finset.Ico m q, oldStepCharge a b w.forget root l := by
  let levels : Vertex n → Level k := fun v => (w.1 v).1
  let edgeWeight := fun (e : Query n) => b (levels e.left) (levels e.right)
  let r := countReward levels a edgeWeight
  let V := freshPotential levels a
  let finishV := V (w.forget.queryMask root).types
  change (enhance levels ρ T s).rewards r w ≤ finishV - V s.touched + _
  induction T generalizing m s with
  | stop _ =>
    rw [enhance, Script.rewards]
    exact add_nonneg (sub_nonneg.mpr (freshPotential_mono ha (htouch ▸ w.forget.prefixMask_types_subset root m)))
      (Finset.sum_nonneg fun l _ => oldStepCharge_nonneg ha hb _ _ _)
  | ask e next ih =>
    have hdrop := congrArg (fun l : List (Query n × Bool) => l[0]?) htrace
    have hget : (root.transcript w.forget.graph)[m]? = some (e, w.forget.graph e) := by
      simpa [Tree.transcript, List.getElem?_drop] using hdrop.symm
    have hnext : w.forget.nextQuery root m = some e := by
      rw [World.nextQuery, Tree.eval_queryPrefix, hget]
      rfl
    have hfresh : w.forget.freshQuery root m = some e := by
      rwa [w.forget.freshQuery_eq_nextQuery_of_nodup root hN]
    have hm : m < q := by
      have hlen' : 0 < (root.transcript w.forget.graph).length - m := by
        rw [← List.length_drop, ← htrace]
        simp [Tree.transcript]
      omega
    have htail :
        (next (w.forget.graph e)).transcript w.forget.graph =
          (root.transcript w.forget.graph).drop (m + 1) := by
      have h := congrArg (List.drop 1) htrace
      simpa [Tree.transcript, List.drop_drop, Nat.add_comm] using h
    rw [enhance, inspect, Script.rewards, readOf]
    simp only [r, countReward, zero_add]
    cases hhit : (w.2 e).1 with
    | false =>
      have hG : w.forget.graph e = false := by simp [World.graph, BlockParameters.OracleWorld.forget, hhit]
      have ht' : s.touched = (w.forget.prefixMask root (m + 1)).types :=
        htouch.trans (prefix_touched_of_miss _ root m e hfresh hhit).symm
      have hh := ih false (m + 1) {s with queried := insert e s.queried}
        (by simpa only [hG] using htail) ht' hs
      simp only [Bool.false_eq_true, ite_false]
      calc
        _ ≤ finishV - V s.touched + ∑ l ∈ Finset.Ico (m + 1) q, oldStepCharge a b w.forget root l := hh
        _ ≤ _ := by
          rw [Finset.sum_eq_sum_Ico_succ_bot hm]
          linarith only [oldStepCharge_nonneg ha hb w.forget root m]
    | true =>
      have hG : w.forget.graph e = (w.2 e).2.2 := by
        simp [World.graph, BlockParameters.OracleWorld.forget, hhit]
      rw [ite_eq_left (rfl : true = true)]
      obtain ⟨t, htt, htvalid, hrew⟩ := afterHit_countReward_le ha edgeWeight ρ e
        (fun b t => enhance levels ρ (next b) t) s hs w
      have ht' : t.touched = (w.forget.prefixMask root (m + 1)).types := by
        rw [htt, htouch, prefix_touched_of_hit _ root m e hfresh hhit]
      have hrec := ih (w.2 e).2.2 (m + 1) t (by simpa only [hG] using htail) ht' htvalid
      have hFresh : freshEndpointWeight levels a s e = V t.touched - V s.touched := by
        rw [htt]
        exact freshEndpointWeight_eq_sub levels a s e
      have hOld := oldEndpointWeight_le_charge ha hb w.forget root m s e htouch hfresh hhit
      calc
        _ ≤ freshEndpointWeight levels a s e + oldEndpointWeight levels a edgeWeight s e +
            (enhance levels ρ (next (w.2 e).2.2) t).rewards r w := hrew
        _ ≤ (V t.touched - V s.touched) + oldStepCharge a b w.forget root m +
            (finishV - V t.touched + ∑ l ∈ Finset.Ico (m + 1) q, oldStepCharge a b w.forget root l) :=
          add_le_add (add_le_add hFresh.le hOld) hrec
        _ = _ := by rw [Finset.sum_eq_sum_Ico_succ_bot hm]; ring

private theorem sum_oldStepCharge (a : Level k → ℝ) (b : Level k → Level k → ℝ)
    (w : World n k) (T : Tree n α) (q : ℕ) :
    (∑ m ∈ Finset.range q, oldStepCharge a b w T m) =
      ∑ i : Level k, ∑ j : Level k, oldPairWeight a b i j * (w.oldHitCount T q i j : ℝ) := by
  unfold oldStepCharge
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  simp only [World.oldHitCount, indicator, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]

private theorem rewards_count_le {a : Level k → ℝ} {b : Level k → Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (ρ : ℝ) (w : BlockParameters.OracleWorld n k)
    (T : Tree n α) {q : ℕ} (hq : T.depth ≤ q)
    (hN : ((T.transcript w.forget.graph).map Prod.fst).Nodup) :
    (enhance (fun v => (w.1 v).1) ρ T State.empty).rewards
        (countReward (fun v => (w.1 v).1) a (fun e => b (w.1 e.left).1 (w.1 e.right).1)) w ≤
      freshPotential (fun v => (w.1 v).1) a (w.forget.queryMask T).types +
        ∑ i : Level k, ∑ j : Level k, oldPairWeight a b i j * (w.forget.oldHitCount T q i j : ℝ) := by
  have hlen : (T.transcript w.forget.graph).length ≤ q :=
    (T.transcript_length_eq_cost w.forget.graph).le.trans ((T.cost_le_depth w.forget.graph).trans hq)
  have hzero : (State.empty : State n).touched = (w.forget.prefixMask T 0).types := by
    cases T <;> simp [State.empty, World.prefixMask, Tree.queryPrefix, World.queryMask,
      World.queried, Tree.transcript]
  have h := rewards_count_le_tail ha hb ρ w T T 0 q State.empty hN hlen (by simp) hzero
    (fun _ => rfl)
  simpa only [State.empty, freshPotential, Finset.sum_empty, sub_zero, Nat.Ico_zero_eq_range,
    sum_oldStepCharge] using h

private theorem freshPotential_eq_touchedCount (a : Level k → ℝ) (w : World n k)
    (T : Tree n α) (i₁ : Level k) (hi₁ : i₁.val = 1) :
    freshPotential (fun v => (w.1 v).1) a (w.queryMask T).types =
      a i₁ * (w.touchedCount T i₁ : ℝ) := by
  have he (v : Vertex n) :
      (if (w.1 v).1.val = 1 then a (w.1 v).1 else 0) = (if (w.1 v).1 = i₁ then a i₁ else 0) := by
    by_cases h : (w.1 v).1 = i₁
    · simp [h, hi₁]
    · have h' : (w.1 v).1.val ≠ 1 := fun hv => h (Fin.ext (hv.trans hi₁.symm))
      simp [h, h']
  simp only [freshPotential, he, ← Finset.sum_filter, World.touchedCount, World.touchedLevel,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem rewards_ordinaryReveal_le (ω ρ : ℝ) (hω : 0 ≤ ω) (w : BlockParameters.OracleWorld n k)
    (T : Tree n α) {q : ℕ} (hq : T.depth ≤ q) (i₁ : Level k) (hi₁ : i₁.val = 1)
    (hN : ((T.transcript w.forget.graph).map Prod.fst).Nodup) :
    (enhance (fun v => (w.1 v).1) ρ T State.empty).rewards
        (ordinaryRevealReward (fun v => (w.1 v).1) ω) w ≤ ordinaryWeightBound ω i₁ w.forget T q := by
  have h := rewards_count_le (a := disclosureWeight ω) (b := fun _ _ => 0)
    (disclosureWeight_nonneg hω) (fun _ _ => le_rfl) ρ w T hq hN
  have he (i j : Level k) : oldPairWeight (disclosureWeight ω) (fun _ _ => 0) i j =
      adjacentDisclosureWeight ω i j := by simp [oldPairWeight, adjacentDisclosureWeight]
  have hf : freshPotential (fun v => (w.1 v).1) (disclosureWeight ω) (w.forget.queryMask T).types =
      disclosureWeight ω i₁ * (w.forget.touchedCount T i₁ : ℝ) :=
    freshPotential_eq_touchedCount (disclosureWeight ω) w.forget T i₁ hi₁
  simpa only [ordinaryRevealReward, ordinaryWeightBound, he, hf] using h

private theorem terminal_interaction_iff (hk : 2 ≤ k) (i j : Level k) :
    (interaction i j ∧ i ≠ j ∧ max i.val j.val = k) ↔
      (i = penultimateLevel (by omega) ∧ j = Fin.last k) ∨
        (i = Fin.last k ∧ j = penultimateLevel (by omega)) := by
  constructor
  · rintro ⟨hi, hne, htop⟩
    rcases hi.2.2.resolve_left hne with h | h
    · exact Or.inl ⟨Fin.ext (by dsimp [penultimateLevel]; omega), Fin.ext (by simp; omega)⟩
    · exact Or.inr ⟨Fin.ext (by simp; omega), Fin.ext (by dsimp [penultimateLevel]; omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp only [interaction, adjacentLevels, penultimateLevel, Fin.val_last, ne_eq]
    · refine ⟨⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩, ?_, by omega⟩
      intro he
      have h := congrArg Fin.val he
      simp at h
      omega
    · refine ⟨⟨by omega, by omega, Or.inr (Or.inr (by omega))⟩, ?_, by omega⟩
      intro he
      have h := congrArg Fin.val he
      simp at h
      omega

private theorem terminal_oldPairWeight (hk : 2 ≤ k) (i j : Level k) :
    oldPairWeight (fun _ => 0) (fun i j => if max i.val j.val = k then 1 else 0) i j =
      (if i = penultimateLevel (by omega) ∧ j = Fin.last k then 1 else 0) +
        (if i = Fin.last k ∧ j = penultimateLevel (by omega) then 1 else 0) := by
  have hneq : penultimateLevel (by omega : 1 ≤ k) ≠ Fin.last k := by
    intro he
    have h := congrArg Fin.val he
    simp [penultimateLevel] at h
    omega
  have he :
      oldPairWeight (fun _ => 0) (fun i j => if max i.val j.val = k then 1 else 0) i j =
        if interaction i j ∧ i ≠ j ∧ max i.val j.val = k then 1 else 0 := by
    by_cases h : interaction i j <;> by_cases h' : i ≠ j <;> simp [oldPairWeight, h, h']
  simp only [he, terminal_interaction_iff hk]
  by_cases h : i = penultimateLevel (by omega) ∧ j = Fin.last k
  · rcases h with ⟨rfl, rfl⟩
    simp [hneq]
  · simp only [h, false_or, ite_false, zero_add]

theorem rewards_terminalProduct_le (ρ : ℝ) (w : BlockParameters.OracleWorld n k) (T : Tree n α)
    {q : ℕ} (hq : T.depth ≤ q) (hk : 2 ≤ k)
    (hN : ((T.transcript w.forget.graph).map Prod.fst).Nodup) :
    (enhance (fun v => (w.1 v).1) ρ T State.empty).rewards
        (terminalProductReward (fun v => (w.1 v).1)) w ≤ terminalCountBound (by omega) w.forget T q := by
  let v (i j : Level k) : ℝ := if max i.val j.val = k then 1 else 0
  have h := rewards_count_le (a := fun _ => 0) (b := v) (fun _ => le_rfl)
    (fun i j => by unfold v; split <;> norm_num) ρ w T hq hN
  have hs : (∑ i : Level k, ∑ j : Level k,
      oldPairWeight (fun _ => 0) v i j * (w.forget.oldHitCount T q i j : ℝ)) =
        terminalCountBound (by omega) w.forget T q := by
    simp only [v, terminal_oldPairWeight hk, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      terminalCountBound]
    simp [ite_and]
  simpa only [terminalProductReward, v, freshPotential, ite_self, Finset.sum_const_zero, zero_add, hs]
    using h

end
end GreedyMIS.Oracle
