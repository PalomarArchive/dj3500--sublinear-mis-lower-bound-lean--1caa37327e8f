module

public import GreedyMIS.OracleOrdinaryWeightScales
public import GreedyMIS.OracleInvariantState
import Mathlib.Tactic

/-! Local reward accounting for one actual oracle hit, through all of its
passive observations and extra disclosures. -/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {α : Type*}

/-- Rewards for ordinary disclosures and noisy product reads with two old
endpoints. Extra disclosures carry no reward here. -/
def countReward (levels : Vertex n → Level k) (a : Level k → ℝ) (b : Query n → ℝ)
    (l : Label n) : ℝ :=
  match l.operation with
  | .reveal v false => a (levels v)
  | .product e none true => b e
  | _ => 0

def ordinaryRevealReward (levels : Vertex n → Level k) (ω : ℝ) : Label n → ℝ :=
  countReward levels (disclosureWeight ω) (fun _ => 0)

def terminalProductReward (levels : Vertex n → Level k) : Label n → ℝ :=
  countReward levels (fun _ => 0)
    (fun e => if max (levels e.left).val (levels e.right).val = k then 1 else 0)

private theorem freshChild_none_iff_touched (s : State n) (e : Query n) :
    freshChild s e = none ↔ e.left ∈ s.touched ∧ e.right ∈ s.touched := by
  unfold freshChild
  by_cases hr : e.right ∈ s.touched <;> by_cases hl : e.left ∈ s.touched <;> simp [hr, hl]

private theorem freshChild_endpoint {s : State n} {e : Query n} {x : Vertex n}
    (hx : freshChild s e = some x) : x = e.left ∨ x = e.right := by
  unfold freshChild at hx
  split at hx
  · exact Or.inr (Option.some.inj hx).symm
  · split at hx
    · exact Or.inl (Option.some.inj hx).symm
    · contradiction

private theorem materialize_touched_eq (s : State n) (e : Query n) :
    (materialize s e).touched = insert e.left (insert e.right s.touched) := by
  ext v
  by_cases hr : e.right ∈ s.touched <;> by_cases hl : e.left ∈ s.touched
  · simp [materialize, freshChild, hr, hl, Finset.insert_eq_of_mem]
  · by_cases hv : v = e.right
    · subst v; simp [materialize, freshChild, hr, hl, other, State.mem_touch, Finset.mem_insert]
    · simp [materialize, freshChild, hr, hl, other, State.mem_touch, Finset.mem_insert, hv]
  · by_cases hv : v = e.left
    · subst v; simp [materialize, freshChild, hr, hl, other, e.left_ne_right.symm, State.mem_touch]
    · simp [materialize, freshChild, hr, other, e.left_ne_right.symm, State.mem_touch,
        Finset.mem_insert, or_comm, hv]
  · simp [materialize, freshChild, hr, other, e.left_ne_right.symm, State.mem_touch,
      Finset.mem_insert, or_left_comm, or_comm]

/-- The only structural property needed for numerical rewards: aliasing
does not change the level used to weight a disclosure. -/
def State.LevelPreserving (s : State n) (levels : Vertex n → Level k) : Prop :=
  ∀ v, levels (s.aliases.rep v) = levels v

theorem State.levelPreserving_of_valid {s : State n} {levels : Vertex n → Level k}
    (hs : s.Valid levels) : s.LevelPreserving levels := hs.rep_level

private theorem materialize_levelPreserving {s : State n} {levels : Vertex n → Level k}
    (hs : s.LevelPreserving levels) (e : Query n) :
    (materialize s e).LevelPreserving levels := by
  unfold materialize
  split
  · simpa [State.LevelPreserving] using hs
  · exact hs

private theorem flush_countReward (levels : Vertex n → Level k) (a : Level k → ℝ)
    (b : Query n → ℝ) (ρ : ℝ) (κ : State n → Program n k α) (fuel : ℕ) (s : State n)
    (w : BlockParameters.OracleWorld n k) :
    ∃ t, t.touched = s.touched ∧ t.aliases = s.aliases ∧
      (flush ρ κ fuel s).rewards (countReward levels a b) w =
        (κ t).rewards (countReward levels a b) w := by
  induction fuel generalizing s with
  | zero => exact ⟨s, rfl, rfl, rfl⟩
  | succ fuel ih =>
    rw [flush]
    split
    · rename_i h
      let x := s.firstOverloaded h
      obtain ⟨t, h₁, h₂, h₃⟩ := ih (s.disclose x ρ (w.1 x).2)
      exact ⟨t, h₁, h₂, by simpa [inspect, Script.rewards, readOf, countReward, x] using h₃⟩
    · exact ⟨s, rfl, rfl, rfl⟩

private theorem reveal_countReward_le {levels : Vertex n → Level k} {a : Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (b : Query n → ℝ) (ρ : ℝ) (κ : State n → Program n k α)
    (s : State n) (hs : s.LevelPreserving levels) (v : Vertex n) (w : BlockParameters.OracleWorld n k) :
    ∃ t, t.touched = s.touched ∧ t.aliases = s.aliases ∧
      (reveal ρ κ s v).rewards (countReward levels a b) w ≤
        a (levels v) + (κ t).rewards (countReward levels a b) w := by
  dsimp only [reveal]
  split
  · exact ⟨s, rfl, rfl, le_add_of_nonneg_left (ha _)⟩
  · obtain ⟨t, h₁, h₂, h₃⟩ := flush_countReward levels a b ρ κ n
      (s.disclose (s.aliases.rep v) ρ (w.1 (s.aliases.rep v)).2) w
    exact ⟨t, h₁, h₂, by
      simp only [inspect, Script.rewards, readOf, countReward, h₃, hs v, le_refl]⟩

private theorem conditional_reveal_countReward_le {levels : Vertex n → Level k} {a : Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (b : Query n → ℝ) (ρ : ℝ) (κ : State n → Program n k α)
    (s : State n) (hs : s.LevelPreserving levels) (v : Vertex n)
    (w : BlockParameters.OracleWorld n k) (E : Prop) [Decidable E] :
    ∃ t, t.touched = s.touched ∧ t.aliases = s.aliases ∧
      (if E then reveal ρ κ s v else κ s).rewards (countReward levels a b) w ≤
        (if E then a (levels v) else 0) + (κ t).rewards (countReward levels a b) w := by
  by_cases he : E
  · simpa [he] using reveal_countReward_le ha b ρ κ s hs v w
  · exact ⟨s, rfl, rfl, by simp [he]⟩

private theorem observeProduct_countReward_eq {levels : Vertex n → Level k}
    (a : Level k → ℝ) (b : Query n → ℝ) (e : Query n) (fresh : Option (Vertex n))
    (κ : State n → Program n k α) (s : State n) (hs : s.LevelPreserving levels)
    (hf : ∀ {x}, fresh = some x → x = e.left ∨ x = e.right) (w : BlockParameters.OracleWorld n k) :
    ∃ t, t.touched = s.touched ∧ t.LevelPreserving levels ∧
      (observeProduct levels e fresh κ s).rewards (countReward levels a b) w =
        (if fresh = none ∧ interaction (levels e.left) (levels e.right) ∧
          levels e.left ≠ levels e.right then b e else 0) + (κ t).rewards (countReward levels a b) w := by
  by_cases hi : interaction (levels e.left) (levels e.right)
  · cases hF : fresh with
    | none =>
      refine ⟨s, rfl, hs, ?_⟩
      by_cases hne : levels e.left ≠ levels e.right <;>
        simp [observeProduct, hi, hne, inspect, Script.rewards, countReward]
    | some x =>
      by_cases hne : levels e.left ≠ levels e.right
      · let t := s.connect x (other e x) (max (levels e.left).val (levels e.right).val) (w.2 e).2.1
        refine ⟨t, rfl, hs, ?_⟩
        simp [observeProduct, hi, hne, t, inspect, Script.rewards, countReward, readOf]
      · have heq : levels e.left = levels e.right := not_ne_iff.mp hne
        have hother : levels (other e x) = levels x := by
          rcases hf hF with rfl | rfl
          · simpa [other] using heq.symm
          · simpa [other, e.left_ne_right.symm] using heq
        let t := s.merge x (other e x) (w.2 e).2.1
        refine ⟨t, rfl, ?_, ?_⟩
        · intro v
          by_cases hv : v = x
          · subst v
            simpa [t, State.merge, SignAliases.absorb] using (hs (other e x)).trans hother
          · simpa [t, State.merge, SignAliases.absorb, hv] using hs v
        · simp [observeProduct, hi, hne, t, inspect, Script.rewards, countReward, readOf]
  · exact ⟨s, rfl, hs, by simp [observeProduct, hi]⟩

def freshEndpointWeight (levels : Vertex n → Level k) (a : Level k → ℝ)
    (s : State n) (e : Query n) : ℝ :=
  (if e.left ∉ s.touched ∧ (levels e.left).val = 1 then a (levels e.left) else 0) +
    (if e.right ∉ s.touched ∧ (levels e.right).val = 1 then a (levels e.right) else 0)

def oldEndpointWeight (levels : Vertex n → Level k) (a : Level k → ℝ) (b : Query n → ℝ)
    (s : State n) (e : Query n) : ℝ :=
  if e.left ∈ s.touched ∧ e.right ∈ s.touched ∧ interaction (levels e.left) (levels e.right)
  then (a (levels e.left) + a (levels e.right)) +
    (if levels e.left ≠ levels e.right then b e else 0) else 0

/-- A hit emits at most one ordinary reward for each eligible endpoint,
and at most one noisy product reward, before continuing on its actual retention bit. -/
theorem afterHit_countReward_le {levels : Vertex n → Level k} {a : Level k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (b : Query n → ℝ) (ρ : ℝ) (e : Query n)
    (κ : Bool → State n → Program n k α) (s : State n) (hs : s.LevelPreserving levels)
    (w : BlockParameters.OracleWorld n k) :
    ∃ t, t.touched = insert e.left (insert e.right s.touched) ∧ t.LevelPreserving levels ∧
      (afterHit levels ρ e κ s).rewards (countReward levels a b) w ≤
        freshEndpointWeight levels a s e + oldEndpointWeight levels a b s e +
          (κ (w.2 e).2.2 t).rewards (countReward levels a b) w := by
  let r := countReward levels a b
  let L : Prop := e.left ∉ s.touched ∧ (levels e.left).val = 1
  let R : Prop := e.right ∉ s.touched ∧ (levels e.right).val = 1
  let H : Prop := freshChild s e = none ∧ interaction (levels e.left) (levels e.right)
  let U := insert e.left (insert e.right s.touched)
  let fL := if L then a (levels e.left) else 0
  let fR := if R then a (levels e.right) else 0
  let productCost := if freshChild s e = none ∧ interaction (levels e.left) (levels e.right) ∧
    levels e.left ≠ levels e.right then b e else 0
  let Goal (P : Program n k α) (c : ℝ) := ∃ t, t.touched = U ∧ t.LevelPreserving levels ∧
    P.rewards r w ≤ c + (κ (w.2 e).2.2 t).rewards r w
  let finish (t : State n) := inspect t (.keep e) fun b => κ b {t with queried := insert e t.queried}
  have hfinish (t : State n) (ht : t.touched = U) (hl : t.LevelPreserving levels) :
      Goal (finish t) 0 :=
    ⟨{t with queried := insert e t.queried}, ht, hl, by
      simp [finish, inspect, Script.rewards, readOf, r, countReward]⟩
  let beforeRight (t : State n) := if R then reveal ρ finish t e.right else finish t
  have hright (t : State n) (ht : t.touched = U) (hl : t.LevelPreserving levels) :
      Goal (beforeRight t) fR := by
    obtain ⟨u, hu, ha', hr⟩ := conditional_reveal_countReward_le ha b ρ finish t hl e.right w R
    obtain ⟨v, hv, hv', he⟩ := hfinish u (hu.trans ht) (by rwa [State.LevelPreserving, ha'])
    refine ⟨v, hv, hv', ?_⟩
    calc
      _ ≤ fR + (finish u).rewards r w := hr
      _ ≤ _ := add_le_add le_rfl (by simpa only [zero_add] using he)
  let beforeKeep (t : State n) := if L then reveal ρ beforeRight t e.left else beforeRight t
  have hleft (t : State n) (ht : t.touched = U) (hl : t.LevelPreserving levels) :
      Goal (beforeKeep t) (fL + fR) := by
    obtain ⟨u, hu, ha', hr⟩ := conditional_reveal_countReward_le ha b ρ beforeRight t hl e.left w L
    obtain ⟨v, hv, hv', he⟩ := hright u (hu.trans ht) (by rwa [State.LevelPreserving, ha'])
    refine ⟨v, hv, hv', ?_⟩
    calc
      _ ≤ fL + (beforeRight u).rewards r w := hr
      _ ≤ fL + (fR + (κ (w.2 e).2.2 v).rewards r w) := add_le_add le_rfl he
      _ = _ := by rw [add_assoc]
  let product (t : State n) :=
    observeProduct levels e (freshChild s e) beforeKeep (materialize t e)
  have hproduct (t : State n) (ht : t.touched = s.touched) (hl : t.LevelPreserving levels) :
      Goal (product t) (fL + fR + productCost) := by
    obtain ⟨u, hu, hu', he⟩ := observeProduct_countReward_eq a b e (freshChild s e) beforeKeep
      (materialize t e) (materialize_levelPreserving hl e) (fun hx => freshChild_endpoint hx) w
    have hum : u.touched = U := by rw [hu, materialize_touched_eq, ht]
    obtain ⟨v, hv, hv', hr⟩ := hleft u hum hu'
    refine ⟨v, hv, hv', ?_⟩
    calc
      _ = productCost + (beforeKeep u).rewards r w := he
      _ ≤ productCost + (fL + fR + (κ (w.2 e).2.2 v).rewards r w) := add_le_add le_rfl hr
      _ = _ := by ring
  have hH : (freshChild s e).isNone ∧ interaction (levels e.left) (levels e.right) ↔ H := by
    simp [H, Option.isNone_iff_eq_none]
  have hold : oldEndpointWeight levels a b s e =
      if H then a (levels e.left) + a (levels e.right) + productCost else 0 := by
    have he : (e.left ∈ s.touched ∧ e.right ∈ s.touched ∧
        interaction (levels e.left) (levels e.right)) ↔ H := by
      simp [H, freshChild_none_iff_touched, and_assoc]
    by_cases h : H
    · simp [oldEndpointWeight, he.mpr h, h, productCost, h.1]
    · simp [oldEndpointWeight, mt he.mp h, h]
  have hfresh : freshEndpointWeight levels a s e = fL + fR := rfl
  change Goal (if (freshChild s e).isNone ∧ _ then
    reveal ρ (fun t => reveal ρ product t e.right) s e.left else product s) _
  rw [hold, hfresh]
  by_cases h : H
  · rw [ite_eq_left (hH.mpr h), ite_eq_left h]
    obtain ⟨t, ht, ha', h₁⟩ := reveal_countReward_le ha b ρ
      (fun t => reveal ρ product t e.right) s hs e.left w
    have htl : t.LevelPreserving levels := by rwa [State.LevelPreserving, ha']
    obtain ⟨u, hu, ha'', h₂⟩ := reveal_countReward_le ha b ρ product t htl e.right w
    have hul : u.LevelPreserving levels := by rwa [State.LevelPreserving, ha'']
    obtain ⟨v, hv, hv', h₃⟩ := hproduct u (hu.trans ht) hul
    refine ⟨v, hv, hv', ?_⟩
    calc
      _ ≤ a (levels e.left) + (reveal ρ product t e.right).rewards r w := h₁
      _ ≤ a (levels e.left) + (a (levels e.right) + (product u).rewards r w) :=
        add_le_add le_rfl h₂
      _ ≤ a (levels e.left) + (a (levels e.right) +
            (fL + fR + productCost + (κ (w.2 e).2.2 v).rewards r w)) :=
        add_le_add le_rfl (add_le_add le_rfl h₃)
      _ = _ := by ring
  · rw [ite_eq_right (mt hH.mp h), ite_eq_right h, add_zero]
    have hn : ¬ (freshChild s e = none ∧ interaction (levels e.left) (levels e.right) ∧
        levels e.left ≠ levels e.right) := fun hh => h ⟨hh.1, hh.2.1⟩
    have hz : productCost = 0 := ite_eq_right hn
    simpa only [hz, add_zero] using hproduct s rfl hs

end
end GreedyMIS.Oracle
