module

public import GreedyMIS.DisclosureForest

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V] (F : Forest V)

/-- Attach an unused leaf and choose its rank above its new parent's rank.
No other parent, rank, or coefficient is changed. -/
def graft {leaf p : V} (hne : leaf ≠ p) (hchild : ∀ u, F.parent u ≠ some leaf)
    (b : ℝ → ℝ) : Forest V where
  parent := Function.update F.parent leaf (some p)
  rank := Function.update F.rank leaf (F.rank p + 1)
  beta := Function.update F.beta leaf b
  parent_rank := by
    intro u v hp
    by_cases hu : u = leaf
    · subst u
      have hv : p = v := Option.some.inj (by simpa using hp)
      subst v
      simp [Function.update_of_ne hne.symm]
    · have hp' : F.parent u = some v := by simpa [Function.update_of_ne hu] using hp
      have hv : v ≠ leaf := fun he => hchild u (he ▸ hp')
      simpa [Function.update_of_ne hu, Function.update_of_ne hv] using F.parent_rank hp'

variable {leaf p : V} {b : ℝ → ℝ}
variable (hne : leaf ≠ p) (hchild : ∀ u, F.parent u ≠ some leaf)

@[simp] theorem graft_parent_self : (F.graft hne hchild b).parent leaf = some p := by simp [graft]

@[simp] theorem graft_beta_self : (F.graft hne hchild b).beta leaf = b := by simp [graft]

@[simp] theorem graft_rank_self : (F.graft hne hchild b).rank leaf = F.rank p + 1 := by simp [graft]

theorem graft_parent_ne {v : V} (hv : v ≠ leaf) :
    (F.graft hne hchild b).parent v = F.parent v := by simp [graft, Function.update_of_ne hv]

theorem graft_beta_ne {v : V} (hv : v ≠ leaf) :
    (F.graft hne hchild b).beta v = F.beta v := by simp [graft, Function.update_of_ne hv]

theorem graft_rank_ne {v : V} (hv : v ≠ leaf) :
    (F.graft hne hchild b).rank v = F.rank v := by simp [graft, Function.update_of_ne hv]

theorem graft_no_child (v : V) : (F.graft hne hchild b).parent v ≠ some leaf := by
  by_cases hv : v = leaf
  · subst v
    simpa using hne.symm
  · rw [F.graft_parent_ne hne hchild hv]
    exact hchild v

theorem up_graft_of_ne (j : ℕ) {v : V} (hv : v ≠ leaf) :
    (F.graft hne hchild b).up j v = F.up j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [up_succ, F.graft_parent_ne hne hchild hv, up_succ]
    cases hp : F.parent v with
    | none => rfl
    | some u =>
      have hu : u ≠ leaf := fun he => hchild v (he ▸ hp)
      exact ih hu

theorem desc_graft_of_ne {v u : V} (hu : u ≠ leaf) :
    (F.graft hne hchild b).Desc v u ↔ F.Desc v u := by
  simp only [Desc, F.up_graft_of_ne hne hchild _ hu]

omit [DecidableEq V] in
theorem desc_eq_self_of_no_child {c u : V} (hc : ∀ v, F.parent v ≠ some c) :
    F.Desc c u ↔ u = c := by
  refine ⟨?_, fun he => he.symm ▸ F.desc_self c⟩
  rintro ⟨i, hi⟩
  induction i generalizing u with
  | zero => exact Option.some.inj hi
  | succ i ih =>
    cases hp : F.parent u with
    | none => simp [hp] at hi
    | some v =>
      have hv := ih (u := v) (by simpa [hp] using hi)
      exact (hc u (hv ▸ hp)).elim

section Finite

variable [Fintype V]

private def flip (v : V) : Assignment V ≃ Assignment V := by
  let e (a : Assignment V) := Function.update a v (!a v)
  have he : Function.Involutive e := by
    intro a
    funext u
    by_cases h : u = v
    · subst u
      simp [e]
    · simp [e, Function.update_of_ne h]
  exact ⟨e, e, he, he⟩

omit [Fintype V] in
private theorem flip_at (v : V) (a : Assignment V) : flip v a v = !a v := by
  change Function.update a v (!a v) v = !a v
  simp

private theorem mean_sign_eq_zero (v : V) : assignmentMean (fun a => sign (a v)) = 0 := by
  have he (a : Assignment V) : sign (flip v a v) = -sign (a v) := by
    cases h : a v <;> simp [flip_at, sign, h]
  have hs : -(∑ a : Assignment V, sign (a v)) = ∑ a : Assignment V, sign (a v) := by
    simpa only [he, sum_neg_distrib] using (flip v).sum_comp (fun a => sign (a v))
  unfold assignmentMean
  rw [show (∑ a : Assignment V, sign (a v)) = 0 by linarith, zero_div]

private theorem mean_pin_eq (v : V) : assignmentMean (pin v true) = assignmentMean (pin v false) := by
  have he (a : Assignment V) : pin v true (flip v a) = pin v false a := by
    cases h : a v <;> simp [pin, flip_at, h]
  unfold assignmentMean
  rw [show (∑ a, pin v false a) = ∑ a, pin v true a from
    by simpa only [he] using (flip v).sum_comp (pin v true)]

theorem assignmentMean_pin_half (v : V) (s : Bool) : assignmentMean (pin v s) = 1 / 2 := by
  have hunit : assignmentMean (fun _ : Assignment V => 1) = 1 := by
    simp [assignmentMean]
  have hsum : assignmentMean (pin v true) + assignmentMean (pin v false) = 1 := by
    rw [← assignmentMean_add]
    simpa only [pin_add] using hunit
  cases s <;> linarith [mean_pin_eq v]

private theorem mean_mul_leaf_link (f : Assignment V → ℝ) (β : ℝ)
    (hf : Depends ({leaf} : Set V)ᶜ f) (hn : leaf ≠ p) :
    assignmentMean (fun a => f a * (1 + β * sign (a p) * sign (a leaf))) = assignmentMean f := by
  let g (a : Assignment V) := f a * (β * sign (a p))
  have hg : Depends ({leaf} : Set V)ᶜ g := by
    refine hf.mul ?_
    intro a a' ha
    have hp : p ∈ ({leaf} : Set V)ᶜ := hn.symm
    exact congrArg (fun s => β * sign s) (ha hp)
  have hsign : Depends ({leaf} : Set V) (fun a => sign (a leaf)) :=
    fun a a' ha => congrArg sign (ha (by simp))
  calc
    _ = assignmentMean (fun a => f a + sign (a leaf) * g a) := by
      congr 1
      funext a
      simp only [g]
      ring
    _ = _ := by
      rw [assignmentMean_add, assignmentMean_mul_of_cut _ _ _ hsign hg, mean_sign_eq_zero, zero_mul,
        add_zero]

theorem scopedWeight_depends_off_fair_root {known : Known V} {leaf : V}
    (hk : known leaf = none) (hr : F.parent leaf = none)
    (hchild : ∀ u, F.parent u ≠ some leaf) (root : Option V) (t : ℝ) :
    Depends ({leaf} : Set V)ᶜ (F.scopedWeight known root t) := by
  intro a a' ha
  unfold scopedWeight
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : v = leaf
  · subst v
    simp [factor, edge, edgeTo, hr, knownFactor, hk]
  · have hs : a v = a' v := ha hv
    have hknown : knownFactor known v a = knownFactor known v a' := by
      cases h : known v <;> simp [knownFactor, h, pin, hs]
    unfold factor
    rw [hknown]
    cases hp : F.parent v with
    | none => simp [edge, edgeTo, hp]
    | some u =>
      have hu : u ≠ leaf := fun he => hchild v (he ▸ hp)
      simp [edge, edgeTo, hp, hs, ha hu]

private theorem prod_erase_or {α : Type*} [DecidableEq α] (S : Finset α) (v : α) (f : α → ℝ) :
    (∏ s ∈ S, f s) = (∏ s ∈ S.erase v, f s) * (if v ∈ S then f v else 1) := by
  by_cases hv : v ∈ S
  · simp [hv, prod_erase_mul _ _ hv]
  · simp [hv]

theorem scopedWeight_graft {known : Known V} (hk : known leaf = none)
    (hroot : F.parent leaf = none) {root : Option V} (hr : root ≠ some leaf)
    (t : ℝ) (a : Assignment V) :
    (F.graft hne hchild b).scopedWeight known root t a =
      F.scopedWeight known root t a *
        (if leaf ∈ (F.graft hne hchild b).nodes root then
          1 + b t * sign (a p) * sign (a leaf) else 1) := by
  let G := F.graft hne hchild b
  have hset : (G.nodes root).erase leaf = (F.nodes root).erase leaf := by
    ext u
    by_cases hu : u = leaf
    · subst u
      simp
    · cases root with
      | none => simp
      | some v =>
        simp only [mem_erase, mem_nodes_some]
        exact and_congr_right (fun _ => F.desc_graft_of_ne hne hchild hu)
  have hfactor (v : V) (hv : v ≠ leaf) :
      G.factor known root t a v = F.factor known root t a v := by
    simp [factor, edge, edgeTo, link, F.graft_parent_ne (b := b) hne hchild hv,
      F.graft_beta_ne (b := b) hne hchild hv, G]
  have hold : F.factor known root t a leaf = 1 := by
    simp [factor, knownFactor, hk, edge, edgeTo, hroot]
  have hnew : G.factor known root t a leaf = 1 + b t * sign (a p) * sign (a leaf) := by
    simp [G, factor, hr.symm, knownFactor, hk, edge, edgeTo, link]
  change G.scopedWeight known root t a = F.scopedWeight known root t a * _
  unfold scopedWeight
  rw [prod_erase_or (G.nodes root) leaf, prod_erase_or (F.nodes root) leaf, hset, hold, hnew,
    ite_self, mul_one]
  have hp : (∏ v ∈ (F.nodes root).erase leaf, G.factor known root t a v) =
      ∏ v ∈ (F.nodes root).erase leaf, F.factor known root t a v :=
    prod_congr rfl (fun v hv => hfactor v (mem_erase.mp hv).1)
  rw [hp]

/-- On every event not inspecting the fresh fair leaf, even the unnormalized
forest mass (with the same ambient uniform prior) is unchanged by a graft. -/
theorem mass_graft {known : Known V} (hk : known leaf = none) (hroot : F.parent leaf = none)
    {root : Option V} (hr : root ≠ some leaf) (t : ℝ) {E : Assignment V → ℝ}
    (hE : Depends ({leaf} : Set V)ᶜ E) :
    (F.graft hne hchild b).mass known root t E = F.mass known root t E := by
  unfold mass
  simp_rw [F.scopedWeight_graft hne hchild hk hroot hr]
  by_cases hm : leaf ∈ (F.graft hne hchild b).nodes root
  · simp only [hm, ite_true, ← mul_assoc]
    exact mean_mul_leaf_link _ _ (hE.mul (F.scopedWeight_depends_off_fair_root hk hroot hchild root t)) hne
  · simp [hm]

theorem weight_graft {known : Known V} (hk : known leaf = none) (hroot : F.parent leaf = none)
    (t : ℝ) (a : Assignment V) :
    (F.graft hne hchild b).weight known t a =
      F.weight known t a * (1 + b t * sign (a p) * sign (a leaf)) := by
  simpa [weight] using F.scopedWeight_graft (b := b) hne hchild hk hroot (root := none) (by simp) t a

/-- Inactive coordinates and other nodes keep their fields when a fair leaf is attached. -/
theorem field_graft_of_ne {known : Known V} (hk : known leaf = none) (hroot : F.parent leaf = none)
    {v : V} (hv : v ≠ leaf) (t : ℝ) :
    (F.graft hne hchild b).field known v t = F.field known v t := by
  have he (s : Bool) := F.mass_graft (b := b) hne hchild hk hroot (root := some v) (by simpa using hv)
    t (depends_pin ({leaf} : Set V)ᶜ hv s)
  unfold field subtreeWeight
  rw [he true, he false]

theorem field_of_fair_leaf {known : Known V} {v : V} (hk : known v = none)
    (hchild : ∀ u, F.parent u ≠ some v) (t : ℝ) : F.field known v t = 0 := by
  have hn : F.nodes (some v) = {v} := by
    ext u
    simp only [mem_nodes_some, mem_singleton]
    exact F.desc_eq_self_of_no_child hchild
  have hp (s : Bool) : F.subtreeWeight known v t s = assignmentMean (pin v s) := by
    simp [subtreeWeight, mass, scopedWeight, hn, factor, knownFactor, hk]
  simp [field, hp, mean_pin_eq, subtreeField, halfDiff]

theorem field_graft_leaf {known : Known V} (hk : known leaf = none) (t : ℝ) :
    (F.graft hne hchild b).field known leaf t = 0 :=
  (F.graft hne hchild b).field_of_fair_leaf hk (F.graft_no_child hne hchild) t

end Finite

end

end GreedyMIS.Disclosure.Forest
