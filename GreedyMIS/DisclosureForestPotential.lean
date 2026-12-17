module

public import GreedyMIS.DisclosureForestDeriv
public import GreedyMIS.DisclosureForestPosterior
public import GreedyMIS.DisclosureLoad
public import GreedyMIS.DisclosurePotential

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def potentialTerm (F : Forest V) (known : Known V) (t : ℝ) (load : V → ℝ) (v : V) : ℝ :=
  if known v = none then (3 - load v) * (deriv (F.field known v) t) ^ 2 else 0

/-- Potential of the actual fields obtained by summing out forest subtrees. -/
def potential (F : Forest V) (known : Known V) (t : ℝ) (load : V → ℝ) : ℝ :=
  ∑ v : V, F.potentialTerm known t load v

theorem potential_eq_of_graph_eq (F G : Forest V) (hp : F.parent = G.parent) (hb : F.beta = G.beta)
    (known : Known V) (t : ℝ) (load : V → ℝ) : F.potential known t load = G.potential known t load := by
  simp only [potential, potentialTerm, F.field_eq_of_graph_eq G hp hb]

theorem potential_graft_eq (F : Forest V) {leaf p : V} (hne : leaf ≠ p)
    (hchild : ∀ u, F.parent u ≠ some leaf) (b : ℝ → ℝ)
    {known : Known V} (hk : known leaf = none) (hr : F.parent leaf = none)
    (t : ℝ) (load newLoad : V → ℝ) (hload : ∀ v, v ≠ leaf → newLoad v = load v) :
    (F.graft hne hchild b).potential known t newLoad = F.potential known t load := by
  let G := F.graft hne hchild b
  unfold potential
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v = leaf
  · subst v
    have h₁ : F.field known leaf = fun _ => 0 := funext (F.field_of_fair_leaf hk hchild)
    have h₂ : G.field known leaf = fun _ => 0 := funext (F.field_graft_leaf hne hchild hk)
    simp [potentialTerm, h₁, h₂, G]
  · have hfield : (F.graft hne hchild b).field known v = F.field known v :=
      funext (F.field_graft_of_ne hne hchild hk hr hv)
    simp only [potentialTerm, hload v hv, hfield]

/-- The oracle may use its own discovery ranks for the grafted forest. -/
theorem potential_insert_leaf_eq (F G : Forest V) {leaf p : V} (hne : leaf ≠ p)
    (hchild : ∀ u, F.parent u ≠ some leaf) (b : ℝ → ℝ)
    (hp : G.parent = Function.update F.parent leaf (some p))
    (hb : G.beta = Function.update F.beta leaf b)
    {known : Known V} (hk : known leaf = none) (hr : F.parent leaf = none)
    (t : ℝ) (load newLoad : V → ℝ) (hload : ∀ v, v ≠ leaf → newLoad v = load v) :
    G.potential known t newLoad = F.potential known t load := by
  rw [G.potential_eq_of_graph_eq (F.graft hne hchild b) hp hb]
  exact F.potential_graft_eq hne hchild b hk hr t load newLoad hload

/-- Pinning a fair isolated dummy coordinate costs no field potential. -/
theorem potential_observe_fair_root (F : Forest V) {known : Known V} {v : V}
    (hk : known v = none) (hr : F.parent v = none) (hchild : ∀ u, F.parent u ≠ some v)
    (y : Bool) (t : ℝ) (load : V → ℝ) :
    F.potential (observe known v y) t load = F.potential known t load := by
  unfold potential
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u = v
  · subst u
    have he : F.field known v = fun _ => 0 := funext (F.field_of_fair_leaf hk hchild)
    simp [potentialTerm, he]
  · have hd : ¬ F.Desc u v := by
      rintro ⟨j, hj⟩
      cases j with
      | zero => exact hu (Option.some.inj hj).symm
      | succ j => simp [hr] at hj
    have he : F.field (observe known v y) u = F.field known u :=
      funext (F.field_observe_of_not_desc hd y)
    simp only [potentialTerm, observe_of_ne known y hu, he]

namespace HiddenPath

variable {F : Forest V} {known : Known V} {x : V}

def toLoadPath (H : F.HiddenPath known x) : Load.Path V where
  length := H.length
  node := ⟨fun j => H.node j.val, H.node_injective⟩

def loadAfter (H : F.HiddenPath known x) (ρ : ℝ) (load : V → ℝ) (v : V) : ℝ :=
  load v + H.toLoadPath.increment ρ v

omit [Fintype V] in
theorem loadAfter_ancestor (H : F.HiddenPath known x) (ρ : ℝ) (load : V → ℝ)
    (j : Fin H.length) :
    H.loadAfter ρ load (H.node (j.val + 1)) = load (H.node (j.val + 1)) + ρ ^ (2 * (j.val + 1)) := by
  exact congrArg (load (H.node (j.val + 1)) + ·) (H.toLoadPath.increment_ancestor ρ j)

omit [Fintype V] in
theorem loadAfter_of_off_path (H : F.HiddenPath known x) (ρ : ℝ) (load : V → ℝ) {v : V}
    (hv : ∀ j ≤ H.length, H.node j ≠ v) : H.loadAfter ρ load v = load v := by
  unfold loadAfter
  rw [H.toLoadPath.increment_eq_zero, add_zero]
  exact fun j => hv (j.val + 1) (Nat.succ_le_of_lt j.isLt)

def remainingCoeff (H : F.HiddenPath known x) (ρ : ℝ) (load : V → ℝ) (j : ℕ) : ℝ :=
  3 - (load (H.node j) + ρ ^ (2 * j))

def fieldDeltaTerm (H : F.HiddenPath known x) {t : ℝ} (ht : F.ValidAt t) (hs : F.SmoothAt t)
    (ρ : ℝ) (load : V → ℝ) (y : Bool) (j : ℕ) : ℝ :=
  H.remainingCoeff ρ load j *
    (((H.derivatives ht hs).fieldDot j + H.toPath.change y j t) ^ 2 -
      ((H.derivatives ht hs).fieldDot j) ^ 2)

/-- The exact change in the forest's potential is a load charge plus changes
of field sensitivities only on the strict hidden ancestors. -/
theorem potential_delta_eq (H : F.HiddenPath known x) {t : ℝ} (ht : F.ValidAt t)
    (hs : F.SmoothAt t) (ρ : ℝ) (load : V → ℝ) (y : Bool) :
    F.potential (observe known x y) t (H.loadAfter ρ load) - F.potential known t load =
      (∑ j ∈ range H.length, H.fieldDeltaTerm ht hs ρ load y (j + 1)) -
        (H.derivatives ht hs).loadCharge ρ (load ∘ H.node) := by
  let d := H.derivatives ht hs
  let δ (v : V) := F.potentialTerm (observe known x y) t (H.loadAfter ρ load) v -
    F.potentialTerm known t load v
  let e := H.toLoadPath.node
  have hoff (v : V) (hv : v ∉ (univ : Finset (Fin (H.length + 1))).map e) : δ v = 0 := by
    have hout (j : ℕ) (hj : j ≤ H.length) : H.node j ≠ v := by
      intro he
      exact hv (mem_map.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, mem_univ _, he⟩)
    have hne : v ≠ x := fun he => hout 0 (Nat.zero_le _) (H.start.trans he.symm)
    have hload := H.loadAfter_of_off_path ρ load hout
    by_cases hk : known v = none
    · have hderiv := H.field_deriv_observe_eq_of_off_path hk hout ht hs y
      simp [δ, potentialTerm, observe_of_ne known y hne, hload, hk, hderiv]
    · simp [δ, potentialTerm, observe_of_ne known y hne, hk]
  have hsum : (∑ v : V, δ v) = ∑ j : Fin (H.length + 1), δ (H.node j.val) := by
    calc
      _ = ∑ v ∈ (univ : Finset (Fin (H.length + 1))).map e, δ v :=
        (sum_subset (subset_univ _) (fun v _ hv => hoff v hv)).symm
      _ = _ := sum_map _ _ _
  have h0 : δ (H.node 0) = -(3 - load (H.node 0)) * d.fieldDot 0 ^ 2 := by
    have hk : known (H.node 0) = none := H.hidden 0 (Nat.zero_le _)
    have hk' : observe known x y (H.node 0) = some y := by rw [H.start, observe_self]
    simp [δ, d, derivatives, potentialTerm, hk, hk']
    ring
  have hstep (j : Fin H.length) : δ (H.node j.succ.val) =
      H.fieldDeltaTerm ht hs ρ load y (j.val + 1) - ρ ^ (2 * (j.val + 1)) * d.fieldDot (j.val + 1) ^ 2 := by
    have hne : H.node (j.val + 1) ≠ x := by
      have h := H.toLoadPath.ancestor_ne_source j
      change H.node (j.val + 1) ≠ H.node 0 at h
      rwa [H.start] at h
    have hj : j.val + 1 ≤ H.length := Nat.succ_le_of_lt j.isLt
    have hk := H.hidden (j.val + 1) hj
    have hd := (H.field_observe_hasDerivAt (show 0 < j.val + 1 by omega) hj ht hs y).deriv
    change δ (H.node (j.val + 1)) = _
    simp only [δ, potentialTerm, observe_of_ne known y hne, hk, ite_true, hd, H.loadAfter_ancestor]
    simp only [fieldDeltaTerm, remainingCoeff, d, derivatives]
    ring
  unfold potential
  rw [← sum_sub_distrib]
  change (∑ v, δ v) = _
  rw [hsum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, h0]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun j => H.fieldDeltaTerm ht hs ρ load y (j + 1) -
    ρ ^ (2 * (j + 1)) * d.fieldDot (j + 1) ^ 2), sum_sub_distrib]
  change -(3 - load (H.node 0)) * d.fieldDot 0 ^ 2 + _ = _ - d.loadCharge ρ (load ∘ H.node)
  unfold Path.Derivatives.loadCharge
  simp only [Function.comp_apply]
  ring

/-- Averaging the actual outcome-dependent forest potential recovers the
analytic path's `potentialFieldIncrease - loadCharge` exactly. -/
theorem expected_potential_delta_eq (H : F.HiddenPath known x) {t : ℝ} (ht : F.ValidAt t)
    (hs : F.SmoothAt t) (ρ : ℝ) (load : V → ℝ) :
    binaryMean (F.probability known t x) (fun y =>
      F.potential (observe known x y) t (H.loadAfter ρ load) - F.potential known t load) =
      (H.derivatives ht hs).potentialFieldIncrease (boundarySign H.boundary) (H.remainingCoeff ρ load) -
        (H.derivatives ht hs).loadCharge ρ (load ∘ H.node) := by
  let d := H.derivatives ht hs
  let P := H.toPath.law (H.length + 1) (boundarySign H.boundary) t
  let C := d.loadCharge ρ (load ∘ H.node)
  let S (y : Bool) := ∑ j ∈ range H.length, H.fieldDeltaTerm ht hs ρ load y (j + 1)
  have hn : P true + P false = 1 := H.toPath.law_normalized _ _ _
  have hm : P true * S true + P false * S false =
      d.potentialFieldIncrease (boundarySign H.boundary) (H.remainingCoeff ρ load) := by
    unfold S
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    unfold Path.Derivatives.potentialFieldIncrease
    refine sum_congr rfl fun j _ => ?_
    simp only [fieldDeltaTerm, binaryMean]
    linear_combination
      -(H.remainingCoeff ρ load (j + 1) * (d.fieldDot (j + 1)) ^ 2) * hn
  simp only [binaryMean, H.probability_eq_law ht, H.potential_delta_eq ht hs]
  change P true * (S true - C) + P false * (S false - C) =
    d.potentialFieldIncrease _ _ - C
  rw [← hm]
  linear_combination -C * hn

theorem actual_potential_drift (H : F.HiddenPath known x) {t θ L : ℝ}
    (ht : F.ValidAt t) (hs : F.SmoothAt t) (load : V → ℝ) {terminal : ℕ → Bool}
    (h : Path.Bounds (H.derivatives ht hs) θ L terminal)
    (hx : load x ≤ 2)
    (hanc : ∀ j, 1 ≤ j → j ≤ H.length →
      0 ≤ load (H.node j) ∧ load (H.node j) + (L * θ) ^ (2 * j) ≤ 3) :
    binaryMean (F.probability known t x) (fun y =>
      F.potential (observe known x y) t (H.loadAfter (L * θ) load) - F.potential known t load) ≤
      -(H.derivatives ht hs).fieldEnergy (L * θ) +
        (1920 / L) * (H.derivatives ht hs).energy (L * θ) L terminal := by
  rw [H.expected_potential_delta_eq ht hs]
  exact h.potential_drift (boundarySign H.boundary) (load ∘ H.node) (by simpa [H.start] using hx) hanc

end HiddenPath

end

end GreedyMIS.Disclosure.Forest
