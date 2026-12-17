module

public import GreedyMIS.DisclosureForestCut

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Forest V)

theorem scopedWeight_observe_of_not_mem {known : Known V} {root : Option V} {x : V}
    (hx : x ∉ F.nodes root) (y : Bool) (t : ℝ) (a : Assignment V) :
    F.scopedWeight (observe known x y) root t a = F.scopedWeight known root t a := by
  unfold scopedWeight
  refine prod_congr rfl fun v hv => ?_
  have hvx : v ≠ x := fun he => hx (he ▸ hv)
  simp [factor, knownFactor, observe_of_ne known y hvx]

theorem scopedWeight_observe_of_mem {known : Known V} {root : Option V} {x : V}
    (hx : x ∈ F.nodes root) (hk : known x = none) (y : Bool) (t : ℝ) (a : Assignment V) :
    F.scopedWeight (observe known x y) root t a =
      pin x y a * F.scopedWeight known root t a := by
  unfold scopedWeight
  rw [← prod_erase_mul _ (F.factor (observe known x y) root t a) hx,
    ← prod_erase_mul _ (F.factor known root t a) hx]
  have heq : (∏ v ∈ (F.nodes root).erase x, F.factor (observe known x y) root t a v) =
      ∏ v ∈ (F.nodes root).erase x, F.factor known root t a v := by
    refine prod_congr rfl fun v hv => ?_
    simp [factor, knownFactor, observe_of_ne known y (mem_erase.mp hv).1]
  rw [heq]
  rw [show F.factor (observe known x y) root t a x =
      pin x y a * (if some x = root then 1 else F.edge x t a) by simp [factor, knownFactor],
    show F.factor known root t a x =
      (if some x = root then 1 else F.edge x t a) by simp [factor, knownFactor, hk]]
  ring

/-- In the global posterior an observation multiplies the old unnormalized
product by exactly the pin indicator, with no change to any link. -/
theorem weight_observe {known : Known V} {x : V} (hx : known x = none) (y : Bool) (t : ℝ)
    (a : Assignment V) :
    F.weight (observe known x y) t a = pin x y a * F.weight known t a :=
  F.scopedWeight_observe_of_mem (by simp) hx y t a

theorem mass_observe_of_mem {known : Known V} {root : Option V} {x : V}
    (hx : x ∈ F.nodes root) (hk : known x = none) (y : Bool) (t : ℝ) (f : Assignment V → ℝ) :
    F.mass (observe known x y) root t f = F.mass known root t (fun a => f a * pin x y a) := by
  unfold mass
  congr 1
  funext a
  rw [F.scopedWeight_observe_of_mem hx hk y t a]
  ring

theorem field_observe_of_not_desc {known : Known V} {x v : V} (h : ¬ F.Desc v x)
    (y : Bool) (t : ℝ) : F.field (observe known x y) v t = F.field known v t := by
  have hne : x ∉ F.nodes (some v) := fun hx => h (F.mem_nodes_some.mp hx)
  simp only [field, subtreeWeight, mass, F.scopedWeight_observe_of_not_mem hne y t]

theorem subtreeWeight_observe_eq_mul_conditional {known : Known V} {x v : V} {t : ℝ}
    (ht : F.ValidAt t) (hx : F.Desc v x) (hk : known x = none) (hv : known v = none)
    (y s : Bool) :
    F.subtreeWeight (observe known x y) v t s =
      F.subtreeWeight known v t s * F.subtreeConditional known v t s x y := by
  unfold subtreeConditional conditionalSign subtreeWeight
  rw [F.mass_observe_of_mem (F.mem_nodes_some.mpr hx) hk]
  exact (mul_div_cancel₀ _ (F.mass_pin_pos (some v) ht hv s).ne').symm

private theorem subtreeField_scale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    subtreeField (c * a) (c * b) = subtreeField a b := by
  rw [mul_comm c a, mul_comm c b, subtreeField_mul ha hb hc hc]
  simp [subtreeField, halfDiff]

/-- A fixed intermediate sign separates the subtree below it from the
ancestor's field. The pinned inner mass cancels from the ancestor's log odds. -/
theorem field_observe_of_known_separator {known : Known V} {x c v : V} {t : ℝ}
    (ht : F.ValidAt t) (hx : F.Desc c x) (hcut : F.IsCut (some v) c)
    {s : Bool} (hc : known c = some s) (hk : known x = none) (hv : known v = none) (y : Bool) :
    F.field (observe known x y) v t = F.field known v t := by
  let A := F.mass known (some c) t (pin c s)
  let A' := F.mass known (some c) t (fun a => pin c s a * pin x y a)
  let B (r : Bool) := F.cutExterior known (some v) c t s (pin v r)
  have hvo : ¬ F.Desc c v := F.cut_root_not_desc hcut rfl
  have hpin (r : Bool) := depends_pin ((F.Desc c : Set V)ᶜ) hvo r
  have hbefore (r : Bool) : F.subtreeWeight known v t r = A * B r := by
    unfold subtreeWeight
    rw [← F.mass_pin_known_eq hcut.inside hc]
    have h := F.mass_cut_pin (known := known) hcut t s (depends_const _ 1) (hpin r)
    simpa only [mul_one] using h
  have hafter (r : Bool) : F.subtreeWeight (observe known x y) v t r = A' * B r := by
    have hxd : x ∈ F.nodes (some v) :=
      F.mem_nodes_some.mpr (F.desc_trans (F.mem_nodes_some.mp hcut.inside) hx)
    unfold subtreeWeight
    rw [F.mass_observe_of_mem hxd hk, ← F.mass_pin_known_eq hcut.inside hc]
    have he : (fun a => pin c s a * (pin v r a * pin x y a)) =
        fun a => pin c s a * pin x y a * pin v r a := by funext a; ring
    rw [he, F.mass_cut_pin hcut t s (depends_pin (F.Desc c : Set V) hx y) (hpin r)]
  have hposA : 0 < A := by
    refine F.mass_pos_of ht (pin_nonneg c s) (baseAssignment_agrees known) ?_
    simp [pin, baseAssignment, hc]
  have hposA' : 0 < A' := by
    have hcx : c ≠ x := by rintro rfl; rw [hk] at hc; contradiction
    refine F.mass_pos_of ht (fun a => mul_nonneg (pin_nonneg c s a) (pin_nonneg x y a))
      (agrees_update (baseAssignment_agrees known) hk y) ?_
    simp [pin, Function.update_of_ne hcx, baseAssignment, hc]
  have hposB (r : Bool) : 0 < B r := by
    have hp : 0 < F.subtreeWeight known v t r := F.mass_pin_pos (some v) ht hv r
    rw [hbefore] at hp
    exact (mul_pos_iff_of_pos_left hposA).mp hp
  simp only [field, hafter, hbefore,
    subtreeField_scale (hposB true) (hposB false) hposA,
    subtreeField_scale (hposB true) (hposB false) hposA']

end

end GreedyMIS.Disclosure.Forest
