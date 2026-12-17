module

public import GreedyMIS.DisclosureForest

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Forest V)

/-- A subtree cut inside a larger subtree, or inside the whole forest. -/
structure IsCut (root : Option V) (c : V) : Prop where
  inside : c ∈ F.nodes root
  strict : root ≠ some c

omit [DecidableEq V] in
theorem cut_none (c : V) : F.IsCut none c := ⟨by simp, by simp⟩

omit [DecidableEq V] in
theorem cut_parent {c p : V} (hp : F.parent c = some p) : F.IsCut (some p) c := by
  refine ⟨F.mem_nodes_some.mpr (F.desc_of_parent (F.desc_self p) hp), ?_⟩
  intro h
  have hr := F.parent_rank hp
  cases Option.some.inj h
  omega

omit [DecidableEq V] in
theorem cut_root_not_desc {root : Option V} {c v : V} (h : F.IsCut root c)
    (hv : root = some v) : ¬ F.Desc c v := by
  subst root
  have hne : c ≠ v := fun he => h.strict (congrArg some he).symm
  have h₁ := F.rank_lt_of_desc (F.mem_nodes_some.mp h.inside) hne
  exact fun h₂ => (not_lt_of_ge (F.rank_le_of_desc h₂)) h₁

omit [DecidableEq V] in
private theorem parent_mem_nodes {root : Option V} {v p : V}
    (hv : v ∈ F.nodes root) (hne : some v ≠ root) (hp : F.parent v = some p) :
    p ∈ F.nodes root := by
  cases root with
  | none => simp
  | some c =>
    have hvne : v ≠ c := fun he => hne (congrArg some he)
    obtain ⟨q, hq, hd⟩ := F.parent_in_desc (F.mem_nodes_some.mp hv) hvne
    have he : p = q := Option.some.inj (hp.symm.trans hq)
    exact F.mem_nodes_some.mpr (he.symm ▸ hd)

omit [Fintype V] [DecidableEq V] in
private theorem knownFactor_congr {known : Known V} {a b : Assignment V} {v : V}
    (hv : a v = b v) : knownFactor known v a = knownFactor known v b := by
  cases hk : known v <;> simp [knownFactor, hk, pin, hv]

omit [Fintype V] in
private theorem factor_congr {known : Known V} {root : Option V} {t : ℝ} {a b : Assignment V}
    {v : V} (hv : a v = b v)
    (hp : ∀ p, some v ≠ root → F.parent v = some p → a p = b p) :
    F.factor known root t a v = F.factor known root t b v := by
  unfold factor
  rw [knownFactor_congr hv]
  by_cases hr : some v = root
  · simp [hr]
  · cases h : F.parent v with
    | none => simp [hr, edge, edgeTo, h]
    | some p => simp [hr, edge, edgeTo, h, hv, hp p hr h]

theorem depends_scopedWeight (known : Known V) (root : Option V) (t : ℝ) :
    Depends {v | v ∈ F.nodes root} (F.scopedWeight known root t) := by
  intro a b h
  unfold scopedWeight
  exact prod_congr rfl fun v hv =>
    F.factor_congr (h hv) (fun p hr hp => h (F.parent_mem_nodes hv hr hp))

def outsideWeight (known : Known V) (root : Option V) (c : V) (t : ℝ)
    (a : Assignment V) : ℝ :=
  ∏ v ∈ F.nodes root \ F.nodes (some c), F.factor known root t a v

theorem depends_outsideWeight (known : Known V) (root : Option V) (c : V) (t : ℝ) :
    Depends (F.Desc c : Set V)ᶜ (F.outsideWeight known root c t) := by
  intro a b h
  unfold outsideWeight
  refine prod_congr rfl fun v hv => ?_
  have hn : ¬ F.Desc c v := fun hd => (mem_sdiff.mp hv).2 (F.mem_nodes_some.mpr hd)
  exact F.factor_congr (h hn) fun _ _ hp => h (fun hd => hn (F.desc_of_parent hd hp))

omit [Fintype V] [DecidableEq V] in
theorem depends_edgeTo (c : V) (t : ℝ) (r : Bool) :
    Depends (F.Desc c : Set V)ᶜ (fun a => F.edgeTo c t a r) := by
  intro a b h
  cases hp : F.parent c with
  | none => simp [edgeTo, hp]
  | some p => simp [edgeTo, hp, h (F.parent_not_desc hp)]

theorem scopedWeight_split {root : Option V} {c : V} (h : F.IsCut root c)
    (known : Known V) (t : ℝ) (a : Assignment V) :
    F.scopedWeight known root t a =
      F.scopedWeight known (some c) t a * F.edge c t a * F.outsideWeight known root c t a := by
  have hfactor (v : V) (hv : v ∈ F.nodes (some c)) :
      F.factor known root t a v =
        F.factor known (some c) t a v * (if v = c then F.edge c t a else 1) := by
    have hn : some v ≠ root := fun he => F.cut_root_not_desc h he.symm (F.mem_nodes_some.mp hv)
    by_cases hvc : v = c
    · subst v
      simp [factor, hn]
    · simp [factor, hn, hvc]
  have hprod :
      (∏ v ∈ F.nodes (some c), F.factor known root t a v) =
        F.scopedWeight known (some c) t a * F.edge c t a := by
    have heq := prod_congr (s₁ := F.nodes (some c)) rfl hfactor
    rw [heq, prod_mul_distrib]
    simp [scopedWeight, F.mem_nodes_some]
  unfold outsideWeight
  rw [← hprod]
  unfold scopedWeight
  rw [mul_comm, prod_sdiff (F.nodes_subset_of_mem h.inside)]

def cutExterior (known : Known V) (root : Option V) (c : V) (t : ℝ) (r : Bool)
    (O : Assignment V → ℝ) : ℝ :=
  assignmentMean (fun a => (O a * F.edgeTo c t a r) * F.outsideWeight known root c t a)

/-- Once the cut vertex is pinned, its incoming link belongs entirely to the
exterior factor. Arbitrary events on either side of the cut factor exactly. -/
theorem mass_cut_pin {known : Known V} {root : Option V} {c : V} (h : F.IsCut root c)
    (t : ℝ) (r : Bool) {E O : Assignment V → ℝ}
    (hE : Depends (F.Desc c : Set V) E) (hO : Depends (F.Desc c : Set V)ᶜ O) :
    F.mass known root t (fun a => pin c r a * E a * O a) =
      F.mass known (some c) t (fun a => pin c r a * E a) * F.cutExterior known root c t r O := by
  have hs : Depends (F.Desc c : Set V) (F.scopedWeight known (some c) t) := by
    intro a b hab
    exact F.depends_scopedWeight known (some c) t a b (fun _ hv => hab (F.mem_nodes_some.mp hv))
  have hi := ((depends_pin (F.Desc c : Set V) (F.desc_self c) r).mul hE).mul hs
  have ho := (hO.mul (F.depends_edgeTo c t r)).mul (F.depends_outsideWeight known root c t)
  unfold mass cutExterior
  rw [← assignmentMean_mul_of_cut _ _ _ hi ho]
  congr 1
  funext a
  rw [F.scopedWeight_split h known t a]
  by_cases ha : a c = r
  · simp [pin, ha, edge]
    ring
  · simp [pin, ha]

/-- An absent parent gives an empty boundary event; an actual parent gives a pin. -/
def boundaryEvent (b : Option (V × Bool)) (a : Assignment V) : ℝ :=
  match b with
  | none => 1
  | some (p, s) => pin p s a

def boundarySign (b : Option (V × Bool)) : Bool := (b.map Prod.snd).getD false

def tilt (c : V) (t : ℝ) (s r : Bool) : ℝ := 1 + F.incomingBeta c t * sign s * sign r

omit [Fintype V] [DecidableEq V] in
theorem tilt_pos {t : ℝ} (ht : F.ValidAt t) (c : V) (s r : Bool) : 0 < F.tilt c t s r := by
  cases hp : F.parent c with
  | none => simp [tilt, incomingBeta, hp]
  | some p => simpa [tilt, incomingBeta, hp, link] using F.link_pos ht c s r

omit [Fintype V] [DecidableEq V] in
theorem depends_boundaryEvent {c : V} {b : Option (V × Bool)}
    (hb : F.parent c = b.map Prod.fst) :
    Depends (F.Desc c : Set V)ᶜ (boundaryEvent b) := by
  cases b with
  | none => exact depends_const _ 1
  | some ps => exact depends_pin _ (F.parent_not_desc hb) ps.2

def outsideMass (known : Known V) (root : Option V) (c : V) (t : ℝ)
    (O : Assignment V → ℝ) : ℝ := assignmentMean (fun a => O a * F.outsideWeight known root c t a)

theorem cutExterior_boundary {known : Known V} {root : Option V} {c : V}
    {b : Option (V × Bool)} (hb : F.parent c = b.map Prod.fst) (t : ℝ) (r : Bool) :
    F.cutExterior known root c t r (boundaryEvent b) =
      F.tilt c t (boundarySign b) r * F.outsideMass known root c t (boundaryEvent b) := by
  unfold cutExterior outsideMass
  rw [← assignmentMean_const_mul]
  congr 1
  funext a
  cases b with
  | none => simp [boundaryEvent, tilt, incomingBeta, edgeTo, hb]
  | some ps =>
    obtain ⟨p, s⟩ := ps
    change F.parent c = some p at hb
    by_cases ha : a p = s
    · simp [boundaryEvent, boundarySign, pin, ha, tilt, incomingBeta, edgeTo, hb, link]
    · simp [boundaryEvent, pin, ha]

theorem mass_cut_boundary {known : Known V} {root : Option V} {c : V} (h : F.IsCut root c)
    {b : Option (V × Bool)} (hb : F.parent c = b.map Prod.fst) (t : ℝ)
    (r : Bool) {E : Assignment V → ℝ} (hE : Depends (F.Desc c : Set V) E) :
    F.mass known root t (fun a => pin c r a * E a * boundaryEvent b a) =
      F.mass known (some c) t (fun a => pin c r a * E a) *
        (F.tilt c t (boundarySign b) r * F.outsideMass known root c t (boundaryEvent b)) := by
  rw [F.mass_cut_pin h t r hE (F.depends_boundaryEvent hb), F.cutExterior_boundary hb]

def conditionalSign (known : Known V) (root : Option V) (t : ℝ) (v : V) (s : Bool)
    (x : V) (y : Bool) : ℝ :=
  F.mass known root t (fun a => pin v s a * pin x y a) / F.mass known root t (pin v s)

def subtreeConditional (known : Known V) (v : V) (t : ℝ) (s : Bool) (x : V) (y : Bool) : ℝ :=
  F.conditionalSign known (some v) t v s x y

theorem conditionalSign_eq_subtree {known : Known V} {root : Option V} {c x : V}
    (h : F.IsCut root c) (hx : F.Desc c x) {t : ℝ} (ht : F.ValidAt t)
    (hc : known c = none) (s y : Bool) :
    F.conditionalSign known root t c s x y = F.subtreeConditional known c t s x y := by
  have hnum := F.mass_cut_pin (known := known) h t s (depends_pin (F.Desc c : Set V) hx y)
    (depends_const _ 1)
  have hden := F.mass_cut_pin (known := known) h t s (depends_const _ 1) (depends_const _ 1)
  simp only [mul_one] at hnum hden
  have hn : F.cutExterior known root c t s (fun _ => 1) ≠ 0 := by
    intro hz
    have hpos := F.mass_pin_pos root ht hc s
    rw [hden, hz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  unfold subtreeConditional conditionalSign
  rw [hnum, hden, mul_div_mul_right _ _ hn]

theorem subtreeConditional_self (known : Known V) {t : ℝ} (ht : F.ValidAt t)
    {v : V} (hv : known v = none) (s y : Bool) :
    F.subtreeConditional known v t s v y = if y = s then 1 else 0 := by
  unfold subtreeConditional conditionalSign
  have hm : (fun a => pin v s a * pin v y a) =
      fun a => (if y = s then 1 else 0) * pin v s a := by
    funext a
    rw [mul_comm, pin_mul_same]
  rw [hm, F.mass_const_mul, mul_div_assoc, div_self (F.mass_pin_pos (some v) ht hv s).ne', mul_one]

theorem tilted_plus_eq {known : Known V} {c : V} {t : ℝ} (ht : F.ValidAt t)
    (hc : known c = none) (s : Bool) :
    (F.subtreeWeight known c t true * F.tilt c t s true) /
      (F.subtreeWeight known c t true * F.tilt c t s true +
        F.subtreeWeight known c t false * F.tilt c t s false) =
      plusWeight (F.field known c t + sign s * F.incomingField c t) := by
  have ha : 0 < F.subtreeWeight known c t true := F.mass_pin_pos (some c) ht hc true
  have hm : 0 < F.subtreeWeight known c t false := F.mass_pin_pos (some c) ht hc false
  have hb : |F.incomingBeta c t| < 1 := by
    cases hp : F.parent c with
    | none => simp [incomingBeta, hp]
    | some p => simpa [incomingBeta, hp] using ht c
  have hfield := subtreeField_incoming_link ha hm hb s
  have hfalse : F.tilt c t s false = 1 - F.incomingBeta c t * sign s := by
    simp [tilt, sign, sub_eq_add_neg]
  have htrue : F.tilt c t s true = 1 + F.incomingBeta c t * sign s := by simp [tilt, sign]
  unfold field incomingField
  rw [← hfield, ← hfalse, ← htrue]
  exact (plusWeight_subtreeField (mul_pos ha (F.tilt_pos ht c s true))
    (mul_pos hm (F.tilt_pos ht c s false))).symm

/-- The conditional transition at a cut vertex is the binary field transition
from the analytic path; both the likelihood and the averaging law come from
the original assignment product. -/
theorem boundaryConditional_eq_mix {known : Known V} {root : Option V} {c x : V}
    (h : F.IsCut root c) (hx : F.Desc c x) {b : Option (V × Bool)}
    (hb : F.parent c = b.map Prod.fst) {t : ℝ} (ht : F.ValidAt t)
    (hc : known c = none) (hd : F.mass known root t (boundaryEvent b) ≠ 0) (y : Bool) :
    F.mass known root t (fun a => pin x y a * boundaryEvent b a) /
        F.mass known root t (boundaryEvent b) =
      mix (plusWeight (F.field known c t + sign (boundarySign b) * F.incomingField c t))
        (F.subtreeConditional known c t true x y) (F.subtreeConditional known c t false x y) := by
  let A (r : Bool) := F.mass known (some c) t (fun a => pin c r a * pin x y a)
  let W (r : Bool) := F.subtreeWeight known c t r
  let B (r : Bool) := F.tilt c t (boundarySign b) r
  let O := F.outsideMass known root c t (boundaryEvent b)
  have hnum : F.mass known root t (fun a => pin x y a * boundaryEvent b a) =
      A true * (B true * O) + A false * (B false * O) := by
    rw [F.mass_split known root t _ c]
    simp only [← mul_assoc]
    rw [F.mass_cut_boundary h hb t true (depends_pin (F.Desc c : Set V) hx y),
      F.mass_cut_boundary h hb t false (depends_pin (F.Desc c : Set V) hx y)]
    simp only [mul_assoc, A, B, O]
  have hden : F.mass known root t (boundaryEvent b) =
      W true * (B true * O) + W false * (B false * O) := by
    rw [F.mass_split known root t _ c]
    have hcut (r : Bool) := F.mass_cut_boundary (known := known) h hb t r (depends_const _ 1)
    simp only [mul_one] at hcut
    rw [hcut true, hcut false]
    rfl
  have hO : O ≠ 0 := fun he => hd (by rw [hden, he]; ring)
  have hW (r : Bool) : 0 < W r := F.mass_pin_pos (some c) ht hc r
  have hB (r : Bool) : 0 < B r := F.tilt_pos ht c (boundarySign b) r
  have hS : 0 < W true * B true + W false * B false :=
    add_pos (mul_pos (hW _) (hB _)) (mul_pos (hW _) (hB _))
  have hS' : B true * W true + B false * W false ≠ 0 := by simpa only [mul_comm] using hS.ne'
  rw [hnum, hden]
  rw [← F.tilted_plus_eq ht hc (boundarySign b)]
  change (A true * (B true * O) + A false * (B false * O)) /
      (W true * (B true * O) + W false * (B false * O)) =
    mix (W true * B true / (W true * B true + W false * B false))
      (A true / W true) (A false / W false)
  rw [show W true * (B true * O) + W false * (B false * O) =
    (W true * B true + W false * B false) * O by ring]
  unfold mix
  field_simp [hO, hS.ne', hS', (hW true).ne', (hW false).ne']
  ring

end

end GreedyMIS.Disclosure.Forest
