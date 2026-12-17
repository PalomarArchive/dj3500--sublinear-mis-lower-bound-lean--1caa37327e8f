module

public import GreedyMIS.DisclosureForestUpdate

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

variable {V : Type*}

/-- A maximal hidden path from `x`. The boundary is either absent (a root)
or the first known parent, together with its observed sign. -/
structure HiddenPath (F : Forest V) (known : Known V) (x : V) where
  length : ℕ
  node : ℕ → V
  start : node 0 = x
  step : ∀ j < length, F.parent (node j) = some (node (j + 1))
  hidden : ∀ j ≤ length, known (node j) = none
  boundary : Option (V × Bool)
  boundary_parent : F.parent (node length) = boundary.map Prod.fst
  boundary_known : ∀ p s, boundary = some (p, s) → known p = some s

namespace HiddenPath

variable {F : Forest V} {known : Known V} {x : V}

def single (hx : known x = none) (b : Option (V × Bool))
    (hb : F.parent x = b.map Prod.fst) (hk : ∀ p s, b = some (p, s) → known p = some s) :
    F.HiddenPath known x where
  length := 0
  node := fun _ => x
  start := rfl
  step := fun j hj => (Nat.not_lt_zero j hj).elim
  hidden := fun _ _ => hx
  boundary := b
  boundary_parent := hb
  boundary_known := hk

def prepend {p : V} (H : F.HiddenPath known p) (hp : F.parent x = some p)
    (hx : known x = none) : F.HiddenPath known x where
  length := H.length + 1
  node
    | 0 => x
    | j + 1 => H.node j
  start := rfl
  step := by
    intro j hj
    cases j with
    | zero => simpa only [H.start] using hp
    | succ j => exact H.step j (by omega)
  hidden := by
    intro j hj
    cases j with
    | zero => exact hx
    | succ j => exact H.hidden j (by omega)
  boundary := H.boundary
  boundary_parent := H.boundary_parent
  boundary_known := H.boundary_known

theorem up_eq (H : F.HiddenPath known x) {j : ℕ} (hj : j ≤ H.length) :
    F.up j x = some (H.node j) := by
  induction j with
  | zero => simp [H.start]
  | succ j ih =>
    have hp := H.step j (by omega)
    rw [F.up_add, ih (by omega)]
    simp [Forest.up, hp]

theorem desc_node (H : F.HiddenPath known x) {j : ℕ} (hj : j ≤ H.length) : F.Desc (H.node j) x :=
  ⟨j, H.up_eq hj⟩

theorem source_hidden (H : F.HiddenPath known x) : known x = none := by
  simpa only [H.start] using H.hidden 0 (Nat.zero_le _)

theorem up_boundary (H : F.HiddenPath known x) :
    F.up (H.length + 1) x = H.boundary.map Prod.fst := by
  rw [F.up_add, H.up_eq le_rfl]
  have hp := H.boundary_parent
  cases h : F.parent (H.node H.length) <;> simpa [Forest.up, h] using hp

theorem node_injective (H : F.HiddenPath known x) :
    Function.Injective (fun j : Fin (H.length + 1) => H.node j.val) := by
  have hcase (i j : Fin (H.length + 1)) (hij : i.val ≤ j.val) (he : H.node i.val = H.node j.val) :
      i.val = j.val := by
    have hi := H.up_eq (Nat.le_of_lt_succ i.isLt)
    have hj := H.up_eq (Nat.le_of_lt_succ j.isLt)
    have hp : F.up (j.val - i.val) (H.node i.val) = some (H.node j.val) := by
      have h := calc
        (F.up i.val x).bind (F.up (j.val - i.val)) = F.up (i.val + (j.val - i.val)) x :=
          (F.up_add _ _ _).symm
        _ = _ := by rw [Nat.add_sub_of_le hij, hj]
      simpa only [hi, Option.bind_some] using h
    have hr := F.up_rank hp
    rw [he] at hr
    omega
  intro i j h
  rcases le_total i.val j.val with hle | hge
  · exact Fin.ext (hcase i j hle h)
  · exact Fin.ext (hcase j i hge h.symm).symm

end HiddenPath

/-- Ranking supplies a maximal hidden path for every hidden starting sign. -/
theorem hiddenPath_exists (F : Forest V) (known : Known V) (x : V) (hx : known x = none) :
    Nonempty (F.HiddenPath known x) := by
  revert hx
  refine (measure F.rank).wf.induction (C := fun v => known v = none → Nonempty (F.HiddenPath known v)) x ?_
  intro v ih hv
  cases hp : F.parent v with
  | none => exact ⟨HiddenPath.single hv none hp (by simp)⟩
  | some p =>
    cases hk : known p with
    | none =>
      obtain ⟨H⟩ := ih p (F.parent_rank hp) hk
      exact ⟨H.prepend hp hv⟩
    | some s =>
      refine ⟨HiddenPath.single hv (some (p, s)) hp ?_⟩
      intro u r he
      cases he
      exact hk

namespace HiddenPath

variable [DecidableEq V] [Fintype V] {F : Forest V} {known : Known V} {x : V}

/-- The analytic path uses the actual subtree log odds and incoming links. -/
def toPath (H : F.HiddenPath known x) : Path where
  field := fun j => F.field known (H.node j)
  link := fun j => F.incomingField (H.node j)

theorem law_eq_subtreeConditional (H : F.HiddenPath known x) {j : ℕ} (hj : j ≤ H.length)
    {t : ℝ} (ht : F.ValidAt t) (s y : Bool) :
    H.toPath.law j s t y = F.subtreeConditional known (H.node j) t s x y := by
  induction j generalizing s with
  | zero =>
    change (if y = s then 1 else 0) = F.subtreeConditional known (H.node 0) t s x y
    rw [H.start, F.subtreeConditional_self known ht H.source_hidden]
  | succ j ih =>
    have hp := H.step j (by omega)
    have hmix := F.boundaryConditional_eq_mix (known := known) (F.cut_parent hp)
      (H.desc_node (by omega : j ≤ H.length)) (b := some (H.node (j + 1), s)) hp ht
      (H.hidden j (by omega)) (F.mass_pin_pos (some (H.node (j + 1))) ht (H.hidden (j + 1) hj) s).ne' y
    have hleft :
        F.mass known (some (H.node (j + 1))) t
          (fun a => pin x y a * boundaryEvent (some (H.node (j + 1), s)) a) /
          F.mass known (some (H.node (j + 1))) t (boundaryEvent (some (H.node (j + 1), s))) =
        F.subtreeConditional known (H.node (j + 1)) t s x y := by
      simp only [boundaryEvent, subtreeConditional, conditionalSign, mul_comm (pin x y _)]
      rfl
    rw [hleft] at hmix
    rw [Path.law_succ, ih (by omega) true, ih (by omega) false]
    exact hmix.symm

theorem conditionalSign_eq_law (H : F.HiddenPath known x) {j : ℕ} (hj : j ≤ H.length)
    {t : ℝ} (ht : F.ValidAt t) (s y : Bool) :
    F.conditionalSign known none t (H.node j) s x y = H.toPath.law j s t y := by
  rw [F.conditionalSign_eq_subtree (F.cut_none _) (H.desc_node hj) ht (H.hidden j hj),
    H.law_eq_subtreeConditional hj ht]

theorem mass_boundary_eq (H : F.HiddenPath known x) (t : ℝ) (f : Assignment V → ℝ) :
    F.mass known none t (fun a => f a * boundaryEvent H.boundary a) = F.mass known none t f := by
  cases hb : H.boundary with
  | none => simp [boundaryEvent]
  | some ps =>
    obtain ⟨p, s⟩ := ps
    simpa only [boundaryEvent, mul_comm] using
      F.mass_pin_known_eq (t := t) (root := none) (by simp : p ∈ F.nodes none)
        (H.boundary_known p s hb) f

/-- The actual outcome law, averaged with the known parent (or no incoming
link at a root), is the last binary-path law. -/
theorem probability_eq_law (H : F.HiddenPath known x) {t : ℝ} (ht : F.ValidAt t) (y : Bool) :
    F.probability known t x y = H.toPath.law (H.length + 1) (boundarySign H.boundary) t y := by
  have hb : F.mass known none t (boundaryEvent H.boundary) = F.mass known none t (fun _ => 1) := by
    simpa only [one_mul] using H.mass_boundary_eq t (fun _ => 1)
  have h := F.boundaryConditional_eq_mix (known := known) (F.cut_none _)
    (H.desc_node le_rfl) H.boundary_parent ht (H.hidden _ le_rfl)
    (hb ▸ (F.mass_one_pos none ht).ne') y
  rw [H.mass_boundary_eq t (pin x y), hb] at h
  rw [Path.law_succ, H.law_eq_subtreeConditional le_rfl ht, H.law_eq_subtreeConditional le_rfl ht]
  exact h

/-- Conditioning on the observed sign multiplies each of the two subtree
weights by the corresponding conditional likelihood. Their log odds therefore
increase by the actual `Path.update`. -/
theorem field_observe_eq_add_update (H : F.HiddenPath known x) {j : ℕ}
    (hj₀ : 0 < j) (hj : j ≤ H.length) {t : ℝ} (ht : F.ValidAt t) (y : Bool) :
    F.field (observe known x y) (H.node j) t =
      F.field known (H.node j) t + H.toPath.update y j t := by
  cases j with
  | zero => omega
  | succ j =>
    have hweight (s : Bool) := F.subtreeWeight_observe_eq_mul_conditional ht (H.desc_node hj)
      H.source_hidden (H.hidden (j + 1) hj) y s
    unfold field
    rw [hweight true, hweight false, ← H.law_eq_subtreeConditional hj ht true,
      ← H.law_eq_subtreeConditional hj ht false]
    exact H.toPath.subtreeField_after_disclosure y j t
      (F.mass_pin_pos _ ht (H.hidden _ hj) true) (F.mass_pin_pos _ ht (H.hidden _ hj) false)

theorem field_observe_eq_of_off_path (H : F.HiddenPath known x) {v : V}
    (hv : known v = none) (hout : ∀ j ≤ H.length, H.node j ≠ v)
    {t : ℝ} (ht : F.ValidAt t) (y : Bool) :
    F.field (observe known x y) v t = F.field known v t := by
  by_cases hx : F.Desc v x
  · obtain ⟨i, hi⟩ := hx
    have hlarge : H.length + 1 ≤ i := by
      by_contra hn
      have hi' : i ≤ H.length := by omega
      exact hout i hi' (Option.some.inj ((H.up_eq hi').symm.trans hi))
    have htail : (F.up (H.length + 1) x).bind (F.up (i - (H.length + 1))) = some v := by
      rwa [← F.up_add, Nat.add_sub_of_le hlarge]
    rw [H.up_boundary] at htail
    cases hb : H.boundary with
    | none => simp [hb] at htail
    | some ps =>
      obtain ⟨c, s⟩ := ps
      have hc : known c = some s := H.boundary_known c s hb
      have hcv : c ≠ v := fun he => by rw [he, hv] at hc; contradiction
      have hd : F.Desc v c := ⟨_, by simpa [hb] using htail⟩
      have hdx : F.Desc c x := ⟨H.length + 1, by rw [H.up_boundary, hb]; rfl⟩
      exact F.field_observe_of_known_separator ht hdx
        ⟨F.mem_nodes_some.mpr hd, fun he => hcv (Option.some.inj he).symm⟩ hc H.source_hidden hv y
  · exact F.field_observe_of_not_desc hx y t

end HiddenPath

end

end GreedyMIS.Disclosure.Forest
