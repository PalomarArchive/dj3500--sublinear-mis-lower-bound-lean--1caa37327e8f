module

public import GreedyMIS.DisclosureForestPath
public import GreedyMIS.Disclosure

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

open Finset Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Forest V)

def SmoothAt (t : ℝ) : Prop := ∀ v, DifferentiableAt ℝ (F.beta v) t

omit [DecidableEq V] in
theorem eventually_validAt {t : ℝ} (ht : F.ValidAt t) (hs : F.SmoothAt t) :
    ∀ᶠ z in 𝓝 t, F.ValidAt z := by
  have he (v : V) : ∀ᶠ z in 𝓝 t, |F.beta v z| < 1 :=
    (hs v).continuousAt.abs.eventually_lt continuousAt_const (ht v)
  have h := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set V).Finite)).mpr
    (fun v _ => he v)
  exact h.mono (fun _ hz v => hz v (Set.mem_univ _))

omit [Fintype V] [DecidableEq V] in
theorem differentiableAt_incomingBeta {t : ℝ} (hs : F.SmoothAt t) (v : V) :
    DifferentiableAt ℝ (F.incomingBeta v) t := by
  change DifferentiableAt ℝ (fun z => F.incomingBeta v z) t
  cases hp : F.parent v with
  | none =>
    simpa only [incomingBeta, hp] using
      (show DifferentiableAt ℝ (fun _ : ℝ => (0 : ℝ)) t from differentiableAt_const 0)
  | some p =>
    simpa only [incomingBeta, hp] using hs v

omit [Fintype V] [DecidableEq V] in
theorem differentiableAt_incomingField {t : ℝ} (ht : F.ValidAt t) (hs : F.SmoothAt t) (v : V) :
    DifferentiableAt ℝ (F.incomingField v) t := by
  have hβ : |F.incomingBeta v t| < 1 := by cases h : F.parent v <;> simp [incomingBeta, h, ht v]
  exact (hasDerivAt_parameterized_linkField hβ (F.differentiableAt_incomingBeta hs v).hasDerivAt)
    |>.differentiableAt

omit [Fintype V] [DecidableEq V] in
theorem differentiableAt_edge {t : ℝ} (hs : F.SmoothAt t) (v : V) (a : Assignment V) :
    DifferentiableAt ℝ (fun z => F.edge v z a) t := by
  cases hp : F.parent v with
  | none =>
    simpa only [edge, edgeTo, hp] using (differentiableAt_const (c := (1 : ℝ)) (x := t))
  | some p =>
    have h := hs v
    simp only [edge, edgeTo, hp, link]
    fun_prop

theorem differentiableAt_scopedWeight {t : ℝ} (hs : F.SmoothAt t) (known : Known V)
    (root : Option V) (a : Assignment V) :
    DifferentiableAt ℝ (fun z => F.scopedWeight known root z a) t := by
  unfold scopedWeight
  refine DifferentiableAt.fun_finsetProd (u := F.nodes root)
    (f := fun v z => F.factor known root z a v) fun v _ => ?_
  by_cases hv : some v = root
  · simp only [factor, hv, ite_true, mul_one]
    exact differentiableAt_const (knownFactor known v a)
  · simpa only [factor, hv, ite_false] using (F.differentiableAt_edge hs v a).const_mul
      (knownFactor known v a)

theorem differentiableAt_mass {t : ℝ} (hs : F.SmoothAt t) (known : Known V) (root : Option V)
    (E : Assignment V → ℝ) : DifferentiableAt ℝ (fun z => F.mass known root z E) t := by
  have hd := DifferentiableAt.sum (u := (univ : Finset (Assignment V)))
    (fun a _ => (F.differentiableAt_scopedWeight hs known root a).const_mul (E a))
  simpa only [mass, assignmentMean, Finset.sum_apply] using
    hd.div_const (Fintype.card (Assignment V) : ℝ)

theorem differentiableAt_field {known : Known V} {v : V} {t : ℝ} (ht : F.ValidAt t)
    (hs : F.SmoothAt t) (hv : known v = none) :
    DifferentiableAt ℝ (F.field known v) t := by
  have hp (s : Bool) := (F.differentiableAt_mass hs known (some v) (pin v s)).log
    (F.mass_pin_pos (some v) ht hv s).ne'
  exact ((hp true).sub (hp false)).div_const 2

namespace HiddenPath

variable {F : Forest V} {known : Known V} {x : V}

/-- The calculus data come from differentiating the finite subtree sums, not
from an assumed differentiable path law. -/
def derivatives (H : F.HiddenPath known x) {t : ℝ} (ht : F.ValidAt t) (hs : F.SmoothAt t) :
    H.toPath.Derivatives t H.length where
  fieldDot j := deriv (F.field known (H.node j)) t
  linkDot j := deriv (F.incomingField (H.node j)) t
  field_hasDerivAt j hj := (F.differentiableAt_field ht hs (H.hidden j hj)).hasDerivAt
  link_hasDerivAt j _ := (F.differentiableAt_incomingField ht hs (H.node j)).hasDerivAt

theorem bounds_of_beta (H : F.HiddenPath known x) {t θ L : ℝ} (ht : F.ValidAt t)
    (hs : F.SmoothAt t) (hθ : 0 ≤ θ) (hL : 4 ≤ L) (hdecay : 2 * θ ≤ 1 / L)
    (terminal : ℕ → Bool) (hβ : ∀ j ≤ H.length, |F.incomingBeta (H.node j) t| ≤ θ)
    (hd : ∀ j ≤ H.length, |deriv (F.incomingBeta (H.node j)) t| ≤ indicator (terminal j)) :
    Path.Bounds (H.derivatives ht hs) θ L terminal :=
  Path.Bounds.of_binary_links _ hθ hL hdecay (fun j => F.incomingBeta (H.node j))
    (fun j => deriv (F.incomingBeta (H.node j)) t) (fun _ _ => rfl) hβ
    (fun j _ => (F.differentiableAt_incomingBeta hs (H.node j)).hasDerivAt) hd

theorem probability_log_hasDerivAt (H : F.HiddenPath known x) {t : ℝ}
    (ht : F.ValidAt t) (hs : F.SmoothAt t) (y : Bool) :
    HasDerivAt (fun z => Real.log (F.probability known z x y))
      (H.toPath.score y H.length (boundarySign H.boundary) t) t := by
  apply ((H.derivatives ht hs).logLaw_hasDerivAt y le_rfl (boundarySign H.boundary)).congr_of_eventuallyEq
  filter_upwards [F.eventually_validAt ht hs] with z hz
  simp only [H.probability_eq_law hz y]

theorem probability_hasDerivAt (H : F.HiddenPath known x) {t : ℝ}
    (ht : F.ValidAt t) (hs : F.SmoothAt t) (y : Bool) :
    HasDerivAt (fun z => F.probability known z x y)
      (F.probability known t x y * H.toPath.score y H.length (boundarySign H.boundary) t) t := by
  have hp {z : ℝ} (hz : F.ValidAt z) : 0 < F.probability known z x y :=
    div_pos (F.mass_pin_pos none hz H.source_hidden y) (F.mass_one_pos none hz)
  have hd := (H.probability_log_hasDerivAt ht hs y).exp
  rw [Real.exp_log (hp ht)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [F.eventually_validAt ht hs] with z hz
  exact (Real.exp_log (hp hz)).symm

theorem actual_score_eq (H : F.HiddenPath known x) {t : ℝ}
    (ht : F.ValidAt t) (hs : F.SmoothAt t) (y : Bool) :
    deriv (fun z => F.probability known z x y) t / F.probability known t x y =
      H.toPath.score y H.length (boundarySign H.boundary) t := by
  have hp : 0 < F.probability known t x y :=
    div_pos (F.mass_pin_pos none ht H.source_hidden y) (F.mass_one_pos none ht)
  rw [(H.probability_hasDerivAt ht hs y).deriv, mul_comm, mul_div_cancel_right₀ _ hp.ne']

theorem actual_fisherContribution_le (H : F.HiddenPath known x) {t θ L : ℝ}
    (ht : F.ValidAt t) (hs : F.SmoothAt t) {terminal : ℕ → Bool}
    (h : Path.Bounds (H.derivatives ht hs) θ L terminal) :
    binaryMean (F.probability known t x) (fun y => deriv (fun z => Real.log (F.probability known z x y)) t ^ 2)
      ≤ 64 * (H.derivatives ht hs).energy (L * θ) L terminal := by
  have hscore (y : Bool) := (H.probability_log_hasDerivAt ht hs y).deriv
  simpa only [binaryMean, H.probability_eq_law ht, hscore] using
    h.fisherContribution_le (boundarySign H.boundary)

theorem field_observe_hasDerivAt (H : F.HiddenPath known x) {j : ℕ}
    (hj₀ : 0 < j) (hj : j ≤ H.length) {t : ℝ} (ht : F.ValidAt t) (hs : F.SmoothAt t)
    (y : Bool) : HasDerivAt (F.field (observe known x y) (H.node j))
      ((H.derivatives ht hs).fieldDot j + H.toPath.change y j t) t := by
  let d := H.derivatives ht hs
  have hU : HasDerivAt (H.toPath.update y j) (H.toPath.change y j t) t := by
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j ≤ H.length := by omega
      rw [d.change_eq y hj']
      exact d.update_hasDerivAt y hj'
  apply ((d.field_hasDerivAt j hj).add hU).congr_of_eventuallyEq
  filter_upwards [F.eventually_validAt ht hs] with z hz
  exact H.field_observe_eq_add_update hj₀ hj hz y

theorem field_deriv_observe_eq_of_off_path (H : F.HiddenPath known x) {v : V}
    (hv : known v = none) (hout : ∀ j ≤ H.length, H.node j ≠ v)
    {t : ℝ} (ht : F.ValidAt t) (hs : F.SmoothAt t) (y : Bool) :
    deriv (F.field (observe known x y) v) t = deriv (F.field known v) t := by
  apply ((F.differentiableAt_field ht hs hv).hasDerivAt.congr_of_eventuallyEq ?_).deriv
  filter_upwards [F.eventually_validAt ht hs] with z hz
  exact H.field_observe_eq_of_off_path hv hout hz y

end HiddenPath

end

end GreedyMIS.Disclosure.Forest
