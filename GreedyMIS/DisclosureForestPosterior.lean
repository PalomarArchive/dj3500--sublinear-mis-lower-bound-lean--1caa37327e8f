module

public import GreedyMIS.DisclosureForestGraft
public import GreedyMIS.DisclosureForestUpdate

@[expose] public section

namespace GreedyMIS.Disclosure.Forest

noncomputable section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Forest V)

theorem weight_sum_pos (known : Known V) {t : ℝ} (ht : F.ValidAt t) :
    0 < ∑ a, F.weight known t a := by
  have hp := F.scopedWeight_pos ht none (baseAssignment_agrees known)
  exact hp.trans_le (single_le_sum (fun a _ => F.scopedWeight_nonneg ht known none a)
    (mem_univ (baseAssignment known)))

theorem posterior_nonneg (known : Known V) {t : ℝ} (ht : F.ValidAt t) (a : Assignment V) :
    0 ≤ F.posterior known t a :=
  div_nonneg (F.scopedWeight_nonneg ht known none a) (F.weight_sum_pos known ht).le

theorem sum_posterior (known : Known V) {t : ℝ} (ht : F.ValidAt t) :
    ∑ a, F.posterior known t a = 1 := by
  unfold posterior
  rw [← sum_div, div_self (F.weight_sum_pos known ht).ne']

theorem probability_eq_weight_ratio (known : Known V) (t : ℝ) (x : V) (y : Bool) :
    F.probability known t x y = (∑ a, pin x y a * F.weight known t a) / ∑ a, F.weight known t a := by
  unfold probability mass assignmentMean weight
  simp only [one_mul, div_div_div_cancel_right₀ (assignment_card_pos (V := V)).ne']

theorem probability_pos_of_hidden {known : Known V} {t : ℝ} (ht : F.ValidAt t)
    {x : V} (hx : known x = none) (y : Bool) : 0 < F.probability known t x y :=
  div_pos (F.mass_pin_pos none ht hx y) (F.mass_one_pos none ht)

/-- Bayes updating on a hidden sign, stated for normalized assignment masses. -/
theorem posterior_observe {known : Known V} {t : ℝ} (ht : F.ValidAt t) {x : V}
    (hx : known x = none) (y : Bool) (a : Assignment V) :
    F.posterior (observe known x y) t a =
      pin x y a * F.posterior known t a / F.probability known t x y := by
  rw [F.probability_eq_weight_ratio]
  unfold posterior
  simp_rw [F.weight_observe hx y t]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (F.weight_sum_pos known ht).ne']

/-- The observed noisy product multiplies the normalized posterior by its link
factor: the denominator stays the same when the newly attached leaf is fair. -/
theorem posterior_graft {leaf p : V} (hne : leaf ≠ p) (hchild : ∀ u, F.parent u ≠ some leaf)
    (b : ℝ → ℝ) {known : Known V} (hk : known leaf = none) (hroot : F.parent leaf = none)
    (t : ℝ) (a : Assignment V) :
    (F.graft hne hchild b).posterior known t a =
      F.posterior known t a * (1 + b t * sign (a p) * sign (a leaf)) := by
  let G := F.graft hne hchild b
  have hmass := F.mass_graft (b := b) hne hchild hk hroot (root := none) (by simp) t
    (depends_const ({leaf} : Set V)ᶜ 1)
  have hsum : (∑ a, G.weight known t a) = ∑ a, F.weight known t a := by
    simp only [mass, assignmentMean, one_mul] at hmass
    have he := congrArg (fun r : ℝ => r * (Fintype.card (Assignment V) : ℝ)) hmass
    simpa only [G, weight, div_mul_cancel₀ _ (assignment_card_pos (V := V)).ne'] using he
  change G.posterior known t a = _
  unfold posterior
  rw [hsum, F.weight_graft (b := b) hne hchild hk hroot, div_mul_eq_mul_div]

/-- Fair isolated coordinates are independent of all events off that
coordinate, including events specified with signs of known representatives. -/
theorem mass_observe_fair_root {known : Known V} {v : V} (hk : known v = none)
    (hr : F.parent v = none) (hchild : ∀ u, F.parent u ≠ some v) (y : Bool) (t : ℝ)
    {E : Assignment V → ℝ} (hE : Depends ({v} : Set V)ᶜ E) :
    F.mass (observe known v y) none t E = (1 / 2) * F.mass known none t E := by
  rw [F.mass_observe_of_mem (by simp) hk]
  have hdep := hE.mul (F.scopedWeight_depends_off_fair_root hk hr hchild none t)
  have he : (fun a => (E a * pin v y a) * F.scopedWeight known none t a) =
      fun a => pin v y a * (E a * F.scopedWeight known none t a) := by funext a; ring
  unfold mass
  rw [he, assignmentMean_mul_of_cut _ _ _ (depends_pin ({v} : Set V) (by simp) y) hdep,
    assignmentMean_pin_half]

omit [Fintype V] [DecidableEq V] in
theorem up_eq_of_parent_eq (G : Forest V) (hp : F.parent = G.parent) (j : ℕ) (v : V) :
    F.up j v = G.up j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [up_succ, up_succ, hp]
    cases G.parent v with
    | none => rfl
    | some p => exact ih p

/-- Rank is only a certificate of acyclicity; it plays no role in the
finite sums, even when the scope is a proper subtree. -/
theorem scopedWeight_eq_of_graph_eq (G : Forest V) (hp : F.parent = G.parent) (hb : F.beta = G.beta)
    (known : Known V) (root : Option V) (t : ℝ) (a : Assignment V) :
    F.scopedWeight known root t a = G.scopedWeight known root t a := by
  have hn : F.nodes root = G.nodes root := by
    ext u
    cases root with
    | none => simp
    | some v => simp only [mem_nodes_some, Desc, F.up_eq_of_parent_eq G hp]
  unfold scopedWeight
  rw [hn]
  exact prod_congr rfl (fun u _ => by simp only [factor, edge, edgeTo, link, hp, hb])

theorem field_eq_of_graph_eq (G : Forest V) (hp : F.parent = G.parent) (hb : F.beta = G.beta)
    (known : Known V) (v : V) : F.field known v = G.field known v := by
  funext t
  simp only [field, subtreeWeight, mass, F.scopedWeight_eq_of_graph_eq G hp hb]

end

end GreedyMIS.Disclosure.Forest
