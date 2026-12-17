module

public import GreedyMIS.OracleReads
import Mathlib.Tactic

/-! Conditional scores of the elementary oracle observations. -/

@[expose] public section

open scoped BigOperators Classical Topology

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters Disclosure

variable {n k : ℕ} (B : BlockParameters k)

abbrev OracleRead n k := OracleWorld n k → Bool

def oracleScore (_ : Label n) (E : OracleWorld n k → Prop) (read : OracleRead n k)
    (t : ℝ) (b : Bool) : ℝ :=
  deriv (fun u => (Script.conditional B.signedWorldLaw E read u).mass b) t /
    (Script.conditional B.signedWorldLaw E read t).mass b

theorem hasScore_of_mass_derivative {E : OracleWorld n k → Prop} {read : OracleRead n k}
    (l : Label n) {t : ℝ} (f f' : Bool → ℝ)
    (hf : ∀ b, (Script.conditional B.signedWorldLaw E read t).mass b = f b)
    (hd : ∀ b, HasDerivAt (fun u => (Script.conditional B.signedWorldLaw E read u).mass b) (f' b) t)
    (hz : ∀ b, f b = 0 → f' b = 0) :
    FiniteLaw.HasScore (Script.conditional B.signedWorldLaw E read) t (oracleScore B l E read t) := by
  intro b
  rw [oracleScore, (hd b).deriv, hf b]
  by_cases h : f b = 0
  · rw [h, zero_mul, ← hz b h]
    exact hd b
  · rw [show f b * (f' b / f b) = f' b by field_simp]
    exact hd b

theorem hasScore_const {E : OracleWorld n k → Prop} {read : OracleRead n k}
    (l : Label n) (Q : FiniteLaw Bool)
    (hq : ∀ t, Script.conditional B.signedWorldLaw E read t = Q)
    (t : ℝ) :
    FiniteLaw.HasScore (Script.conditional B.signedWorldLaw E read) t (oracleScore B l E read t) ∧
      ∀ b, oracleScore B l E read t b = 0 := by
  have hd (b : Bool) :
      HasDerivAt (fun u => (Script.conditional B.signedWorldLaw E read u).mass b) 0 t := by
    simp only [hq]
    exact hasDerivAt_const _ _
  exact ⟨hasScore_of_mass_derivative B l Q.mass (fun _ => 0)
    (by simp [hq]) hd (by simp), fun b => by simp [oracleScore, (hd b).deriv]⟩

theorem hasScore_null_history {E : OracleWorld n k → Prop} {read : OracleRead n k}
    (l : Label n) (hθ : B.θ ≤ 1 / 2) {t : ℝ} (h : (B.signedWorldLaw t).prob E = 0) :
    FiniteLaw.HasScore (Script.conditional B.signedWorldLaw E read) t (oracleScore B l E read t) ∧
      ∀ b, oracleScore B l E read t b = 0 := by
  apply hasScore_const B l (FiniteLaw.point false) _ t
  intro u
  have hu : (B.signedWorldLaw u).prob E = 0 := by
    apply le_antisymm _ ((B.signedWorldLaw u).prob_nonneg E)
    apply le_of_not_gt
    intro hp
    have ht := (B.signedWorldLaw_prob_pos_iff hθ u t E).mp hp
    rw [h] at ht
    exact (lt_irrefl 0) ht
  simp [Script.conditional, FiniteLaw.conditionalRead, hu]

private theorem sum_half_of_twist {V : Type*} [Fintype V] [DecidableEq V]
    (e : SignAssignment V ≃ SignAssignment V)
    (W g : SignAssignment V → ℝ) (hw : ∀ a, W (e a) = W a) (hg : ∀ a, g (e a) = 1 - g a) :
    ∑ a, W a * g a = (∑ a, W a) / 2 := by
  have h := Fintype.sum_equiv e (fun a => W a * g (e a)) (fun a => W a * g a)
    (fun a => by rw [hw])
  simp only [hg, mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith

namespace Represents

variable {l : Vertex n → Level k} {A : SignAliases (Vertex n)} {F : Disclosure.Forest (Vertex n)}
  {K : Disclosure.Known (Vertex n)} {C : Cylinder n k}

theorem read_mass_const_of_agrees (h : Represents B l A F K C) (op : Operation n) (b : Bool)
    (t d : ℝ) (hE : 0 < (B.signedWorldLaw t).prob C.holds)
    (val : (Vertex n → Kind k) → ℝ)
    (hv : (C.observe op b).expectation B t (fun _ => 1) = C.expectation B t val)
    (hd : ∀ a, Disclosure.Forest.Agrees K a → val (typeOfSigns l (A.actual a)) = d) :
    ((B.signedWorldLaw t).conditionalRead C.holds (readOf op)).mass b = d := by
  rw [h.read_mass op b t hE val hv]
  have hz : (∑ a, F.weight K t a) ≠ 0 := by
    intro hz
    obtain ⟨c, hc⟩ := h t
    have hm := hc (fun _ => 1)
    simp only [C.mass_eq, mul_one, hz, mul_zero] at hm
    exact hE.ne' hm
  have hsum : ∑ a, F.weight K t a * val (typeOfSigns l (A.actual a)) =
      (∑ a, F.weight K t a) * d := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : Disclosure.Forest.Agrees K a
    · rw [hd a ha]
    · rw [F.weight_eq_zero_of_not_agrees K t ha, zero_mul, zero_mul]
  rw [hsum]
  field_simp

theorem read_mass_fresh_noisy (h : Represents B l A F K C) {e : Query n}
    (hc : C.PairOnly e (fun x => x.1 = true))
    (hlevels : C.TracksLevels l) (hpos : positiveNeighbor (l e.left) (l e.right))
    {x : Vertex n} (hx : x = e.left ∨ x = e.right)
    (hFresh : A.Fresh x) (hp : F.parent x = none) (hchild : ∀ v, F.parent v ≠ some x)
    (hk : K x = none) (b : Bool) (t : ℝ) (hE : 0 < (B.signedWorldLaw t).prob C.holds) :
    ((B.signedWorldLaw t).conditionalRead C.holds (readOf (.product e (some x) true))).mass b =
      1 / 2 := by
  let γ := B.signedCoupling (max (l e.left).val (l e.right).val) t
  let val := fun τ : Vertex n → Kind k => productMass γ (τ e.left).2 (τ e.right).2 b
  let W := F.weight K t
  let g := fun a => val (typeOfSigns l (A.actual a))
  rw [h.read_mass (.product e (some x) true) b t hE val (by
    rw [product_expectation_noisy B hc hlevels hpos]; simp only [val, γ, mul_one])]
  have hw (a : SignAssignment (Vertex n)) : W (SignAssignment.flip x a) = W a :=
    F.weight_fresh_update K x hp hchild hk t a _
  have hself (a : SignAssignment (Vertex n)) :
      A.actual (SignAssignment.flip x a) x = !(A.actual a x) := by
    rw [A.actual_fresh x hFresh, A.actual_fresh x hFresh, SignAssignment.flip_self]
  have hother (a : SignAssignment (Vertex n)) {v : Vertex n} (hne : v ≠ x) :
      A.actual (SignAssignment.flip x a) v = A.actual a v :=
    A.actual_update_of_fresh x v hFresh hne a _
  have hneg (z : Bool) : GreedyMIS.sign (!z) = -GreedyMIS.sign z := by
    cases z <;> norm_num [GreedyMIS.sign]
  have hg (a : SignAssignment (Vertex n)) : g (SignAssignment.flip x a) = 1 - g a := by
    simp only [g, val, typeOfSigns, productMass]
    rcases hx with rfl | rfl
    · rw [hself, hother a e.left_ne_right.symm, hneg]
      ring
    · rw [hself, hother a e.left_ne_right, hneg]
      ring
  have hz : (∑ a, W a) ≠ 0 := by
    intro hz
    obtain ⟨c, h'⟩ := h t
    have hm := h' (fun _ => 1)
    have h'zero : ∑ a, F.weight K t a = 0 := hz
    simp only [C.mass_eq, mul_one, h'zero, mul_zero] at hm
    exact hE.ne' hm
  change (∑ a, W a * g a) / (∑ a, W a) = _
  rw [sum_half_of_twist _ W g hw hg]
  field_simp

theorem read_mass_fresh_exact (h : Represents B l A F K C) {e : Query n}
    (hc : C.PairOnly e (fun x => x.1 = true))
    (hlevels : C.TracksLevels l) (hpos : ¬ positiveNeighbor (l e.left) (l e.right))
    {x : Vertex n} (hx : x = e.left ∨ x = e.right)
    (hFresh : A.Fresh x) (hp : F.parent x = none) (hchild : ∀ v, F.parent v ≠ some x)
    (hk : K x = none) (b : Bool) (t : ℝ) (hE : 0 < (B.signedWorldLaw t).prob C.holds) :
    ((B.signedWorldLaw t).conditionalRead C.holds (readOf (.product e (some x) false))).mass b =
      1 / 2 := by
  let val := fun τ : Vertex n → Kind k => @ite ℝ (signMul (τ e.left).2 (τ e.right).2 = b)
    (Classical.propDecidable _) 1 0
  let W := F.weight K t
  let g := fun a => val (typeOfSigns l (A.actual a))
  rw [h.read_mass (.product e (some x) false) b t hE val (by
    rw [product_expectation_exact B hc hlevels hpos]
    congr 1
    funext a
    by_cases h : signMul (a e.left).2 (a e.right).2 = b <;> simp [h, val])]
  have hw (a : SignAssignment (Vertex n)) : W (SignAssignment.flip x a) = W a :=
    F.weight_fresh_update K x hp hchild hk t a _
  have hself (a : SignAssignment (Vertex n)) :
      A.actual (SignAssignment.flip x a) x = !(A.actual a x) := by
    rw [A.actual_fresh x hFresh, A.actual_fresh x hFresh, SignAssignment.flip_self]
  have hother (a : SignAssignment (Vertex n)) {v : Vertex n} (hne : v ≠ x) :
      A.actual (SignAssignment.flip x a) v = A.actual a v :=
    A.actual_update_of_fresh x v hFresh hne a _
  have hneg₁ (z w : Bool) : signMul (!z) w = !(signMul z w) := by cases z <;> cases w <;> rfl
  have hneg₂ (z w : Bool) : signMul z (!w) = !(signMul z w) := by cases z <;> cases w <;> rfl
  have hg (a : SignAssignment (Vertex n)) : g (SignAssignment.flip x a) = 1 - g a := by
    have h : signMul (A.actual (SignAssignment.flip x a) e.left) (A.actual (SignAssignment.flip x a) e.right) =
        !(signMul (A.actual a e.left) (A.actual a e.right)) := by
      rcases hx with rfl | rfl
      · rw [hself, hother a e.left_ne_right.symm, hneg₁]
      · rw [hself, hother a e.left_ne_right, hneg₂]
    simp only [g, val, typeOfSigns, h]
    let z := signMul (A.actual a e.left) (A.actual a e.right)
    change (if (!z) = b then (1 : ℝ) else 0) =
      1 - @ite ℝ (z = b) (Classical.propDecidable _) 1 0
    have hf (z b : Bool) : (!z) = b ↔ z ≠ b := by
      cases z <;> cases b <;> decide
    by_cases hz : z = b
    · rw [ite_eq_right (fun he => (hf _ _).mp he hz), ite_eq_left hz]
      norm_num
    · rw [ite_eq_left ((hf _ _).mpr hz), ite_eq_right hz]
      norm_num
  have hz : (∑ a, W a) ≠ 0 := by
    intro hz
    obtain ⟨c, h'⟩ := h t
    have hm := h' (fun _ => 1)
    have h'zero : ∑ a, F.weight K t a = 0 := hz
    simp only [C.mass_eq, mul_one, h'zero, mul_zero] at hm
    exact hE.ne' hm
  change (∑ a, W a * g a) / (∑ a, W a) = _
  rw [sum_half_of_twist _ W g hw hg]
  field_simp

theorem read_mass_old_noisy (h : Represents B l A F K C) {e : Query n}
    (hc : C.PairOnly e (fun x => x.1 = true))
    (hlevels : C.TracksLevels l) (hpos : positiveNeighbor (l e.left) (l e.right))
    (u v : Bool) (hknow₁ : K (A.rep e.left) = some u) (hknow₂ : K (A.rep e.right) = some v)
    (b : Bool) (t : ℝ) (hE : 0 < (B.signedWorldLaw t).prob C.holds) :
    ((B.signedWorldLaw t).conditionalRead C.holds (readOf (.product e none true))).mass b =
      productMass (B.signedCoupling (max (l e.left).val (l e.right).val) t)
        (signMul u (A.offset e.left)) (signMul v (A.offset e.right)) b := by
  apply h.read_mass_const_of_agrees B (.product e none true) b t _ hE
    (fun τ => productMass (B.signedCoupling (max (l e.left).val (l e.right).val) t) (τ e.left).2 (τ e.right).2 b)
  · rw [product_expectation_noisy B hc hlevels hpos]
    simp only [mul_one]
  · intro a ha
    simp only [typeOfSigns, SignAliases.actual, ha _ _ hknow₁, ha _ _ hknow₂]

end Represents

end
end GreedyMIS.Oracle
