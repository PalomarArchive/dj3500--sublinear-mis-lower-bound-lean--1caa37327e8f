module

public import GreedyMIS.OracleCoins
import Mathlib.Tactic

/-! Sign-coordinate elimination for an exact observation with a fresh endpoint. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

theorem expect_map_equiv (P : FiniteLaw α) (e : α ≃ α)
    (h : ∀ a, P.mass (e a) = P.mass a) (f : α → ℝ) :
    P.expect (fun a => f (e a)) = P.expect f := by
  unfold expect
  calc
    ∑ a, P.mass a * f (e a) = ∑ a, P.mass (e a) * f (e a) := by simp only [h]
    _ = _ := Fintype.sum_equiv e _ _ fun _ => rfl

def posterior (P : FiniteLaw α) (likelihood : α → ℝ)
    (hl : ∀ a, 0 ≤ likelihood a) (hz : 0 < P.expect likelihood) : FiniteLaw α where
  mass a := P.mass a * likelihood a / P.expect likelihood
  nonneg a := div_nonneg (mul_nonneg (P.nonneg a) (hl a)) hz.le
  total := by
    rw [← Finset.sum_div]
    exact div_self hz.ne'

theorem expect_posterior (P : FiniteLaw α) (likelihood : α → ℝ)
    (hl : ∀ a, 0 ≤ likelihood a) (hz : 0 < P.expect likelihood) (f : α → ℝ) :
    P.expect (fun a => likelihood a * f a) =
      P.expect likelihood * (P.posterior likelihood hl hz).expect f := by
  change (∑ a, P.mass a * (likelihood a * f a)) =
    P.expect likelihood * (∑ a, (P.posterior likelihood hl hz).mass a * f a)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change P.mass a * (likelihood a * f a) =
    P.expect likelihood * (P.mass a * likelihood a / P.expect likelihood * f a)
  field_simp [hz.ne']

end FiniteLaw

abbrev SignAssignment (V : Type*) := V → Bool

namespace SignAssignment

variable {V : Type*} [DecidableEq V]

theorem twist_involutive (u : V) (b : SignAssignment V → Bool)
    (hb : ∀ ξ x, b (Function.update ξ u x) = b ξ) :
    Function.Involutive (fun ξ => Function.update ξ u (signMul (ξ u) (b ξ))) := by
  intro ξ
  dsimp only
  rw [hb, Function.update_self, signMul_cancel_right, Function.update_idem, Function.update_eq_self]

def twist (u : V) (b : SignAssignment V → Bool)
    (hb : ∀ ξ x, b (Function.update ξ u x) = b ξ) : SignAssignment V ≃ SignAssignment V where
  toFun ξ := Function.update ξ u (signMul (ξ u) (b ξ))
  invFun ξ := Function.update ξ u (signMul (ξ u) (b ξ))
  left_inv := twist_involutive u b hb
  right_inv := twist_involutive u b hb

@[simp] theorem twist_self (u : V) (b : SignAssignment V → Bool) (hb) (ξ : SignAssignment V) :
    twist u b hb ξ u = signMul (ξ u) (b ξ) := Function.update_self ..

theorem twist_of_ne (u v : V) (hne : v ≠ u) (b : SignAssignment V → Bool) (hb)
    (ξ : SignAssignment V) : twist u b hb ξ v = ξ v := Function.update_of_ne hne ..

def flip (u : V) : SignAssignment V ≃ SignAssignment V :=
  twist u (fun _ => false) fun _ _ => rfl

@[simp] theorem flip_self (u : V) (ξ : SignAssignment V) : flip u ξ u = !ξ u := by
  cases h : ξ u <;> simp [flip, h, signMul]

theorem flip_of_ne (u v : V) (hne : v ≠ u) (ξ : SignAssignment V) : flip u ξ v = ξ v :=
  twist_of_ne u v hne _ _ ξ

end SignAssignment

structure SignAliases (V : Type*) where
  rep : V → V
  offset : V → Bool

namespace SignAliases

variable {V : Type*} [DecidableEq V]

def identity : SignAliases V := ⟨id, fun _ => true⟩

def actual (A : SignAliases V) (ξ : SignAssignment V) (v : V) : Bool :=
  signMul (ξ (A.rep v)) (A.offset v)

def absorb (A : SignAliases V) (u v : V) (y : Bool) : SignAliases V :=
  ⟨Function.update A.rep u (A.rep v), Function.update A.offset u (signMul y (A.offset v))⟩

def Fresh (A : SignAliases V) (u : V) : Prop :=
  A.rep u = u ∧ A.offset u = true ∧ ∀ v, v ≠ u → A.rep v ≠ u

omit [DecidableEq V] in
theorem actual_fresh (A : SignAliases V) (u : V) (hu : A.Fresh u) (ξ : SignAssignment V) :
    A.actual ξ u = ξ u := by simp [actual, hu.1, hu.2.1]

theorem actual_update_of_fresh (A : SignAliases V) (u v : V) (hu : A.Fresh u)
    (hne : v ≠ u) (ξ : SignAssignment V) (b : Bool) :
    A.actual (Function.update ξ u b) v = A.actual ξ v := by
  rw [actual, actual, Function.update_of_ne (hu.2.2 _ hne)]

theorem actual_absorb_of_ne (A : SignAliases V) (u v w : V) (hne : w ≠ u)
    (ξ : SignAssignment V) (y : Bool) : (A.absorb u v y).actual ξ w = A.actual ξ w := by
  simp [actual, absorb, Function.update_of_ne hne]

theorem actual_absorb_self (A : SignAliases V) (u v : V) (ξ : SignAssignment V) (y : Bool) :
    (A.absorb u v y).actual ξ u = signMul y (A.actual ξ v) := by
  simp only [actual, absorb, Function.update_self]
  generalize ξ (A.rep v) = b
  generalize A.offset v = c
  cases b <;> cases c <;> cases y <;> rfl

def absorbEquiv (A : SignAliases V) (u v : V) (hu : A.Fresh u) (hv : v ≠ u) (y : Bool) :
    SignAssignment V ≃ SignAssignment V :=
  SignAssignment.twist u (fun ξ => signMul y (A.actual ξ v)) fun ξ b => by
    rw [A.actual_update_of_fresh u v hu hv ξ b]

theorem absorbEquiv_exact_iff (A : SignAliases V) (u v : V) (hu : A.Fresh u) (hv : v ≠ u)
    (y : Bool) (ξ : SignAssignment V) :
    (A.absorbEquiv u v hu hv y ξ) u = true ↔ signMul (A.actual ξ u) (A.actual ξ v) = y := by
  rw [A.actual_fresh u hu ξ]
  unfold absorbEquiv
  rw [SignAssignment.twist_self]
  generalize ξ u = a
  generalize A.actual ξ v = b
  cases a <;> cases b <;> cases y <;> decide

theorem actual_absorb_comp (A : SignAliases V) (u v : V) (hu : A.Fresh u) (hv : v ≠ u)
    (y : Bool) (ξ : SignAssignment V) (h : signMul (A.actual ξ u) (A.actual ξ v) = y) :
    (A.absorb u v y).actual (A.absorbEquiv u v hu hv y ξ) = A.actual ξ := by
  funext w
  let e := A.absorbEquiv u v hu hv y
  have he (w : V) (hw : w ≠ u) : A.actual (e ξ) w = A.actual ξ w := by
    rw [actual, actual]
    exact congrArg (fun z => signMul z (A.offset w))
      (SignAssignment.twist_of_ne u (A.rep w) (hu.2.2 w hw) _ _ ξ)
  by_cases hw : w = u
  · subst w
    rw [actual_absorb_self, he v hv, ← h, signMul_cancel_right]
  · rw [actual_absorb_of_ne A u v w hw, he w hw]

variable [Fintype V]

theorem expect_exact_product (A : SignAliases V) (u v : V) (hu : A.Fresh u) (hv : v ≠ u)
    (P : FiniteLaw (SignAssignment V))
    (hP : ∀ ξ b, P.mass (Function.update ξ u b) = P.mass ξ)
    (y : Bool) (f : SignAssignment V → ℝ) :
    P.expect (fun ξ => if signMul (A.actual ξ u) (A.actual ξ v) = y then f (A.actual ξ) else 0) =
      P.expect (fun ξ => if ξ u = true then f ((A.absorb u v y).actual ξ) else 0) := by
  let e := A.absorbEquiv u v hu hv y
  have he : ∀ ξ, P.mass (e ξ) = P.mass ξ := by intro ξ; apply hP
  rw [← P.expect_map_equiv e he (fun ξ => if ξ u = true then f ((A.absorb u v y).actual ξ) else 0)]
  congr 1
  funext ξ
  by_cases h : signMul (A.actual ξ u) (A.actual ξ v) = y
  · rw [ite_eq_left h, ite_eq_left ((A.absorbEquiv_exact_iff u v hu hv y ξ).mpr h),
      A.actual_absorb_comp u v hu hv y ξ h]
  · rw [ite_eq_right h, ite_eq_right (fun he' => h ((A.absorbEquiv_exact_iff u v hu hv y ξ).mp he'))]

theorem fresh_sign_half (P : FiniteLaw (SignAssignment V)) (u : V)
    (hP : ∀ ξ b, P.mass (Function.update ξ u b) = P.mass ξ) (b : Bool) :
    P.prob (fun ξ => ξ u = b) = 1 / 2 := by
  have h : P.prob (fun ξ => SignAssignment.flip u ξ u = b) = P.prob (fun ξ => ξ u = b) :=
    P.expect_map_equiv (SignAssignment.flip u) (fun ξ => hP ξ _)
      (fun ξ => @ite ℝ (ξ u = b) (Classical.propDecidable _) 1 0)
  have hflip (ξ : SignAssignment V) : SignAssignment.flip u ξ u = b ↔ ¬ ξ u = b := by
    rw [SignAssignment.flip_self]
    cases b <;> cases h : ξ u <;> decide
  rw [P.prob_congr hflip] at h
  rw [P.prob_not] at h
  linarith

end SignAliases
end
end GreedyMIS
