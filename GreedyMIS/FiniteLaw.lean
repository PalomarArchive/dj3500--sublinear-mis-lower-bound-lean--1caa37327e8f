module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! Finite probability laws with real-valued masses. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

def expect (P : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ a, P.mass a * f a

noncomputable def prob (P : FiniteLaw α) (event : α → Prop) : ℝ :=
  P.expect fun a => if event a then 1 else 0

theorem expect_mono (P : FiniteLaw α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

@[simp] theorem expect_const (P : FiniteLaw α) (c : ℝ) : P.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, P.total, one_mul]

theorem expect_add (P : FiniteLaw α) (f g : α → ℝ) :
    P.expect (fun a => f a + g a) = P.expect f + P.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (P : FiniteLaw α) (f g : α → ℝ) :
    P.expect (fun a => f a - g a) = P.expect f - P.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul (P : FiniteLaw α) (c : ℝ) (f : α → ℝ) :
    P.expect (fun a => c * f a) = c * P.expect f := by
  simp only [expect, Finset.mul_sum]
  congr 1
  ext a
  ring

@[simp] theorem prob_true (P : FiniteLaw α) : P.prob (fun _ => True) = 1 := by simp [prob]

@[simp] theorem prob_false (P : FiniteLaw α) : P.prob (fun _ => False) = 0 := by simp [prob]

theorem prob_nonneg (P : FiniteLaw α) (event : α → Prop) : 0 ≤ P.prob event := by
  rw [← P.expect_const 0, prob]
  apply expect_mono
  intro a
  split <;> norm_num

theorem prob_le_one (P : FiniteLaw α) (event : α → Prop) : P.prob event ≤ 1 := by
  rw [← P.expect_const 1, prob]
  apply expect_mono
  intro a
  split <;> norm_num

theorem prob_congr (P : FiniteLaw α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) :
    P.prob E = P.prob F := by
  simp only [prob, h]

theorem prob_mono (P : FiniteLaw α) {E F : α → Prop} (h : ∀ a, E a → F a) :
    P.prob E ≤ P.prob F := by
  apply expect_mono
  intro a
  by_cases he : E a
  · simp [he, h a he]
  · simp only [he, ↓reduceIte]
    split <;> norm_num

theorem prob_not (P : FiniteLaw α) (E : α → Prop) :
    P.prob (fun a => ¬ E a) = 1 - P.prob E := by
  rw [← P.expect_const 1, prob, prob, ← P.expect_sub]
  congr 1
  funext a
  by_cases h : E a <;> simp [h]

theorem prob_or_le (P : FiniteLaw α) (E F : α → Prop) :
    P.prob (fun a => E a ∨ F a) ≤ P.prob E + P.prob F := by
  rw [prob, prob, prob, ← P.expect_add]
  apply expect_mono
  intro a
  by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']

theorem expect_ge_mul_prob (P : FiniteLaw α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) {v : ℝ} :
    v * P.prob (fun a => v ≤ f a) ≤ P.expect f := by
  unfold prob
  rw [← P.expect_mul]
  apply expect_mono
  intro a
  by_cases h : v ≤ f a <;> simp [h, hf a]

noncomputable def map (P : FiniteLaw α) (f : α → β) : FiniteLaw β where
  mass b := ∑ a, if f a = b then P.mass a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by split <;> simp [P.nonneg]
  total := by
    rw [Finset.sum_comm]
    simp [P.total]

@[simp] theorem expect_map (P : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (P.map f).expect g = P.expect (g ∘ f) := by
  simp only [expect, map, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext a
  simp [ite_mul, eq_comm (a := f a)]

@[simp] theorem prob_map (P : FiniteLaw α) (f : α → β) (E : β → Prop) :
    (P.map f).prob E = P.prob (E ∘ f) := by simp [prob, Function.comp_def]

/-- First draw `a`, then draw `b` from its conditional law. -/
def joint (P : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass ab := P.mass ab.1 * (K ab.1).mass ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) ((K ab.1).nonneg ab.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (K _).total, mul_one, P.total]

@[simp] theorem expect_joint (P : FiniteLaw α) (K : α → FiniteLaw β) (f : α × β → ℝ) :
    (P.joint K).expect f = P.expect (fun a => (K a).expect (fun b => f (a, b))) := by
  rw [expect, Fintype.sum_prod_type]
  simp only [expect, joint, mul_assoc, Finset.mul_sum]

@[simp] theorem prob_joint (P : FiniteLaw α) (K : α → FiniteLaw β) (E : α × β → Prop) :
    (P.joint K).prob E = P.expect (fun a => (K a).prob (fun b => E (a, b))) :=
  expect_joint P K _

def bernoulli (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : FiniteLaw Bool where
  mass b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [h₀, sub_nonneg.mpr h₁]
  total := by rw [Fintype.sum_bool]; simp

def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (P : ∀ i, FiniteLaw (X i)) : FiniteLaw (∀ i, X i) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (P i).nonneg (x i)
  total := by rw [← Fintype.prod_sum]; simp only [(P _).total, Finset.prod_const_one]

theorem expect_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (P : ∀ i, FiniteLaw (X i)) (f : ∀ i, X i → ℝ) :
    (pi P).expect (fun x => ∏ i, f i (x i)) = ∏ i, (P i).expect (f i) := by
  simp only [expect, pi, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem prob_singleton (P : FiniteLaw α) (a : α) : P.prob (· = a) = P.mass a := by
  simp [prob, expect, mul_ite]

theorem expect_restrict_const (P : FiniteLaw α) (E : α → Prop) (r : ℝ) :
    P.expect (fun a => if E a then r else 0) = r * P.prob E := by
  rw [prob, ← P.expect_mul]
  congr 1
  funext a
  by_cases h : E a <;> simp [h]

theorem prob_pi_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, FiniteLaw (X i)) (J : Finset ι) (v : ∀ i, X i) :
    (pi P).prob (fun x => ∀ i ∈ J, x i = v i) = ∏ i ∈ J, (P i).mass (v i) := by
  let f := fun (i : ι) (x : X i) => if i ∈ J then if x = v i then (1 : ℝ) else 0 else 1
  have h (x : ∀ i, X i) : (if ∀ i ∈ J, x i = v i then (1 : ℝ) else 0) = ∏ i, f i (x i) := by
    split_ifs with h
    · symm
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ J <;> simp [f, hi, h]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi, hne])
  have he (i : ι) : (P i).expect (f i) = if i ∈ J then (P i).mass (v i) else 1 := by
    by_cases hi : i ∈ J
    · simp only [f, hi, ↓reduceIte]
      exact (P i).prob_singleton (v i)
    · simp [f, hi]
  have hf : (pi P).prob (fun x => ∀ i ∈ J, x i = v i) =
      (pi P).expect (fun x => ∏ i, f i (x i)) := by
    unfold prob
    congr 1
    funext x
    by_cases hx : ∀ i ∈ J, x i = v i
    · rw [ite_eq_left hx, ← h x, ite_eq_left hx]
    · rw [ite_eq_right hx, ← h x, ite_eq_right hx]
  rw [hf, expect_pi_prod]
  simp only [he, ← Finset.prod_filter]
  rw [show Finset.univ.filter (· ∈ J) = J by ext; simp]

theorem prob_joint_and (P : FiniteLaw α) (K : α → FiniteLaw β) (E : α → Prop)
    (F : α → β → Prop) :
    (P.joint K).prob (fun ab => E ab.1 ∧ F ab.1 ab.2) =
      P.expect (fun a => if E a then (K a).prob (F a) else 0) := by
  rw [prob_joint]
  congr 1
  funext a
  by_cases ha : E a <;> simp [ha]

noncomputable def tv (P Q : FiniteLaw α) : ℝ :=
  (∑ a, |P.mass a - Q.mass a|) / 2

theorem abs_prob_sub_le_tv (P Q : FiniteLaw α) (E : α → Prop) :
    |P.prob E - Q.prob E| ≤ P.tv Q := by
  let d := fun a => P.mass a - Q.mass a
  have hd : ∑ a, d a = 0 := by simp [d, Finset.sum_sub_distrib, P.total, Q.total]
  let s : α → ℝ := fun a => if E a then 1 else -1
  have hs : ∑ a, d a * s a = 2 * (P.prob E - Q.prob E) := by
    have he : P.prob E - Q.prob E = ∑ a, d a * (if E a then 1 else 0) := by
      simp only [prob, expect, ← Finset.sum_sub_distrib, d, sub_mul]
    calc
      ∑ a, d a * s a = ∑ a, (2 * (d a * (if E a then 1 else 0)) - d a) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : E a
        · simp [s, h]; ring
        · simp [s, h]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, sub_zero, ← he]
  have h := Finset.abs_sum_le_sum_abs (fun a => d a * s a) Finset.univ
  rw [hs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm]
  refine h.trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  by_cases e : E a <;> simp [s, d, e]

end FiniteLaw
end GreedyMIS
