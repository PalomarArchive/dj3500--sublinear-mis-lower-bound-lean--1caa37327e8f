module

public import GreedyMIS.DisclosureFields

@[expose] public section

namespace GreedyMIS.Disclosure

noncomputable section

open Finset

abbrev Assignment (V : Type*) := V → Bool

abbrev Known (V : Type*) := V → Option Bool

/-- Every incoming edge points to a smaller rank. Positivity of the edge
weights is a separate, pointwise hypothesis in the parameter. -/
structure Forest (V : Type*) where
  parent : V → Option V
  rank : V → ℕ
  beta : V → ℝ → ℝ
  parent_rank : ∀ {u p}, parent u = some p → rank p < rank u

def pin {V : Type*} (v : V) (s : Bool) (a : Assignment V) : ℝ :=
  if a v = s then 1 else 0

@[simp] theorem pin_nonneg {V : Type*} (v : V) (s : Bool) (a : Assignment V) :
    0 ≤ pin v s a := by unfold pin; split <;> norm_num

@[simp] theorem pin_add {V : Type*} (v : V) (a : Assignment V) :
    pin v true a + pin v false a = 1 := by cases h : a v <;> norm_num [pin, h]

theorem pin_mul_same {V : Type*} (v : V) (r s : Bool) (a : Assignment V) :
    pin v r a * pin v s a = (if r = s then 1 else 0) * pin v s a := by
  cases r <;> cases s <;> cases h : a v <;> norm_num [pin, h]

namespace Forest

variable {V : Type*} (F : Forest V)

def ValidAt (t : ℝ) : Prop := ∀ v, |F.beta v t| < 1

def up (F : Forest V) : ℕ → V → Option V
  | 0, v => some v
  | n + 1, v => (F.parent v).bind (F.up n)

@[simp] theorem up_zero (v : V) : F.up 0 v = some v := rfl

@[simp] theorem up_succ (n : ℕ) (v : V) : F.up (n + 1) v = (F.parent v).bind (F.up n) := rfl

theorem up_add (i j : ℕ) (v : V) : F.up (i + j) v = (F.up i v).bind (F.up j) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, up_succ, up_succ]
    cases h : F.parent v with
    | none => rfl
    | some p => exact ih p

theorem up_rank {i : ℕ} {u v : V} (h : F.up i u = some v) : F.rank v + i ≤ F.rank u := by
  induction i generalizing u with
  | zero => cases Option.some.inj h; simp
  | succ i ih =>
    cases hp : F.parent u with
    | none => simp [hp] at h
    | some p =>
      have h' : F.up i p = some v := by simpa [hp] using h
      have h₁ := ih h'
      have h₂ := F.parent_rank hp
      omega

/-- `Desc v u` says that `u` is in the subtree rooted at `v`, including `v`. -/
def Desc (v u : V) : Prop := ∃ i, F.up i u = some v

@[simp] theorem desc_self (v : V) : F.Desc v v := ⟨0, rfl⟩

theorem desc_of_parent {v u p : V} (h : F.Desc v p) (hp : F.parent u = some p) : F.Desc v u := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by simp [hp, hi]⟩

theorem desc_trans {u v w : V} (hu : F.Desc u v) (hv : F.Desc v w) : F.Desc u w := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  exact ⟨j + i, by simp [F.up_add, hi, hj]⟩

theorem rank_le_of_desc {u v : V} (h : F.Desc u v) : F.rank u ≤ F.rank v := by
  obtain ⟨i, hi⟩ := h
  have hr := F.up_rank hi
  omega

theorem rank_lt_of_desc {u v : V} (h : F.Desc u v) (hne : v ≠ u) : F.rank u < F.rank v := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero => exact (hne (Option.some.inj hi)).elim
  | succ i =>
    have hr := F.up_rank hi
    omega

theorem parent_not_desc {u p : V} (hp : F.parent u = some p) : ¬ F.Desc u p :=
  fun h => (not_lt_of_ge (F.rank_le_of_desc h)) (F.parent_rank hp)

theorem parent_in_desc {u v : V} (h : F.Desc v u) (hne : u ≠ v) :
    ∃ p, F.parent u = some p ∧ F.Desc v p := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero => exact (hne (Option.some.inj hi)).elim
  | succ i =>
    cases hp : F.parent u with
    | none => simp [hp] at hi
    | some p => exact ⟨p, rfl, i, by simpa [hp] using hi⟩

def knownFactor (known : Known V) (v : V) (a : Assignment V) : ℝ :=
  match known v with
  | none => 1
  | some s => pin v s a

@[simp] theorem knownFactor_nonneg (known : Known V) (v : V) (a : Assignment V) :
    0 ≤ knownFactor known v a := by cases h : known v <;> simp [knownFactor, h]

def Agrees (known : Known V) (a : Assignment V) : Prop := ∀ v s, known v = some s → a v = s

theorem knownFactor_eq_one {known : Known V} {a : Assignment V} (ha : Agrees known a)
    (v : V) : knownFactor known v a = 1 := by
  cases h : known v with
  | none => simp [knownFactor, h]
  | some s => simp [knownFactor, h, pin, ha v s h]

theorem knownFactor_eq_zero {known : Known V} {a : Assignment V} {v : V} {s : Bool}
    (hv : known v = some s) (ha : a v ≠ s) : knownFactor known v a = 0 := by
  simp [knownFactor, hv, pin, ha]

def baseAssignment (known : Known V) : Assignment V := fun v => (known v).getD false

theorem baseAssignment_agrees (known : Known V) : Agrees known (baseAssignment known) := by
  intro v s h
  simp [baseAssignment, h]

def link (v : V) (t : ℝ) (s r : Bool) : ℝ := 1 + F.beta v t * sign s * sign r

theorem link_pos {t : ℝ} (ht : F.ValidAt t) (v : V) (s r : Bool) : 0 < F.link v t s r := by
  have h : |F.beta v t * sign s * sign r| < 1 := by simpa [abs_mul] using ht v
  unfold link
  linarith [(abs_lt.mp h).1]

def edgeTo (v : V) (t : ℝ) (a : Assignment V) (r : Bool) : ℝ :=
  match F.parent v with
  | none => 1
  | some p => F.link v t (a p) r

def edge (v : V) (t : ℝ) (a : Assignment V) : ℝ := F.edgeTo v t a (a v)

theorem edgeTo_pos {t : ℝ} (ht : F.ValidAt t) (v : V) (a : Assignment V) (r : Bool) :
    0 < F.edgeTo v t a r := by
  cases h : F.parent v with
  | none => simp [edgeTo, h]
  | some p => simpa [edgeTo, h] using F.link_pos ht v (a p) r

section Finite

variable [DecidableEq V]

def observe (known : Known V) (v : V) (s : Bool) : Known V := Function.update known v (some s)

@[simp] theorem observe_self (known : Known V) (v : V) (s : Bool) :
    observe known v s v = some s := by simp [observe]

theorem observe_of_ne (known : Known V) {v u : V} (s : Bool) (h : u ≠ v) :
    observe known v s u = known u := by simp [observe, Function.update_of_ne h]

theorem agrees_update {known : Known V} {a : Assignment V} (ha : Agrees known a)
    {v : V} (hv : known v = none) (s : Bool) : Agrees known (Function.update a v s) := by
  intro u r hu
  have hn : u ≠ v := by rintro rfl; simp [hv] at hu
  simpa [Function.update_of_ne hn] using ha u r hu

variable [Fintype V]

/-- `none` is the entire forest; `some v` is the subtree at `v`. -/
def nodes (root : Option V) : Finset V := by
  classical
  exact match root with
  | none => univ
  | some v => univ.filter (F.Desc v)

omit [DecidableEq V] in
@[simp] theorem nodes_none : F.nodes none = univ := rfl

omit [DecidableEq V] in
@[simp] theorem mem_nodes_some {v u : V} : u ∈ F.nodes (some v) ↔ F.Desc v u := by
  classical simp [nodes]

omit [DecidableEq V] in
theorem nodes_subset_of_mem {root : Option V} {v : V} (hv : v ∈ F.nodes root) :
    F.nodes (some v) ⊆ F.nodes root := by
  intro u hu
  cases root with
  | none => simp
  | some c => exact F.mem_nodes_some.mpr (F.desc_trans (F.mem_nodes_some.mp hv) (F.mem_nodes_some.mp hu))

def factor (known : Known V) (root : Option V) (t : ℝ) (a : Assignment V) (v : V) : ℝ :=
  knownFactor known v a * (if some v = root then 1 else F.edge v t a)

/-- The incoming link is dropped only at the retained subtree's root. -/
def scopedWeight (known : Known V) (root : Option V) (t : ℝ) (a : Assignment V) : ℝ :=
  ∏ v ∈ F.nodes root, F.factor known root t a v

/-- Unnormalized mass of an assignment under the full link product. -/
def weight (known : Known V) (t : ℝ) (a : Assignment V) : ℝ := F.scopedWeight known none t a

theorem weight_eq (known : Known V) (t : ℝ) (a : Assignment V) :
    F.weight known t a = ∏ v : V, knownFactor known v a * F.edge v t a := by
  simp [weight, scopedWeight, factor]

theorem scopedWeight_nonneg {t : ℝ} (ht : F.ValidAt t) (known : Known V) (root : Option V)
    (a : Assignment V) : 0 ≤ F.scopedWeight known root t a := by
  refine prod_nonneg fun v _ => mul_nonneg (knownFactor_nonneg known v a) ?_
  split
  · norm_num
  · exact (F.edgeTo_pos ht v a (a v)).le

theorem scopedWeight_pos {t : ℝ} (ht : F.ValidAt t) {known : Known V} (root : Option V)
    {a : Assignment V} (ha : Agrees known a) : 0 < F.scopedWeight known root t a := by
  refine prod_pos fun v _ => mul_pos (by rw [knownFactor_eq_one ha]; norm_num) ?_
  split
  · norm_num
  · exact F.edgeTo_pos ht v a (a v)

theorem scopedWeight_eq_zero_of_mismatch {t : ℝ} {known : Known V} {root : Option V}
    {a : Assignment V} {v : V} {s : Bool} (hv : v ∈ F.nodes root)
    (hk : known v = some s) (ha : a v ≠ s) : F.scopedWeight known root t a = 0 := by
  apply prod_eq_zero hv
  simp [factor, knownFactor_eq_zero hk ha]

end Finite

end Forest

section Uniform

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform mean over full Boolean assignments. Its factorization across a
coordinate cut includes the normalizing power of two automatically. -/
def assignmentMean (f : Assignment V → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card (Assignment V) : ℝ)

theorem assignment_card_pos : (0 : ℝ) < Fintype.card (Assignment V) := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => false⟩

theorem assignmentMean_add (f g : Assignment V → ℝ) :
    assignmentMean (fun a => f a + g a) = assignmentMean f + assignmentMean g := by
  simp [assignmentMean, sum_add_distrib, add_div]

theorem assignmentMean_const_mul (c : ℝ) (f : Assignment V → ℝ) :
    assignmentMean (fun a => c * f a) = c * assignmentMean f := by
  simp [assignmentMean, ← mul_sum, mul_div_assoc]

theorem assignmentMean_nonneg (f : Assignment V → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ assignmentMean f :=
  div_nonneg (sum_nonneg fun a _ => hf a) (assignment_card_pos (V := V)).le

theorem assignmentMean_pos (f : Assignment V → ℝ) (hf : ∀ a, 0 ≤ f a)
    {a : Assignment V} (ha : 0 < f a) : 0 < assignmentMean f := by
  apply div_pos _ (assignment_card_pos (V := V))
  exact ha.trans_le (single_le_sum (fun x _ => hf x) (mem_univ a))

def Depends (S : Set V) (f : Assignment V → ℝ) : Prop :=
  ∀ a b, Set.EqOn a b S → f a = f b

omit [Fintype V] [DecidableEq V] in
theorem Depends.mul {S : Set V} {f g : Assignment V → ℝ} (hf : Depends S f) (hg : Depends S g) :
    Depends S (fun a => f a * g a) := fun a b h =>
  congrArg₂ (· * ·) (hf a b h) (hg a b h)

omit [Fintype V] [DecidableEq V] in
theorem depends_pin (S : Set V) {v : V} (hv : v ∈ S) (s : Bool) : Depends S (pin v s) :=
  fun a b h => by simp [pin, h hv]

omit [Fintype V] [DecidableEq V] in
theorem depends_const (S : Set V) (c : ℝ) : Depends S (fun _ => c) := fun _ _ _ => rfl

private def swapCut (S : Set V) : Assignment V × Assignment V ≃ Assignment V × Assignment V := by
  classical
  let e (ab : Assignment V × Assignment V) : Assignment V × Assignment V :=
    (fun v => if v ∈ S then ab.1 v else ab.2 v, fun v => if v ∈ S then ab.2 v else ab.1 v)
  have he : Function.Involutive e := by
    intro ab
    apply Prod.ext <;> funext v <;> by_cases h : v ∈ S <;> simp [e, h]
  exact ⟨e, e, he, he⟩

theorem assignmentMean_mul_of_cut (S : Set V) (f g : Assignment V → ℝ)
    (hf : Depends S f) (hg : Depends Sᶜ g) :
    assignmentMean (fun a => f a * g a) = assignmentMean f * assignmentMean g := by
  classical
  let e := swapCut S
  have he (ab : Assignment V × Assignment V) :
      f (e ab).1 * g (e ab).1 = f ab.1 * g ab.2 := by
    rw [hf (e ab).1 ab.1, hg (e ab).1 ab.2]
    · intro v hv
      have hn : v ∉ S := hv
      change (if v ∈ S then ab.1 v else ab.2 v) = ab.2 v
      simp [hn]
    · intro v hv
      change (if v ∈ S then ab.1 v else ab.2 v) = ab.1 v
      simp [hv]
  have heq : (∑ ab : Assignment V × Assignment V, f ab.1 * g ab.2) =
      ∑ ab : Assignment V × Assignment V, f ab.1 * g ab.1 := by
    simpa only [he] using e.sum_comp (fun ab => f ab.1 * g ab.1)
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul] at heq
  have heq' : (∑ a, f a) * (∑ a, g a) =
      (Fintype.card (Assignment V) : ℝ) * ∑ a, f a * g a := by
    rw [heq, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have hcard := (assignment_card_pos (V := V)).ne'
  unfold assignmentMean
  field_simp [hcard]
  nlinarith only [heq']

end Uniform

namespace Forest

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Forest V)

def mass (known : Known V) (root : Option V) (t : ℝ) (f : Assignment V → ℝ) : ℝ :=
  assignmentMean (fun a => f a * F.scopedWeight known root t a)

def posterior (known : Known V) (t : ℝ) (a : Assignment V) : ℝ :=
  F.weight known t a / ∑ b, F.weight known t b

def probability (known : Known V) (t : ℝ) (x : V) (y : Bool) : ℝ :=
  F.mass known none t (pin x y) / F.mass known none t (fun _ => 1)

def subtreeWeight (known : Known V) (v : V) (t : ℝ) (s : Bool) : ℝ :=
  F.mass known (some v) t (pin v s)

def field (known : Known V) (v : V) (t : ℝ) : ℝ :=
  subtreeField (F.subtreeWeight known v t true) (F.subtreeWeight known v t false)

def incomingBeta (v : V) (t : ℝ) : ℝ :=
  match F.parent v with
  | none => 0
  | some _ => F.beta v t

def incomingField (v : V) (t : ℝ) : ℝ := linkField (F.incomingBeta v t)

theorem probability_eq_sum_posterior (known : Known V) (t : ℝ) (x : V) (y : Bool) :
    F.probability known t x y = ∑ a, pin x y a * F.posterior known t a := by
  unfold probability mass assignmentMean posterior weight
  simp only [one_mul]
  rw [div_div_div_cancel_right₀ (assignment_card_pos (V := V)).ne', sum_div]
  simp only [mul_div_assoc]

theorem mass_add (known : Known V) (root : Option V) (t : ℝ) (f g : Assignment V → ℝ) :
    F.mass known root t (fun a => f a + g a) = F.mass known root t f + F.mass known root t g := by
  simp [mass, add_mul, assignmentMean_add]

theorem mass_const_mul (known : Known V) (root : Option V) (t c : ℝ) (f : Assignment V → ℝ) :
    F.mass known root t (fun a => c * f a) = c * F.mass known root t f := by
  simp [mass, mul_assoc, assignmentMean_const_mul]

theorem mass_split (known : Known V) (root : Option V) (t : ℝ) (f : Assignment V → ℝ) (v : V) :
    F.mass known root t f =
      F.mass known root t (fun a => pin v true a * f a) +
        F.mass known root t (fun a => pin v false a * f a) := by
  rw [← F.mass_add]
  congr 1
  funext a
  rw [← add_mul, pin_add, one_mul]

theorem mass_pos_of {known : Known V} {root : Option V} {t : ℝ} (ht : F.ValidAt t)
    {f : Assignment V → ℝ} (hf : ∀ a, 0 ≤ f a) {a : Assignment V}
    (ha : Agrees known a) (hfa : 0 < f a) : 0 < F.mass known root t f :=
  assignmentMean_pos _ (fun b => mul_nonneg (hf b) (F.scopedWeight_nonneg ht known root b))
    (mul_pos hfa (F.scopedWeight_pos ht root ha))

theorem mass_one_pos {known : Known V} (root : Option V) {t : ℝ} (ht : F.ValidAt t) :
    0 < F.mass known root t (fun _ => 1) :=
  F.mass_pos_of ht (fun _ => by norm_num) (baseAssignment_agrees known) (by norm_num)

theorem mass_pin_pos {known : Known V} (root : Option V) {t : ℝ} (ht : F.ValidAt t)
    {v : V} (hv : known v = none) (s : Bool) : 0 < F.mass known root t (pin v s) := by
  refine F.mass_pos_of ht (pin_nonneg v s) (agrees_update (baseAssignment_agrees known) hv s) ?_
  simp [pin]

theorem mass_pin_pin_pos {known : Known V} (root : Option V) {t : ℝ} (ht : F.ValidAt t)
    {v u : V} (hv : known v = none) (hu : known u = none) (hne : v ≠ u) (s r : Bool) :
    0 < F.mass known root t (fun a => pin v s a * pin u r a) := by
  refine F.mass_pos_of ht (fun a => mul_nonneg (pin_nonneg v s a) (pin_nonneg u r a))
    (agrees_update (agrees_update (baseAssignment_agrees known) hu r) hv s) ?_
  simp [pin, Function.update_of_ne hne.symm]

theorem mass_pin_known_eq {known : Known V} {root : Option V} {t : ℝ} {v : V} {s : Bool}
    (hv : v ∈ F.nodes root) (hk : known v = some s) (f : Assignment V → ℝ) :
    F.mass known root t (fun a => pin v s a * f a) = F.mass known root t f := by
  unfold mass
  congr 1
  funext a
  by_cases ha : a v = s
  · simp [pin, ha]
  · simp [F.scopedWeight_eq_zero_of_mismatch hv hk ha]

end Forest

end

end GreedyMIS.Disclosure
