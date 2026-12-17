module

public import Mathlib

@[expose] public section

namespace GreedyMIS.Disclosure.Load

noncomputable section

open Finset

/-- The source followed by its strict hidden ancestors, listed towards the root. -/
structure Path (V : Type*) where
  length : ℕ
  node : Fin (length + 1) ↪ V

namespace Path

variable {V : Type*}

def source (p : Path V) : V := p.node 0

def ancestor (p : Path V) (j : Fin p.length) : V := p.node j.succ

theorem ancestor_injective (p : Path V) : Function.Injective p.ancestor := by
  intro i j hij
  apply Fin.ext
  exact Nat.succ.inj (congrArg Fin.val (p.node.injective hij))

theorem ancestor_ne_source (p : Path V) (j : Fin p.length) : p.ancestor j ≠ p.source := by
  intro h
  have heq := congrArg Fin.val (p.node.injective h)
  change j.val + 1 = 0 at heq
  omega

theorem level_le_source_add (p : Path V) (level : V → ℕ)
    (hstep : ∀ j : Fin p.length, level (p.ancestor j) ≤ level (p.node j.castSucc) + 1)
    (j : Fin p.length) : level (p.ancestor j) ≤ level p.source + (j.val + 1) := by
  have h (k : Fin (p.length + 1)) : level (p.node k) ≤ level p.source + k.val := by
    induction k using Fin.induction with
    | zero => simp [source]
    | succ k ih => simpa [ancestor, Nat.add_assoc] using (hstep k).trans (Nat.add_le_add_right ih 1)
  exact h j.succ

theorem depth_lt_source (p : Path V) (depth : V → ℕ)
    (hstep : ∀ j : Fin p.length, depth (p.ancestor j) < depth (p.node j.castSucc))
    (j : Fin p.length) : depth (p.ancestor j) < depth p.source := by
  have h (k : Fin (p.length + 1)) : depth (p.node k) ≤ depth p.source := by
    induction k using Fin.induction with
    | zero => exact le_rfl
    | succ k ih => exact (hstep k).le.trans ih
  exact (hstep j).trans_le (h j.castSucc)

variable [DecidableEq V]

def increment (p : Path V) (ρ : ℝ) (v : V) : ℝ :=
  ∑ j : Fin p.length, if p.ancestor j = v then ρ ^ (2 * (j.val + 1)) else 0

theorem increment_nonneg (p : Path V) (ρ : ℝ) (v : V) : 0 ≤ p.increment ρ v := by
  unfold increment
  refine sum_nonneg fun j _ => ?_
  split
  · rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  · exact le_rfl

theorem increment_eq_zero (p : Path V) (ρ : ℝ) (v : V)
    (h : ∀ j, p.ancestor j ≠ v) : p.increment ρ v = 0 := by
  simp [increment, h]

theorem increment_ancestor (p : Path V) (ρ : ℝ) (j : Fin p.length) :
    p.increment ρ (p.ancestor j) = ρ ^ (2 * (j.val + 1)) := by
  classical
  unfold increment
  simp only [p.ancestor_injective.eq_iff]
  simp

theorem increment_le_sq (p : Path V) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (v : V) :
    p.increment ρ v ≤ ρ ^ 2 := by
  by_cases hav : ∃ j, p.ancestor j = v
  · obtain ⟨j, rfl⟩ := hav
    rw [p.increment_ancestor]
    exact pow_le_pow_of_le_one hρ hρ₁ (by omega)
  · rw [p.increment_eq_zero ρ v (fun j hj => hav ⟨j, hj⟩)]
    exact sq_nonneg ρ

end Path

/-- Finite disclosure data. The local assumptions record unit-bounded level steps, strictly
decreasing depth, and that no node of the path has previously been disclosed. -/
structure Trace (V : Type*) (n : ℕ) where
  path : Fin n → Path V
  extra : Fin n → Bool
  level : V → ℕ
  depth : V → ℕ
  level_step : ∀ (i : Fin n) (j : Fin (path i).length),
    level ((path i).ancestor j) ≤ level ((path i).node j.castSucc) + 1 ∧
      level ((path i).node j.castSucc) ≤ level ((path i).ancestor j) + 1
  depth_step : ∀ (i : Fin n) (j : Fin (path i).length),
    depth ((path i).ancestor j) < depth ((path i).node j.castSucc)
  path_hidden : ∀ (i prev : Fin n), prev.val < i.val →
    ∀ j : Fin ((path i).length + 1), (path prev).source ≠ (path i).node j

namespace Trace

variable {V : Type*} {n : ℕ} (T : Trace V n)

def source (i : Fin n) : V := (T.path i).source

def Hidden (k : ℕ) (v : V) : Prop := ∀ i : Fin n, i.val < k → T.source i ≠ v

theorem source_injective : Function.Injective T.source := by
  intro i j h
  apply Fin.ext
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact T.path_hidden j i hij 0 h
  · exact T.path_hidden i j hij 0 h.symm

include T in
theorem length_le_card [Fintype V] : n ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective T.source T.source_injective

theorem hidden_path (i : Fin n) (j : Fin ((T.path i).length + 1)) :
    T.Hidden i.val ((T.path i).node j) :=
  fun prev hprev => T.path_hidden i prev hprev j

theorem hidden_ancestor_after (i : Fin n) (j : Fin (T.path i).length) :
    T.Hidden (i.val + 1) ((T.path i).ancestor j) := by
  intro prev hp
  by_cases hpi : prev.val < i.val
  · exact T.path_hidden i prev hpi j.succ
  · have heq : prev = i := Fin.ext (by omega)
    subst prev
    exact Ne.symm ((T.path i).ancestor_ne_source j)

variable [DecidableEq V]

/-- Load at the beginning of step `k`; values of previously disclosed nodes
are retained for accounting, but never receive another increment. -/
def load (ρ : ℝ) (k : ℕ) (v : V) : ℝ :=
  ∑ i : Fin n, if i.val < k then (T.path i).increment ρ v else 0

theorem increment_eq_zero_of_disclosed (ρ : ℝ) {i prev : Fin n} (h : prev.val < i.val) :
    (T.path i).increment ρ (T.source prev) = 0 :=
  (T.path i).increment_eq_zero ρ _ fun j => (T.path_hidden i prev h j.succ).symm

@[simp] theorem load_zero (ρ : ℝ) (v : V) : T.load ρ 0 v = 0 := by simp [load]

theorem load_nonneg (ρ : ℝ) (k : ℕ) (v : V) : 0 ≤ T.load ρ k v := by
  unfold load
  exact sum_nonneg fun i _ => by split <;> first | exact (T.path i).increment_nonneg ρ v | rfl

theorem load_succ (ρ : ℝ) (i : Fin n) (v : V) :
    T.load ρ (i.val + 1) v = T.load ρ i.val v + (T.path i).increment ρ v := by
  classical
  have hterm (j : Fin n) :
      (if j.val < i.val + 1 then (T.path j).increment ρ v else 0) =
        (if j.val < i.val then (T.path j).increment ρ v else 0) +
          (if j = i then (T.path j).increment ρ v else 0) := by
    by_cases heq : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h => heq (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hiff, heq]
  unfold load
  simp_rw [hterm]
  rw [sum_add_distrib]
  simp

theorem load_mono (ρ : ℝ) {k l : ℕ} (hkl : k ≤ l) (v : V) : T.load ρ k v ≤ T.load ρ l v := by
  unfold load
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.val < k
  · simp [hi, hi.trans_le hkl]
  · by_cases hi' : i.val < l
    · simpa [hi, hi'] using (T.path i).increment_nonneg ρ v
    · simp [hi, hi']

/-- Ordinary steps wait until there is no saturated hidden node. Extra steps
select a saturated node whose depth is minimal among saturated hidden nodes. -/
structure Rule (ρ : ℝ) : Prop where
  extra_threshold : ∀ i, T.extra i = true → 1 ≤ T.load ρ i.val (T.source i)
  priority : ∀ (i : Fin n) (v : V), T.Hidden i.val v → 1 ≤ T.load ρ i.val v →
    T.extra i = true ∧ T.depth (T.source i) ≤ T.depth v

theorem increment_eq_zero_of_threshold {ρ : ℝ} (h : T.Rule ρ) {i : Fin n} {v : V}
    (hv : T.Hidden i.val v) (hload : 1 ≤ T.load ρ i.val v) : (T.path i).increment ρ v = 0 := by
  apply (T.path i).increment_eq_zero
  intro j hj
  have hdep := (T.path i).depth_lt_source T.depth (T.depth_step i) j
  rw [hj] at hdep
  exact (not_lt_of_ge (h.priority i v hv hload).2) hdep

theorem hidden_load_lt_one_add_sq {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (h : T.Rule ρ)
    {k : ℕ} (hk : k ≤ n) {v : V} (hv : T.Hidden k v) : T.load ρ k v < 1 + ρ ^ 2 := by
  induction k with
  | zero => rw [T.load_zero]; positivity
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    have hv' : T.Hidden i.val v := fun prev hprev => hv prev (Nat.lt_succ_of_lt hprev)
    have hind := ih (by omega) hv'
    change T.load ρ (i.val + 1) v < 1 + ρ ^ 2
    rw [T.load_succ ρ i]
    by_cases hthreshold : 1 ≤ T.load ρ i.val v
    · rwa [T.increment_eq_zero_of_threshold h hv' hthreshold, add_zero]
    · exact add_lt_add_of_lt_of_le (lt_of_not_ge hthreshold) ((T.path i).increment_le_sq hρ hρ₁ v)

theorem hidden_load_lt_two {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (h : T.Rule ρ)
    {k : ℕ} (hk : k ≤ n) {v : V} (hv : T.Hidden k v) : T.load ρ k v < 2 := by
  have hsq := (sq_lt_one_iff_abs_lt_one ρ).mpr (by rwa [abs_of_nonneg hρ])
  exact (T.hidden_load_lt_one_add_sq hρ hρ₁.le h hk hv).trans (by linarith)

/-- A strict ancestor remains below two after its load increment on the current disclosure. -/
theorem ancestor_load_after_lt_two {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (h : T.Rule ρ)
    (i : Fin n) (j : Fin (T.path i).length) :
    T.load ρ i.val ((T.path i).ancestor j) + ρ ^ (2 * (j.val + 1)) < 2 := by
  have hcap := T.hidden_load_lt_two hρ hρ₁ h (Nat.succ_le_of_lt i.isLt)
    (T.hidden_ancestor_after i j)
  rwa [T.load_succ ρ i, (T.path i).increment_ancestor] at hcap

end Trace

/-- The weight of disclosing a sign at level `i`. -/
def weight (ω : ℝ) (i : ℕ) : ℝ := 1 / ω ^ (2 * i)

theorem weight_nonneg {ω : ℝ} (hω : 0 < ω) (i : ℕ) : 0 ≤ weight ω i := by
  unfold weight
  positivity

def chargeFactor (ρ ω : ℝ) : ℝ := (ρ / ω) ^ 2 / (1 - (ρ / ω) ^ 2)

private theorem sum_geometric_positive_le {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (m : ℕ) :
    ∑ j : Fin m, r ^ (j.val + 1) ≤ r / (1 - r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => r ^ (j + 1))]
  simp_rw [pow_succ' r]
  rw [← mul_sum, geom_sum_eq h₁.ne]
  have heq : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    rw [← neg_sub r 1, ← neg_sub (r ^ m) 1, neg_div_neg_eq]
  rw [heq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr h₁.le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg h₀ m)) h₀

theorem chargeFactor_paper {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 < L) :
    chargeFactor ρ (L * ρ) = 1 / (L ^ 2 - 1) := by
  have hL₀ : 0 < L := by linarith
  have hratio : ρ / (L * ρ) = 1 / L := by field_simp [hρ.ne', hL₀.ne']
  have hsq : 1 < L ^ 2 := by nlinarith
  have hratio' : (1 / L : ℝ) < 1 := (div_lt_one hL₀).mpr hL
  have hsq' := (sq_lt_one_iff_abs_lt_one (1 / L : ℝ)).mpr (by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / L by positivity)]
    exact hratio')
  rw [chargeFactor, hratio]
  field_simp [hL₀.ne', (sub_pos.mpr hsq).ne', (sub_pos.mpr hsq').ne']

namespace Path

variable {V : Type*} [Fintype V] [DecidableEq V]

def weightedIncrement (p : Path V) (ρ ω : ℝ) (level : V → ℕ) : ℝ :=
  ∑ v : V, weight ω (level v) * p.increment ρ v

theorem weightedIncrement_eq (p : Path V) (ρ ω : ℝ) (level : V → ℕ) :
    p.weightedIncrement ρ ω level =
      ∑ j : Fin p.length, weight ω (level (p.ancestor j)) * ρ ^ (2 * (j.val + 1)) := by
  unfold weightedIncrement increment
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_ite, mul_zero]
  simp

/-- Every step changes levels by at most one, so charging an ancestor of
distance `j` costs at most `(ρ / ω)^(2j)` times the source's weight. -/
theorem weightedIncrement_le (p : Path V) {ρ ω : ℝ} (level : V → ℕ)
    (hρ : 0 ≤ ρ) (hω : 0 < ω) (hω₁ : ω ≤ 1) (hρω : ρ < ω)
    (hstep : ∀ j : Fin p.length, level (p.ancestor j) ≤ level (p.node j.castSucc) + 1) :
    p.weightedIncrement ρ ω level ≤ chargeFactor ρ ω * weight ω (level p.source) := by
  let r := (ρ / ω) ^ 2
  have hr₀ : 0 ≤ ρ / ω := by positivity
  have hr₁ : ρ / ω < 1 := (div_lt_one hω).mpr hρω
  have hr : r < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_of_nonneg hr₀])
  have hpoint (j : Fin p.length) :
      weight ω (level (p.ancestor j)) * ρ ^ (2 * (j.val + 1)) ≤
        weight ω (level p.source) * r ^ (j.val + 1) := by
    let k := j.val + 1
    have hl := p.level_le_source_add level hstep j
    have hw : weight ω (level (p.ancestor j)) ≤ weight ω (level p.source + k) :=
      one_div_le_one_div_of_le (pow_pos hω _) (pow_le_pow_of_le_one hω.le hω₁ (by omega))
    calc
      _ ≤ weight ω (level p.source + k) * ρ ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by
        change weight ω (level p.source + k) * ρ ^ (2 * k) = weight ω (level p.source) * r ^ k
        unfold r weight
        rw [Nat.mul_add, pow_add, ← pow_mul, div_pow, div_mul_eq_mul_div, div_mul_div_comm]
  rw [p.weightedIncrement_eq]
  calc
    _ ≤ ∑ j : Fin p.length, weight ω (level p.source) * r ^ (j.val + 1) :=
      sum_le_sum fun j _ => hpoint j
    _ = weight ω (level p.source) * ∑ j : Fin p.length, r ^ (j.val + 1) := (mul_sum ..).symm
    _ ≤ weight ω (level p.source) * chargeFactor ρ ω :=
      mul_le_mul_of_nonneg_left (sum_geometric_positive_le (sq_nonneg _) hr _) (weight_nonneg hω _)
    _ = _ := mul_comm _ _

end Path

namespace Trace

variable {V : Type*} {n : ℕ} (T : Trace V n)

def extraSteps : Finset (Fin n) := univ.filter (fun i => T.extra i = true)

def totalWeight (ω : ℝ) : ℝ := ∑ i : Fin n, weight ω (T.level (T.source i))

def extraWeight (ω : ℝ) : ℝ := ∑ i ∈ T.extraSteps, weight ω (T.level (T.source i))

def ordinaryWeight (ω : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => ¬ T.extra i = true), weight ω (T.level (T.source i))

theorem extra_add_ordinary (ω : ℝ) : T.extraWeight ω + T.ordinaryWeight ω = T.totalWeight ω :=
  sum_filter_add_sum_filter_not _ _ _

variable [DecidableEq V] [Fintype V]

/-- Distinct extra disclosures each pay their weight from a distinct saturated load. -/
theorem extraWeight_le_weightedLoad {ρ ω : ℝ} (hω : 0 < ω)
    (hthreshold : ∀ i, T.extra i = true → 1 ≤ T.load ρ i.val (T.source i)) :
    T.extraWeight ω ≤ ∑ v : V, weight ω (T.level v) * T.load ρ n v := by
  let f (v : V) := weight ω (T.level v) * T.load ρ n v
  unfold extraWeight
  calc
    _ ≤ ∑ i ∈ T.extraSteps, f (T.source i) := by
      refine sum_le_sum fun i hi => ?_
      have h := hthreshold i (mem_filter.mp hi).2
      have hfin : 1 ≤ T.load ρ n (T.source i) :=
        h.trans (T.load_mono ρ i.isLt.le (T.source i))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfin (weight_nonneg hω (T.level (T.source i)))
    _ = ∑ v ∈ T.extraSteps.image T.source, f v := (sum_image T.source_injective.injOn).symm
    _ ≤ ∑ v : V, f v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
        mul_nonneg (weight_nonneg hω _) (T.load_nonneg ρ n v)

theorem weightedLoad_le_charge {ρ ω : ℝ} (hρ : 0 ≤ ρ) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hρω : ρ < ω) :
    (∑ v : V, weight ω (T.level v) * T.load ρ n v) ≤ chargeFactor ρ ω * T.totalWeight ω := by
  simp only [load, Fin.isLt, ite_true, mul_sum]
  rw [sum_comm]
  change (∑ i : Fin n, (T.path i).weightedIncrement ρ ω T.level) ≤ _
  unfold totalWeight
  rw [mul_sum]
  exact sum_le_sum fun i _ =>
    (T.path i).weightedIncrement_le T.level hρ hω hω₁ hρω (fun j => (T.level_step i j).1)

theorem extraWeight_le_charge {ρ ω : ℝ} (hρ : 0 ≤ ρ) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hρω : ρ < ω) (hthreshold : ∀ i, T.extra i = true → 1 ≤ T.load ρ i.val (T.source i)) :
    T.extraWeight ω ≤ chargeFactor ρ ω * T.totalWeight ω :=
  (T.extraWeight_le_weightedLoad hω hthreshold).trans (T.weightedLoad_le_charge hρ hω hω₁ hρω)

/-- The paper's load charge, with `ω = L * ρ`. -/
theorem extraWeight_le_paper {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 < L) (hω₁ : L * ρ ≤ 1)
    (h : T.Rule ρ) :
    T.extraWeight (L * ρ) ≤ (1 / (L ^ 2 - 1)) * T.totalWeight (L * ρ) := by
  have hL₀ : 0 < L := by linarith
  have hρω : ρ < L * ρ := by nlinarith
  have hc := T.extraWeight_le_charge hρ.le (by positivity) hω₁ hρω h.extra_threshold
  rwa [chargeFactor_paper hρ hL] at hc

theorem totalWeight_le_two_ordinary {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L) (hω₁ : L * ρ ≤ 1)
    (h : T.Rule ρ) :
    T.totalWeight (L * ρ) ≤ 2 * T.ordinaryWeight (L * ρ) := by
  have hL₀ : 0 < L := by linarith
  have htotal : 0 ≤ T.totalWeight (L * ρ) := sum_nonneg fun _ _ =>
    weight_nonneg (by positivity) _
  have hfactor : 1 / (L ^ 2 - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hextra := (T.extraWeight_le_paper hρ (by linarith) hω₁ h).trans
    (mul_le_mul_of_nonneg_right hfactor htotal)
  linarith [T.extra_add_ordinary (L * ρ)]

end Trace

/-- The pathwise charge survives finite averaging, including when the number of
disclosures depends on the outcome. The ordinary-weight estimate is separate. -/
theorem weighted_total_le_two_ordinary {V Ω : Type*} [DecidableEq V] [Fintype V] [Fintype Ω]
    {n : Ω → ℕ} (T : ∀ a : Ω, Trace V (n a)) (mass : Ω → ℝ) (hmass : ∀ a, 0 ≤ mass a)
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L) (hω₁ : L * ρ ≤ 1) (h : ∀ a, (T a).Rule ρ) :
    (∑ a : Ω, mass a * (T a).totalWeight (L * ρ)) ≤
      2 * ∑ a : Ω, mass a * (T a).ordinaryWeight (L * ρ) := by
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ mass a * (2 * (T a).ordinaryWeight (L * ρ)) :=
      mul_le_mul_of_nonneg_left ((T a).totalWeight_le_two_ordinary hρ hL hω₁ (h a)) (hmass a)
    _ = _ := by ring

end

end GreedyMIS.Disclosure.Load
