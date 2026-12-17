module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Concentration on finite probability spaces

The probability law is given by real point weights. Independence is expressed by
factorization over finite intersections, and conditional centering by a zero weighted
sum on each history fiber, including fibers of probability zero.
-/

open scoped BigOperators
open Classical

@[expose] public section

namespace GreedyMIS.Concentration

noncomputable section

variable {Ω ι : Type*} [Fintype Ω]

/-- Real-valued expectation with respect to the point weights `p`. -/
def expect (p : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * X ω

/-- The real-valued indicator of an event. -/
def indicator (A : Ω → Prop) (ω : Ω) : ℝ :=
  if A ω then 1 else 0

/-- The total weight of an event. -/
def eventProb (p : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  expect p (indicator A)

theorem eventProb_eq_sum_filter (p : Ω → ℝ) (A : Ω → Prop) :
    eventProb p A = ∑ ω ∈ Finset.univ.filter A, p ω := by
  simp only [eventProb, expect, indicator, Finset.sum_filter, mul_ite, mul_one, mul_zero]

theorem expect_mono {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : expect p X ≤ expect p Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hp ω)

theorem expect_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ expect p X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (h ω)

theorem expect_const {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) (c : ℝ) :
    expect p (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, hp]

theorem expect_add (p : Ω → ℝ) (X Y : Ω → ℝ) :
    expect p (fun ω => X ω + Y ω) = expect p X + expect p Y := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mul_const (p : Ω → ℝ) (X : Ω → ℝ) (c : ℝ) :
    expect p (fun ω => X ω * c) = expect p X * c := by
  simp only [expect, ← mul_assoc, Finset.sum_mul]

theorem expect_sum (p : Ω → ℝ) (s : Finset ι) (X : ι → Ω → ℝ) :
    expect p (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, expect p (X i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem eventProb_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (A : Ω → Prop) :
    0 ≤ eventProb p A :=
  expect_nonneg hp (fun ω => by unfold indicator; split <;> norm_num)

theorem eventProb_mono {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : eventProb p A ≤ eventProb p B := by
  apply expect_mono hp
  intro ω
  by_cases ha : A ω
  · simp [indicator, ha, h ω ha]
  · unfold indicator
    rw [ite_eq_right ha]
    split <;> norm_num

/-- Finite union bound, without any independence assumption. -/
theorem eventProb_exists_finset_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (s : Finset ι) (A : ι → Ω → Prop) :
    eventProb p (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, eventProb p (A i) := by
  unfold eventProb
  rw [← expect_sum]
  refine expect_mono hp fun ω => ?_
  by_cases h : ∃ i ∈ s, A i ω
  · obtain ⟨i, hi, hai⟩ := h
    have hs := Finset.single_le_sum (f := fun j => indicator (A j) ω)
      (fun j _ => by unfold indicator; split <;> norm_num) hi
    simpa [indicator, hai, show ∃ j ∈ s, A j ω from ⟨i, hi, hai⟩] using hs
  · rw [indicator, ite_eq_right h]
    exact Finset.sum_nonneg fun j _ => by unfold indicator; split <;> norm_num

/-- Finite Markov inequality. -/
theorem eventProb_ge_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    eventProb p (fun ω => a ≤ X ω) ≤ expect p X / a := by
  rw [le_div_iff₀ ha, eventProb, ← expect_mul_const]
  apply expect_mono hp
  intro ω
  by_cases h : a ≤ X ω
  · simp [indicator, h]
  · simpa [indicator, h] using hX ω

/-- Markov's inequality at an exponential threshold. -/
theorem exp_tail_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    eventProb p (fun ω => w ≤ X ω) ≤
      expect p (fun ω => Real.exp (t * X ω)) / Real.exp (t * w) :=
  (eventProb_mono hp (fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht))).trans
    (eventProb_ge_le hp (fun _ => Real.exp_nonneg _) (Real.exp_pos _))

/-- Mutual independence of the success events, equivalently factorization of all
their finite intersections for a normalized law. -/
def IndependentEvents (p : Ω → ℝ) (A : ι → Ω → Prop) : Prop :=
  ∀ s : Finset ι, eventProb p (fun ω => ∀ i ∈ s, A i ω) = ∏ i ∈ s, eventProb p (A i)

omit [Fintype Ω] in
theorem prod_indicator_eq (s : Finset ι) (A : ι → Ω → Prop) (ω : Ω) :
    (∏ i ∈ s, indicator (A i) ω) = indicator (fun ω => ∀ i ∈ s, A i ω) ω := by
  by_cases h : ∀ i ∈ s, A i ω
  · rw [indicator, ite_eq_left h]
    exact Finset.prod_eq_one fun i hi => by simp [indicator, h i hi]
  · push Not at h
    obtain ⟨i, hi, hai⟩ := h
    rw [indicator, ite_eq_right (fun h => hai (h i hi))]
    exact Finset.prod_eq_zero hi (by simp [indicator, hai])

theorem expect_prod_one_add_indicator {p : Ω → ℝ} {A : ι → Ω → Prop}
    (hind : IndependentEvents p A) (s : Finset ι) :
    expect p (fun ω => ∏ i ∈ s, (1 + indicator (A i) ω)) =
      ∏ i ∈ s, (1 + eventProb p (A i)) := by
  simp only [Finset.prod_one_add, prod_indicator_eq, expect_sum]
  exact Finset.sum_congr rfl fun t _ => hind t

/-- Exponential moment at `log 2` for a sum of independent indicators. -/
theorem bernoulli_mgf_log_two_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {A : ι → Ω → Prop}
    (hind : IndependentEvents p A) (s : Finset ι) {μ : ℝ}
    (hmean : ∑ i ∈ s, eventProb p (A i) ≤ μ) :
    expect p (fun ω => Real.exp (Real.log 2 * ∑ i ∈ s, indicator (A i) ω)) ≤ Real.exp μ := by
  have htwo (i : ι) (ω : Ω) :
      Real.exp (Real.log 2 * indicator (A i) ω) = 1 + indicator (A i) ω := by
    by_cases h : A i ω <;> norm_num [indicator, h, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp only [Finset.mul_sum, Real.exp_sum, htwo, expect_prod_one_add_indicator hind]
  exact (Real.prod_one_add_le_exp_sum s (fun i => eventProb_nonneg hp (A i))).trans
    (Real.exp_le_exp.mpr hmean)

/-- The paper's Bernoulli tail bound `(e/4)^μ`, in exponential form. -/
theorem bernoulli_tail_ge_two_mul {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {A : ι → Ω → Prop}
    (hind : IndependentEvents p A) (s : Finset ι) {μ : ℝ}
    (hmean : ∑ i ∈ s, eventProb p (A i) ≤ μ) :
    eventProb p (fun ω => 2 * μ ≤ ∑ i ∈ s, indicator (A i) ω) ≤
      Real.exp ((1 - 2 * Real.log 2) * μ) := by
  refine (exp_tail_le hp _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) _).trans ?_
  calc
    _ ≤ Real.exp μ / Real.exp (Real.log 2 * (2 * μ)) :=
      div_le_div_of_nonneg_right (bernoulli_mgf_log_two_le hp hind s hmean) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

/-- The same Bernoulli tail bound expressed as a real power. -/
theorem bernoulli_tail_ge_two_mul_rpow {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {A : ι → Ω → Prop}
    (hind : IndependentEvents p A) (s : Finset ι) {μ : ℝ}
    (hmean : ∑ i ∈ s, eventProb p (A i) ≤ μ) :
    eventProb p (fun ω => 2 * μ ≤ ∑ i ∈ s, indicator (A i) ω) ≤
      (Real.exp 1 / 4) ^ μ := by
  have hlog : Real.log (Real.exp 1 / 4) = 1 - 2 * Real.log 2 := by
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.rpow_def_of_pos (by positivity), hlog]
  exact bernoulli_tail_ge_two_mul hp hind s hmean

section ProductLaw

variable [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- The product law on independent finite coordinates. -/
def productWeight (q : ∀ i, κ i → ℝ) (ω : ∀ i, κ i) : ℝ :=
  ∏ i, q i (ω i)

omit [∀ i, Fintype (κ i)] in
theorem productWeight_nonneg {q : ∀ i, κ i → ℝ}
    (hq : ∀ i x, 0 ≤ q i x) (ω : ∀ i, κ i) : 0 ≤ productWeight q ω :=
  Finset.prod_nonneg fun i _ => hq i (ω i)

variable [DecidableEq ι]

theorem sum_productWeight {q : ∀ i, κ i → ℝ} (hq : ∀ i, ∑ x, q i x = 1) :
    ∑ ω, productWeight q ω = 1 := by
  rw [show (∑ ω, productWeight q ω) = ∏ i, ∑ x, q i x from (Fintype.prod_sum q).symm]
  simp only [hq, Finset.prod_const_one]

/-- The probability of coordinatewise constraints in a product law. -/
theorem eventProb_productWeight_all {q : ∀ i, κ i → ℝ} (hq : ∀ i, ∑ x, q i x = 1)
    (s : Finset ι) (A : ∀ i, κ i → Prop) :
    eventProb (productWeight q) (fun ω => ∀ i ∈ s, A i (ω i)) =
      ∏ i ∈ s, eventProb (q i) (A i) := by
  unfold eventProb expect
  calc
    _ = ∑ ω : (∀ i, κ i), ∏ i, q i (ω i) * (if i ∈ s then indicator (A i) (ω i) else 1) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [productWeight, Finset.prod_mul_distrib,
        ← prod_indicator_eq s (fun (i : ι) (x : ∀ i, κ i) => A i (x i)) ω, ← Finset.prod_filter]
      simp [indicator]
    _ = ∏ i, ∑ x, q i x * (if i ∈ s then indicator (A i) x else 1) :=
      (Fintype.prod_sum (fun i (x : κ i) =>
        q i x * (if i ∈ s then indicator (A i) x else 1))).symm
    _ = ∏ i, if i ∈ s then (∑ x, q i x * indicator (A i) x) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [hi, hq]
    _ = _ := by rw [← Finset.prod_filter]; simp

theorem independentEvents_productWeight {q : ∀ i, κ i → ℝ} (hq : ∀ i, ∑ x, q i x = 1)
    (A : ∀ i, κ i → Prop) :
    IndependentEvents (productWeight q) (fun i ω => A i (ω i)) := by
  intro s
  rw [eventProb_productWeight_all hq s A]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa using (eventProb_productWeight_all hq {i} A).symm

end ProductLaw

section BoundedIncrements

/-- The outcomes consistent with one snapshot of the past. -/
def historyFiber {H : Type*} (history : Ω → H) (h : H) : Finset Ω :=
  Finset.univ.filter (fun ω => history ω = h)

/-- Conditional mean zero on every history fiber, expressed without division. -/
def CenteredGiven {H : Type*} (p : Ω → ℝ) (history : Ω → H) (X : Ω → ℝ) : Prop :=
  ∀ h, ∑ ω ∈ historyFiber history h, p ω * X ω = 0

theorem CenteredGiven.expect_mul {H : Type*} {p : Ω → ℝ} {history : Ω → H} {X : Ω → ℝ}
    (hc : CenteredGiven p history X) (f : H → ℝ) :
    expect p (fun ω => f (history ω) * X ω) = 0 := by
  have hmaps (ω : Ω) (hω : ω ∈ Finset.univ) : history ω ∈ Finset.univ.image history :=
    Finset.mem_image_of_mem history hω
  unfold expect
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_eq_zero fun h _ => ?_
  change ∑ ω ∈ historyFiber history h, p ω * (f (history ω) * X ω) = 0
  calc
    _ = ∑ ω ∈ historyFiber history h, f h * (p ω * X ω) := by
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
      ring
    _ = 0 := by rw [← Finset.mul_sum, hc h, mul_zero]

/-- Coarsening the history preserves conditional centering. -/
theorem CenteredGiven.comp {H K : Type*} {p : Ω → ℝ} {history : Ω → H} {X : Ω → ℝ}
    (hc : CenteredGiven p history X) (f : H → K) :
    CenteredGiven p (fun ω => f (history ω)) X := by
  intro k
  rw [← hc.expect_mul (fun h => if f h = k then 1 else 0)]
  unfold expect historyFiber
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by
    by_cases he : f (history ω) = k <;> simp [he]

private theorem exp_le_chord {b x : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (t : ℝ) :
    Real.exp (t * x) ≤
      Real.cosh (t * b) + (Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b) * x := by
  let a := (b - x) / (2 * b)
  let c := (b + x) / (2 * b)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (abs_le.mp hx).2) (by positivity)
  have hc : 0 ≤ c := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hac : a + c = 1 := by dsimp [a, c]; field_simp [hb.ne']; ring
  have htx : a * (-(t * b)) + c * (t * b) = t * x := by
    dsimp [a, c]
    field_simp [hb.ne']
    ring
  have h := convexOn_exp.2 (Set.mem_univ (-(t * b))) (Set.mem_univ (t * b)) ha hc hac
  simp only [smul_eq_mul, htx] at h
  calc
    _ ≤ a * Real.exp (-(t * b)) + c * Real.exp (t * b) := h
    _ = _ := by rw [Real.cosh_eq]; dsimp [a, c]; field_simp [hb.ne']; ring

/-- Adding a centered, bounded increment multiplies the exponential-moment upper
bound by at most `exp (t² b² / 2)`, even for history-dependent increments. -/
theorem expect_exp_add_le {H : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {history : Ω → H} {X : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : CenteredGiven p history X) (hbound : ∀ ω, |X ω| ≤ b) (S : H → ℝ) (t : ℝ) :
    expect p (fun ω => Real.exp (t * (S (history ω) + X ω))) ≤
      expect p (fun ω => Real.exp (t * S (history ω))) * Real.exp (t ^ 2 * b ^ 2 / 2) := by
  let c := Real.cosh (t * b)
  let d := (Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b)
  have hz : expect p (fun ω => Real.exp (t * S (history ω)) * (d * X ω)) = 0 := by
    simpa only [mul_assoc] using hc.expect_mul (fun h => Real.exp (t * S h) * d)
  calc
    _ ≤ expect p (fun ω => Real.exp (t * S (history ω)) * (c + d * X ω)) := by
      refine expect_mono hp fun ω => ?_
      rw [mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_chord hb (hbound ω) t) (Real.exp_nonneg _)
    _ = expect p (fun ω => Real.exp (t * S (history ω))) * c := by
      simp only [mul_add, expect_add, expect_mul_const, hz, add_zero]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (expect_nonneg hp fun _ => Real.exp_nonneg _)
      calc
        c ≤ Real.exp ((t * b) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
        _ = _ := by congr 1; ring

/-- Sum of the first `n` increments (indexed starting at zero). -/
def prefixSum (V : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, V j ω

omit [Fintype Ω] in
@[simp] theorem prefix_zero (V : ℕ → Ω → ℝ) (ω : Ω) : prefixSum V 0 ω = 0 := by
  simp [prefixSum]

omit [Fintype Ω] in
theorem prefix_succ (V : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prefixSum V (n + 1) ω = prefixSum V n ω + V n ω := by
  simp [prefixSum, Finset.sum_range_succ]

/-- The exponential moment of the sum of conditionally centered increments.
It suffices to center each increment given the running sum, rather than the
entire past. -/
theorem prefix_mgf_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1)
    (V : ℕ → Ω → ℝ) {n : ℕ} {b : ℝ} (hb : 0 < b)
    (hc : ∀ j < n, CenteredGiven p (prefixSum V j) (V j))
    (hbound : ∀ j < n, ∀ ω, |V j ω| ≤ b) (t : ℝ) :
    expect p (fun ω => Real.exp (t * prefixSum V n ω)) ≤
      Real.exp ((n : ℝ) * (t ^ 2 * b ^ 2 / 2)) := by
  induction n with
  | zero => simp [expect_const hnorm]
  | succ n ih =>
    calc
      _ ≤ expect p (fun ω => Real.exp (t * prefixSum V n ω)) *
          Real.exp (t ^ 2 * b ^ 2 / 2) := by
        simp only [prefix_succ]
        exact expect_exp_add_le hp hb (hc n n.lt_succ_self) (hbound n n.lt_succ_self) id t
      _ ≤ Real.exp ((n : ℝ) * (t ^ 2 * b ^ 2 / 2)) * Real.exp (t ^ 2 * b ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right
          (ih (fun j hj => hc j (Nat.lt_succ_of_lt hj)) (fun j hj => hbound j (Nat.lt_succ_of_lt hj)))
          (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

/-- A two-sided tail bound from a common upper bound on the two exponential moments. -/
theorem exp_abs_tail_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (w : ℝ) {M : ℝ}
    (hpos : expect p (fun ω => Real.exp (t * X ω)) ≤ M)
    (hneg : expect p (fun ω => Real.exp (-t * X ω)) ≤ M) :
    eventProb p (fun ω => w ≤ |X ω|) ≤ 2 * M / Real.exp (t * w) := by
  rw [le_div_iff₀ (Real.exp_pos _), eventProb, ← expect_mul_const]
  calc
    _ ≤ expect p (fun ω => Real.exp (t * X ω) + Real.exp (-t * X ω)) := by
      refine expect_mono hp fun ω => ?_
      by_cases h : w ≤ |X ω|
      · rw [indicator, ite_eq_left h, one_mul]
        rcases le_abs.mp h with h | h
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)).trans
            (le_add_of_nonneg_right (Real.exp_nonneg _))
        · have hh : t * w ≤ -t * X ω := by
            simpa only [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left h ht
          exact (Real.exp_le_exp.mpr hh).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
      · simp only [indicator, h, ite_false, zero_mul]
        exact add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ ≤ _ := by rw [expect_add, two_mul]; exact add_le_add hpos hneg

/-- A two-sided Azuma–Hoeffding bound at any prefix of a horizon `n`, with
the uniform denominator `2 * n * b²` used in the paper. -/
theorem prefix_abs_tail_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1)
    (V : ℕ → Ω → ℝ) {m n : ℕ} (hm : m ≤ n) (hn : 0 < n) {b w : ℝ}
    (hb : 0 < b) (hw : 0 < w)
    (hc : ∀ j < n, CenteredGiven p (prefixSum V j) (V j))
    (hbound : ∀ j < n, ∀ ω, |V j ω| ≤ b) :
    eventProb p (fun ω => w ≤ |prefixSum V m ω|) ≤
      2 * Real.exp (-w ^ 2 / (2 * (n : ℝ) * b ^ 2)) := by
  let t := w / ((n : ℝ) * b ^ 2)
  have ht : 0 ≤ t := div_nonneg hw.le (by positivity)
  have he (u : ℝ) :
      expect p (fun ω => Real.exp (u * prefixSum V m ω)) ≤
        Real.exp ((n : ℝ) * (u ^ 2 * b ^ 2 / 2)) := by
    refine (prefix_mgf_le hp hnorm V hb
      (fun j hj => hc j (hj.trans_le hm)) (fun j hj => hbound j (hj.trans_le hm)) u).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
  have hopt : (n : ℝ) * (t ^ 2 * b ^ 2 / 2) - t * w =
      -w ^ 2 / (2 * (n : ℝ) * b ^ 2) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [t]
    field_simp [hn'.ne', hb.ne']
    ring
  have hneg : expect p (fun ω => Real.exp (-t * prefixSum V m ω)) ≤
      Real.exp ((n : ℝ) * (t ^ 2 * b ^ 2 / 2)) := by simpa only [neg_sq] using he (-t)
  calc
    _ ≤ 2 * Real.exp ((n : ℝ) * (t ^ 2 * b ^ 2 / 2)) / Real.exp (t * w) :=
      exp_abs_tail_le hp (prefixSum V m) ht w (he t) hneg
    _ = _ := by rw [mul_div_assoc (2 : ℝ), ← Real.exp_sub, hopt]

/-- Maximal prefix concentration, with exactly the paper's `2n` prefactor.
The event includes prefix zero, which cannot cross a positive threshold. -/
theorem maximal_prefix_abs_tail_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1)
    (V : ℕ → Ω → ℝ) {n : ℕ} {b w : ℝ} (hb : 0 < b) (hw : 0 < w)
    (hc : ∀ j < n, CenteredGiven p (prefixSum V j) (V j))
    (hbound : ∀ j < n, ∀ ω, |V j ω| ≤ b) :
    eventProb p (fun ω => ∃ m ≤ n, w ≤ |prefixSum V m ω|) ≤
      2 * (n : ℝ) * Real.exp (-w ^ 2 / (2 * (n : ℝ) * b ^ 2)) := by
  have he (ω : Ω) : (∃ m ≤ n, w ≤ |prefixSum V m ω|) ↔
      ∃ j ∈ Finset.range n, w ≤ |prefixSum V (j + 1) ω| := by
    constructor
    · rintro ⟨m, hm, h⟩
      cases m with
      | zero => exact (hw.not_ge (by simpa using h)).elim
      | succ j => exact ⟨j, Finset.mem_range.mpr (Nat.lt_of_succ_le hm), h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j + 1, Nat.succ_le_of_lt (Finset.mem_range.mp hj), h⟩
  rw [show (fun ω => ∃ m ≤ n, w ≤ |prefixSum V m ω|) =
    (fun ω => ∃ j ∈ Finset.range n, w ≤ |prefixSum V (j + 1) ω|) from
      funext (fun ω => propext (he ω))]
  refine (eventProb_exists_finset_le hp _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range n, 2 * Real.exp (-w ^ 2 / (2 * (n : ℝ) * b ^ 2)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      exact prefix_abs_tail_le hp hnorm V (Nat.succ_le_of_lt hj')
        (Nat.zero_le j |>.trans_lt hj') hb hw hc hbound
    _ = _ := by simp; ring

/-- History-based form of maximal prefix concentration: `read` recovers the
running sum from the information revealed before each increment. -/
theorem maximal_prefix_abs_tail_le_of_history {H : ℕ → Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1)
    (V : ℕ → Ω → ℝ) (history : (j : ℕ) → Ω → H j) (read : (j : ℕ) → H j → ℝ)
    {n : ℕ} {b w : ℝ} (hb : 0 < b) (hw : 0 < w)
    (hread : ∀ j < n, ∀ ω, read j (history j ω) = prefixSum V j ω)
    (hc : ∀ j < n, CenteredGiven p (history j) (V j))
    (hbound : ∀ j < n, ∀ ω, |V j ω| ≤ b) :
    eventProb p (fun ω => ∃ m ≤ n, w ≤ |prefixSum V m ω|) ≤
      2 * (n : ℝ) * Real.exp (-w ^ 2 / (2 * (n : ℝ) * b ^ 2)) :=
  maximal_prefix_abs_tail_le hp hnorm V hb hw
    (fun j hj => funext (hread j hj) ▸ (hc j hj).comp (read j)) hbound

end BoundedIncrements
end
end GreedyMIS.Concentration
