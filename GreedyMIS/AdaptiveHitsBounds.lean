module

public import GreedyMIS.AdaptiveHitsConditional
import Mathlib.Tactic

/-!
# Hit and touched-vertex bounds for the actual world law

One fresh hit can expose at most two new levels. For `D ∈ {0,1,2}` we
use `2^D ≤ 1 + 3D/2`. This bounds the touched-count exponential moment
directly without conditioning on the final hit or touched counts.
-/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS

open Concentration

noncomputable section

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)

private theorem expect_two_pow_add_adaptive (R : Ω → Ω → Prop) (hR : Equivalence R)
    (A D : Ω → ℕ) (c : ℝ) (hA : ∀ a x, R a x → A x = A a)
    (hD : ∀ a, P.cylinderExpect (R a) (fun x => (2 : ℝ) ^ D x) ≤ c * P.prob (R a)) :
    P.expect (fun x => (2 : ℝ) ^ (A x + D x)) ≤ c * P.expect (fun x => (2 : ℝ) ^ A x) := by
  rw [← P.expect_mul]
  refine P.expect_le_of_cylinder_le R hR _ _ fun a => ?_
  calc
    _ = (2 : ℝ) ^ A a * P.cylinderExpect (R a) (fun x => (2 : ℝ) ^ D x) := by
      rw [← P.cylinderExpect_mul]
      exact P.cylinderExpect_congr (fun x hx => by rw [pow_add, hA a x hx])
    _ ≤ (2 : ℝ) ^ A a * (c * P.prob (R a)) :=
      mul_le_mul_of_nonneg_left (hD a) (by positivity)
    _ = P.cylinderExpect (R a) (fun _ => c * (2 : ℝ) ^ A a) := by
      rw [P.cylinderExpect_const]
      ring
    _ = _ := P.cylinderExpect_congr (fun x hx => by rw [hA a x hx])

private theorem expect_two_pow_prefix_adaptive (A : ℕ → Ω → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h₀ : ∀ x, A 0 x = 0)
    (hs : ∀ m, P.expect (fun x => (2 : ℝ) ^ A (m + 1) x) ≤
      (1 + c) * P.expect (fun x => (2 : ℝ) ^ A m x)) (m : ℕ) :
    P.expect (fun x => (2 : ℝ) ^ A m x) ≤ Real.exp (c * m) := by
  induction m with
  | zero => simp [h₀]
  | succ m ih =>
    calc
      _ ≤ (1 + c) * P.expect (fun x => (2 : ℝ) ^ A m x) := hs m
      _ ≤ (1 + c) * Real.exp (c * m) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ Real.exp c * Real.exp (c * m) :=
        mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp c)
          (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

private theorem prob_count_ge_of_expect_two_pow (X : Ω → ℕ) {μ a : ℝ}
    (hX : P.expect (fun x => (2 : ℝ) ^ X x) ≤ Real.exp μ) :
    P.prob (fun x => a ≤ (X x : ℝ)) ≤ Real.exp (μ - Real.log 2 * a) := by
  have h (x : Ω) : Real.exp (Real.log 2 * X x) = (2 : ℝ) ^ X x := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have ht := exp_tail_le P.nonneg (fun x => (X x : ℝ))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) a
  simp only [h, ← P.prob_eq_eventProb] at ht
  exact ht.trans (by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_right hX (Real.exp_nonneg _))

end FiniteLaw

variable {n k : ℕ} {α : Type*}

namespace BlockParameters

variable (B : BlockParameters k) (T : Tree n α)

private theorem cylinderExpect_two_pow_hit (w : World n k) (m : ℕ) :
    B.worldLaw.cylinderExpect ((w.prefixMask T m).Matches w)
      (fun x => (2 : ℝ) ^ (if x.newHit T m then (1 : ℕ) else 0)) ≤
        (1 + B.p) * B.worldLaw.prob ((w.prefixMask T m).Matches w) := by
  let P := B.worldLaw (n := n)
  let C := (w.prefixMask T m).Matches w
  have h (x : World n k) : (2 : ℝ) ^ (if x.newHit T m then (1 : ℕ) else 0) =
      1 + indicator (fun x => x.newHit T m) x := by
    by_cases hh : x.newHit T m <;> norm_num [indicator, hh]
  simp only [h, FiniteLaw.cylinderExpect_add, FiniteLaw.cylinderExpect_const,
    B.cylinderExpect_newHit T w m, one_mul]
  rw [add_mul, one_mul]
  refine add_le_add le_rfl ?_
  refine mul_le_mul_of_nonneg_right ?_ (P.prob_nonneg C)
  split <;> simp [B.p_nonneg]

private theorem expect_two_pow_prefix_hit (q : ℕ) :
    B.worldLaw.expect (fun w : World n k => (2 : ℝ) ^ w.prefixHitCount T q) ≤
      Real.exp (B.p * q) := by
  refine FiniteLaw.expect_two_pow_prefix_adaptive (B.worldLaw (n := n))
    (fun m w => w.prefixHitCount T m) B.p B.p_nonneg
    (fun w => w.prefixHitCount_zero T) (fun m => ?_) q
  simp only [World.prefixHitCount_succ]
  exact FiniteLaw.expect_two_pow_add_adaptive _
    (fun w x => (w.prefixMask T m).Matches w x) (World.prefixMatches_equivalence T m)
    (fun w => w.prefixHitCount T m) (fun w => if w.newHit T m then 1 else 0) (1 + B.p)
    (fun w _ hw => w.prefixHitCount_eq_of_prefixMatches T hw)
    (fun w => B.cylinderExpect_two_pow_hit T w m)

private theorem cylinderExpect_newTouchedLevel_le (w : World n k) (m : ℕ) (i : Level k) :
    B.worldLaw.cylinderExpect ((w.prefixMask T m).Matches w)
      (fun x => if x.newHit T m then (x.pendingLevelCount T m i : ℝ) else 0) ≤
        2 * (B.p * levelMass B.s i) * B.worldLaw.prob ((w.prefixMask T m).Matches w) := by
  rw [B.cylinderExpect_newTouchedLevel T w m i]
  have h := mul_nonneg B.p_nonneg (levelMass_nonneg B.ratio_nonneg B.ratio_le_half i)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w.card_pendingVertices_le T m) h)
    (B.worldLaw.prob_nonneg _)

private theorem cylinderExpect_two_pow_newTouchedLevel (w : World n k) (m : ℕ) (i : Level k) :
    B.worldLaw.cylinderExpect ((w.prefixMask T m).Matches w)
      (fun x => (2 : ℝ) ^ (if x.newHit T m then x.pendingLevelCount T m i else 0)) ≤
        (1 + 3 * (B.p * levelMass B.s i)) * B.worldLaw.prob ((w.prefixMask T m).Matches w) := by
  let P := B.worldLaw (n := n)
  let C := (w.prefixMask T m).Matches w
  let D (x : World n k) : ℕ := if x.newHit T m then x.pendingLevelCount T m i else 0
  have hpoint (x : World n k) : (2 : ℝ) ^ D x ≤ 1 + (3 / 2 : ℝ) * (D x : ℝ) := by
    have hD : D x ≤ 2 := by
      dsimp [D]
      split
      · exact x.pendingLevelCount_le T m i
      · norm_num
    generalize D x = d at *
    interval_cases d <;> norm_num
  have hcast (x : World n k) :
      (D x : ℝ) = if x.newHit T m then (x.pendingLevelCount T m i : ℝ) else 0 := by
    unfold D
    split <;> simp
  change P.cylinderExpect C (fun x => (2 : ℝ) ^ D x) ≤
    (1 + 3 * (B.p * levelMass B.s i)) * P.prob C
  calc
    _ ≤ P.cylinderExpect C (fun x => 1 + (3 / 2 : ℝ) * (D x : ℝ)) :=
      P.cylinderExpect_mono (fun x _ => hpoint x)
    _ = P.prob C + (3 / 2 : ℝ) * P.cylinderExpect C
        (fun x => if x.newHit T m then (x.pendingLevelCount T m i : ℝ) else 0) := by
      simp only [hcast, FiniteLaw.cylinderExpect_add, FiniteLaw.cylinderExpect_const,
        FiniteLaw.cylinderExpect_mul, one_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (B.cylinderExpect_newTouchedLevel_le T w m i)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith

private theorem expect_two_pow_prefix_touched (q : ℕ) (i : Level k) :
    B.worldLaw.expect (fun w : World n k => (2 : ℝ) ^ w.prefixTouchedCount T q i) ≤
      Real.exp (3 * (B.p * levelMass B.s i) * q) := by
  have hz := levelMass_nonneg B.ratio_nonneg B.ratio_le_half i
  have hp := B.p_nonneg
  refine FiniteLaw.expect_two_pow_prefix_adaptive (B.worldLaw (n := n))
    (fun m w => w.prefixTouchedCount T m i) (3 * (B.p * levelMass B.s i)) (by positivity)
    (fun w => w.prefixTouchedCount_zero T i) (fun m => ?_) q
  simp only [World.prefixTouchedCount_succ]
  exact FiniteLaw.expect_two_pow_add_adaptive _
    (fun w x => (w.prefixMask T m).Matches w x) (World.prefixMatches_equivalence T m)
    (fun w => w.prefixTouchedCount T m i)
    (fun w => if w.newHit T m then w.pendingLevelCount T m i else 0)
    (1 + 3 * (B.p * levelMass B.s i))
    (fun w _ hw => w.prefixTouchedCount_eq_of_prefixMatches T hw i)
    (fun w => B.cylinderExpect_two_pow_newTouchedLevel T w m i)

private theorem prefixHitCount_eq_final {q : ℕ} (hq : T.depth ≤ q) (w : World n k) :
    w.prefixHitCount T q = w.queryHitCount T :=
  congrArg (fun M : ExposureMask n => M.kept.card) (w.prefixMask_eq_queryMask_of_depth T hq)

private theorem prefixTouchedCount_eq_final {q : ℕ} (hq : T.depth ≤ q) (w : World n k)
    (i : Level k) : w.prefixTouchedCount T q i = w.touchedCount T i :=
  congrArg (fun M : ExposureMask n => (M.types.filter (fun v => (w.1 v).1 = i)).card)
    (w.prefixMask_eq_queryMask_of_depth T hq)

def hitCountFailure (q : ℕ) : ℝ :=
  Real.exp ((1 - 2 * Real.log 2) * (B.p * q))

def touchedCountFailure (q : ℕ) (i : Level k) : ℝ :=
  Real.exp ((3 - 10 * Real.log 2) * (B.p * q * levelMass B.s i))

theorem worldLaw_prob_many_hits {q : ℕ} (hq : T.depth ≤ q) :
    B.worldLaw.prob (fun w : World n k => 2 * (B.p * q) < (w.queryHitCount T : ℝ)) ≤
      B.hitCountFailure q := by
  have hM : B.worldLaw.expect (fun w : World n k => (2 : ℝ) ^ w.queryHitCount T) ≤
      Real.exp (B.p * q) := by
    simpa only [prefixHitCount_eq_final T hq] using B.expect_two_pow_prefix_hit T q
  refine (B.worldLaw.prob_mono (fun _ h => le_of_lt h)).trans ?_
  have h := FiniteLaw.prob_count_ge_of_expect_two_pow (B.worldLaw (n := n))
    (fun w => w.queryHitCount T)
    (a := 2 * (B.p * q)) hM
  exact h.trans_eq (by unfold hitCountFailure; congr 1; ring)

theorem worldLaw_prob_many_touched {q : ℕ} (hq : T.depth ≤ q) (i : Level k) :
    B.worldLaw.prob (fun w : World n k =>
      10 * (B.p * q * levelMass B.s i) < (w.touchedCount T i : ℝ)) ≤ B.touchedCountFailure q i := by
  have hM : B.worldLaw.expect (fun w : World n k => (2 : ℝ) ^ w.touchedCount T i) ≤
      Real.exp (3 * (B.p * levelMass B.s i) * q) := by
    simpa only [prefixTouchedCount_eq_final T hq] using B.expect_two_pow_prefix_touched T q i
  refine (B.worldLaw.prob_mono (fun _ h => le_of_lt h)).trans ?_
  have h := FiniteLaw.prob_count_ge_of_expect_two_pow (B.worldLaw (n := n))
    (fun w => w.touchedCount T i)
    (a := 10 * (B.p * q * levelMass B.s i)) hM
  exact h.trans_eq (by unfold touchedCountFailure; congr 1; ring)

/-- Simultaneous finite failure bound for `K ≤ 2pq` and each `Nᵢ ≤ 10pq zᵢ`. -/
theorem worldLaw_prob_adaptive_count_failure {q : ℕ} (hq : T.depth ≤ q) :
    B.worldLaw.prob (fun w : World n k =>
      ¬ ((w.queryHitCount T : ℝ) ≤ 2 * (B.p * q) ∧
        ∀ i, (w.touchedCount T i : ℝ) ≤ 10 * (B.p * q * levelMass B.s i))) ≤
      B.hitCountFailure q + ∑ i : Level k, B.touchedCountFailure q i := by
  let P := B.worldLaw (n := n)
  let E (w : World n k) := 2 * (B.p * q) < (w.queryHitCount T : ℝ)
  let F (i : Level k) (w : World n k) :=
    10 * (B.p * q * levelMass B.s i) < (w.touchedCount T i : ℝ)
  refine (P.prob_mono (F := fun w => E w ∨ ∃ i, F i w) ?_).trans
    ((P.prob_or_le _ _).trans (add_le_add (B.worldLaw_prob_many_hits T hq) ?_))
  · intro w hw
    by_cases h : (w.queryHitCount T : ℝ) ≤ 2 * (B.p * q)
    · exact Or.inr ((not_forall.mp (fun hi => hw ⟨h, hi⟩)).imp (fun _ hi => lt_of_not_ge hi))
    · exact Or.inl (lt_of_not_ge h)
  · exact (P.prob_exists_fintype_le F).trans
      (Finset.sum_le_sum (fun i _ => B.worldLaw_prob_many_touched T hq i))

/-- Expected number of queried hits; padding after a stop can only increase it. -/
theorem worldLaw_expect_queryHitCount_le {q : ℕ} (hq : T.depth ≤ q) :
    B.worldLaw.expect (fun w : World n k => (w.queryHitCount T : ℝ)) ≤ B.p * q := by
  let P := B.worldLaw (n := n)
  have hstep (m : ℕ) : P.expect (indicator (fun w => w.newHit T m)) ≤ B.p := by
    rw [← P.expect_const B.p]
    refine P.expect_le_of_cylinder_le _ (World.prefixMatches_equivalence T m) _ _ fun w => ?_
    rw [B.cylinderExpect_newHit, P.cylinderExpect_const]
    refine mul_le_mul_of_nonneg_right ?_ (P.prob_nonneg _)
    split <;> simp [B.p_nonneg]
  have h (m : ℕ) : P.expect (fun w => (w.prefixHitCount T m : ℝ)) ≤ B.p * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : (fun w : World n k => (w.prefixHitCount T (m + 1) : ℝ)) =
          fun w => (w.prefixHitCount T m : ℝ) + indicator (fun x => x.newHit T m) w := by
        funext w
        rw [World.prefixHitCount_succ, Nat.cast_add]
        by_cases hh : w.newHit T m <;> simp [indicator, hh]
      rw [he, P.expect_add]
      exact (add_le_add ih (hstep m)).trans_eq (by rw [Nat.cast_succ]; ring)
  simpa only [prefixHitCount_eq_final T hq] using h q

/-- First moment of the level count, with no exceptional-event term. -/
theorem worldLaw_expect_touchedCount_le {q : ℕ} (hq : T.depth ≤ q) (i : Level k) :
    B.worldLaw.expect (fun w : World n k => (w.touchedCount T i : ℝ)) ≤
      2 * (B.p * q * levelMass B.s i) := by
  let P := B.worldLaw (n := n)
  let c := 2 * (B.p * levelMass B.s i)
  have hstep (m : ℕ) : P.expect
      (fun x => if x.newHit T m then (x.pendingLevelCount T m i : ℝ) else 0) ≤ c := by
    rw [← P.expect_const c]
    exact P.expect_le_of_cylinder_le _ (World.prefixMatches_equivalence T m) _ _
      (fun w => (P.cylinderExpect_const _ c).symm ▸ B.cylinderExpect_newTouchedLevel_le T w m i)
  have hm (m : ℕ) : P.expect (fun w => (w.prefixTouchedCount T m i : ℝ)) ≤ c * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : (fun w : World n k => (w.prefixTouchedCount T (m + 1) i : ℝ)) =
          fun w => (w.prefixTouchedCount T m i : ℝ) +
            if w.newHit T m then (w.pendingLevelCount T m i : ℝ) else 0 := by
        funext w
        rw [World.prefixTouchedCount_succ, Nat.cast_add]
        split <;> simp
      rw [he, P.expect_add]
      exact (add_le_add ih (hstep m)).trans_eq (by rw [Nat.cast_succ]; ring)
  calc
    _ ≤ c * q := by simpa only [prefixTouchedCount_eq_final T hq] using hm q
    _ = _ := by dsimp [c]; ring

/-- Mixed moment bound using the exponentially small per-level failure terms. -/
theorem worldLaw_expect_touchedCount_mul_le {q : ℕ} (hq : T.depth ≤ q) (i j : Level k) :
    B.worldLaw.expect
        (fun w : World n k => (w.touchedCount T i : ℝ) * (w.touchedCount T j : ℝ)) ≤
      (10 * (B.p * q * levelMass B.s i)) * (10 * (B.p * q * levelMass B.s j)) +
        (n : ℝ) ^ 2 * (B.touchedCountFailure q i + B.touchedCountFailure q j) := by
  let P := B.worldLaw (n := n)
  let a := 10 * (B.p * q * levelMass B.s i)
  let b := 10 * (B.p * q * levelMass B.s j)
  let Ei (w : World n k) := a < (w.touchedCount T i : ℝ)
  let Ej (w : World n k) := b < (w.touchedCount T j : ℝ)
  have hp := B.p_nonneg
  have ha : 0 ≤ a := by have := levelMass_nonneg B.ratio_nonneg B.ratio_le_half i; positivity
  have hb : 0 ≤ b := by have := levelMass_nonneg B.ratio_nonneg B.ratio_le_half j; positivity
  have hpoint (w : World n k) : (w.touchedCount T i : ℝ) * (w.touchedCount T j : ℝ) ≤
      a * b + (n : ℝ) ^ 2 * indicator (fun w => Ei w ∨ Ej w) w := by
    by_cases h : Ei w ∨ Ej w
    · simp only [indicator, h, ite_true, mul_one]
      have hi : (w.touchedCount T i : ℝ) ≤ n := by exact_mod_cast w.touchedCount_le T i
      have hj : (w.touchedCount T j : ℝ) ≤ n := by exact_mod_cast w.touchedCount_le T j
      exact (mul_le_mul hi hj (by positivity) (by positivity)).trans (by
        rw [pow_two]
        exact le_add_of_nonneg_left (mul_nonneg ha hb))
    · simp only [indicator, h, ite_false, mul_zero, add_zero]
      exact mul_le_mul (le_of_not_gt (fun hi => h (Or.inl hi))) (le_of_not_gt (fun hj => h (Or.inr hj)))
        (by positivity) ha
  calc
    _ ≤ P.expect (fun w => a * b + (n : ℝ) ^ 2 * indicator (fun w => Ei w ∨ Ej w) w) :=
      P.expect_mono hpoint
    _ = a * b + (n : ℝ) ^ 2 * P.prob (fun w => Ei w ∨ Ej w) := by
      rw [P.expect_add, P.expect_const, P.expect_mul]
      rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((P.prob_or_le Ei Ej).trans
        (add_le_add (B.worldLaw_prob_many_touched T hq i) (B.worldLaw_prob_many_touched T hq j)))
      (sq_nonneg (n : ℝ)))

end BlockParameters
end
end GreedyMIS
