module

public import GreedyMIS.AdaptiveHitsOld
import Mathlib.Tactic

/-! Error-free mixed moments at scales `p q zᵢ ≥ 1`. -/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS

noncomputable section

variable {n k : ℕ} {α : Type*}

namespace BlockParameters

variable (B : BlockParameters k) (T : Tree n α)

private theorem worldLaw_expect_prefixTouchedCount_sq_le (q : ℕ) (i : Level k) :
    B.worldLaw.expect (fun w : World n k => (w.prefixTouchedCount T q i : ℝ) ^ 2) ≤
      (2 * (B.p * levelMass B.s i) * q) ^ 2 + 4 * (B.p * levelMass B.s i) * q := by
  let P := B.worldLaw (n := n)
  let c := 2 * (B.p * levelMass B.s i)
  let N (m : ℕ) (w : World n k) : ℝ := w.prefixTouchedCount T m i
  let D (m : ℕ) (w : World n k) : ℝ :=
    if w.newHit T m then (w.pendingLevelCount T m i : ℝ) else 0
  have hp := B.p_nonneg
  have hz := levelMass_nonneg B.ratio_nonneg B.ratio_le_half i
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD (m : ℕ) (w : World n k) : 0 ≤ D m w ∧ D m w ≤ 2 := by
    unfold D
    split
    · exact ⟨by positivity, by exact_mod_cast w.pendingLevelCount_le T m i⟩
    · norm_num
  have hsucc (m : ℕ) (w : World n k) : N (m + 1) w = N m w + D m w := by
    unfold N D
    rw [World.prefixTouchedCount_succ, Nat.cast_add]
    split <;> simp
  have hlocal (m : ℕ) (w : World n k) :
      P.cylinderExpect ((w.prefixMask T m).Matches w) (D m) ≤
        c * P.prob ((w.prefixMask T m).Matches w) := by
    change B.worldLaw.cylinderExpect _ _ ≤ c * _
    rw [B.cylinderExpect_newTouchedLevel T w m i]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w.card_pendingVertices_le T m) (mul_nonneg hp hz))
      (P.prob_nonneg _)
  have hmeanD (m : ℕ) : P.expect (D m) ≤ c := by
    rw [← P.expect_const c]
    refine P.expect_le_of_cylinder_le _ (World.prefixMatches_equivalence T m) _ _ fun w => ?_
    rw [P.cylinderExpect_const]
    exact hlocal m w
  have hmeanN (m : ℕ) : P.expect (N m) ≤ c * m := by
    induction m with
    | zero => simp [N]
    | succ m ih =>
      have hN : N (m + 1) = fun w => N m w + D m w := funext (hsucc m)
      change P.expect (N (m + 1)) ≤ c * ((m + 1 : ℕ) : ℝ)
      rw [hN, P.expect_add]
      exact (add_le_add ih (hmeanD m)).trans_eq (by rw [Nat.cast_succ]; ring)
  have hcross (m : ℕ) : P.expect (fun w => N m w * D m w) ≤ c * P.expect (N m) := by
    rw [← P.expect_mul]
    refine P.expect_le_of_cylinder_le _ (World.prefixMatches_equivalence T m) _ _ fun w => ?_
    let C := (w.prefixMask T m).Matches w
    have hN (x : World n k) (hx : C x) : N m x = N m w := by
      simp only [N, w.prefixTouchedCount_eq_of_prefixMatches T hx i]
    calc
      _ = N m w * P.cylinderExpect C (D m) := by
        rw [← P.cylinderExpect_mul]
        exact P.cylinderExpect_congr (fun x hx => by rw [hN x hx])
      _ ≤ N m w * (c * P.prob C) :=
        mul_le_mul_of_nonneg_left (hlocal m w) (by unfold N; positivity)
      _ = P.cylinderExpect C (fun _ => c * N m w) := by rw [P.cylinderExpect_const]; ring
      _ = _ := P.cylinderExpect_congr (fun x hx => by rw [hN x hx])
  have hDsq (m : ℕ) : P.expect (fun w => D m w ^ 2) ≤ 2 * c := by
    calc
      _ ≤ P.expect (fun w => 2 * D m w) := by
        exact P.expect_mono (fun w => by
          simpa only [pow_two, mul_comm 2] using
            mul_le_mul_of_nonneg_right (hD m w).2 (hD m w).1)
      _ ≤ _ := by
        rw [P.expect_mul]
        exact mul_le_mul_of_nonneg_left (hmeanD m) (by norm_num)
  have hsq (m : ℕ) : P.expect (fun w => (N m w) ^ 2) ≤ (c * m) ^ 2 + 2 * c * m := by
    induction m with
    | zero => simp [N]
    | succ m ih =>
      have hsum (w : World n k) : (N (m + 1) w) ^ 2 =
          (N m w) ^ 2 + 2 * (N m w * D m w) + (D m w) ^ 2 := by rw [hsucc]; ring
      simp only [hsum, P.expect_add, P.expect_mul, Nat.cast_succ]
      have hcross' := (hcross m).trans (mul_le_mul_of_nonneg_left (hmeanN m) hc)
      nlinarith [hDsq m, sq_nonneg c]
  calc
    _ ≤ (c * q) ^ 2 + 2 * c * q := hsq q
    _ = _ := by dsimp [c]; ring

theorem worldLaw_expect_touchedCount_sq_le {q : ℕ} (hq : T.depth ≤ q) (i : Level k) :
    B.worldLaw.expect (fun w : World n k => (w.touchedCount T i : ℝ) ^ 2) ≤
      (2 * (B.p * q * levelMass B.s i)) ^ 2 + 4 * (B.p * q * levelMass B.s i) := by
  have hw (w : World n k) : w.prefixTouchedCount T q i = w.touchedCount T i :=
    congrArg (fun M : ExposureMask n => (M.types.filter (fun v => (w.1 v).1 = i)).card)
      (w.prefixMask_eq_queryMask_of_depth T hq)
  calc
    _ ≤ (2 * (B.p * levelMass B.s i) * q) ^ 2 + 4 * (B.p * levelMass B.s i) * q := by
      simpa only [hw] using B.worldLaw_expect_prefixTouchedCount_sq_le T q i
    _ = _ := by ring

private theorem worldLaw_expect_normalizedTouched_sq_le {q : ℕ} (hq : T.depth ≤ q)
    (i : Level k) (hi : 1 ≤ B.p * q * levelMass B.s i) :
    B.worldLaw.expect (fun w : World n k =>
      ((w.touchedCount T i : ℝ) / (B.p * q * levelMass B.s i)) ^ 2) ≤ 8 := by
  let P := B.worldLaw (n := n)
  let a := B.p * q * levelMass B.s i
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hi
  have hupper : (2 * a) ^ 2 + 4 * a ≤ 8 * a ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hi ha.le]
  calc
    _ = (a ^ 2)⁻¹ * P.expect (fun w => (w.touchedCount T i : ℝ) ^ 2) := by
      rw [← P.expect_mul]
      congr 1
      funext w
      rw [div_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (a ^ 2)⁻¹ * (8 * a ^ 2) := mul_le_mul_of_nonneg_left
      ((B.worldLaw_expect_touchedCount_sq_le T hq i).trans hupper) (by positivity)
    _ = _ := by field_simp [ha.ne']

/-- Mixed moment bound without an exceptional-event term when both mean
scales are at least one. -/
theorem worldLaw_expect_touchedCount_mul_le_scaled {q : ℕ} (hq : T.depth ≤ q)
    (i j : Level k) (hi : 1 ≤ B.p * q * levelMass B.s i)
    (hj : 1 ≤ B.p * q * levelMass B.s j) :
    B.worldLaw.expect
        (fun w : World n k => (w.touchedCount T i : ℝ) * (w.touchedCount T j : ℝ)) ≤
      8 * (B.p * q * levelMass B.s i) * (B.p * q * levelMass B.s j) := by
  let P := B.worldLaw (n := n)
  let a := B.p * q * levelMass B.s i
  let b := B.p * q * levelMass B.s j
  let Xi (w : World n k) := (w.touchedCount T i : ℝ) / a
  let Xj (w : World n k) := (w.touchedCount T j : ℝ) / b
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hi
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hj
  have hnorm : P.expect (fun w => Xi w * Xj w) ≤ 8 := by
    calc
      _ ≤ P.expect (fun w => (1 / 2 : ℝ) * (Xi w ^ 2 + Xj w ^ 2)) :=
        P.expect_mono (fun w => by nlinarith [sq_nonneg (Xi w - Xj w)])
      _ = (1 / 2 : ℝ) * (P.expect (fun w => Xi w ^ 2) + P.expect (fun w => Xj w ^ 2)) := by
        rw [P.expect_mul, P.expect_add]
      _ ≤ _ := by
        have hi' : P.expect (fun w => Xi w ^ 2) ≤ 8 :=
          B.worldLaw_expect_normalizedTouched_sq_le T hq i hi
        have hj' : P.expect (fun w => Xj w ^ 2) ≤ 8 :=
          B.worldLaw_expect_normalizedTouched_sq_le T hq j hj
        linarith
  change P.expect (fun w => (w.touchedCount T i : ℝ) * (w.touchedCount T j : ℝ)) ≤ 8 * a * b
  calc
    _ = (a * b) * P.expect (fun w => Xi w * Xj w) := by
      rw [← P.expect_mul]
      congr 1
      funext w
      dsimp [Xi, Xj]
      field_simp [ha.ne', hb.ne']
    _ ≤ (a * b) * 8 := mul_le_mul_of_nonneg_left hnorm (mul_nonneg ha.le hb.le)
    _ = _ := by ring

theorem worldLaw_expect_oldHitCount_le_scaled {q : ℕ} (hq : T.depth ≤ q)
    (i j : Level k) (hi : 1 ≤ B.p * q * levelMass B.s i)
    (hj : 1 ≤ B.p * q * levelMass B.s j) :
    B.worldLaw.expect (fun w : World n k => (w.oldHitCount T q i j : ℝ)) ≤
      B.p * (8 * (B.p * q * levelMass B.s i) * (B.p * q * levelMass B.s j)) :=
  (B.worldLaw_expect_oldHitCount_le T q i j).trans
    (mul_le_mul_of_nonneg_left (B.worldLaw_expect_touchedCount_mul_le_scaled T hq i j hi hj) B.p_nonneg)

end BlockParameters
end
end GreedyMIS
