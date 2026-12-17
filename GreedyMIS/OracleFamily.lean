module

public import GreedyMIS.OracleCoins
import Mathlib.Tactic

/-! A differentiable extension of the oracle experiment past both ends of the
testing interval, with the same support at every interpolation parameter. -/

@[expose] public section

open scoped BigOperators Classical Topology
open Filter

namespace GreedyMIS

noncomputable section

def clipCoupling (t : ℝ) : ℝ := max (-(1 / 2)) (min (1 / 2) t)

theorem clipCoupling_abs_le (t : ℝ) : |clipCoupling t| ≤ 1 / 2 := by
  rw [abs_le]
  unfold clipCoupling
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clipCoupling_eq {t : ℝ} (ht : |t| ≤ 1 / 2) : clipCoupling t = t := by
  obtain ⟨h0, h1⟩ := abs_le.mp ht
  exact (congrArg (max (-(1 / 2))) (min_eq_right h1)).trans (max_eq_right h0)

theorem hasDerivAt_clipCoupling {t : ℝ} (ht : |t| < 1 / 2) :
    HasDerivAt clipCoupling 1 t := by
  apply (hasDerivAt_id t).congr_of_eventuallyEq
  have h : ∀ᶠ u in 𝓝 t, |u| < (1 / 2 : ℝ) :=
    (continuous_abs.continuousAt.tendsto.eventually_lt_const ht)
  filter_upwards [h] with u hu
  exact clipCoupling_eq hu.le

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

def atCoupling (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : BlockParameters k :=
  { B with h := h, h_nonneg := h0, h_le_one := h1 }

def signedCoupling (i : ℕ) (t : ℝ) : ℝ := if i = k then clipCoupling t else B.θ

theorem signedCoupling_abs_le (i : ℕ) (t : ℝ) : |B.signedCoupling i t| ≤ 1 := by
  unfold signedCoupling
  split
  · exact (clipCoupling_abs_le t).trans (by norm_num)
  · exact (abs_of_nonneg B.theta_nonneg).trans_le B.theta_le_one

theorem signedCoupling_abs_le_half (i : ℕ) (t : ℝ) (hθ : B.θ ≤ 1 / 2) :
    |B.signedCoupling i t| ≤ 1 / 2 := by
  unfold signedCoupling
  split
  · exact clipCoupling_abs_le t
  · exact (abs_of_nonneg B.theta_nonneg).trans_le hθ

def signedObservation (types : Vertex n → Kind k) (e : Query n) (t : ℝ) :
    FiniteLaw (Bool × Bool) :=
  let τ := types e.left
  let ν := types e.right
  let i := max τ.1.val ν.1.val
  if positiveNeighbor τ.1 ν.1 then
    (productLaw (B.signedCoupling i t) (B.signedCoupling_abs_le i t) τ.2 ν.2).joint
      (retentionAfterProduct (cross B.L) (by unfold cross; positivity) B.twice_cross_le_one)
  else B.edgeObservation types e

def signedPairLaw (types : Vertex n → Kind k) (e : Query n) (t : ℝ) : FiniteLaw OraclePair :=
  (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).joint (fun _ => B.signedObservation types e t)

def signedWorldLaw (t : ℝ) : FiniteLaw (OracleWorld n k) :=
  B.typeAssignmentLaw.joint (fun types => FiniteLaw.pi (fun e => B.signedPairLaw types e t))

theorem signed_worldLaw_at (hk : 2 ≤ k) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    B.signedWorldLaw (n := n) t = (B.atCoupling t ht (ht'.trans (by norm_num))).oracleWorldLaw := by
  have hcl := clipCoupling_eq ((abs_of_nonneg ht).trans_le ht')
  unfold signedWorldLaw oracleWorldLaw
  congr 1
  funext types
  congr 1
  funext e
  let τ := types e.left
  let ν := types e.right
  have hobs : B.signedObservation types e t =
      (B.atCoupling t ht (ht'.trans (by norm_num))).edgeObservation types e := by
    unfold signedObservation
    by_cases h : positiveNeighbor τ.1 ν.1
    · rw [ite_eq_left h]
      have h' : (B.atCoupling t ht (ht'.trans (by norm_num))).coupling τ.1 ν.1 =
          B.signedCoupling (max τ.1.val ν.1.val) t := by
        simp only [coupling, largestCoupling, atCoupling, signedCoupling, hcl]
      change _ = ite (positiveNeighbor τ.1 ν.1) _ _
      rw [ite_eq_left h]
      congr 1
      apply FiniteLaw.eq_of_mass_eq
      intro y
      simp only [productLaw]
      rw [h']
    · rw [ite_eq_right h]
      unfold edgeObservation
      rw [ite_eq_right h, ite_eq_right h]
      have hK : pairKernel B.L B.θ B.h types e = pairKernel B.L B.θ t types e := by
        calc
          _ = kernel B.L B.θ B.h τ ν :=
            (congrArg _ e.pair_left_right.symm).trans (pairKernel_pair _ _ _ _ _ _ _)
          _ = kernel B.L B.θ t τ ν := by
            unfold kernel
            split
            · rfl
            · split
              · rename_i hadj
                have hmax : max τ.1.val ν.1.val ≠ k := by
                  by_contra he
                  exact h ⟨by omega, by omega, hadj⟩
                rw [largestCoupling, ite_eq_right hmax, largestCoupling, ite_eq_right hmax]
              · rfl
          _ = _ := ((congrArg _ e.pair_left_right.symm).trans (pairKernel_pair _ _ _ _ _ _ _)).symm
      apply congrArg ((FiniteLaw.point (signMul τ.2 ν.2)).joint)
      funext y
      apply FiniteLaw.eq_bool_of_true_mass_eq
      exact hK
  simp only [signedPairLaw, oraclePairLaw, hobs, atCoupling]

theorem signedPairLaw_mass_nonzero_iff (hθ : B.θ ≤ 1 / 2)
    (types : Vertex n → Kind k) (e : Query n) (t u : ℝ) (x : OraclePair) :
    (B.signedPairLaw types e t).mass x ≠ 0 ↔ (B.signedPairLaw types e u).mass x ≠ 0 := by
  simp only [signedPairLaw, signedObservation, FiniteLaw.joint]
  split_ifs with h
  · have hpos (v : ℝ) :
        0 < productMass (B.signedCoupling (max (types e.left).1.val (types e.right).1.val) v)
          (types e.left).2 (types e.right).2 x.2.1 := by
      have h := B.signedCoupling_abs_le_half (max (types e.left).1.val (types e.right).1.val) v hθ
      linarith [productMass_lower (B.signedCoupling (max (types e.left).1.val (types e.right).1.val) v)
        (types e.left).2 (types e.right).2 x.2.1]
    simp only [mul_ne_zero_iff, productLaw]
    exact ⟨fun ⟨hh, _, hk⟩ => ⟨hh, (hpos u).ne', hk⟩,
      fun ⟨hh, _, hk⟩ => ⟨hh, (hpos t).ne', hk⟩⟩
  · rfl

theorem signedWorldLaw_mass_nonzero_iff (hθ : B.θ ≤ 1 / 2)
    (t u : ℝ) (w : OracleWorld n k) :
    (B.signedWorldLaw t).mass w ≠ 0 ↔ (B.signedWorldLaw u).mass w ≠ 0 := by
  simp only [signedWorldLaw, FiniteLaw.joint, FiniteLaw.pi, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]
  exact and_congr_right' (forall_congr' (fun e => B.signedPairLaw_mass_nonzero_iff hθ w.1 e t u (w.2 e)))

theorem signedWorldLaw_prob_pos_iff (hθ : B.θ ≤ 1 / 2) (t u : ℝ)
    (E : OracleWorld n k → Prop) :
    0 < (B.signedWorldLaw t).prob E ↔ 0 < (B.signedWorldLaw u).prob E := by
  have hex (v : ℝ) : 0 < (B.signedWorldLaw v).prob E ↔
      ∃ w, E w ∧ (B.signedWorldLaw v).mass w ≠ 0 := by
    rw [FiniteLaw.prob_eq_eventProb, Concentration.eventProb_eq_sum_filter,
      Finset.sum_pos_iff_of_nonneg (fun _ _ => (B.signedWorldLaw v).nonneg _)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply exists_congr
    intro w
    exact and_congr_right' (lt_iff_le_and_ne.trans (by
      simp [(B.signedWorldLaw v).nonneg w, ne_comm]))
  rw [hex, hex]
  exact exists_congr fun w => and_congr_right' (B.signedWorldLaw_mass_nonzero_iff hθ t u w)

end BlockParameters
end
end GreedyMIS
