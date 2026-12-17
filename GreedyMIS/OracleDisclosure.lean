module

public import GreedyMIS.OracleDisclosureMass
public import GreedyMIS.OracleDisclosureSilent
public import GreedyMIS.OracleDisclosureCharge

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

open Filter
open GreedyMIS.Disclosure

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

/-- Derivative-ratio score of the executable reveal read. Kept independent
of the score proofs for the other oracle read kinds. -/
def revealScore (B : BlockParameters k) (C : Cylinder n k) (x : Vertex n)
    (extra : Bool) (t : ℝ) (y : Bool) : ℝ :=
  deriv (fun u => (revealLaw B C x extra u).mass y) t / (revealLaw B C x extra t).mass y

/-- Local information bound for an actual reveal, including deterministic
level-zero reads and the convention on null histories. -/
theorem legal_reveal_score (S : OracleScales n k) (B : BlockParameters k) (hB : B.θ = theta n k)
    (hs : s.Valid levels) {C : Cylinder n k}
    (hRep : Represents B levels s.aliases (s.forest B hs.parent_rank) (s.pinned levels) C)
    {x : Vertex n} {extra : Bool} (hl : (Operation.reveal x extra).Legal levels s)
    {t : ℝ} (ht : |t| ≤ theta n k) :
    let score := revealScore B C x extra t
    FiniteLaw.HasScore (revealLaw B C x extra) t score ∧
      (revealLaw B C x extra t).information score ≤
        64 * (s.disclosureD B levels x t + s.disclosureJ B levels x) := by
  let score := revealScore B C x extra t
  change FiniteLaw.HasScore (revealLaw B C x extra) t score ∧
    (revealLaw B C x extra t).information score ≤ 64 * (s.disclosureD B levels x t + s.disclosureJ B levels x)
  have hθ : B.θ ≤ 1 / 2 := hB.symm ▸ S.theta_lt_half.le
  by_cases hLive : 0 < (B.signedWorldLaw t).prob C.holds
  · let F := s.forest B hs.parent_rank
    have hmass (u : ℝ) (y : Bool) : (revealLaw B C x extra u).mass y = F.probability (s.pinned levels) u x y :=
      reveal_mass_eq_forest hs hRep hl.2.2.1 extra u ((B.signedWorldLaw_prob_pos_iff hθ t u C.holds).mp hLive) y
    have hv : F.ValidAt t := s.forest_validAt B hs.parent_rank hθ t
    by_cases hx : s.pinned levels x = none
    · let H := s.disclosurePath B levels x hs hx
      have hm : F.SmoothAt t := s.forest_smoothAt B hs.parent_rank (ht.trans_lt S.theta_lt_half)
      have hb := hs.disclosure_bounds S B hB H ht hv hm
      have hd (y : Bool) :
          HasDerivAt (fun u => (revealLaw B C x extra u).mass y)
            (F.probability (s.pinned levels) t x y *
              H.toPath.score y H.length (Forest.boundarySign H.boundary) t) t :=
        (H.probability_hasDerivAt hv hm y).congr_of_eventuallyEq (Eventually.of_forall (fun u => hmass u y))
      have hscore (y : Bool) : score y = H.toPath.score y H.length (Forest.boundarySign H.boundary) t := by
        change deriv (fun u => (revealLaw B C x extra u).mass y) t / (revealLaw B C x extra t).mass y = _
        rw [(hd y).deriv, hmass t y, mul_comm, mul_div_cancel_right₀ _]
        exact (F.probability_pos_of_hidden hv hx y).ne'
      constructor
      · intro y
        rw [hmass t y, hscore y]
        exact hd y
      · rw [State.disclosureD_eq_fieldEnergy hs B hx hv hm, State.disclosureJ_eq_linkEnergy hs B hx]
        have hLaw (y : Bool) : F.probability (s.pinned levels) t x y =
            H.toPath.law (H.length + 1) (Forest.boundarySign H.boundary) t y :=
          H.probability_eq_law hv y
        simp only [FiniteLaw.information, FiniteLaw.expect, Fintype.sum_bool, hmass, hscore, hLaw]
        simpa only [binaryMean, add_comm, Path.Derivatives.energy, disclosureRho, H] using
          hb.fisherContribution_le (Forest.boundarySign H.boundary)
    · have hz : (levels x).val = 0 := by
        by_contra hne
        exact hx ((State.pinned_of_level_pos (Nat.pos_of_ne_zero hne)).trans hl.2.1)
      have hpin : s.pinned levels x = some true := by simp [State.pinned, hz]
      have hc (u : ℝ) (y : Bool) : (revealLaw B C x extra u).mass y = if y = true then 1 else 0 :=
        (hmass u y).trans (forest_probability_eq_of_pinned F
          (s.forest_validAt B hs.parent_rank hθ u) hpin y)
      have hd (y : Bool) : HasDerivAt (fun u => (revealLaw B C x extra u).mass y) 0 t :=
        (hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall (fun u => hc u y))
      have hzero (y : Bool) : score y = 0 := by
        change deriv (fun u => (revealLaw B C x extra u).mass y) t / (revealLaw B C x extra t).mass y = 0
        rw [(hd y).deriv, zero_div]
      constructor
      · intro y
        simpa only [hzero, mul_zero] using hd y
      · simp [FiniteLaw.information, FiniteLaw.expect, hzero,
          State.disclosureD_eq_zero_of_pinned hx, State.disclosureJ_eq_zero_of_pinned hx]
  · have hnull : (B.signedWorldLaw t).prob C.holds = 0 :=
      le_antisymm (le_of_not_gt hLive) ((B.signedWorldLaw t).prob_nonneg _)
    have hnull' (u : ℝ) : (B.signedWorldLaw u).prob C.holds = 0 := by
      apply le_antisymm _ ((B.signedWorldLaw u).prob_nonneg _)
      apply le_of_not_gt
      intro hp
      have h := (B.signedWorldLaw_prob_pos_iff hθ u t C.holds).mp hp
      rw [hnull] at h
      exact (lt_irrefl _) h
    have hc (u : ℝ) (y : Bool) : (revealLaw B C x extra u).mass y = (FiniteLaw.point false).mass y := by
      simp [revealLaw, Script.conditional, FiniteLaw.conditionalRead, hnull' u]
    have hd (y : Bool) : HasDerivAt (fun u => (revealLaw B C x extra u).mass y) 0 t :=
      (hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall (fun u => hc u y))
    have hz (y : Bool) : score y = 0 := by
      change deriv (fun u => (revealLaw B C x extra u).mass y) t / _ = 0
      rw [(hd y).deriv, zero_div]
    refine ⟨fun y => by simpa only [hz y, mul_zero] using hd y, ?_⟩
    simp only [FiniteLaw.information, FiniteLaw.expect, hz,
      zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num)
      (add_nonneg (s.disclosureD_nonneg B levels x t) (State.disclosureJ_nonneg S s B levels x))

/-- The conditional drift for the actual `State.disclose` successor. Positive
history mass is necessary here to use its actual outcome distribution. -/
theorem legal_reveal_potential_drift (S : OracleScales n k) (B : BlockParameters k)
    (hB : B.θ = theta n k) (hs : s.Valid levels) (hload : s.BoundedLoads (disclosureRho n k))
    {C : Cylinder n k}
    (hRep : Represents B levels s.aliases (s.forest B hs.parent_rank) (s.pinned levels) C)
    {x : Vertex n} {extra : Bool} (hl : (Operation.reveal x extra).Legal levels s)
    {t : ℝ} (ht : |t| ≤ theta n k) (hE : 0 < (B.signedWorldLaw t).prob C.holds) :
    (revealLaw B C x extra t).expect (fun y =>
      (s.disclose x (disclosureRho n k) y).potential B levels t - s.potential B levels t) ≤
        -s.disclosureD B levels x t + (1920 / Real.log n) *
          (s.disclosureD B levels x t + s.disclosureJ B levels x) := by
  by_cases hx : s.pinned levels x = none
  · let F := s.forest B hs.parent_rank
    let H := s.disclosurePath B levels x hs hx
    have hθ : B.θ ≤ 1 / 2 := hB.symm ▸ S.theta_lt_half.le
    have hv : F.ValidAt t := s.forest_validAt B hs.parent_rank hθ t
    have hm : F.SmoothAt t := s.forest_smoothAt B hs.parent_rank (ht.trans_lt S.theta_lt_half)
    have hb := hs.disclosure_bounds S B hB H ht hv hm
    have hafter := hload.disclose hs S.rho_pos.le S.rho_lt_one.le hl.2.1 hl.2.2.2 false
    have hanc (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ H.length) :
        0 ≤ s.load (H.node j) ∧ s.load (H.node j) + (Real.log n * theta n k) ^ (2 * j) ≤ 3 := by
      refine ⟨(hload _).1, ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        let i : Fin H.length := ⟨j, by omega⟩
        have hcap := hafter.lt_two S.rho_pos.le S.rho_lt_one (H.node (j + 1))
        rw [hs.disclose_load_eq_path H] at hcap
        change H.loadAfter (disclosureRho n k) s.load (H.node (i.val + 1)) < 2 at hcap
        rw [H.loadAfter_ancestor] at hcap
        exact hcap.le.trans (by norm_num)
    have hd := H.actual_potential_drift hv hm s.load hb (hload.lt_two S.rho_pos.le S.rho_lt_one x).le hanc
    have hpay (y : Bool) :=
      State.potential_disclose_eq hs B H hl.1 (disclosureRho n k) t y
    have hmass (y : Bool) : (revealLaw B C x extra t).mass y = F.probability (s.pinned levels) t x y :=
      reveal_mass_eq_forest hs hRep hl.2.2.1 extra t hE y
    rw [State.disclosureD_eq_fieldEnergy hs B hx hv hm, State.disclosureJ_eq_linkEnergy hs B hx]
    simp only [FiniteLaw.expect, Fintype.sum_bool, hmass, hpay, State.potential_eq hs]
    simpa only [binaryMean, add_comm, Path.Derivatives.energy, disclosureRho, H, F] using hd
  · have hz : (levels x).val = 0 := by
      by_contra hne
      exact hx ((State.pinned_of_level_pos (Nat.pos_of_ne_zero hne)).trans hl.2.1)
    have hp (y : Bool) := State.potential_disclose_zero hs B hl.1 hl.2.1 hz (disclosureRho n k) t y
    simp [FiniteLaw.expect, hp, State.disclosureD_eq_zero_of_pinned hx, State.disclosureJ_eq_zero_of_pinned hx]

theorem legal_reveal_expected_potential_le (S : OracleScales n k) (B : BlockParameters k)
    (hB : B.θ = theta n k) (hs : s.Valid levels) (hload : s.BoundedLoads (disclosureRho n k))
    {C : Cylinder n k}
    (hRep : Represents B levels s.aliases (s.forest B hs.parent_rank) (s.pinned levels) C)
    {x : Vertex n} {extra : Bool} (hl : (Operation.reveal x extra).Legal levels s)
    {t : ℝ} (ht : |t| ≤ theta n k) (hE : 0 < (B.signedWorldLaw t).prob C.holds) :
    (revealLaw B C x extra t).expect (fun y =>
      (s.disclose x (disclosureRho n k) y).potential B levels t) ≤
      s.potential B levels t +
        (-s.disclosureD B levels x t + (1920 / Real.log n) *
          (s.disclosureD B levels x t + s.disclosureJ B levels x)) := by
  have h := legal_reveal_potential_drift S B hB hs hload hRep hl ht hE
  rw [FiniteLaw.expect_sub, FiniteLaw.expect_const] at h
  linarith

end

end GreedyMIS.Oracle
