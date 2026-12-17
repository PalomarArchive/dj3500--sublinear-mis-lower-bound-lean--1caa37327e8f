module

public import GreedyMIS.OracleComparison
public import GreedyMIS.OracleInvariantPotential
public import GreedyMIS.OracleDisclosureScore
public import GreedyMIS.OracleOrdinaryWeightConditioned
import Mathlib.Tactic

/-! The information budget of the actual enhanced oracle. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Script

theorem checks_mono {Ω Label α : Type*} (S : Script Ω Label α)
    {E : Ω → Prop} {p q : Label → (Ω → Prop) → (Ω → Bool) → Prop}
    (h : S.checks p E) (hm : ∀ l A r, p l A r → q l A r) :
    S.checks q E := by
  induction S generalizing E with
  | finish => trivial
  | inspect label read next ih =>
    exact ⟨hm label E read h.1, fun b => ih b (h.2 b)⟩

theorem expectedReward_congr_live {Ω Label α : Type*} [Fintype Ω]
    (S : Script Ω Label α) (P : FiniteLaw Ω) (r u : Reward Ω Label) (E : Ω → Prop)
    (hE : 0 < P.prob E) (he : ∀ l E read, 0 < P.prob E → r l E read = u l E read) :
    S.expectedReward P r E = S.expectedReward P u E := by
  induction S generalizing E with
  | finish => rfl
  | inspect label read next ih =>
    let Q := P.conditionalRead E read
    have hchild (b : Bool) :
        Q.mass b * (next b).expectedReward P r (fun w => E w ∧ read w = b) =
        Q.mass b * (next b).expectedReward P u (fun w => E w ∧ read w = b) := by
      by_cases h : Q.mass b = 0
      · simp [h]
      · rw [ih b]
        rw [← P.conditionalRead_mul_history E read b]
        exact mul_pos hE (lt_of_le_of_ne (Q.nonneg b) (Ne.symm h))
    simp only [expectedReward, he label E read hE, hchild false, hchild true, Q]

end GreedyMIS.Script

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters

variable {n k : ℕ}

def fieldReward (B : BlockParameters k) (l : Vertex n → Level k) (t : ℝ) (label : Label n) : ℝ :=
  match label.operation with
  | .reveal x _ => label.state.disclosureD B l x t
  | _ => 0

def linkReward (B : BlockParameters k) (l : Vertex n → Level k) (label : Label n) : ℝ :=
  match label.operation with
  | .reveal x _ => label.state.disclosureJ B l x
  | _ => 0

def promoted {n k : ℕ} (f : Label n → ℝ) : Script.Reward (OracleWorld n k) (Label n) :=
  fun label _ _ => f label

def replayInvariant (B : BlockParameters k) (l : Vertex n → Level k)
    (phase : Phase n) (s : State n) (E : OracleWorld n k → Prop) : Prop :=
  ∃ (C : Cylinder n k) (hs : s.Valid l),
    (∀ w, E w ↔ C.holds w) ∧ C.Fits l s phase ∧ s.represents B C hs

theorem replayInvariant_empty (B : BlockParameters k) (l : Vertex n → Level k) :
    replayInvariant B l none State.empty (fun w => worldLevels w = l) := by
  refine ⟨Cylinder.levels l, State.Valid.empty l, fun w => ?_,
    Cylinder.Fits.start l, State.represents_empty B l⟩
  simp [worldLevels, typeLevels, Cylinder.holds, Cylinder.levels, funext_iff]

theorem replayInvariant.advance {B : BlockParameters k} {l : Vertex n → Level k}
    {phase : Phase n} {s : State n} {E : OracleWorld n k → Prop}
    (h : replayInvariant B l phase s E) {op : Operation n}
    (hl : op.Legal l s) (hphase : op.PhaseLegal l s phase) (ρ : ℝ) (b : Bool) :
    replayInvariant B l (op.nextPhase phase b) (op.advance l ρ s b) (fun w => E w ∧ readOf op w = b) := by
  obtain ⟨C, hs, hE, hc, hr⟩ := h
  let ht := op.valid_advance hl hs ρ b
  refine ⟨C.observe op b, ht, fun w => ?_, hc.advance ρ b hphase, op.replay B ρ b hc hl hphase hs hr⟩
  rw [Cylinder.matches_observe]
  exact and_congr_left' (hE w)

def driftReward (B : BlockParameters k) (l : Vertex n → Level k) (t : ℝ) (label : Label n) : ℝ :=
  -fieldReward B l t label + (1920 / Real.log n) * (fieldReward B l t label + linkReward B l label)

def liveDriftReward (B : BlockParameters k) (l : Vertex n → Level k) (t : ℝ) :
    Script.Reward (OracleWorld n k) (Label n) := fun label E read =>
  if 0 < (B.signedWorldLaw t).prob E then driftReward B l t label
  else ((B.signedWorldLaw t).conditionalRead E read).expect (fun b =>
    (label.operation.advance l (disclosureRho n k) label.state b).potential B l t) -
    label.state.potential B l t

theorem localPotential (S : OracleScales n k) (l : Vertex n → Level k)
    {t : ℝ} (ht : |t| ≤ theta n k) :
    LocalPotential l (disclosureRho n k) ((paperBase S.valid).signedWorldLaw t)
      (fun s => s.potential (paperBase S.valid) l t) (liveDriftReward (paperBase S.valid) l t)
      (replayInvariant (paperBase S.valid) l) := by
  let B := paperBase S.valid
  constructor
  · intro phase s u E step passive hi
    obtain ⟨C, hs, hE, hC, hRep⟩ := hi
    have hu := passive.valid l hs
    exact ⟨⟨C, hu, hE, hC.passive passive, State.represents_passive hs hu hRep passive⟩,
      passive.potential_eq hs step.load B t⟩
  · intro s E hl _
    exact State.potential_nonneg S hl.state hl.load B t
  · intro phase s op E good hphase hi
    refine ⟨?_, fun b => hi.advance good.legal hphase _ b⟩
    change ((B.signedWorldLaw t).conditionalRead E (readOf op)).mass false * _ + _ ≤ _
    rw [add_comm]
    have he : ((B.signedWorldLaw t).conditionalRead E (readOf op)).expect
        (fun b => (op.advance l (disclosureRho n k) s b).potential B l t) =
        ((B.signedWorldLaw t).conditionalRead E (readOf op)).mass true *
          (op.advance l (disclosureRho n k) s true).potential B l t +
        ((B.signedWorldLaw t).conditionalRead E (readOf op)).mass false *
          (op.advance l (disclosureRho n k) s false).potential B l t := by
      simp only [FiniteLaw.expect, Fintype.sum_bool]
    rw [← he]
    unfold liveDriftReward
    by_cases hEpos : 0 < (B.signedWorldLaw t).prob E
    · rw [ite_eq_left hEpos]
      obtain ⟨C, hs, hE, hC, hrep⟩ := hi
      have hEq : E = C.holds := funext (fun w => propext (hE w))
      subst E
      cases op with
      | reveal x extra =>
        exact legal_reveal_expected_potential_le S B rfl hs good.load hrep good.legal ht hEpos
      | done | hit _ | keep _ | product _ _ _ =>
        have he (b : Bool) : (Operation.advance l (disclosureRho n k) s _ b).potential B l t =
            s.potential B l t :=
          Operation.potential_advance_of_not_reveal hs B t (disclosureRho n k) good.legal
            (by intro x extra h; cases h) b
        simp only [he, FiniteLaw.expect_const, driftReward, fieldReward, linkReward, neg_zero, add_zero, mul_zero]
        exact le_rfl
    · rw [ite_eq_right hEpos]
      linarith

theorem expected_energy_le_two_links (S : OracleScales n k) (T : Tree n Bool)
    (hT : T.NorepeatFrom ∅) (l : Vertex n → Level k) {t : ℝ} (ht : |t| ≤ theta n k)
    (hLevels : 0 < ((paperBase S.valid).signedWorldLaw t).prob (fun w => worldLevels w = l)) :
    let B := paperBase S.valid
    let P := B.signedWorldLaw (n := n) t
    let E := fun w => worldLevels w = l
    let A := paperScript T l
    A.expectedReward P (promoted (fun label => fieldReward B l t label + linkReward B l label)) E ≤
      2 * A.expectedReward P (promoted (linkReward B l)) E := by
  let B := paperBase S.valid
  let A := paperScript T l
  let P := B.signedWorldLaw (n := n) t
  let E := fun w => worldLevels w = l
  let D := promoted (k := k) (fieldReward B l t)
  let J := promoted (k := k) (linkReward B l)
  let ε := 1920 / Real.log n
  have hε : ε ≤ 1 / 2 := (div_le_iff₀ (by linarith [S.log_large])).mpr (by linarith [S.log_large])
  have hcert := certified_enhance_empty l S.rho_pos.le S.rho_lt_one.le T hT
  have hpot := hcert.expected_potential_bounds (localPotential S l ht) (replayInvariant_empty B l)
  have hf := hpot.1.trans hpot.2
  change 0 ≤ (State.empty : State n).potential B l t + A.expectedReward P (liveDriftReward B l t) E at hf
  rw [State.potential_empty, zero_add] at hf
  rw [A.expectedReward_congr_live P _ (promoted (driftReward B l t)) E hLevels
    (fun label E read h => by
      unfold liveDriftReward promoted
      rw [ite_eq_left (show 0 < (B.signedWorldLaw t).prob E from h)])] at hf
  have hn : ∀ label E' read, 0 ≤ (D label E' read + J label E' read) := by
    intro label E' read
    rcases label with ⟨s, op⟩
    cases op with
    | reveal x extra =>
      exact add_nonneg (State.disclosureD_nonneg _ _ _ _ _) (State.disclosureJ_nonneg S _ _ _ _)
    | done | hit | product | keep =>
      simp [D, J, promoted, fieldReward, linkReward]
  have hnon := A.expectedReward_le P (fun _ _ _ => 0) (fun l E read => D l E read + J l E read) E
    (A.checks_mono (hcert.checks E) (fun label E read _ => hn label E read))
  rw [Script.expectedReward_zero, Script.expectedReward_add] at hnon
  have hneg : A.expectedReward P (fun l E read => -D l E read) E = -A.expectedReward P D E := by
    simpa only [neg_one_mul] using A.expectedReward_mul P D (-1) E
  change 0 ≤ A.expectedReward P (fun l E read => -D l E read + ε * (D l E read + J l E read)) E at hf
  rw [Script.expectedReward_add, hneg, Script.expectedReward_mul, Script.expectedReward_add] at hf
  have hh := mul_le_mul_of_nonneg_right hε hnon
  change A.expectedReward P (fun l E read => D l E read + J l E read) E ≤ 2 * A.expectedReward P J E
  rw [Script.expectedReward_add]
  linarith

def infoReward (B : BlockParameters k) (l : Vertex n → Level k) (t : ℝ) (label : Label n) : ℝ :=
  64 * (fieldReward B l t label + linkReward B l label) + 4 * oldTerminalReward l label

theorem readHistory_information (S : OracleScales n k) {l : Vertex n → Level k}
    {label : Label n} {E : OracleWorld n k → Prop} {read : OracleRead n k}
    (h : ReadHistory (paperBase S.valid) l (disclosureRho n k) label E read)
    {t : ℝ} (ht : |t| ≤ theta n k) :
    let B := paperBase S.valid
    let Q := Script.conditional B.signedWorldLaw E read
    let s := oracleScore B label E read
    FiniteLaw.HasScore Q t (s t) ∧ (Q t).information (s t) ≤ infoReward B l t label := by
  let B := paperBase S.valid
  by_cases hn : ∀ x extra, label.operation ≠ .reveal x extra
  · have hs := nonreveal_local_information B h hn S.theta_lt_half.le (ht.trans_lt S.theta_lt_half)
    refine ⟨hs.1, hs.2.trans_eq ?_⟩
    rcases label with ⟨s, op⟩
    cases op with
    | reveal x extra => exact (hn x extra rfl).elim
    | done | hit _ | keep _ | product _ _ _ =>
      simp [infoReward, fieldReward, linkReward]
  · push Not at hn
    obtain ⟨x, extra, hx⟩ := hn
    obtain ⟨C, phase, hl, hE, hread, hC, hphase, hrep⟩ := h.cylinder
    subst read
    have hEq : E = C.holds := funext (fun w => propext (hE w))
    subst E
    rcases label with ⟨s, op⟩
    dsimp only at hx
    subst op
    have hi := legal_reveal_oracleScore S B rfl hl.state hrep hl.legal ht
    exact ⟨hi.1, by
      simpa only [infoReward, fieldReward, linkReward, oldTerminalReward, mul_zero, add_zero,
        Script.conditional] using hi.2⟩

theorem paperExperiment_differentiates (S : OracleScales n k) (T : Tree n Bool)
    (hT : T.NorepeatFrom ∅) (l : Vertex n → Level k) {t : ℝ} (ht : |t| ≤ theta n k) :
    (paperExperiment S.valid T l).Differentiates t := by
  have hr := enhanced_readHistory (paperBase S.valid) l S.rho_pos.le S.rho_lt_one.le T hT
  exact (paperScript T l).experiment_differentiates _ _ _ _
    ((paperScript T l).checks_mono hr (fun _ _ _ h => (readHistory_information S h ht).1))

theorem paperExperiment_info_le_reward (S : OracleScales n k) (T : Tree n Bool)
    (hT : T.NorepeatFrom ∅) (l : Vertex n → Level k) {t : ℝ} (ht : |t| ≤ theta n k) :
    let E := paperExperiment S.valid T l
    (E.leafLaw t).information (E.leafScore t) ≤
      (paperScript T l).expectedReward ((paperBase S.valid).signedWorldLaw t)
        (promoted (infoReward (paperBase S.valid) l t)) (hasOracleLevels l) := by
  let B := paperBase S.valid
  let P := B.signedWorldLaw (n := n)
  let A := paperScript T l
  let E := hasOracleLevels l
  have hr := enhanced_readHistory B l S.rho_pos.le S.rho_lt_one.le T hT
  change ((A.experiment P (oracleScore B) E).leafLaw t).information
    ((A.experiment P (oracleScore B) E).leafScore t) ≤ _
  have hd : (A.experiment P (oracleScore B) E).Differentiates t :=
    paperExperiment_differentiates S T hT l ht
  rw [Experiment.information_eq_cumulative _ t hd,
    Script.cumulative_information_eq_expectedReward]
  exact A.expectedReward_le (P t) _ _ E
    (A.checks_mono hr (fun _ _ _ h => (readHistory_information S h ht).2))

theorem paperExperiment_info_le_paid (S : OracleScales n k) (T : Tree n Bool)
    (hT : T.NorepeatFrom ∅) (l : Vertex n → Level k) {t : ℝ} (ht : |t| ≤ theta n k)
    (hLevels : 0 < (levelLaw (n := n) (paperBase S.valid)).mass l) :
    let E := paperExperiment S.valid T l
    let B := paperBase S.valid
    let P := B.signedWorldLaw (n := n) t
    let A := paperScript T l
    (E.leafLaw t).information (E.leafScore t) ≤
      (256 * Real.log n ^ 2 * disclosureOmega n k ^ (2 * (k - 1))) *
        A.expectedReward P (promoted (Label.disclosureWeight l (disclosureOmega n k))) (hasOracleLevels l) +
      4 * A.expectedReward P (promoted (terminalProductReward l)) (hasOracleLevels l) := by
  let B := paperBase S.valid
  let P := B.signedWorldLaw (n := n) t
  let A := paperScript T l
  let E := hasOracleLevels l
  let W := promoted (k := k) (Label.disclosureWeight l (disclosureOmega n k))
  let J := promoted (k := k) (linkReward B l)
  let D := promoted (k := k) (fieldReward B l t)
  let O := promoted (k := k) (oldTerminalReward l)
  have hLive : 0 < P.prob E := by
    rw [← signedWorldLaw_map_levels B t, FiniteLaw.mass_map_eq_prob] at hLevels
    exact hLevels
  have hE := expected_energy_le_two_links S T hT l ht hLive
  change A.expectedReward P (fun z E r => D z E r + J z E r) E ≤ 2 * A.expectedReward P J E at hE
  have hr := enhanced_readHistory B l S.rho_pos.le S.rho_lt_one.le T hT
  let M := 2 * Real.log n ^ 2 * disclosureOmega n k ^ (2 * (k - 1))
  have hJ : A.expectedReward P J E ≤ M * A.expectedReward P W E := by
    rw [← Script.expectedReward_mul]
    apply A.expectedReward_le
    exact A.checks_mono hr fun label _ _ h => by
      obtain ⟨C, phase, hv, _⟩ := h.cylinder
      rcases label with ⟨s, op⟩
      cases op with
      | reveal x extra =>
        have hcap := hv.state.disclosureJ_le_levelWeight S B x
        simpa [J, W, M, linkReward, promoted, Label.disclosureWeight, revealReward, Disclosure.Load.weight,
          div_eq_mul_inv, mul_assoc] using hcap
      | done | hit | product | keep =>
        simp [J, W, linkReward, Label.disclosureWeight, revealReward, promoted]
  have hO : O = promoted (terminalProductReward l) := by
    funext label E read
    rcases label with ⟨s, op⟩
    cases op with
    | product e fresh noisy =>
      cases fresh <;> cases noisy <;> simp [O, oldTerminalReward, promoted, terminalProductReward, countReward]
    | reveal v extra =>
      cases extra <;> simp [O, oldTerminalReward, promoted, terminalProductReward, countReward]
    | done | hit | keep =>
      simp [O, oldTerminalReward, promoted, terminalProductReward, countReward]
  refine (paperExperiment_info_le_reward S T hT l ht).trans ?_
  change A.expectedReward P (fun z E r => 64 * (D z E r + J z E r) + 4 * O z E r) E ≤
    (256 * Real.log n ^ 2 * disclosureOmega n k ^ (2 * (k - 1))) * A.expectedReward P W E +
      4 * A.expectedReward P (promoted (terminalProductReward l)) E
  rw [Script.expectedReward_add, Script.expectedReward_mul, Script.expectedReward_mul, hO]
  have he := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 64 by norm_num)
  have hj := mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 128 by norm_num)
  dsimp only [M] at hj
  linarith

end
end GreedyMIS.Oracle
