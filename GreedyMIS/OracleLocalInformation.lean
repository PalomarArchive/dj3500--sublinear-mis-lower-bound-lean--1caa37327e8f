module

public import GreedyMIS.OracleReplay
public import GreedyMIS.OracleScore
import Mathlib.Tactic

/-! All non-disclosure reads are score-free except a terminal noisy product
between old representatives. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters

variable {n k : ℕ}

def oldTerminalReward (l : Vertex n → Level k) (label : Label n) : ℝ :=
  match label.operation with
  | .product e none true => if max (l e.left).val (l e.right).val = k then 1 else 0
  | _ => 0

theorem oldTerminalReward_nonneg (l : Vertex n → Level k) (label : Label n) :
    0 ≤ oldTerminalReward l label := by
  unfold oldTerminalReward
  split <;> positivity

theorem read_mass_of_scale (B : BlockParameters k) (C : Cylinder n k)
    (op : Operation n) (b : Bool) (t d : ℝ) (hE : 0 < (B.signedWorldLaw t).prob C.holds)
    (h : (C.observe op b).expectation B t (fun _ => 1) = d * C.expectation B t (fun _ => 1)) :
    ((B.signedWorldLaw t).conditionalRead C.holds (readOf op)).mass b = d := by
  rw [FiniteLaw.conditionalRead_mass_pos_history _ _ _ hE.ne',
    ← (B.signedWorldLaw t).prob_congr (C.matches_observe op b),
    ← (C.observe op b).mass_eq B t, h, C.mass_eq B t]
  field_simp

private theorem information_zero_of_score_zero {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (s : Ω → ℝ) (hs : ∀ a, s a = 0) : P.information s = 0 := by
  simp [FiniteLaw.information, FiniteLaw.expect, hs]

theorem old_noisy_information (B : BlockParameters k) {l : Vertex n → Level k} {s : State n}
    {C : Cylinder n k} {t : ℝ} (hθ : B.θ ≤ 1 / 2) (ht : |t| < 1 / 2)
    {e : Query n} (hc : C.PairOnly e (fun x => x.1 = true))
    (hlevels : C.TracksLevels l) (hpos : positiveNeighbor (l e.left) (l e.right))
    (hs : s.Valid l) (hrep : s.represents B C hs)
    {u v : Bool} (hku : s.pinned l (s.aliases.rep e.left) = some u)
    (hkv : s.pinned l (s.aliases.rep e.right) = some v)
    (hE : 0 < (B.signedWorldLaw t).prob C.holds) :
    let label : Label n := ⟨s, .product e none true⟩
    let Q := Script.conditional B.signedWorldLaw C.holds (readOf label.operation)
    let score := oracleScore B label C.holds (readOf label.operation)
    FiniteLaw.HasScore Q t (score t) ∧ (Q t).information (score t) ≤ 4 * oldTerminalReward l label := by
  let label : Label n := ⟨s, .product e none true⟩
  let i := max (l e.left).val (l e.right).val
  let U := signMul u (s.aliases.offset e.left)
  let V := signMul v (s.aliases.offset e.right)
  let γ := B.signedCoupling i
  let γ' : ℝ := if i = k then 1 else 0
  have hg : HasDerivAt γ γ' t := by
    by_cases h : i = k
    · have hγ : γ = clipCoupling := funext (fun z => by simp [γ, signedCoupling, h])
      simpa only [hγ, γ', ite_eq_left h] using hasDerivAt_clipCoupling ht
    · have hγ : γ = fun _ => B.θ := funext (fun z => by simp [γ, signedCoupling, h])
      simpa only [hγ, γ', ite_eq_right h] using hasDerivAt_const t B.θ
  let Q := Script.conditional B.signedWorldLaw C.holds (readOf label.operation)
  let score := oracleScore B label C.holds (readOf label.operation)
  have hmass (r : ℝ) (y : Bool) : (Q r).mass y = productMass (γ r) U V y := by
    apply Represents.read_mass_old_noisy B hrep hc hlevels hpos u v hku hkv y r
    exact (B.signedWorldLaw_prob_pos_iff hθ t r C.holds).mp hE
  have hd (y : Bool) : HasDerivAt (fun r => (Q r).mass y)
      (sign y * γ' * (sign U * sign V) / 2) t := by
    simp only [hmass]
    exact productMass_derivative hg U V y
  have hhalf := B.signedCoupling_abs_le_half i t hθ
  have hnonzero (y : Bool) : productMass (γ t) U V y ≠ 0 := by
    have h := productMass_lower (γ t) U V y
    exact (show 0 < productMass (γ t) U V y by dsimp [γ] at *; linarith).ne'
  change FiniteLaw.HasScore Q t (score t) ∧ _ ≤ _
  refine ⟨hasScore_of_mass_derivative B label _ _ (hmass t) hd
    (fun y h => (hnonzero y h).elim), ?_⟩
  have hscore (y : Bool) : score t y =
      (sign y * γ' * (sign U * sign V) / 2) / productMass (γ t) U V y := by
    show deriv (fun r => (Q r).mass y) t / (Q t).mass y = _
    rw [hmass, (hd y).deriv]
  by_cases hi : i = k
  · have hb (y : Bool) : |score t y| ≤ 2 := by
      rw [hscore]
      apply product_score_bound hhalf
      simp [γ', hi]
    have h4 : (Q t).information (score t) ≤ 4 := by
      rw [FiniteLaw.information, ← (Q t).expect_const 4]
      exact (Q t).expect_mono (fun y => by nlinarith [abs_le.mp (hb y)])
    simpa [label, oldTerminalReward, i, hi] using h4
  · have hz := information_zero_of_score_zero (Q t) (score t) (fun y => by simp [hscore, γ', hi])
    change (Q t).information (score t) ≤ 4 * oldTerminalReward l label
    rw [hz]
    exact mul_nonneg (by norm_num) (oldTerminalReward_nonneg _ _)

theorem nonreveal_local_information (B : BlockParameters k) {l : Vertex n → Level k} {ρ : ℝ}
    {label : Label n} {E : OracleWorld n k → Prop} {read : OracleRead n k}
    (hHist : ReadHistory B l ρ label E read)
    (hno : ∀ x extra, label.operation ≠ .reveal x extra)
    {t : ℝ} (hθ : B.θ ≤ 1 / 2) (ht : |t| < 1 / 2) :
    let Q := Script.conditional B.signedWorldLaw E read
    let score := oracleScore B label E read
    FiniteLaw.HasScore Q t (score t) ∧ (Q t).information (score t) ≤ 4 * oldTerminalReward l label := by
  obtain ⟨C, phase, hlabel, hE, hread, hC, hphase, hrep⟩ := hHist.cylinder
  subst read
  have hEq : E = C.holds := funext (fun w => propext (hE w))
  subst E
  by_cases h0 : (B.signedWorldLaw t).prob C.holds = 0
  · obtain ⟨hS, hz⟩ := hasScore_null_history B label hθ h0
    refine ⟨hS, ?_⟩
    rw [information_zero_of_score_zero _ _ hz]
    exact mul_nonneg (by norm_num) (oldTerminalReward_nonneg _ _)
  have hp (r : ℝ) : 0 < (B.signedWorldLaw r).prob C.holds :=
    (B.signedWorldLaw_prob_pos_iff hθ t r C.holds).mp
      (lt_of_le_of_ne ((B.signedWorldLaw t).prob_nonneg _) (Ne.symm h0))
  have hconst (Q : FiniteLaw Bool) :
      (∀ r b, (Script.conditional B.signedWorldLaw C.holds (readOf label.operation) r).mass b = Q.mass b) →
      FiniteLaw.HasScore (Script.conditional B.signedWorldLaw C.holds (readOf label.operation)) t
          (oracleScore B label C.holds (readOf label.operation) t) ∧
        ((Script.conditional B.signedWorldLaw C.holds (readOf label.operation)) t).information
            (oracleScore B label C.holds (readOf label.operation) t) ≤ 4 * oldTerminalReward l label := by
    intro hm
    have hq (r : ℝ) : Script.conditional B.signedWorldLaw C.holds (readOf label.operation) r = Q :=
      FiniteLaw.eq_of_mass_eq (hm r)
    obtain ⟨hS, hz⟩ := hasScore_const B label Q hq t
    refine ⟨hS, ?_⟩
    rw [information_zero_of_score_zero _ _ hz]
    exact mul_nonneg (by norm_num) (oldTerminalReward_nonneg _ _)
  rcases label with ⟨s, op⟩
  cases op with
  | reveal x extra => exact (hno x extra rfl).elim
  | done =>
    apply hconst (FiniteLaw.point false)
    intro r b
    apply read_mass_of_scale B C _ _ _ _ (hp r)
    rw [Cylinder.observe, C.expectation_conditionType]
    by_cases h : false = b
    · subst b
      simp [FiniteLaw.point]
    · have h' : b ≠ false := Ne.symm h
      simp [FiniteLaw.point, h', Cylinder.expectation]
  | hit e =>
    apply hconst (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one)
    intro r b
    apply read_mass_of_scale B C _ _ _ _ (hp r)
    obtain ⟨hphase', he⟩ := hphase
    rw [hit_expectation B (hC.unused e he (by simp [hphase']))]
    unfold Cylinder.expectation
    rw [← FiniteLaw.expect_mul]
    congr 1
    funext a
    ring
  | keep e =>
    obtain ⟨y, hy, hi⟩ := hphase
    let mass := keepMass B l s e y
    let Q : FiniteLaw Bool :=
      match y with
      | none => B.retentionLaw (typeOfSigns l (s.aliases.actual (Disclosure.Forest.baseAssignment (s.pinned l)))) e
      | some z =>
        if positiveNeighbor (l e.left) (l e.right) then
          retentionAfterProduct (cross B.L) (by unfold cross; positivity) B.twice_cross_le_one z
        else exactRetention B (l e.left) z
    have hQ (b : Bool) : Q.mass b = mass b := by
      cases y with
      | none => rfl
      | some z =>
        by_cases h : positiveNeighbor (l e.left) (l e.right) <;> simp [Q, mass, keepMass, h]
    apply hconst Q
    intro r b
    rw [hQ]
    apply read_mass_of_scale B C _ _ _ _ (hp r)
    exact keep_expectation_scale B hlabel.state hlabel.legal
      (hC.active e y hy).2 hC.levels hi hrep b r _
  | product e fresh noisy =>
    have hactive := (hC.active e none hphase).2
    have hbits : C.PairOnly e (fun a => a.1 = true) := by
      intro a
      simpa [hitCondition] using hactive a
    obtain ⟨_, hi, hmode, _, _, hFresh⟩ := hlabel.legal
    cases noisy
    · have heq : l e.left = l e.right := by by_contra hn; simp [hn] at hmode
      have hnon : ¬ positiveNeighbor (l e.left) (l e.right) := by
        intro h
        rw [heq] at h
        rcases h.2.2 with hh | hh <;> omega
      cases fresh with
      | none =>
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := And.intro
          (Option.isSome_iff_exists.mp hFresh.1) (Option.isSome_iff_exists.mp hFresh.2)
        have hpu := (State.pinned_rep_positive hlabel.state hi.1).trans hu
        have hpv := (State.pinned_rep_positive hlabel.state hi.2.1).trans hv
        let y := signMul (signMul u (s.aliases.offset e.left)) (signMul v (s.aliases.offset e.right))
        apply hconst (FiniteLaw.point y)
        intro r b
        let val := fun τ : Vertex n → Kind k => @ite ℝ (signMul (τ e.left).2 (τ e.right).2 = b)
          (Classical.propDecidable _) 1 0
        apply Represents.read_mass_const_of_agrees B hrep _ _ _ _ (hp r) val
        · rw [product_expectation_exact B hbits hC.levels hnon]
          congr 1
          funext τ
          by_cases h : signMul (τ e.left).2 (τ e.right).2 = b <;> simp [h, val]
        · intro a ha
          have hrel : signMul (typeOfSigns l (s.aliases.actual a) e.left).2
              (typeOfSigns l (s.aliases.actual a) e.right).2 = y := by
            simp only [typeOfSigns, SignAliases.actual, ha _ _ hpu, ha _ _ hpv, y]
          dsimp only [val]
          by_cases h : y = b
          · rw [ite_eq_left (hrel.trans h)]
            simp [FiniteLaw.point, h.symm]
          · rw [ite_eq_right (fun hh => h (hrel.symm.trans hh))]
            simp [FiniteLaw.point, Ne.symm h]
      | some x =>
        obtain ⟨hx, hattach⟩ := hFresh
        have hLx : 0 < (l x).val := by rcases hx with rfl | rfl; exacts [hi.1, hi.2.1]
        apply hconst fairSign
        intro r b
        have hmass := Represents.read_mass_fresh_exact B hrep hbits hC.levels hnon hx hattach.fresh
          hattach.isolated.1 hattach.isolated.2 ((State.pinned_positive hLx).trans hattach.hidden) b r (hp r)
        exact hmass.trans (by cases b <;> norm_num [fairSign, FiniteLaw.bernoulli])
    · have hne : l e.left ≠ l e.right := by intro hh; simp [hh] at hmode
      have hpos : positiveNeighbor (l e.left) (l e.right) := ⟨hi.1, hi.2.1, hi.2.2.resolve_left hne⟩
      cases fresh with
      | none =>
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hFresh.1
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hFresh.2
        exact old_noisy_information B hθ ht hbits hC.levels hpos hlabel.state hrep
          ((State.pinned_rep_positive hlabel.state hi.1).trans hu)
          ((State.pinned_rep_positive hlabel.state hi.2.1).trans hv) (hp t)
      | some x =>
        obtain ⟨hx, hattach⟩ := hFresh
        have hLx : 0 < (l x).val := by rcases hx with rfl | rfl; exacts [hi.1, hi.2.1]
        apply hconst fairSign
        intro r b
        have hmass := Represents.read_mass_fresh_noisy B hrep hbits hC.levels hpos hx hattach.fresh
          hattach.isolated.1 hattach.isolated.2 ((State.pinned_positive hLx).trans hattach.hidden) b r (hp r)
        exact hmass.trans (by cases b <;> norm_num [fairSign, FiniteLaw.bernoulli])

end
end GreedyMIS.Oracle
