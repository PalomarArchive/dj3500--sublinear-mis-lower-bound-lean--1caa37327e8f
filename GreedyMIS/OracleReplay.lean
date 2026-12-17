module

public import GreedyMIS.OracleReads
public import GreedyMIS.OracleInvariantProgram
import Mathlib.Tactic

/-! Replay the forest posterior along the actual, certified observation script. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters

variable {n k : ℕ} {l : Vertex n → Level k} {s : State n}

def hitCondition (y : Option Bool) (x : OraclePair) : Prop :=
  x.1 = true ∧ ∀ b, y = some b → x.2.1 = b

structure Cylinder.Fits (C : Cylinder n k) (l : Vertex n → Level k)
    (s : State n) (phase : Phase n) : Prop where
  levels : C.TracksLevels l
  unused : ∀ e ∉ s.queried, phase.map Prod.fst ≠ some e → C.PairOnly e (fun _ => True)
  active : ∀ e y, phase = some (e, y) → e ∉ s.queried ∧ C.PairOnly e (hitCondition y)

theorem Cylinder.Fits.start (l : Vertex n → Level k) : (Cylinder.levels l).Fits l State.empty none :=
  ⟨Cylinder.levels_tracks l, fun _ _ _ _ => Iff.rfl, by simp⟩

theorem Cylinder.Fits.passive {C : Cylinder n k} {t : State n} {phase : Phase n}
    (h : C.Fits l s phase) (hp : s.Passive t) : C.Fits l t phase := by
  exact ⟨h.levels, by simpa only [hp.queried] using h.unused, by simpa only [hp.queried] using h.active⟩

theorem Cylinder.Fits.advance {C : Cylinder n k} {phase : Phase n} {op : Operation n}
    (h : C.Fits l s phase) (ρ : ℝ) (b : Bool) (ho : op.PhaseLegal l s phase) :
    (C.observe op b).Fits l (op.advance l ρ s b) (op.nextPhase phase b) := by
  refine ⟨Cylinder.tracks_observe h.levels op b, ?_, ?_⟩
  · intro q hq hnot
    cases op with
    | done => exact Cylinder.pairOnly_conditionType (h.unused q hq (by rw [ho]; simp)) _
    | reveal x extra => exact Cylinder.pairOnly_conditionType (h.unused q hq hnot) _
    | hit e =>
      obtain ⟨rfl, he⟩ := ho
      cases b
      · have hq' : q ∉ insert e s.queried := hq
        have hne : q ≠ e := fun hx => hq' (hx ▸ Finset.mem_insert_self _ _)
        exact Cylinder.pairOnly_conditionPair_other
          (h.unused q (fun h => hq' (Finset.mem_insert_of_mem h)) (by simp)) hne _
      · have hne : q ≠ e := by
          intro heq
          subst q
          exact hnot rfl
        exact Cylinder.pairOnly_conditionPair_other (h.unused q hq (by simp)) hne _
    | product e fresh noisy =>
      have he : phase = some (e, none) := ho
      have hq' : q ∉ s.queried := by simpa [Operation.product_advance_queried] using hq
      have hne : q ≠ e := by
        intro heq
        subst q
        exact hnot rfl
      exact Cylinder.pairOnly_conditionPair_other (h.unused q hq' (by simp [he, Ne.symm hne])) hne _
    | keep e =>
      obtain ⟨y, hp, _⟩ := ho
      have hq' : q ∉ insert e s.queried := hq
      have hne : q ≠ e := fun hx => hq' (hx ▸ Finset.mem_insert_self _ _)
      exact Cylinder.pairOnly_conditionPair_other
        (h.unused q (fun hs => hq' (Finset.mem_insert_of_mem hs)) (by simp [hp, Ne.symm hne])) hne _
  · intro q y he
    cases op with
    | done | keep e => simp [Operation.nextPhase] at he
    | reveal x extra =>
      obtain ⟨hq, hw⟩ := h.active q y he
      exact ⟨hq, Cylinder.pairOnly_conditionType hw _⟩
    | hit e =>
      obtain ⟨rfl, hn⟩ := ho
      cases b
      · simp [Operation.nextPhase] at he
      · simp [Operation.nextPhase] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hn, ?_⟩
        intro a
        simp [Cylinder.observe, Cylinder.conditionPair, h.unused _ hn (by simp) a, hitCondition]
    | product e fresh noisy =>
      have hp : phase = some (e, none) := ho
      simp only [Operation.nextPhase, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hn, hc⟩ := h.active e none hp
      refine ⟨by simpa [Operation.product_advance_queried] using hn, ?_⟩
      intro a
      simp [Cylinder.observe, Cylinder.conditionPair, hc a, hitCondition]

namespace State

def represents (s : State n) (B : BlockParameters k) (C : Cylinder n k)
    (hs : s.Valid l) : Prop :=
  Represents B l s.aliases (s.forest B hs.parent_rank) (s.pinned l) C

theorem represents_empty (B : BlockParameters k) (l : Vertex n → Level k) :
    (State.empty : State n).represents B (Cylinder.levels l) (State.Valid.empty l) :=
  represents_levels B l

theorem represents_passive {B : BlockParameters k} {C : Cylinder n k} {t : State n}
    (hs : s.Valid l) (ht : t.Valid l) (h : s.represents B C hs) (hp : s.Passive t) :
    t.represents B C ht := by
  unfold represents at h ⊢
  have hi := hp.incoming
  have hK : t.pinned l = s.pinned l := by
    change (fun v => if (l v).val = 0 then some true else t.known v) =
      fun v => if (l v).val = 0 then some true else s.known v
    rw [hp.known]
  rw [hp.aliases, hK]
  apply h.congrForest
  · change s.parent = t.parent
    unfold State.parent
    rw [hi]
  · change s.coeff B = t.coeff B
    unfold State.coeff
    rw [hi]

theorem pinned_update_known {x : Vertex n} {b : Bool} (ρ : ℝ) (hx : 0 < (l x).val) :
    (s.disclose x ρ b).pinned l = Disclosure.Forest.observe (s.pinned l) x b := by
  funext v
  by_cases hv : v = x
  · subst v
    simp [pinned, disclose, Disclosure.Forest.observe, ne_of_gt hx]
  · simp [pinned, disclose, Disclosure.Forest.observe, Function.update_of_ne hv]

theorem pinned_disclose_at_zero {x : Vertex n} {b : Bool} (ρ : ℝ) (hx : (l x).val = 0) :
    (s.disclose x ρ b).pinned l = s.pinned l := by
  funext v
  by_cases hv : v = x
  · subst v; simp [pinned, hx]
  · simp [pinned, disclose, Function.update_of_ne hv]

theorem pinned_merge {x v : Vertex n} {b : Bool} (hx : 0 < (l x).val) :
    (s.merge x v b).pinned l = Disclosure.Forest.observe (s.pinned l) x true := by
  funext u
  by_cases hu : u = x
  · subst u; simp [pinned, merge, Disclosure.Forest.observe, ne_of_gt hx]
  · simp [pinned, merge, Disclosure.Forest.observe, Function.update_of_ne hu]

theorem pinned_of_zero (hs : s.Valid l) {v : Vertex n} (hv : (l v).val = 0) :
    s.pinned l (s.aliases.rep v) = some true := by simp [pinned, hs.rep_level, hv]

theorem pinned_of_level_one (hs : s.Valid l) {v : Vertex n} {b : Bool}
    (hv : (l v).val = 1) (hk : s.known (s.aliases.rep v) = some b) :
    s.pinned l (s.aliases.rep v) = some b := by simp [pinned, hs.rep_level, hv, hk]

end State

theorem Operation.valid_advance {op : Operation n} (h : op.Legal l s) (hs : s.Valid l)
    (ρ : ℝ) (b : Bool) : (op.advance l ρ s b).Valid l := by
  cases op with
  | done => exact hs
  | hit e =>
    cases b
    · exact hs.queried _
    · exact hs
  | keep e => exact hs.queried _
  | reveal x extra => exact hs.disclose h.1 h.2.1 ρ b
  | product e fresh noisy => exact Operation.valid_product_advance hs h b

def keepMass (B : BlockParameters k) (l : Vertex n → Level k) (s : State n)
    (e : Query n) (y : Option Bool) (b : Bool) : ℝ :=
  match y with
  | none => (B.retentionLaw (typeOfSigns l (s.aliases.actual (Disclosure.Forest.baseAssignment (s.pinned l)))) e).mass b
  | some z =>
    if positiveNeighbor (l e.left) (l e.right) then
      (retentionAfterProduct (cross B.L) (by unfold cross; positivity) B.twice_cross_le_one z).mass b
    else (exactRetention B (l e.left) z).mass b

theorem keep_plain_kernel_agrees (B : BlockParameters k) (hs : s.Valid l) {e : Query n}
    (hL : Operation.Legal l s (.keep e)) (hn : ¬ interaction (l e.left) (l e.right))
    (a : SignAssignment (Vertex n)) (ha : Disclosure.Forest.Agrees (s.pinned l) a) :
    pairKernel B.L B.θ B.h (typeOfSigns l (s.aliases.actual a)) e =
      pairKernel B.L B.θ B.h (typeOfSigns l (s.aliases.actual (Disclosure.Forest.baseAssignment (s.pinned l)))) e := by
  let a₀ := Disclosure.Forest.baseAssignment (s.pinned l)
  have ha₀ := Disclosure.Forest.baseAssignment_agrees (s.pinned l)
  have hknown (v : Vertex n) (hv : v ∈ s.touched) (hl : (l v).val ≤ 1) :
      ∃ b, s.pinned l (s.aliases.rep v) = some b := by
    by_cases hz : (l v).val = 0
    · exact ⟨true, State.pinned_of_zero hs hz⟩
    · have h1 : (l v).val = 1 := by omega
      have hk := hL.2.1 v hv h1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨b, State.pinned_of_level_one hs h1 hb⟩
  have heq (v : Vertex n) (hv : v ∈ s.touched) (hl : (l v).val ≤ 1) :
      s.aliases.actual a v = s.aliases.actual a₀ v := by
    obtain ⟨b, hb⟩ := hknown v hv hl
    change signMul (a (s.aliases.rep v)) _ =
      signMul (Disclosure.Forest.baseAssignment (s.pinned l) (s.aliases.rep v)) _
    rw [ha _ _ hb, ha₀ _ _ hb]
  have hK (a : SignAssignment (Vertex n)) :
      pairKernel B.L B.θ B.h (typeOfSigns l (s.aliases.actual a)) e =
        kernel B.L B.θ B.h (l e.left, s.aliases.actual a e.left) (l e.right, s.aliases.actual a e.right) :=
    (congrArg _ e.pair_left_right.symm).trans (pairKernel_pair _ _ _ _ _ _ _)
  rw [hK, hK]
  have hboth : ¬ (0 < (l e.left).val ∧ 0 < (l e.right).val ∧
      (l e.left = l e.right ∨ adjacentLevels (l e.left) (l e.right))) := hn
  unfold kernel
  dsimp only
  by_cases h : l e.left = l e.right
  · rw [ite_eq_left h, ite_eq_left h]
    have h' : (l e.left).val = 0 := by
      by_contra ht
      exact hboth ⟨by omega, by rw [← h]; omega, Or.inl h⟩
    rw [heq _ hL.2.2.1 (by omega), heq _ hL.2.2.2 (by rw [← h]; omega)]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases ha' : adjacentLevels (l e.left) (l e.right)
    · have h0 : ¬ (0 < (l e.left).val ∧ 0 < (l e.right).val) :=
        fun h0 => hboth ⟨h0.1, h0.2, Or.inr ha'⟩
      have hb : (l e.left).val ≤ 1 ∧ (l e.right).val ≤ 1 := by
        rcases ha' with hh | hh <;> omega
      rw [heq _ hL.2.2.1 hb.1, heq _ hL.2.2.2 hb.2]
    · change ¬ ((l e.left).val + 1 = (l e.right).val ∨ (l e.right).val + 1 = (l e.left).val) at ha'
      rw [ite_eq_right ha', ite_eq_right ha']

theorem keep_expectation_scale (B : BlockParameters k) {C : Cylinder n k} {e : Query n}
    {y : Option Bool} (hs : s.Valid l) (hl : Operation.Legal l s (.keep e))
    (hc : C.PairOnly e (hitCondition y)) (hlevels : C.TracksLevels l)
    (hy : y.isSome ↔ interaction (l e.left) (l e.right)) (hrep : s.represents B C hs)
    (b : Bool) (t : ℝ) (f : (Vertex n → Kind k) → ℝ) :
    (C.observe (.keep e) b).expectation B t f = keepMass B l s e y b * C.expectation B t f := by
  cases y with
  | none =>
    have hn : ¬ interaction (l e.left) (l e.right) := by simpa using hy.mpr
    have hn' : ¬ positiveNeighbor (l e.left) (l e.right) :=
      fun h => hn ⟨h.1, h.2.1, Or.inr h.2.2⟩
    have hc' : C.PairOnly e (fun x => x.1 = true) := by
      intro a
      simpa [hitCondition] using hc a
    rw [keep_expectation_plain B hc' hlevels hn']
    apply hrep.expectation_const_on_agrees
    intro a ha
    have hK := keep_plain_kernel_agrees B hs hl hn a ha
    cases b <;> simp only [keepMass, retentionLaw, FiniteLaw.bernoulli, ↓reduceIte, hK, Bool.false_eq_true]
  | some y =>
    have hi : interaction (l e.left) (l e.right) := hy.mp rfl
    have hc' : C.PairOnly e (fun x => x.1 = true ∧ x.2.1 = y) := by
      intro a
      simpa [hitCondition] using hc a
    by_cases hpos : positiveNeighbor (l e.left) (l e.right)
    · rw [keep_expectation_after_product B hc']
      apply hrep.expectation_const_on_agrees
      intro a _
      simp [typeOfSigns, keepMass, hpos]
    · have hsame : l e.left = l e.right := hi.2.2.resolve_right (fun h => hpos ⟨hi.1, hi.2.1, h⟩)
      rw [keep_expectation_after_exact B hc' hlevels hsame]
      apply hrep.expectation_const_on_agrees
      intro a _
      simp [keepMass, hpos]

theorem State.represents_change {t : State n} {B : BlockParameters k} {C : Cylinder n k}
    (hs : s.Valid l) (ht : t.Valid l) (hr : s.represents B C hs)
    (ha : t.aliases = s.aliases) (hi : t.incoming = s.incoming) (hk : t.pinned l = s.pinned l) :
    t.represents B C ht := by
  unfold represents at *
  rw [ha, hk]
  apply hr.congrForest
  · change s.parent = t.parent
    unfold State.parent
    rw [hi]
  · change s.coeff B = t.coeff B
    unfold State.coeff
    rw [hi]

theorem State.represents_after_query {B : BlockParameters k} {C : Cylinder n k}
    (hs : s.Valid l) (qs : Finset (Query n)) (hr : s.represents B C hs) :
    ({s with queried := qs} : State n).represents B C (hs.queried qs) :=
  State.represents_change hs (hs.queried qs) hr rfl rfl rfl

theorem State.pinned_positive {v : Vertex n} (hv : 0 < (l v).val) : s.pinned l v = s.known v := by
  simp [pinned, ne_of_gt hv]

theorem State.pinned_rep_positive (hs : s.Valid l) {v : Vertex n} (hv : 0 < (l v).val) :
    s.pinned l (s.aliases.rep v) = s.known (s.aliases.rep v) := by
  simp [pinned, hs.rep_level, ne_of_gt hv]

theorem State.connect_parent (s : State n) (x v : Vertex n) (i : ℕ) (b : Bool) :
    (s.connect x v i b).parent = Function.update s.parent x (some (s.aliases.rep v)) := by
  funext u
  by_cases hu : u = x
  · subst u; simp [parent, connect]
  · simp [parent, connect, Function.update_of_ne hu]

theorem State.connect_coeff (s : State n) (B : BlockParameters k) (x v : Vertex n) (i : ℕ) (b : Bool) :
    (s.connect x v i b).coeff B =
      Function.update (s.coeff B) x (fun t => sign (signMul b (s.aliases.offset v)) * B.signedCoupling i t) := by
  funext u t
  by_cases hu : u = x
  · subst u; simp [connect, coeff]
  · simp [connect, coeff, Function.update_of_ne hu]

theorem Operation.replay {C : Cylinder n k} {phase : Phase n} {op : Operation n}
    (B : BlockParameters k) (ρ : ℝ) (b : Bool)
    (hc : C.Fits l s phase) (hl : op.Legal l s) (hphase : op.PhaseLegal l s phase)
    (hs : s.Valid l) (hrep : s.represents B C hs) :
    (op.advance l ρ s b).represents B (C.observe op b) (op.valid_advance hl hs ρ b) := by
  cases op with
  | done =>
    apply hrep.scale
    refine fun t => ⟨if false = b then 1 else 0, fun f => ?_⟩
    rw [Cylinder.observe, C.expectation_conditionType]
    by_cases h : false = b
    · simp [h]
    · simp [h, Cylinder.expectation]
  | hit e =>
    obtain ⟨rfl, hfresh⟩ := hphase
    have he := hc.unused e hfresh (by simp)
    have hnew : s.represents B (C.observe (.hit e) b) hs := by
      apply hrep.scale
      refine fun t => ⟨(FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).mass b, fun f => ?_⟩
      rw [hit_expectation B he, Cylinder.expectation, Cylinder.expectation, ← FiniteLaw.expect_mul]
      congr 1
      funext τ
      ring
    cases b
    · exact State.represents_after_query hs _ hnew
    · exact hnew
  | keep e =>
    obtain ⟨y, hp, hy⟩ := hphase
    have hnew : s.represents B (C.observe (.keep e) b) hs :=
      hrep.scale fun t => ⟨keepMass B l s e y b,
        keep_expectation_scale B hs hl (hc.active e y hp).2 hc.levels hy hrep b t⟩
    exact State.represents_after_query hs _ hnew
  | reveal x extra =>
    let r := s.disclose x ρ b
    let hR := hs.disclose hl.1 hl.2.1 ρ b
    by_cases hx : 0 < (l x).val
    · have h' := hrep.reveal x b ((State.pinned_positive hx).trans hl.2.1)
        hl.2.2.1 (hs.offset_true _ hl.2.2.1)
      unfold State.represents
      change Represents B l r.aliases (r.forest B hR.parent_rank) (r.pinned l) _
      rw [State.pinned_update_known ρ hx]
      exact h'.congrForest (by rfl) (by rfl)
    · have hx0 : (l x).val = 0 := by omega
      have hpin : s.pinned l x = some true := by simp [State.pinned, hx0]
      have hnew : s.represents B (C.observe (.reveal x extra) b) hs := by
        let d : ℝ := if true = b then 1 else 0
        apply hrep.scale
        refine fun t => ⟨d, fun f => ?_⟩
        rw [Cylinder.observe, Cylinder.expectation_conditionType]
        have hf : (fun τ : Vertex n → Kind k =>
            @ite ℝ ((τ x).2 = b) (Classical.propDecidable _) (f τ) 0) =
              fun τ => (@ite ℝ ((τ x).2 = b) (Classical.propDecidable _) 1 0) * f τ := by
          funext τ
          by_cases h : (τ x).2 = b <;> simp [h]
        rw [hf]
        apply hrep.expectation_const_on_agrees
        intro a ha
        simp only [typeOfSigns, SignAliases.actual, hl.2.2.1, hs.offset_true _ hl.2.2.1,
          ha x true hpin, signMul_true, d]
      exact State.represents_change hs hR hnew rfl rfl (State.pinned_disclose_at_zero ρ hx0)
  | product e fresh noisy =>
    have hactive := (hc.active e none hphase).2
    cases fresh with
    | none =>
      apply hrep.scale
      intro t
      -- The scalar in the old-old read does not depend on the test function.
      obtain ⟨_, hi, hmode, _, _, hknown₁, hknown₂⟩ := hl
      have h₁ := Option.isSome_iff_exists.mp hknown₁
      have h₂ := Option.isSome_iff_exists.mp hknown₂
      obtain ⟨u, hu⟩ := h₁
      obtain ⟨v, hv⟩ := h₂
      have hpu : s.pinned l (s.aliases.rep e.left) = some u := (State.pinned_rep_positive hs hi.1).trans hu
      have hpv : s.pinned l (s.aliases.rep e.right) = some v := (State.pinned_rep_positive hs hi.2.1).trans hv
      have hc' : C.PairOnly e (fun x => x.1 = true) := by intro a; simpa [hitCondition] using hactive a
      cases noisy
      · have heq : l e.left = l e.right := by by_contra hn; simp [hn] at hmode
        have hnon : ¬ positiveNeighbor (l e.left) (l e.right) := by
          intro h
          rw [heq] at h
          rcases h.2.2 with hh | hh <;> omega
        let d : ℝ := if signMul (signMul u (s.aliases.offset e.left))
          (signMul v (s.aliases.offset e.right)) = b then 1 else 0
        refine ⟨d, fun f => ?_⟩
        rw [product_expectation_exact B hc' hc.levels hnon]
        have hfun : (fun τ : Vertex n → Kind k => if signMul (τ e.left).2 (τ e.right).2 = b then f τ else 0) =
            fun τ => (@ite ℝ (signMul (τ e.left).2 (τ e.right).2 = b) (Classical.propDecidable _) 1 0) * f τ := by
          funext τ
          by_cases h : signMul (τ e.left).2 (τ e.right).2 = b <;> simp [h]
        rw [hfun]
        apply hrep.expectation_const_on_agrees
        intro a ha
        simp only [typeOfSigns, SignAliases.actual, ha _ _ hpu, ha _ _ hpv, d]
      · have hne : l e.left ≠ l e.right := by intro he; simp [he] at hmode
        have hpos : positiveNeighbor (l e.left) (l e.right) := ⟨hi.1, hi.2.1, hi.2.2.resolve_left hne⟩
        refine ⟨productMass (B.signedCoupling (max (l e.left).val (l e.right).val) t)
          (signMul u (s.aliases.offset e.left)) (signMul v (s.aliases.offset e.right)) b, fun f => ?_⟩
        rw [product_expectation_noisy B hc' hc.levels hpos]
        apply hrep.expectation_const_on_agrees
        intro a ha
        simp only [typeOfSigns, SignAliases.actual, ha _ _ hpu, ha _ _ hpv]
    | some x =>
      have hlegal := hl
      obtain ⟨_, hi, hmode, _, _, hx, ha⟩ := hl
      have hLx : 0 < (l x).val := by rcases hx with rfl | rfl; exacts [hi.1, hi.2.1]
      have hc' : C.PairOnly e (fun a => a.1 = true) := by intro a; simpa [hitCondition] using hactive a
      let v := other e x
      let F := s.forest B hs.parent_rank
      let K := s.pinned l
      cases noisy
      · have heq : l e.left = l e.right := by by_contra hn; simp [hn] at hmode
        have hnon : ¬ positiveNeighbor (l e.left) (l e.right) := by
          intro h
          rw [heq] at h
          rcases h.2.2 with hh | hh <;> omega
        have hnew : Represents B l (s.aliases.absorb x v b) F (Disclosure.Forest.observe K x true)
            (C.observe (.product e (some x) false) b) :=
          hrep.exactProduct x v b ((State.pinned_positive hLx).trans ha.hidden) ha.fresh ha.ne.symm
            ha.isolated.1 ha.isolated.2 (by
              intro t f
              rw [product_expectation_exact B hc' hc.levels hnon]
              rcases other_eq hx with ⟨h, hv⟩ | ⟨h, hv⟩
              · simp only [h, show v = e.right from hv]
              · simp only [h, show v = e.left from hv]
                congr 1
                funext τ
                rw [signMul_comm (τ e.left).2 (τ e.right).2])
        unfold State.represents
        change Represents B l _ _ ((s.merge x v b).pinned l) _
        rw [State.pinned_merge hLx]
        exact hnew.congrForest (by rfl) (by rfl)
      · have hne : l e.left ≠ l e.right := by intro he; simp [he] at hmode
        have hpos : positiveNeighbor (l e.left) (l e.right) := ⟨hi.1, hi.2.1, hi.2.2.resolve_left hne⟩
        let i := max (l e.left).val (l e.right).val
        let G := (s.connect x v i b).forest B (Operation.valid_advance (op := .product e (some x) true)
          hlegal hs ρ b).parent_rank
        change Represents B l s.aliases G K _
        apply hrep.noisyProduct x v (B.signedCoupling i) b ha.fresh ha.isolated.1
          (State.connect_parent s x v i b) (State.connect_coeff s B x v i b)
        intro t f
        rw [product_expectation_noisy B hc' hc.levels hpos]
        rcases other_eq hx with ⟨h, hv⟩ | ⟨h, hv⟩
        · simp only [h, show v = e.right from hv, i]
        · simp only [h, show v = e.left from hv, i]
          congr 1
          funext τ
          simp only [productMass, mul_comm (sign (τ e.left).2) (sign (τ e.right).2)]

structure ReadHistory (B : BlockParameters k) (l : Vertex n → Level k) (ρ : ℝ)
    (label : Label n) (E : OracleWorld n k → Prop) (read : OracleWorld n k → Bool) : Prop where
  cylinder : ∃ (C : Cylinder n k) (phase : Phase n) (hl : label.Valid l ρ),
    (∀ w, E w ↔ C.holds w) ∧ read = readOf label.operation ∧
      C.Fits l label.state phase ∧ label.operation.PhaseLegal l label.state phase ∧
      label.state.represents B C hl.state

theorem Certified.history {α : Type*} {ρ : ℝ} {phase : Phase n} {P : Program n k α}
    (h : Certified l ρ phase s P) (B : BlockParameters k) (C : Cylinder n k)
    (hs : s.Valid l) (hc : C.Fits l s phase) (hr : s.represents B C hs)
    (E : OracleWorld n k → Prop) (hE : ∀ w, E w ↔ C.holds w) :
    P.checks (ReadHistory B l ρ) E := by
  induction h generalizing C E with
  | @silent phase s t P hst hp rest ih =>
    have ht := hp.valid l hs
    exact ih C ht (hc.passive hp) (State.represents_passive hs ht hr hp) E hE
  | finish good => trivial
  | @inspect phase s op next good legal rest ih =>
    refine ⟨⟨⟨C, phase, good, hE, rfl, hc, legal, hr⟩⟩, ?_⟩
    intro b
    have hvalid := op.valid_advance good.legal hs ρ b
    have hpost := op.replay B ρ b hc good.legal legal hs hr
    exact ih b _ hvalid (hc.advance ρ b legal) hpost _ (fun w => by
      rw [Cylinder.matches_observe, hE])

theorem enhanced_readHistory {α : Type*} (B : BlockParameters k) (l : Vertex n → Level k)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (T : Tree n α)
    (hT : T.NorepeatFrom ∅) :
    (enhance l ρ T State.empty).checks (ReadHistory B l ρ)
      (fun w => (fun v => (w.1 v).1) = l) := by
  let C := Cylinder.levels l
  have hC (w : OracleWorld n k) : (fun v => (w.1 v).1) = l ↔ C.holds w := by
    simp [C, Cylinder.holds, Cylinder.levels, funext_iff]
  exact (certified_enhance_empty l hρ₀ hρ₁ T hT).history B C (State.Valid.empty l)
    (Cylinder.Fits.start l) (State.represents_empty B l) _ hC

end
end GreedyMIS.Oracle
