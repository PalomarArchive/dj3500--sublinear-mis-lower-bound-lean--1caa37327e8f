module

public import GreedyMIS.OracleInvariantProgram
import Mathlib.Tactic

/-! Relate the disclosure trace to the pre-states of the actual enhanced script. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {α : Type*} {levels : Vertex n → Level k} {ρ : ℝ}

structure DisclosureEvent (n : ℕ) where
  state : State n
  source : Vertex n
  extra : Bool

def DisclosureEvent.label (r : DisclosureEvent n) : Label n :=
  ⟨r.state, .reveal r.source r.extra⟩

def DisclosureEvent.after (r : DisclosureEvent n) (ρ : ℝ) (w : BlockParameters.OracleWorld n k) :
    State n := r.state.disclose r.source ρ (w.1 r.source).2

def DisclosureEvent.loadPath (r : DisclosureEvent n) (hr : r.label.Valid levels ρ) :
    Disclosure.Load.Path (Vertex n) :=
  (hr.state.hiddenPath (fun _ _ => 0) hr.legal.2.1).loadPath

@[simp] theorem DisclosureEvent.loadPath_source (r : DisclosureEvent n) (hr : r.label.Valid levels ρ) :
    (r.loadPath hr).source = r.source :=
  Disclosure.Forest.HiddenPath.loadPath_source _

def Program.disclosures : Program n k α → BlockParameters.OracleWorld n k → List (DisclosureEvent n)
  | .finish _ _, _ => []
  | .inspect l read next, w =>
      let tail := Program.disclosures (next (read w)) w
      match l.operation with
      | .reveal x extra => ⟨l.state, x, extra⟩ :: tail
      | _ => tail

def revealReward (reward : Vertex n → Bool → ℝ) (l : Label n) : ℝ :=
  match l.operation with
  | .reveal x extra => reward x extra
  | _ => 0

def Label.disclosureWeight (levels : Vertex n → Level k) (ω : ℝ) : Label n → ℝ :=
  revealReward fun x _ => Disclosure.Load.weight ω (levels x).val

def Label.ordinaryWeight (levels : Vertex n → Level k) (ω : ℝ) : Label n → ℝ :=
  revealReward fun x extra => if extra then 0 else Disclosure.Load.weight ω (levels x).val

theorem Program.rewards_disclosures (P : Program n k α) (w : BlockParameters.OracleWorld n k)
    (reward : Vertex n → Bool → ℝ) :
    P.rewards (revealReward reward) w =
      ((P.disclosures w).map fun r => reward r.source r.extra).sum := by
  induction P with
  | finish => rfl
  | inspect l read next ih =>
    cases hl : l.operation <;> simp [Script.rewards, Program.disclosures, revealReward, hl, ih]

theorem Program.rewards_disclosureWeight (P : Program n k α) (w : BlockParameters.OracleWorld n k)
    (levels : Vertex n → Level k) (ω : ℝ) :
    P.rewards (Label.disclosureWeight levels ω) w =
      ((P.disclosures w).map fun r => Disclosure.Load.weight ω (levels r.source).val).sum :=
  P.rewards_disclosures w _

theorem Program.rewards_ordinaryWeight (P : Program n k α) (w : BlockParameters.OracleWorld n k)
    (levels : Vertex n → Level k) (ω : ℝ) :
    P.rewards (Label.ordinaryWeight levels ω) w =
      ((P.disclosures w).map fun r => if r.extra then 0 else
        Disclosure.Load.weight ω (levels r.source).val).sum :=
  P.rewards_disclosures w _

/-- Chronological state steps after hiding all reads other than disclosures. -/
inductive Timeline (levels : Vertex n → Level k) (ρ : ℝ) (w : BlockParameters.OracleWorld n k) :
    State n → List (DisclosureEvent n) → State n → Prop
  | done (s) : Timeline levels ρ w s [] s
  | silent {s t rs u} (step : s.Silent t) (tail : Timeline levels ρ w t rs u) :
      Timeline levels ρ w s rs u
  | disclose (r : DisclosureEvent n) (hr : r.label.Valid levels ρ) {rs u}
      (tail : Timeline levels ρ w (r.after ρ w) rs u) :
      Timeline levels ρ w r.state (r :: rs) u

theorem Certified.timeline {s : State n} {phase : Phase n} {P : Program n k α}
    (h : Certified levels ρ phase s P) (w : BlockParameters.OracleWorld n k) :
    Timeline levels ρ w s (P.disclosures w) (P.endLabel w).state := by
  induction h with
  | silent step _ _ ih => exact Timeline.silent step ih
  | finish => exact Timeline.done _
  | @inspect phase s op next good _ _ ih =>
    have hstep := ih (readOf op w)
    cases op with
    | reveal x extra => exact Timeline.disclose ⟨s, x, extra⟩ good hstep
    | done => exact Timeline.silent (State.Silent.refl _) hstep
    | hit e =>
      refine Timeline.silent (Operation.advance_silent good.legal ?_ _) hstep
      intro x extra h
      cases h
    | product e fresh noisy =>
      refine Timeline.silent (Operation.advance_silent good.legal ?_ _) hstep
      intro x extra h
      cases h
    | keep e =>
      refine Timeline.silent (Operation.advance_silent good.legal ?_ _) hstep
      intro x extra h
      cases h

theorem Certified.end_valid {s : State n} {phase : Phase n} {P : Program n k α}
    (h : Certified levels ρ phase s P) (w : BlockParameters.OracleWorld n k) :
    (P.endLabel w).Valid levels ρ := by
  induction h with
  | silent _ _ _ ih => exact ih
  | finish good => exact good
  | inspect _ _ _ ih => exact ih _

namespace Timeline

variable {w : BlockParameters.OracleWorld n k} {s u : State n} {rs : List (DisclosureEvent n)}

theorem preserves (h : Timeline levels ρ w s rs u) : s.Preserves u := by
  induction h with
  | done => exact State.Preserves.refl _
  | silent h _ ih => exact h.preserves.trans ih
  | disclose r hr _ ih =>
    exact (r.state.preserves_disclose hr.legal.2.1 ρ _).trans ih

theorem split (h : Timeline levels ρ w s rs u) {i : ℕ} {r : DisclosureEvent n}
    (hi : rs[i]? = some r) :
    Timeline levels ρ w s (rs.take i) r.state ∧ r.label.Valid levels ρ ∧
      Timeline levels ρ w (r.after ρ w) (rs.drop (i + 1)) u := by
  induction h generalizing i with
  | done => simp at hi
  | silent step _ ih =>
    obtain ⟨h₁, hr, h₂⟩ := ih hi
    exact ⟨Timeline.silent step h₁, hr, h₂⟩
  | disclose q hq h ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst r
      exact ⟨Timeline.done _, hq, h⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨h₁, hr, h₂⟩ := ih hi
      exact ⟨Timeline.disclose q hq h₁, hr, h₂⟩

theorem load_eq (h : Timeline levels ρ w s rs u) (v : Vertex n) :
    u.load v = s.load v + (rs.map fun r => r.state.ancestorCharge r.source ρ v).sum := by
  induction h with
  | done => simp
  | silent h _ ih => simpa only [h.load] using ih
  | disclose r hr _ ih => simpa [DisclosureEvent.after, State.disclose, add_assoc] using ih

theorem known_of_load_of_not_disclosed (h : Timeline levels ρ w s rs u) {v : Vertex n} {b : Bool}
    (hv : ∀ r ∈ rs, r.source ≠ v) (hk : u.known v = some b) (hl : u.load v ≠ 0) :
    s.known v = some b ∧ s.load v = u.load v := by
  induction h with
  | done => exact ⟨hk, rfl⟩
  | silent step tail ih =>
    obtain ⟨hknown, hload⟩ := ih hv hk hl
    exact ⟨step.known_of_load hknown (hload.symm ▸ hl),
      (congrFun step.load v).symm.trans hload⟩
  | disclose r hr tail ih =>
    obtain ⟨hknown, hload⟩ := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) hk hl
    have hne := (hv r (List.mem_cons_self ..)).symm
    have hknown' : r.state.known v = some b := by
      simpa only [DisclosureEvent.after, State.disclose, Function.update_of_ne hne] using hknown
    change r.state.load v + r.state.ancestorCharge r.source ρ v = _ at hload
    have hz : r.state.ancestorCharge r.source ρ v = 0 := hr.state.ancestorCharge_known ρ hknown'
    rw [hz, add_zero] at hload
    exact ⟨hknown', hload⟩

theorem start_of_index (h : Timeline levels ρ w s rs u) (i : Fin rs.length) :
    Timeline levels ρ w s (rs.take i.val) (rs.get i).state :=
  (h.split (List.getElem?_eq_getElem i.isLt)).1

theorem valid_of_index (h : Timeline levels ρ w s rs u) (i : Fin rs.length) :
    (rs.get i).label.Valid levels ρ :=
  (h.split (List.getElem?_eq_getElem i.isLt)).2.1

theorem end_preserves_of_index (h : Timeline levels ρ w s rs u) (i : Fin rs.length) :
    (rs.get i).state.Preserves u :=
  ((rs.get i).state.preserves_disclose (h.valid_of_index i).legal.2.1 ρ _).trans
    (h.split (List.getElem?_eq_getElem i.isLt)).2.2.preserves

theorem previous_known (h : Timeline levels ρ w s rs u) {prev i : Fin rs.length}
    (hi : prev.val < i.val) :
    (rs.get i).state.known (rs.get prev).source = some (w.1 (rs.get prev).source).2 := by
  have hg : (rs.take i.val)[prev.val]? = some (rs.get prev) := by
    rw [List.getElem?_take, ite_eq_left hi, List.getElem?_eq_getElem prev.isLt]
    rfl
  exact ((h.start_of_index i).split hg).2.2.preserves.known (Function.update_self ..)

def toLoadTrace (h : Timeline levels ρ w s rs u) : Disclosure.Load.Trace (Vertex n) rs.length where
  path i := (rs.get i).loadPath (h.valid_of_index i)
  extra i := (rs.get i).extra
  level v := (levels v).val
  depth := u.stamp
  level_step i j := (h.valid_of_index i).state.hiddenPath_level_step _ j
  depth_step i j := by
    let r := rs.get i
    let hr := h.valid_of_index i
    let H := hr.state.hiddenPath (fun _ _ => 0) hr.legal.2.1
    have hp := h.end_preserves_of_index i
    change u.stamp (H.loadPath.ancestor j) < u.stamp (H.loadPath.node j.castSucc)
    have hanc : H.loadPath.ancestor j ∈ (rs.get i).state.touched :=
      hr.state.hiddenPath_touched hr.legal.1 H j.succ
    rw [hp.stamp _ hanc,
      hp.stamp _ (hr.state.hiddenPath_touched hr.legal.1 H j.castSucc)]
    exact hr.state.hiddenPath_rank_step H j
  path_hidden i prev hi j := by
    rw [DisclosureEvent.loadPath_source]
    intro he
    have hh := ((h.valid_of_index i).state.hiddenPath (fun _ _ => 0)
      (h.valid_of_index i).legal.2.1).hidden j (Nat.le_of_lt_succ j.isLt)
    have hp := h.previous_known hi
    change (rs.get i).state.known ((rs.get i).loadPath (h.valid_of_index i) |>.node j) = none at hh
    rw [← he, hp] at hh
    contradiction

@[simp] theorem toLoadTrace_source (h : Timeline levels ρ w s rs u) (i : Fin rs.length) :
    h.toLoadTrace.source i = (rs.get i).source :=
  DisclosureEvent.loadPath_source (rs.get i) (h.valid_of_index i)

@[simp] theorem toLoadTrace_extra (h : Timeline levels ρ w s rs u) (i : Fin rs.length) :
    h.toLoadTrace.extra i = (rs.get i).extra := rfl

private theorem sum_take {β : Type*} (f : β → ℝ) (l : List β) (i : ℕ) :
    ((l.take i).map f).sum = ∑ j : Fin l.length, if j.val < i then f (l.get j) else 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, Nat.zero_lt_succ, ite_true, List.get_cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [ih]
      rfl

private theorem sum_map_get {β : Type*} (f : β → ℝ) (l : List β) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  simpa only [List.take_length, Fin.isLt, ite_true] using sum_take f l l.length

theorem toLoadTrace_totalWeight (h : Timeline levels ρ w s rs u) (ω : ℝ) :
    h.toLoadTrace.totalWeight ω =
      (rs.map fun r => Disclosure.Load.weight ω (levels r.source).val).sum := by
  rw [sum_map_get, Disclosure.Load.Trace.totalWeight]
  simp only [h.toLoadTrace_source]
  rfl

theorem toLoadTrace_ordinaryWeight (h : Timeline levels ρ w s rs u) (ω : ℝ) :
    h.toLoadTrace.ordinaryWeight ω =
      (rs.map fun r => if r.extra then 0 else Disclosure.Load.weight ω (levels r.source).val).sum := by
  rw [sum_map_get, Disclosure.Load.Trace.ordinaryWeight, Finset.sum_filter]
  simp only [h.toLoadTrace_source, h.toLoadTrace_extra, ite_not]
  rfl

theorem toLoadTrace_load_of_index (h : Timeline levels ρ w s rs u) (hzero : ∀ v, s.load v = 0)
    (i : Fin rs.length) (v : Vertex n) : h.toLoadTrace.load ρ i.val v = (rs.get i).state.load v := by
  rw [(h.start_of_index i).load_eq, hzero, zero_add, sum_take]
  unfold Disclosure.Load.Trace.load
  apply Finset.sum_congr rfl
  intro j _
  let hj := h.valid_of_index j
  let H := hj.state.hiddenPath (fun _ _ => 0) hj.legal.2.1
  have hi := hj.state.ancestorCharge_eq_increment H ρ v
  change (if j.val < i.val then H.loadPath.increment ρ v else 0) =
    (if j.val < i.val then (rs.get j).state.ancestorCharge (rs.get j).source ρ v else 0)
  change (rs.get j).state.ancestorCharge (rs.get j).source ρ v = H.loadPath.increment ρ v at hi
  rw [hi]

theorem toLoadTrace_rule (h : Timeline levels ρ w s rs u) (hzero : ∀ v, s.load v = 0) :
    h.toLoadTrace.Rule ρ := by
  constructor
  · intro i hi
    change (rs.get i).extra = true at hi
    rw [h.toLoadTrace_load_of_index hzero, h.toLoadTrace_source]
    have hsel := (h.valid_of_index i).legal.2.2.2
    change (rs.get i).state.Selects (rs.get i).source (rs.get i).extra at hsel
    rw [hi] at hsel
    exact (State.mem_overloaded.mp hsel.1).2.2
  · intro i v hv hl
    rw [h.toLoadTrace_load_of_index hzero] at hl
    have hh : (rs.get i).state.known v = none := by
      cases hk : (rs.get i).state.known v with
      | none => rfl
      | some b =>
        have hnd : ∀ r ∈ rs.take i.val, r.source ≠ v := by
          intro r hr
          obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
          have hji : j < i.val := by simp only [List.length_take] at hj; omega
          have hjr : j < rs.length := hji.trans i.isLt
          let j' : Fin rs.length := ⟨j, hjr⟩
          have hrj : rs.get j' = r := by simpa using he
          simpa only [h.toLoadTrace_source, hrj] using hv j' hji
        have hz : (rs.get i).state.load v ≠ 0 := by linarith
        have hback := (h.start_of_index i).known_of_load_of_not_disclosed hnd hk hz
        exact (hz (hback.2 ▸ hzero v)).elim
    have hr := h.valid_of_index i
    have hov := hr.state.mem_overloaded_of_hidden hh hl
    have hsel := hr.legal.2.2.2.priority hov
    refine ⟨hsel.1, ?_⟩
    have hp := h.end_preserves_of_index i
    change u.stamp ((rs.get i).loadPath hr).source ≤ u.stamp v
    rw [DisclosureEvent.loadPath_source, hp.stamp _ hr.legal.1, hp.stamp _ (State.mem_overloaded.mp hov).1]
    exact hsel.2

end Timeline

/-- The machine reaches its continuation at quiescence. Its prefix consists
only of extra disclosures, with one fewer hidden sign after each read. -/
theorem flush_exhausts (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (κ : State n → Program n k α)
    (w : BlockParameters.OracleWorld n k) (fuel : ℕ) {s : State n}
    (hs : s.Valid levels) (hb : State.BoundedLoads ρ s) (hcard : s.hiddenSet.card ≤ fuel) :
    ∃ t rs, t.Quiescent ∧ rs.length ≤ fuel ∧ (∀ r ∈ rs, r.extra = true) ∧
      Timeline levels ρ w s rs t ∧
      (flush ρ κ fuel s).disclosures w = rs ++ (κ t).disclosures w ∧
      (flush ρ κ fuel s).run w = (κ t).run w := by
  induction fuel generalizing s with
  | zero =>
    exact ⟨s, [], State.quiescent_of_hiddenSet_le_zero hcard, le_rfl, by simp,
      Timeline.done _, rfl, rfl⟩
  | succ fuel ih =>
    rw [flush]
    split
    · rename_i ho
      let x := s.firstOverloaded ho
      let r : DisclosureEvent n := ⟨s, x, true⟩
      let b := (w.1 x).2
      have hsel : s.Selects x true := State.Selects.firstOverloaded ho
      have hx := State.mem_overloaded.mp (s.firstOverloaded_mem ho)
      have hr : r.label.Valid levels ρ := ⟨hs, hb, hx.1, hx.2.1, hs.hidden_rep hx.2.1, hsel⟩
      have hc : (r.after ρ w).hiddenSet.card + 1 = s.hiddenSet.card :=
        s.disclose_hiddenSet_card hx.2.1 ρ b
      obtain ⟨t, rs, hq, hn, hextra, ht, hlog, hrun⟩ :=
        ih (hs.disclose hx.1 hx.2.1 ρ b) (hb.disclose hs hρ₀ hρ₁ hx.2.1 hsel b)
          (show (r.after ρ w).hiddenSet.card ≤ fuel by omega)
      refine ⟨t, r :: rs, hq, Nat.succ_le_succ hn, ?_, Timeline.disclose r hr ht, ?_, hrun⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact hextra q hq
      · change r :: (flush ρ κ fuel (r.after ρ w)).disclosures w = _
        change (flush ρ κ fuel (r.after ρ w)).disclosures w = _ at hlog
        rw [hlog, List.cons_append]
    · exact ⟨s, [], ‹_›, Nat.zero_le _, by simp, Timeline.done _, rfl, rfl⟩

theorem compiled_load_trace (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (T : Tree n α)
    (hnr : T.NorepeatFrom ∅) (w : BlockParameters.OracleWorld n k) :
    let rs := (enhance levels ρ T State.empty).disclosures w
    ∃ tr : Disclosure.Load.Trace (Vertex n) rs.length,
      tr.Rule ρ ∧ ∀ i, tr.source i = (rs.get i).source ∧ tr.extra i = (rs.get i).extra ∧
        ∀ v, tr.load ρ i.val v = (rs.get i).state.load v := by
  let h := (certified_enhance_empty levels hρ₀ hρ₁ T hnr).timeline w
  refine ⟨h.toLoadTrace, h.toLoadTrace_rule (fun _ => rfl), fun i => ?_⟩
  exact ⟨h.toLoadTrace_source i, rfl, h.toLoadTrace_load_of_index (fun _ => rfl) i⟩

theorem compiled_disclosures_le (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (T : Tree n α)
    (hnr : T.NorepeatFrom ∅) (w : BlockParameters.OracleWorld n k) :
    ((enhance levels ρ T State.empty).disclosures w).length ≤ n := by
  obtain ⟨tr, _, _⟩ := compiled_load_trace (levels := levels) hρ₀ hρ₁ T hnr w
  simpa using tr.length_le_card

theorem Certified.rewards_eq_loadTrace {phase : Phase n} {s : State n} {P : Program n k α}
    (h : Certified levels ρ phase s P) (w : BlockParameters.OracleWorld n k) (ω : ℝ) :
    P.rewards (Label.disclosureWeight levels ω) w = (h.timeline w).toLoadTrace.totalWeight ω ∧
      P.rewards (Label.ordinaryWeight levels ω) w = (h.timeline w).toLoadTrace.ordinaryWeight ω := by
  rw [(h.timeline w).toLoadTrace_totalWeight, (h.timeline w).toLoadTrace_ordinaryWeight,
    P.rewards_disclosureWeight, P.rewards_ordinaryWeight]
  exact ⟨rfl, rfl⟩

theorem compiled_load_trace_with_weights (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (T : Tree n α)
    (hnr : T.NorepeatFrom ∅) (w : BlockParameters.OracleWorld n k) :
    let P := enhance levels ρ T State.empty
    let rs := P.disclosures w
    ∃ tr : Disclosure.Load.Trace (Vertex n) rs.length,
      tr.Rule ρ ∧ (∀ i, tr.source i = (rs.get i).source ∧ tr.extra i = (rs.get i).extra ∧
        ∀ v, tr.load ρ i.val v = (rs.get i).state.load v) ∧
      ∀ ω, P.rewards (Label.disclosureWeight levels ω) w = tr.totalWeight ω ∧
        P.rewards (Label.ordinaryWeight levels ω) w = tr.ordinaryWeight ω := by
  let cert := certified_enhance_empty levels hρ₀ hρ₁ T hnr
  let h := cert.timeline w
  exact ⟨h.toLoadTrace, h.toLoadTrace_rule (fun _ => rfl),
    fun i => ⟨h.toLoadTrace_source i, rfl, h.toLoadTrace_load_of_index (fun _ => rfl) i⟩,
    cert.rewards_eq_loadTrace w⟩

theorem compiled_reveal_rewards_le {L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L) (hω : L * ρ ≤ 1)
    (T : Tree n α) (hnr : T.NorepeatFrom ∅) (w : BlockParameters.OracleWorld n k) :
    let price := fun v : Vertex n => Disclosure.Load.weight (L * ρ) (levels v).val
    let P := enhance levels ρ T State.empty
    P.rewards (revealReward fun v _ => price v) w ≤
      2 * P.rewards (revealReward fun v extra => if extra then 0 else price v) w := by
  have hr : ρ ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) hρ.le]
  let cert := certified_enhance_empty levels hρ.le hr T hnr
  change (enhance levels ρ T State.empty).rewards (Label.disclosureWeight levels (L * ρ)) w ≤
      2 * (enhance levels ρ T State.empty).rewards (Label.ordinaryWeight levels (L * ρ)) w
  rw [(cert.rewards_eq_loadTrace w _).1, (cert.rewards_eq_loadTrace w _).2]
  exact (cert.timeline w).toLoadTrace.totalWeight_le_two_ordinary hρ hL hω
    ((cert.timeline w).toLoadTrace_rule fun _ => rfl)

/-- Every actual oracle world obeys the doubling bound on weighted disclosures. -/
theorem compiled_disclosureWeight_le_two_ordinaryWeight {ω L : ℝ}
    (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) (hL : 2 ≤ L) (hρω : ρ / ω = 1 / L)
    (T : Tree n α) (hnr : T.NorepeatFrom ∅) (w : BlockParameters.OracleWorld n k) :
    let P := enhance levels ρ T State.empty
    P.rewards (Label.disclosureWeight levels ω) w ≤ 2 * P.rewards (Label.ordinaryWeight levels ω) w := by
  have hL₀ : 0 < L := by linarith
  have he : ω = L * ρ := by
    simpa only [one_mul, mul_comm ρ L] using ((div_eq_div_iff hω₀.ne' hL₀.ne').mp hρω).symm
  have hp : 0 < L * ρ := he ▸ hω₀
  have hρ : 0 < ρ := pos_of_mul_pos_right hp hL₀.le
  rw [he]
  exact compiled_reveal_rewards_le hρ hL (he ▸ hω₁) T hnr w

end
end GreedyMIS.Oracle
