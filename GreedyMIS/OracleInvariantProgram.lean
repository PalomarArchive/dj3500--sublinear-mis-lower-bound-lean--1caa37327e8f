module

public import GreedyMIS.OracleInvariantPath
public import GreedyMIS.RepeatFree
import Mathlib.Tactic

@[expose] public section

open scoped Classical

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {α : Type*} {levels : Vertex n → Level k} {ρ : ℝ} {s : State n}

namespace State

structure Silent (s t : State n) : Prop where
  preserves : s.Preserves t
  load : t.load = s.load
  known_of_load : ∀ {v b}, t.known v = some b → t.load v ≠ 0 → s.known v = some b

theorem Silent.refl (s : State n) : s.Silent s := ⟨Preserves.refl _, rfl, fun h _ => h⟩

theorem Silent.trans {t u : State n} (hst : s.Silent t) (htu : t.Silent u) : s.Silent u :=
  ⟨hst.preserves.trans htu.preserves, htu.load.trans hst.load,
    fun hk hv => hst.known_of_load (htu.known_of_load hk hv) (htu.load ▸ hv)⟩

theorem Preserves.hidden_before {t : State n} (h : s.Preserves t) {v : Vertex n}
    (hv : t.known v = none) : s.known v = none := by
  cases hk : s.known v with
  | none => rfl
  | some b =>
    have h' := h.known hk
    simp [hv] at h'

theorem Silent.quiescent {t : State n} (hst : s.Silent t) (hs : Valid levels s)
    (hq : s.Quiescent) : t.Quiescent := by
  rintro ⟨v, hv⟩
  obtain ⟨_, hk, hl⟩ := mem_overloaded.mp hv
  exact hq ⟨v, hs.mem_overloaded_of_hidden (hst.preserves.hidden_before hk) (hst.load ▸ hl)⟩

theorem Silent.boundedLoads {t : State n} (hst : s.Silent t) (hs : BoundedLoads ρ s) :
    BoundedLoads ρ t := by simpa only [BoundedLoads, hst.load] using hs

theorem silent_touch (s : State n) (v : Vertex n) : s.Silent (s.touch v) :=
  ⟨preserves_touch s v, touch_load s v, fun h _ => by simpa using h⟩

theorem silent_merge {x y : Vertex n} (ha : s.Attachable x y) (b : Bool) :
    s.Silent (s.merge x y b) := by
  refine ⟨preserves_merge s ha b, rfl, ?_⟩
  intro v r hk hl
  have hv : v ≠ x := fun h => hl (h.symm ▸ ha.load_zero)
  simpa only [merge, Function.update_of_ne hv] using hk

theorem silent_connect (s : State n) (x y : Vertex n) (i : ℕ) (b : Bool) :
    s.Silent (s.connect x y i b) := ⟨preserves_connect s x y i b, rfl, fun h _ => h⟩

theorem silent_queried (s : State n) (qs : Finset (Query n)) :
    s.Silent {s with queried := qs} := ⟨preserves_queried s qs, rfl, fun h _ => h⟩

structure Passive (s t : State n) : Prop where
  aliases : t.aliases = s.aliases
  known : t.known = s.known
  incoming : t.incoming = s.incoming
  queried : t.queried = s.queried
  valid : ∀ {k' : ℕ} (levels : Vertex n → Level k'), s.Valid levels → t.Valid levels

theorem Passive.refl (s : State n) : s.Passive s := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem Passive.trans {t u : State n} (hst : s.Passive t) (htu : t.Passive u) :
    s.Passive u :=
  ⟨htu.aliases.trans hst.aliases, htu.known.trans hst.known, htu.incoming.trans hst.incoming,
    htu.queried.trans hst.queried, fun levels h => htu.valid levels (hst.valid levels h)⟩

theorem passive_touch (s : State n) (x : Vertex n) : s.Passive (s.touch x) := by
  refine ⟨touch_aliases s x, touch_known s x, touch_incoming s x, ?_, fun _ h => h.touch x⟩
  unfold State.touch
  split <;> rfl

structure SameKinematics (s t : State n) : Prop where
  aliases : t.aliases = s.aliases
  touched : t.touched = s.touched
  stamp : t.stamp = s.stamp
  clock : t.clock = s.clock
  incoming : t.incoming = s.incoming
  queried : t.queried = s.queried

theorem SameKinematics.refl (s : State n) : s.SameKinematics s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameKinematics.trans {t u : State n} (hst : s.SameKinematics t)
    (htu : t.SameKinematics u) : s.SameKinematics u :=
  ⟨htu.aliases.trans hst.aliases, htu.touched.trans hst.touched, htu.stamp.trans hst.stamp,
    htu.clock.trans hst.clock, htu.incoming.trans hst.incoming, htu.queried.trans hst.queried⟩

theorem sameKinematics_disclose (s : State n) (x : Vertex n) (ρ : ℝ) (b : Bool) :
    s.SameKinematics (s.disclose x ρ b) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def LevelOneKnownOn (levels : Vertex n → Level k) (V : Finset (Vertex n)) (s : State n) : Prop :=
  ∀ v ∈ V, (levels v).val = 1 → (s.known (s.aliases.rep v)).isSome

theorem LevelOneKnownOn.lift {V : Finset (Vertex n)} {t : State n}
    (h : LevelOneKnownOn levels V s) (hkeep : s.Preserves t)
    (halias : ∀ v ∈ V, t.aliases.rep v = s.aliases.rep v) : LevelOneKnownOn levels V t := by
  intro v hv hl
  rw [halias v hv]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h v hv hl)
  exact Option.isSome_iff_exists.mpr ⟨b, hkeep.known hb⟩

theorem LevelOneKnownOn.empty (levels : Vertex n → Level k) :
    LevelOneKnownOn levels State.empty.touched State.empty := by
  simp [LevelOneKnownOn, State.empty]

end State

theorem freshChild_eq_none (s : State n) (e : Query n) :
    freshChild s e = none ↔ e.left ∈ s.touched ∧ e.right ∈ s.touched := by
  unfold freshChild
  by_cases hr : e.right ∈ s.touched <;> by_cases hl : e.left ∈ s.touched <;> simp [hr, hl]

theorem freshChild_some {e : Query n} {x : Vertex n} (h : freshChild s e = some x) :
    (x = e.left ∨ x = e.right) ∧ x ∉ s.touched := by
  unfold freshChild at h
  split at h
  · rename_i hr
    cases Option.some.inj h
    exact ⟨Or.inr rfl, hr⟩
  · split at h
    · rename_i hl
      cases Option.some.inj h
      exact ⟨Or.inl rfl, hl⟩
    · contradiction

theorem other_eq {e : Query n} {x : Vertex n} (hx : x = e.left ∨ x = e.right) :
    (x = e.left ∧ other e x = e.right) ∨ (x = e.right ∧ other e x = e.left) := by
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl, by simp [other]⟩
  · exact Or.inr ⟨rfl, by simp [other, e.left_ne_right.symm]⟩

theorem other_ne {e : Query n} {x : Vertex n} (hx : x = e.left ∨ x = e.right) :
    x ≠ other e x := by
  rcases other_eq hx with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · rw [he]; exact e.left_ne_right
  · rw [he]; exact e.left_ne_right.symm

theorem valid_materialize (hs : s.Valid levels) (e : Query n) :
    (materialize s e).Valid levels := by
  unfold materialize
  split
  · exact (hs.touch _).touch _
  · exact hs

theorem silent_materialize (s : State n) (e : Query n) : s.Silent (materialize s e) := by
  unfold materialize
  split
  · exact (State.silent_touch _ _).trans (State.silent_touch _ _)
  · exact State.Silent.refl _

theorem passive_materialize (s : State n) (e : Query n) : s.Passive (materialize s e) := by
  unfold materialize
  split
  · exact (State.passive_touch _ _).trans (State.passive_touch _ _)
  · exact State.Passive.refl _

@[simp] theorem materialize_aliases (s : State n) (e : Query n) :
    (materialize s e).aliases = s.aliases := by
  unfold materialize
  split <;> simp

theorem materialize_attachable (hs : s.Valid levels) {e : Query n} {x : Vertex n}
    (hf : freshChild s e = some x) : (materialize s e).Attachable x (other e x) := by
  obtain ⟨hx, hxt⟩ := freshChild_some hf
  have hn := other_ne hx
  simp only [materialize, hf]
  exact (hs.touch _).touch_attachable (by simp [State.mem_touch, hn, hxt]) (by simp)

theorem materialize_endpoints (s : State n) (e : Query n) :
    e.left ∈ (materialize s e).touched ∧ e.right ∈ (materialize s e).touched := by
  cases hf : freshChild s e with
  | none => simpa [materialize, hf] using (freshChild_eq_none s e).mp hf
  | some x =>
    rcases other_eq (freshChild_some hf).1 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
      simp [materialize, hf, he]

theorem materialize_touched_subset (s : State n) (e : Query n) :
    (materialize s e).touched ⊆ insert e.left (insert e.right s.touched) := by
  cases hf : freshChild s e with
  | none => exact fun v hv => by simpa [materialize, hf] using
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simpa [materialize, hf] using hv)) :
        v ∈ insert e.left (insert e.right s.touched))
  | some x =>
    rcases other_eq (freshChild_some hf).1 with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · simp [materialize, hf, he, Finset.subset_iff, State.mem_touch, Finset.mem_insert]
    · simp [materialize, hf, he, Finset.subset_iff, State.mem_touch, Finset.mem_insert, or_left_comm]

/-- Local checks available at every actual scripted observation. -/
def Operation.Legal (levels : Vertex n → Level k) (s : State n) : Operation n → Prop
  | .done | .hit _ => s.Quiescent ∧ State.LevelOneKnownOn levels s.touched s
  | .keep e =>
      s.Quiescent ∧ State.LevelOneKnownOn levels s.touched s ∧
        e.left ∈ s.touched ∧ e.right ∈ s.touched
  | .product e fresh noisy =>
      s.Quiescent ∧ interaction (levels e.left) (levels e.right) ∧
        noisy = decide (levels e.left ≠ levels e.right) ∧
        e.left ∈ s.touched ∧ e.right ∈ s.touched ∧
        match fresh with
        | none =>
          (s.known (s.aliases.rep e.left)).isSome ∧ (s.known (s.aliases.rep e.right)).isSome
        | some x => (x = e.left ∨ x = e.right) ∧ s.Attachable x (other e x)
  | .reveal x extra =>
      x ∈ s.touched ∧ s.known x = none ∧ s.aliases.rep x = x ∧ s.Selects x extra

def Operation.advance (levels : Vertex n → Level k) (ρ : ℝ) (s : State n) :
    Operation n → Bool → State n
  | .hit e => fun b => if b then s else {s with queried := insert e s.queried}
  | .keep e => fun _ => {s with queried := insert e s.queried}
  | .reveal x _ => fun b => s.disclose x ρ b
  | .product e fresh noisy => fun b =>
      match fresh with
      | none => s
      | some x =>
        if noisy then s.connect x (other e x) (max (levels e.left).val (levels e.right).val) b
        else s.merge x (other e x) b
  | .done => fun _ => s

theorem Operation.advance_silent {op : Operation n} (h : op.Legal levels s)
    (hn : ∀ x extra, op ≠ .reveal x extra) (b : Bool) :
    s.Silent (op.advance levels ρ s b) := by
  cases op with
  | done => exact State.Silent.refl _
  | hit e =>
    cases b
    · exact State.silent_queried _ _
    · exact State.Silent.refl _
  | keep e => cases b <;> exact State.silent_queried _ _
  | reveal x extra => exact (hn x extra rfl).elim
  | product e fresh noisy =>
    cases fresh with
    | none => exact State.Silent.refl _
    | some x =>
      cases noisy
      · exact State.silent_merge h.2.2.2.2.2.2 b
      · exact State.silent_connect _ _ _ _ _

structure Label.Valid (levels : Vertex n → Level k) (ρ : ℝ) (l : Label n) : Prop where
  state : l.state.Valid levels
  load : State.BoundedLoads ρ l.state
  legal : l.operation.Legal levels l.state

abbrev Phase (n : ℕ) := Option (Query n × Option Bool)

def Operation.PhaseLegal (levels : Vertex n → Level k) (s : State n) (phase : Phase n) :
    Operation n → Prop
  | .done => phase = none
  | .hit e => phase = none ∧ e ∉ s.queried
  | .product e _ _ => phase = some (e, none)
  | .keep e => ∃ y, phase = some (e, y) ∧ (y.isSome ↔ interaction (levels e.left) (levels e.right))
  | .reveal _ _ => True

def Operation.nextPhase (phase : Phase n) : Operation n → Bool → Phase n
  | .done, _ | .keep _, _ => none
  | .hit e, b => if b then some (e, none) else none
  | .product e _ _, y => some (e, some y)
  | .reveal _ _, _ => phase

/-- A certificate follows the actual script branches, including the silent
materialization and the state and active pair after every branch. -/
inductive Certified (levels : Vertex n → Level k) (ρ : ℝ) :
    Phase n → State n → Program n k α → Prop
  | silent {phase s t P} (step : s.Silent t) (passive : s.Passive t)
      (rest : Certified levels ρ phase t P) :
      Certified levels ρ phase s P
  | finish {s out} (good : Label.Valid levels ρ ⟨s, .done⟩) :
      Certified levels ρ none s (.finish ⟨s, .done⟩ out)
  | inspect {phase s op next} (good : Label.Valid levels ρ ⟨s, op⟩)
      (legal : op.PhaseLegal levels s phase)
      (rest : ∀ b, Certified levels ρ (op.nextPhase phase b) (op.advance levels ρ s b) (next b)) :
      Certified levels ρ phase s (Oracle.inspect s op next)

theorem Certified.checks {phase : Phase n} {P : Program n k α} (h : Certified levels ρ phase s P)
    (E : BlockParameters.OracleWorld n k → Prop) :
    P.checks (fun l _ read => Label.Valid levels ρ l ∧ read = readOf l.operation) E := by
  induction h generalizing E with
  | silent _ _ _ ih => exact ih E
  | finish => trivial
  | inspect good _ rest ih =>
    exact ⟨⟨good, rfl⟩, fun b => ih b _⟩

theorem certified_flush (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (κ : State n → Program n k α)
    (fuel : ℕ) (hs : s.Valid levels) (hb : State.BoundedLoads ρ s) (hf : s.hiddenSet.card ≤ fuel)
    {phase : Phase n}
    (hκ : ∀ t, t.Valid levels → State.BoundedLoads ρ t → t.Quiescent →
      s.Preserves t → s.SameKinematics t → Certified levels ρ phase t (κ t)) :
    Certified levels ρ phase s (flush ρ κ fuel s) := by
  induction fuel generalizing s with
  | zero =>
    exact hκ s hs hb (State.quiescent_of_hiddenSet_le_zero hf) (State.Preserves.refl _)
      (State.SameKinematics.refl _)
  | succ fuel ih =>
    rw [flush]
    split
    · rename_i ho
      let x := s.firstOverloaded ho
      obtain ⟨ht, hx, _⟩ := State.mem_overloaded.mp (s.firstOverloaded_mem ho)
      have hsel : s.Selects x true := State.Selects.firstOverloaded ho
      refine Certified.inspect ⟨hs, hb, ht, hx, hs.hidden_rep hx, hsel⟩ trivial ?_
      intro b
      exact ih (hs.disclose ht hx ρ b) (hb.disclose hs hρ₀ hρ₁ hx hsel b)
        (by
          change (s.disclose x ρ b).hiddenSet.card ≤ fuel
          have hc : (s.disclose x ρ b).hiddenSet.card + 1 = s.hiddenSet.card :=
            s.disclose_hiddenSet_card hx ρ b
          omega)
        (fun t ht hb hq hp hk => hκ t ht hb hq
          ((s.preserves_disclose hx ρ b).trans hp) ((s.sameKinematics_disclose x ρ b).trans hk))
    · exact hκ s hs hb ‹_› (State.Preserves.refl _) (State.SameKinematics.refl _)

theorem certified_reveal (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (κ : State n → Program n k α)
    (hs : s.Valid levels) (hb : State.BoundedLoads ρ s) (hq : s.Quiescent)
    {phase : Phase n} {v : Vertex n} (hv : v ∈ s.touched)
    (hκ : ∀ t, t.Valid levels → State.BoundedLoads ρ t → t.Quiescent →
      s.Preserves t → s.SameKinematics t →
      (t.known (t.aliases.rep v)).isSome → Certified levels ρ phase t (κ t)) :
    Certified levels ρ phase s (reveal ρ κ s v) := by
  let x := s.aliases.rep v
  have hxt := hs.rep_touched v hv
  change Certified levels ρ phase s
    (if (s.known x).isSome then κ s
      else inspect s (.reveal x false) (fun b => flush ρ κ n (s.disclose x ρ b)))
  by_cases hx : s.known x = none
  · simp only [hx, Option.isSome_none, Bool.false_eq_true, ite_false]
    have hsel : s.Selects x false := hq
    refine Certified.inspect ⟨hs, hb, hxt, hx, hs.rep_idem v, hsel⟩ trivial ?_
    intro b
    exact certified_flush hρ₀ hρ₁ κ n (hs.disclose hxt hx ρ b) (hb.disclose hs hρ₀ hρ₁ hx hsel b)
      (State.hiddenSet_card_le _) (fun t htt hbt hqt hp hk => by
        have hknown : t.known x = some b :=
          hp.known (show (s.disclose x ρ b).known x = some b from Function.update_self ..)
        have hcomp := (s.sameKinematics_disclose x ρ b).trans hk
        apply hκ t htt hbt hqt ((s.preserves_disclose hx ρ b).trans hp) hcomp
        rw [hcomp.aliases]
        exact Option.isSome_iff_exists.mpr ⟨b, hknown⟩)
  · have hsome : (s.known x).isSome := Option.isSome_iff_ne_none.mpr hx
    simpa only [hsome, ite_true] using
      hκ s hs hb hq (State.Preserves.refl _) (State.SameKinematics.refl _) hsome

theorem Operation.valid_product_advance (hs : s.Valid levels) {e : Query n}
    {fresh : Option (Vertex n)} {noisy : Bool}
    (h : (Operation.product e fresh noisy).Legal levels s) (b : Bool) :
    ((Operation.product e fresh noisy).advance levels ρ s b).Valid levels := by
  cases fresh with
  | none => exact hs
  | some x =>
    obtain ⟨_, hi, hn, _, _, hx, ha⟩ := h
    rcases other_eq hx with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · cases noisy
      · have hl := not_ne_iff.mp (of_decide_eq_false hn.symm)
        exact hs.merge ha (by rw [he]; exact hl) b
      · have hl : positiveNeighbor (levels e.left) (levels e.right) :=
          ⟨hi.1, hi.2.1, hi.2.2.resolve_left (of_decide_eq_true hn.symm)⟩
        have hr : positiveNeighbor (levels e.left) (levels (other e e.left)) := by rwa [he]
        simpa [Operation.advance, he] using (hs.connect ha hr b)
    · cases noisy
      · have hl := not_ne_iff.mp (of_decide_eq_false hn.symm)
        exact hs.merge ha (by rw [he]; exact hl.symm) b
      · have hl : positiveNeighbor (levels e.right) (levels e.left) :=
          ⟨hi.2.1, hi.1, (hi.2.2.resolve_left (of_decide_eq_true hn.symm)).symm⟩
        have hr : positiveNeighbor (levels e.right) (levels (other e e.right)) := by rwa [he]
        simpa [Operation.advance, he, max_comm] using (hs.connect ha hr b)

theorem Operation.product_advance_touched (e : Query n) (fresh : Option (Vertex n))
    (noisy b : Bool) : ((Operation.product e fresh noisy).advance levels ρ s b).touched = s.touched := by
  cases fresh <;> cases noisy <;> rfl

theorem Operation.product_advance_queried (e : Query n) (fresh : Option (Vertex n))
    (noisy b : Bool) : ((Operation.product e fresh noisy).advance levels ρ s b).queried = s.queried := by
  cases fresh <;> cases noisy <;> rfl

theorem Operation.product_advance_rep (e : Query n) {fresh : Option (Vertex n)}
    (noisy b : Bool) {v : Vertex n} (hv : fresh ≠ some v) :
    ((Operation.product e fresh noisy).advance levels ρ s b).aliases.rep v = s.aliases.rep v := by
  cases fresh with
  | none => rfl
  | some x =>
    have hne : v ≠ x := fun h => hv (congrArg some h.symm)
    cases noisy
    · exact Function.update_of_ne hne ..
    · rfl

theorem certified_observeProduct (s : State n) (e : Query n) (fresh : Option (Vertex n))
    (κ : State n → Program n k α) (hs : s.Valid levels)
    (hb : State.BoundedLoads ρ s) (hq : s.Quiescent)
    (ht : e.left ∈ s.touched ∧ e.right ∈ s.touched)
    (hf : ∀ x, fresh = some x → (x = e.left ∨ x = e.right) ∧ s.Attachable x (other e x))
    (ho : fresh = none → interaction (levels e.left) (levels e.right) →
      (s.known (s.aliases.rep e.left)).isSome ∧ (s.known (s.aliases.rep e.right)).isSome)
    (hκ : ∀ t y, (y.isSome ↔ interaction (levels e.left) (levels e.right)) →
      t.Valid levels → s.Silent t → t.touched = s.touched → t.queried = s.queried →
      (∀ v, fresh ≠ some v → t.aliases.rep v = s.aliases.rep v) →
      Certified levels ρ (some (e, y)) t (κ t)) :
    Certified levels ρ (some (e, none)) s (observeProduct levels e fresh κ s) := by
  unfold observeProduct
  dsimp only
  split
  · rename_i hi
    let op := Operation.product e fresh (decide (levels e.left ≠ levels e.right))
    have hlegal : op.Legal levels s := by
      refine ⟨hq, hi, rfl, ht.1, ht.2, ?_⟩
      cases h : fresh with
      | none => exact ho h hi
      | some x => exact hf x h
    refine Certified.inspect ⟨hs, hb, hlegal⟩ rfl ?_
    intro b
    change Certified levels ρ (some (e, some b)) (op.advance levels ρ s b) (κ (op.advance levels ρ s b))
    have hnr (x : Vertex n) (extra : Bool) : op ≠ .reveal x extra := by
      intro he
      dsimp only [op] at he
      cases he
    apply hκ _ (some b) (by simp [hi]) (Operation.valid_product_advance hs hlegal b)
      (Operation.advance_silent hlegal hnr b)
      (Operation.product_advance_touched _ _ _ _)
      (Operation.product_advance_queried _ _ _ _)
    exact fun _ h => Operation.product_advance_rep _ _ _ h
  · rename_i hi
    exact hκ s none (by simp [hi]) hs (State.Silent.refl _) rfl rfl (fun _ _ => rfl)

theorem certified_reveal_one (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (κ : State n → Program n k α)
    (hs : s.Valid levels) (hb : State.BoundedLoads ρ s) (hq : s.Quiescent)
    (base : State n) {phase : Phase n} {v : Vertex n} (hv : v ∈ s.touched)
    (hold : State.LevelOneKnownOn levels base.touched s)
    (hκ : ∀ t, t.Valid levels → State.BoundedLoads ρ t → t.Quiescent →
      s.Preserves t → s.SameKinematics t →
      ((levels v).val = 1 → (t.known (t.aliases.rep v)).isSome) →
        Certified levels ρ phase t (κ t)) :
    Certified levels ρ phase s
      (if v ∉ base.touched ∧ (levels v).val = 1 then reveal ρ κ s v else κ s) := by
  split
  · exact certified_reveal hρ₀ hρ₁ κ hs hb hq hv
      (fun t ht hb hq hp hk hknown => hκ t ht hb hq hp hk (fun _ => hknown))
  · rename_i hn
    exact hκ s hs hb hq (State.Preserves.refl _) (State.SameKinematics.refl _) (fun hl =>
      hold v (by by_contra ht; exact hn ⟨ht, hl⟩) hl)

theorem certified_afterHit (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (e : Query n)
    (κ : Bool → State n → Program n k α) (hs : s.Valid levels) (hb : State.BoundedLoads ρ s)
    (hq : s.Quiescent) (hknown : State.LevelOneKnownOn levels s.touched s)
    (hκ : ∀ b t, t.queried = insert e s.queried →
      t.Valid levels → State.BoundedLoads ρ t → t.Quiescent →
      State.LevelOneKnownOn levels t.touched t → Certified levels ρ none t (κ b t)) :
    Certified levels ρ (some (e, none)) s (afterHit levels ρ e κ s) := by
  let finish (t : State n) := inspect t (.keep e) fun b => κ b {t with queried := insert e t.queried}
  let beforeRight (t : State n) :=
    if e.right ∉ s.touched ∧ (levels e.right).val = 1 then reveal ρ finish t e.right else finish t
  let beforeKeep (t : State n) :=
    if e.left ∉ s.touched ∧ (levels e.left).val = 1 then reveal ρ beforeRight t e.left else beforeRight t
  let product (t : State n) := observeProduct levels e (freshChild s e) beforeKeep (materialize t e)
  have hbefore : ∀ t y, (y.isSome ↔ interaction (levels e.left) (levels e.right)) →
      t.Valid levels → State.BoundedLoads ρ t → t.Quiescent → t.queried = s.queried →
      e.left ∈ t.touched ∧ e.right ∈ t.touched →
      t.touched ⊆ insert e.left (insert e.right s.touched) →
      State.LevelOneKnownOn levels s.touched t → Certified levels ρ (some (e, y)) t (beforeKeep t) := by
    intro t y hy hvt hbt hqt hquery het hdom hold
    dsimp only [beforeKeep]
    apply certified_reveal_one hρ₀ hρ₁ beforeRight hvt hbt hqt s het.1 hold
    intro u hvu hbu hqu hptu hktu hleft
    have holdu := hold.lift hptu (fun _ _ => by rw [hktu.aliases])
    dsimp only [beforeRight]
    apply certified_reveal_one hρ₀ hρ₁ finish hvu hbu hqu s (hptu.touched het.2) holdu
    intro v hvv hbv hqv hpuv hkuv hright
    have he := hptu.trans hpuv
    have hkv := hktu.trans hkuv
    have holdv := holdu.lift hpuv (fun _ _ => by rw [hkuv.aliases])
    have hlevel : State.LevelOneKnownOn levels v.touched v := by
      intro a ha hl
      rw [hkv.touched] at ha
      rcases Finset.mem_insert.mp (hdom ha) with rfl | ha
      · rw [hkuv.aliases]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hleft hl)
        exact Option.isSome_iff_exists.mpr ⟨b, hpuv.known hb⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hright hl
        · exact holdv a ha hl
    refine Certified.inspect ⟨hvv, hbv, hqv, hlevel, he.touched het.1, he.touched het.2⟩
      ⟨y, rfl, hy⟩ ?_
    intro b
    exact hκ b _ (congrArg (insert e) (hkv.queried.trans hquery)) (hvv.queried _) hbv hqv hlevel
  have hproduct : ∀ t, t.Valid levels → State.BoundedLoads ρ t → t.Quiescent →
      t.touched = s.touched → t.queried = s.queried → State.LevelOneKnownOn levels s.touched t →
      (freshChild s e = none → interaction (levels e.left) (levels e.right) →
        (t.known (t.aliases.rep e.left)).isSome ∧ (t.known (t.aliases.rep e.right)).isSome) →
      Certified levels ρ (some (e, none)) t (product t) := by
    intro t hvt hbt hqt hsame hquery hold ho
    have hfresh : freshChild t e = freshChild s e := by simp [freshChild, hsame]
    have hsilent := silent_materialize t e
    have hvmat := valid_materialize hvt e
    apply Certified.silent hsilent (passive_materialize t e)
    dsimp only [product]
    apply certified_observeProduct _ _ _ _ hvmat (hsilent.boundedLoads hbt)
      (hsilent.quiescent hvt hqt) (materialize_endpoints t e)
    · intro x hx
      have h := hfresh.trans hx
      exact ⟨(freshChild_some hx).1, materialize_attachable hvt h⟩
    · intro hf hi
      simpa [materialize, hfresh, hf] using ho hf hi
    · intro u y hy hvu hstep htouched hquery' halias
      have hkeep := hsilent.trans hstep
      refine hbefore u y hy hvu (hkeep.boundedLoads hbt) (hkeep.quiescent hvt hqt)
        (hquery'.trans ((passive_materialize t e).queried.trans hquery)) ?_ ?_ ?_
      · rw [htouched]
        exact materialize_endpoints t e
      · rw [htouched, ← hsame]
        exact materialize_touched_subset t e
      · apply hold.lift hkeep.preserves
        intro v hv
        rw [halias v (fun he => (freshChild_some he).2 hv), materialize_aliases]
  change Certified levels ρ (some (e, none)) s
    (if (freshChild s e).isNone ∧ interaction (levels e.left) (levels e.right) then
      reveal ρ (fun t => reveal ρ product t e.right) s e.left else product s)
  split
  · rename_i h
    have hf := Option.isNone_iff_eq_none.mp h.1
    have he := (freshChild_eq_none s e).mp hf
    apply certified_reveal hρ₀ hρ₁ _ hs hb hq he.1
    intro t hvt hbt hqt hst hkt hleft
    apply certified_reveal hρ₀ hρ₁ _ hvt hbt hqt (hst.touched he.2)
    intro u hvu hbu hqu htu hku hright
    have hsk := hkt.trans hku
    apply hproduct u hvu hbu hqu hsk.touched hsk.queried
      (hknown.lift (hst.trans htu) (fun _ _ => by rw [hsk.aliases]))
    intro _ _
    refine ⟨?_, hright⟩
    rw [hku.aliases]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hleft
    exact Option.isSome_iff_exists.mpr ⟨b, htu.known hb⟩
  · rename_i h
    exact hproduct s hs hb hq rfl rfl hknown (fun hf hi => (h ⟨by simp [hf], hi⟩).elim)

theorem certified_enhance (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (T : Tree n α)
    (hs : s.Valid levels) (hb : State.BoundedLoads ρ s) (hq : s.Quiescent)
    (hknown : State.LevelOneKnownOn levels s.touched s) (hnr : T.NorepeatFrom s.queried) :
    Certified levels ρ none s (enhance levels ρ T s) := by
  induction T generalizing s with
  | stop out => exact Certified.finish ⟨hs, hb, hq, hknown⟩
  | ask e next ih =>
    rw [enhance]
    refine Certified.inspect ⟨hs, hb, hq, hknown⟩ ⟨rfl, hnr.1⟩ ?_
    intro b
    cases b
    · exact ih false (hs.queried _) hb hq hknown (hnr.2 false)
    · exact certified_afterHit hρ₀ hρ₁ e _ hs hb hq hknown
        (fun b _ hquery ht hb hq hk => ih b ht hb hq hk (hquery ▸ hnr.2 b))

theorem certified_enhance_empty (levels : Vertex n → Level k) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (T : Tree n α) (hnr : T.NorepeatFrom ∅) :
    Certified levels ρ none State.empty (enhance levels ρ T State.empty) :=
  certified_enhance hρ₀ hρ₁ T (State.Valid.empty _) (State.BoundedLoads.empty _)
    State.quiescent_empty (State.LevelOneKnownOn.empty _) hnr

end
end GreedyMIS.Oracle
