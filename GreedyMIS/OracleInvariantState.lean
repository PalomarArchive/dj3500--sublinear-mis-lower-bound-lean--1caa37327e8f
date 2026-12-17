module

public import GreedyMIS.OracleMachine
import Mathlib.Tactic

@[expose] public section

open scoped Classical

namespace GreedyMIS.Oracle

noncomputable section

namespace State

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

/-- Local data certified for every noisy incoming link. -/
structure EdgeValid (levels : Vertex n → Level k) (s : State n)
    (x : Vertex n) (l : Link (Vertex n)) : Prop where
  child_touched : x ∈ s.touched
  parent_touched : l.parent ∈ s.touched
  child_rep : s.aliases.rep x = x
  parent_rep : s.aliases.rep l.parent = l.parent
  rank_lt : s.stamp l.parent < s.stamp x
  child_positive : 0 < (levels x).val
  parent_positive : 0 < (levels l.parent).val
  adjacent : adjacentLevels (levels x) (levels l.parent)
  level_eq : l.level = max (levels x).val (levels l.parent).val

/-- Structural invariants of the sign coordinates and the incoming forest. -/
structure Valid (levels : Vertex n → Level k) (s : State n) : Prop where
  clock_eq : s.clock = s.touched.card
  stamp_pos : ∀ v ∈ s.touched, 0 < s.stamp v
  stamp_le_clock : ∀ v ∈ s.touched, s.stamp v ≤ s.clock
  stamp_injective : ∀ {u v}, u ∈ s.touched → v ∈ s.touched → s.stamp u = s.stamp v → u = v
  untouched : ∀ v ∉ s.touched,
    s.aliases.rep v = v ∧ s.aliases.offset v = true ∧ s.stamp v = 0 ∧
      s.known v = none ∧ s.load v = 0
  rep_idem : ∀ v, s.aliases.rep (s.aliases.rep v) = s.aliases.rep v
  rep_touched : ∀ v ∈ s.touched, s.aliases.rep v ∈ s.touched
  rep_level : ∀ v, levels (s.aliases.rep v) = levels v
  offset_true : ∀ v, s.aliases.rep v = v → s.aliases.offset v = true
  ghost_known : ∀ v, s.aliases.rep v ≠ v → s.known v = some true
  edge : ∀ {v l}, s.incoming v = some l → EdgeValid levels s v l

def Isolated (s : State n) (x : Vertex n) : Prop :=
  s.parent x = none ∧ ∀ v, s.parent v ≠ some x

/-- Preconditions supplied by the two consecutive touches of a fresh endpoint. -/
structure Attachable (s : State n) (x y : Vertex n) : Prop where
  ne : x ≠ y
  fresh : s.aliases.Fresh x
  isolated : s.Isolated x
  hidden : s.known x = none
  load_zero : s.load x = 0
  child_touched : x ∈ s.touched
  other_touched : y ∈ s.touched
  rank_lt : s.stamp (s.aliases.rep y) < s.stamp x

/-- Permanence of observations and of assigned ranks. -/
structure Preserves (s t : State n) : Prop where
  touched : s.touched ⊆ t.touched
  stamp : ∀ v ∈ s.touched, t.stamp v = s.stamp v
  known : ∀ {v b}, s.known v = some b → t.known v = some b

theorem Preserves.refl (s : State n) : s.Preserves s := ⟨le_rfl, fun _ _ => rfl, id⟩

theorem Preserves.trans {t u : State n} (hst : s.Preserves t) (htu : t.Preserves u) :
    s.Preserves u :=
  ⟨hst.touched.trans htu.touched, fun v hv => (htu.stamp v (hst.touched hv)).trans (hst.stamp v hv),
    fun h => htu.known (hst.known h)⟩

theorem Valid.empty (levels : Vertex n → Level k) : Valid levels State.empty where
  clock_eq := rfl
  stamp_pos := by simp [State.empty]
  stamp_le_clock := by simp [State.empty]
  stamp_injective := by simp [State.empty]
  untouched := by simp [State.empty, SignAliases.identity]
  rep_idem := fun _ => rfl
  rep_touched := fun _ h => h
  rep_level := fun _ => rfl
  offset_true := fun _ _ => rfl
  ghost_known := by simp [State.empty, SignAliases.identity]
  edge := by simp [State.empty]

theorem Valid.stamp_le (hs : Valid levels s) (v : Vertex n) : s.stamp v ≤ n := by
  by_cases hv : v ∈ s.touched
  · have hc : s.touched.card ≤ n := by simpa using Finset.card_le_univ s.touched
    rw [← hs.clock_eq] at hc
    exact (hs.stamp_le_clock v hv).trans hc
  · rw [(hs.untouched v hv).2.2.1]
    exact Nat.zero_le n

theorem Valid.edge_of_parent (hs : Valid levels s) {v p : Vertex n}
    (h : s.parent v = some p) :
    ∃ l, s.incoming v = some l ∧ l.parent = p ∧ EdgeValid levels s v l := by
  cases he : s.incoming v with
  | none => simp [parent, he] at h
  | some l => exact ⟨l, rfl, Option.some.inj (by simpa only [parent, he, Option.map_some] using h),
      hs.edge he⟩

theorem Valid.parent_rank (hs : Valid levels s) {v p : Vertex n} (h : s.parent v = some p) :
    s.stamp p < s.stamp v := by
  obtain ⟨l, _, rfl, hl⟩ := hs.edge_of_parent h
  exact hl.rank_lt

theorem Valid.parent_touched (hs : Valid levels s) {v p : Vertex n} (h : s.parent v = some p) :
    p ∈ s.touched := by
  obtain ⟨l, _, rfl, hl⟩ := hs.edge_of_parent h
  exact hl.parent_touched

theorem Valid.child_touched (hs : Valid levels s) {v p : Vertex n} (h : s.parent v = some p) :
    v ∈ s.touched := by
  obtain ⟨l, _, _, hl⟩ := hs.edge_of_parent h
  exact hl.child_touched

theorem Valid.parent_adjacent (hs : Valid levels s) {v p : Vertex n} (h : s.parent v = some p) :
    adjacentLevels (levels v) (levels p) := by
  obtain ⟨l, _, rfl, hl⟩ := hs.edge_of_parent h
  exact hl.adjacent

theorem Valid.hidden_rep (hs : Valid levels s) {v : Vertex n} (h : s.known v = none) :
    s.aliases.rep v = v := by
  by_contra hn
  rw [hs.ghost_known v hn] at h
  contradiction

theorem Valid.untouched_fresh (hs : Valid levels s) {x : Vertex n} (hx : x ∉ s.touched) :
    s.aliases.Fresh x := by
  refine ⟨(hs.untouched x hx).1, (hs.untouched x hx).2.1, ?_⟩
  intro v hv hrep
  by_cases ht : v ∈ s.touched
  · exact hx (hrep ▸ hs.rep_touched v ht)
  · exact hv ((hs.untouched v ht).1.symm.trans hrep)

theorem Valid.untouched_isolated (hs : Valid levels s) {x : Vertex n} (hx : x ∉ s.touched) :
    s.Isolated x := by
  constructor
  · cases h : s.parent x with
    | none => rfl
    | some p => exact (hx (hs.child_touched h)).elim
  · exact fun _ h => hx (hs.parent_touched h)

theorem Valid.ghost_isolated (hs : Valid levels s) {x : Vertex n} (hx : s.aliases.rep x ≠ x) :
    s.Isolated x := by
  constructor
  · cases h : s.parent x with
    | none => rfl
    | some p =>
      obtain ⟨l, _, _, hl⟩ := hs.edge_of_parent h
      exact (hx hl.child_rep).elim
  · intro v h
    obtain ⟨l, _, rfl, hl⟩ := hs.edge_of_parent h
    exact hx hl.parent_rep

theorem Isolated.incoming_none {x : Vertex n} (h : s.Isolated x) : s.incoming x = none := by
  cases he : s.incoming x with
  | none => rfl
  | some l =>
    have hp := h.1
    simp [parent, he] at hp

theorem Isolated.edge_ne {x v : Vertex n} {l : Link (Vertex n)} (hx : s.Isolated x)
    (he : s.incoming v = some l) : v ≠ x ∧ l.parent ≠ x := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp [hx.incoming_none] at he
  · rintro rfl
    exact hx.2 v (by simp [parent, he])

@[simp] theorem touch_aliases (s : State n) (x : Vertex n) : (s.touch x).aliases = s.aliases := by
  unfold touch
  split <;> rfl

@[simp] theorem touch_incoming (s : State n) (x : Vertex n) : (s.touch x).incoming = s.incoming := by
  unfold touch
  split <;> rfl

@[simp] theorem touch_parent (s : State n) (x : Vertex n) : (s.touch x).parent = s.parent := by
  unfold touch
  split <;> rfl

@[simp] theorem touch_known (s : State n) (x : Vertex n) : (s.touch x).known = s.known := by
  unfold touch
  split <;> rfl

@[simp] theorem touch_load (s : State n) (x : Vertex n) : (s.touch x).load = s.load := by
  unfold touch
  split <;> rfl

@[simp] theorem mem_touch {x v : Vertex n} :
    v ∈ (s.touch x).touched ↔ v = x ∨ v ∈ s.touched := by
  by_cases hx : x ∈ s.touched
  · simp only [touch, ite_eq_left hx]
    exact ⟨Or.inr, fun h => h.elim (fun h => h.symm ▸ hx) id⟩
  · simp [touch, hx]

theorem touch_stamp_of_mem {x v : Vertex n} (hv : v ∈ s.touched) :
    (s.touch x).stamp v = s.stamp v := by
  by_cases hx : x ∈ s.touched
  · simp [touch, hx]
  · have hne : v ≠ x := fun h => hx (h ▸ hv)
    simp [touch, hx, Function.update_of_ne hne]

theorem touch_stamp_of_not_mem {x : Vertex n} (hx : x ∉ s.touched) :
    (s.touch x).stamp x = s.clock + 1 := by simp [touch, hx]

theorem preserves_touch (s : State n) (x : Vertex n) : s.Preserves (s.touch x) :=
  ⟨fun _ h => mem_touch.mpr (Or.inr h), fun _ h => touch_stamp_of_mem h,
    fun h => by simpa using h⟩

theorem Valid.touch (hs : Valid levels s) (x : Vertex n) : Valid levels (s.touch x) := by
  unfold State.touch
  split
  · exact hs
  rename_i hx
  refine ⟨?_, ?_, ?_, ?_, ?_, hs.rep_idem, ?_, hs.rep_level, hs.offset_true, hs.ghost_known, ?_⟩
  · simpa [Finset.card_insert_of_notMem hx] using hs.clock_eq
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · have hne : v ≠ x := fun h => hx (h ▸ hv)
      simpa [Function.update_of_ne hne] using hs.stamp_pos v hv
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · have hne : v ≠ x := fun h => hx (h ▸ hv)
      simpa [Function.update_of_ne hne] using (hs.stamp_le_clock v hv).trans (Nat.le_succ s.clock)
  · intro u v hu hv he
    change Function.update s.stamp x (s.clock + 1) u = Function.update s.stamp x (s.clock + 1) v at he
    by_cases hnu : u = x
    · subst u
      by_cases hnv : v = x
      · exact hnv.symm
      · have hv := (Finset.mem_insert.mp hv).resolve_left hnv
        rw [Function.update_self, Function.update_of_ne hnv] at he
        have h := hs.stamp_le_clock v hv
        omega
    · have hu := (Finset.mem_insert.mp hu).resolve_left hnu
      by_cases hnv : v = x
      · subst v
        rw [Function.update_self, Function.update_of_ne hnu] at he
        have h := hs.stamp_le_clock u hu
        omega
      have hv := (Finset.mem_insert.mp hv).resolve_left hnv
      exact hs.stamp_injective hu hv (by simpa [Function.update_of_ne hnu, Function.update_of_ne hnv]
        using he)
  · intro v hv
    have hn : v ≠ x := fun h => hv (h ▸ Finset.mem_insert_self _ _)
    have ht : v ∉ s.touched := fun h => hv (Finset.mem_insert_of_mem h)
    simpa [Function.update_of_ne hn] using hs.untouched v ht
  · intro v hv
    rcases Finset.mem_insert.mp hv with he | hv
    · subst v
      change s.aliases.rep x ∈ insert x s.touched
      rw [(hs.untouched x hx).1]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hs.rep_touched v hv)
  · intro v l he
    have he := hs.edge he
    have hv : v ≠ x := fun h => hx (h ▸ he.child_touched)
    have hp : l.parent ≠ x := fun h => hx (h ▸ he.parent_touched)
    refine ⟨Finset.mem_insert_of_mem he.child_touched, Finset.mem_insert_of_mem he.parent_touched,
      he.child_rep, he.parent_rep, ?_, he.child_positive, he.parent_positive, he.adjacent, he.level_eq⟩
    simpa [Function.update_of_ne hv, Function.update_of_ne hp] using he.rank_lt

theorem Valid.touch_attachable (hs : Valid levels s) {x y : Vertex n}
    (hx : x ∉ s.touched) (hy : y ∈ s.touched) : (s.touch x).Attachable x y := by
  have hrep := hs.rep_touched y hy
  refine ⟨fun h => hx (h.symm ▸ hy), ?_, ?_, ?_, ?_, mem_touch.mpr (Or.inl rfl),
    mem_touch.mpr (Or.inr hy), ?_⟩
  · simpa using hs.untouched_fresh hx
  · simpa [Isolated] using hs.untouched_isolated hx
  · simpa using (hs.untouched x hx).2.2.2.1
  · simpa using (hs.untouched x hx).2.2.2.2
  · rw [touch_aliases, touch_stamp_of_mem hrep, touch_stamp_of_not_mem hx]
    exact Nat.lt_succ_of_le (hs.stamp_le_clock _ hrep)

theorem Attachable.rep_ne {x y : Vertex n} (ha : s.Attachable x y) : s.aliases.rep y ≠ x :=
  ha.fresh.2.2 y ha.ne.symm

theorem preserves_merge (s : State n) {x y : Vertex n} (ha : s.Attachable x y) (b : Bool) :
    s.Preserves (s.merge x y b) := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_⟩
  intro v r hk
  have hne : v ≠ x := by rintro rfl; simp [ha.hidden] at hk
  simpa [merge, Function.update_of_ne hne] using hk

theorem Valid.merge (hs : Valid levels s) {x y : Vertex n} (ha : s.Attachable x y)
    (hl : levels x = levels y) (b : Bool) : Valid levels (s.merge x y b) := by
  have hrep : (s.merge x y b).aliases.rep x = s.aliases.rep y :=
    Function.update_self ..
  have hrep' {v : Vertex n} (hv : v ≠ x) :
      (s.merge x y b).aliases.rep v = s.aliases.rep v := Function.update_of_ne hv ..
  have hoff' {v : Vertex n} (hv : v ≠ x) :
      (s.merge x y b).aliases.offset v = s.aliases.offset v := Function.update_of_ne hv ..
  refine ⟨hs.clock_eq, hs.stamp_pos, hs.stamp_le_clock, hs.stamp_injective, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hne : v ≠ x := fun h => hv (h.symm ▸ ha.child_touched)
    obtain ⟨hr, ho, hc, hk, hload⟩ := hs.untouched v hv
    refine ⟨(hrep' hne).trans hr, (hoff' hne).trans ho, hc, ?_, hload⟩
    simp [State.merge, Function.update_of_ne hne, hk]
  · intro v
    by_cases hv : v = x
    · subst v
      rw [hrep, hrep' ha.rep_ne, hs.rep_idem]
    · rw [hrep' hv, hrep' (ha.fresh.2.2 v hv), hs.rep_idem]
  · intro v hv
    by_cases he : v = x
    · subst v
      rw [hrep]
      exact hs.rep_touched y ha.other_touched
    · rw [hrep' he]
      exact hs.rep_touched v hv
  · intro v
    by_cases hv : v = x
    · subst v
      rw [hrep, hs.rep_level, hl]
    · rw [hrep' hv, hs.rep_level]
  · intro v hv
    have hn : v ≠ x := by
      rintro rfl
      rw [hrep] at hv
      exact ha.rep_ne hv
    rw [hoff' hn]
    exact hs.offset_true v ((hrep' hn).symm.trans hv)
  · intro v hv
    by_cases he : v = x
    · subst v
      exact Function.update_self ..
    · rw [hrep' he] at hv
      exact (Function.update_of_ne he ..).trans (hs.ghost_known v hv)
  · intro v l he
    have h := hs.edge he
    obtain ⟨hv, hp⟩ := ha.isolated.edge_ne he
    exact ⟨h.child_touched, h.parent_touched, (hrep' hv).trans h.child_rep,
      (hrep' hp).trans h.parent_rep, h.rank_lt, h.child_positive, h.parent_positive,
      h.adjacent, h.level_eq⟩

theorem preserves_connect (s : State n) (x y : Vertex n) (i : ℕ) (b : Bool) :
    s.Preserves (s.connect x y i b) := ⟨le_rfl, fun _ _ => rfl, id⟩

theorem Valid.connect (hs : Valid levels s) {x y : Vertex n} (ha : s.Attachable x y)
    (hl : positiveNeighbor (levels x) (levels y)) (b : Bool) :
    Valid levels (s.connect x y (max (levels x).val (levels y).val) b) := by
  refine ⟨hs.clock_eq, hs.stamp_pos, hs.stamp_le_clock, hs.stamp_injective, hs.untouched,
    hs.rep_idem, hs.rep_touched, hs.rep_level, hs.offset_true, hs.ghost_known, ?_⟩
  intro v l he
  change Function.update s.incoming x (some ⟨s.aliases.rep y, signMul b (s.aliases.offset y),
    max (levels x).val (levels y).val⟩) v = some l at he
  by_cases hv : v = x
  · subst v
    rw [Function.update_self] at he
    cases Option.some.inj he
    exact ⟨ha.child_touched, hs.rep_touched y ha.other_touched, ha.fresh.1, hs.rep_idem y,
      ha.rank_lt, hl.1, by simpa only [hs.rep_level] using hl.2.1,
      by simpa only [hs.rep_level] using hl.2.2, by rw [hs.rep_level]⟩
  · rw [Function.update_of_ne hv] at he
    cases hs.edge he
    constructor <;> assumption

theorem preserves_queried (s : State n) (qs : Finset (Query n)) :
    s.Preserves {s with queried := qs} := ⟨le_rfl, fun _ _ => rfl, id⟩

theorem Valid.queried (hs : Valid levels s) (qs : Finset (Query n)) :
    Valid levels {s with queried := qs} := by
  refine ⟨hs.clock_eq, hs.stamp_pos, hs.stamp_le_clock, hs.stamp_injective, hs.untouched, hs.rep_idem,
    hs.rep_touched, hs.rep_level, hs.offset_true, hs.ghost_known, ?_⟩
  intro v l he
  cases hs.edge he
  constructor <;> assumption

theorem Valid.ancestor_mem (hs : Valid levels s) {fuel : ℕ} {x v : Vertex n}
    (hv : v ∈ s.ancestors fuel x) :
    v ∈ s.touched ∧ s.known v = none ∧ s.stamp v < s.stamp x := by
  induction fuel generalizing x with
  | zero => simp [ancestors] at hv
  | succ fuel ih =>
    cases hp : s.parent x with
    | none => simp [ancestors, hp] at hv
    | some p =>
      cases hk : s.known p with
      | some b => simp [ancestors, hp, hk] at hv
      | none =>
        simp only [ancestors, hp, hk, Option.isSome_none, Bool.false_eq_true, ite_false,
          List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨hs.parent_touched hp, hk, hs.parent_rank hp⟩
        · obtain ⟨ht, hh, hr⟩ := ih hv
          exact ⟨ht, hh, hr.trans (hs.parent_rank hp)⟩

theorem ancestorCharge_eq_zero {x v : Vertex n} (ρ : ℝ) (hv : v ∉ s.ancestors n x) :
    s.ancestorCharge x ρ v = 0 := by
  unfold ancestorCharge
  apply Finset.sum_eq_zero
  intro i _
  have hne : (s.ancestors n x).get i ≠ v := fun he => hv (he ▸ List.get_mem _ i)
  exact ite_eq_right hne

theorem Valid.ancestorCharge_known (hs : Valid levels s) {x v : Vertex n} (ρ : ℝ)
    {b : Bool} (hv : s.known v = some b) : s.ancestorCharge x ρ v = 0 :=
  ancestorCharge_eq_zero ρ fun h => by
    have h' := (hs.ancestor_mem h).2.1
    simp [hv] at h'

theorem Valid.ancestorCharge_self (hs : Valid levels s) (x : Vertex n) (ρ : ℝ) :
    s.ancestorCharge x ρ x = 0 :=
  ancestorCharge_eq_zero ρ fun h => (Nat.lt_irrefl _) (hs.ancestor_mem h).2.2

theorem preserves_disclose (s : State n) {x : Vertex n} (hx : s.known x = none) (ρ : ℝ) (b : Bool) :
    s.Preserves (s.disclose x ρ b) := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_⟩
  intro v r hk
  have hne : v ≠ x := by rintro rfl; simp [hx] at hk
  exact (Function.update_of_ne hne ..).trans hk

theorem Valid.disclose (hs : Valid levels s) {x : Vertex n} (ht : x ∈ s.touched)
    (hx : s.known x = none) (ρ : ℝ) (b : Bool) : Valid levels (s.disclose x ρ b) := by
  refine ⟨hs.clock_eq, hs.stamp_pos, hs.stamp_le_clock, hs.stamp_injective, ?_, hs.rep_idem,
    hs.rep_touched, hs.rep_level, hs.offset_true, ?_, ?_⟩
  · intro v hv
    have hne : v ≠ x := fun h => hv (h.symm ▸ ht)
    have hcharge : s.ancestorCharge x ρ v = 0 :=
      ancestorCharge_eq_zero ρ (fun h => hv (hs.ancestor_mem h).1)
    obtain ⟨ha, ho, hc, hk, hl⟩ := hs.untouched v hv
    exact ⟨ha, ho, hc, (Function.update_of_ne hne ..).trans hk, by
      change s.load v + s.ancestorCharge x ρ v = 0
      rw [hcharge, add_zero, hl]⟩
  · exact fun v hv => (preserves_disclose s hx ρ b).known (hs.ghost_known v hv)
  · intro v l he
    cases hs.edge he
    constructor <;> assumption

def hiddenSet (s : State n) : Finset (Vertex n) := Finset.univ.filter (fun v => s.known v = none)

@[simp] theorem mem_hiddenSet {v : Vertex n} : v ∈ s.hiddenSet ↔ s.known v = none := by
  simp [hiddenSet]

theorem hiddenSet_card_le (s : State n) : s.hiddenSet.card ≤ n := by
  simpa using Finset.card_le_univ s.hiddenSet

theorem disclose_hiddenSet (s : State n) (x : Vertex n) (ρ : ℝ) (b : Bool) :
    (s.disclose x ρ b).hiddenSet = s.hiddenSet.erase x := by
  ext v
  by_cases hv : v = x
  · subst v
    simp [disclose]
  · simp [disclose, hv]

theorem disclose_hiddenSet_card (s : State n) {x : Vertex n} (hx : s.known x = none)
    (ρ : ℝ) (b : Bool) : (s.disclose x ρ b).hiddenSet.card + 1 = s.hiddenSet.card := by
  rw [disclose_hiddenSet]
  exact Finset.card_erase_add_one (mem_hiddenSet.mpr hx)

@[simp] theorem mem_overloaded {v : Vertex n} :
    v ∈ s.overloaded ↔ v ∈ s.touched ∧ s.known v = none ∧ 1 ≤ s.load v := by
  simp [overloaded]

def Quiescent (s : State n) : Prop := ¬s.overloaded.Nonempty

theorem Valid.mem_overloaded_of_hidden (hs : Valid levels s) {v : Vertex n}
    (hv : s.known v = none) (hl : 1 ≤ s.load v) : v ∈ s.overloaded := by
  refine mem_overloaded.mpr ⟨?_, hv, hl⟩
  by_contra ht
  rw [(hs.untouched v ht).2.2.2.2] at hl
  norm_num at hl

theorem quiescent_of_hiddenSet_le_zero (h : s.hiddenSet.card ≤ 0) : s.Quiescent := by
  rintro ⟨x, hx⟩
  have hc : 0 < s.hiddenSet.card :=
    Finset.card_pos.mpr ⟨x, mem_hiddenSet.mpr (mem_overloaded.mp hx).2.1⟩
  omega

theorem quiescent_empty : (State.empty : State n).Quiescent := by
  simp [Quiescent, overloaded, empty]

end State
end
end GreedyMIS.Oracle
