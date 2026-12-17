module

public import GreedyMIS.OracleInvariantState
public import GreedyMIS.DisclosureForestPath
public import GreedyMIS.DisclosureLoad
import Mathlib.Tactic

@[expose] public section

open scoped Classical

namespace GreedyMIS.Disclosure.Forest.HiddenPath

variable {V : Type*} {F : Forest V} {known : Known V} {x : V}

def loadPath (H : F.HiddenPath known x) : Load.Path V :=
  ⟨H.length, ⟨fun j => H.node j.val, H.node_injective⟩⟩

@[simp] theorem loadPath_source (H : F.HiddenPath known x) : H.loadPath.source = x := H.start

@[simp] theorem loadPath_ancestor (H : F.HiddenPath known x) (j : Fin H.length) :
    H.loadPath.ancestor j = H.node (j.val + 1) := rfl

end GreedyMIS.Disclosure.Forest.HiddenPath

namespace GreedyMIS.Oracle.State

noncomputable section

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

def Valid.forest (hs : Valid levels s) (β : Vertex n → ℝ → ℝ) : Disclosure.Forest (Vertex n) :=
  ⟨s.parent, s.stamp, β, hs.parent_rank⟩

def linkBeta (s : State n) (coupling : ℕ → ℝ → ℝ) (v : Vertex n) (t : ℝ) : ℝ :=
  match s.incoming v with
  | none => 0
  | some l => Disclosure.sign l.positive * coupling l.level t

theorem Valid.forest_validAt (hs : Valid levels s) {coupling : ℕ → ℝ → ℝ} {t : ℝ}
    (hc : ∀ i > 1, i ≤ k → |coupling i t| < 1) :
    (hs.forest (s.linkBeta coupling)).ValidAt t := by
  intro v
  change |s.linkBeta coupling v t| < 1
  cases he : s.incoming v with
  | none => simp [linkBeta, he]
  | some l =>
    have hv := hs.edge he
    simp only [linkBeta, he, abs_mul, Disclosure.abs_sign, one_mul]
    have hl := hv.level_eq
    have hpos := hv.child_positive
    have hpos' := hv.parent_positive
    have hb := (levels v).isLt
    have hb' := (levels l.parent).isLt
    refine hc _ ?_ ?_
    · rcases hv.adjacent with ha | ha <;> omega
    · omega

def Valid.hiddenPath (hs : Valid levels s) (β : Vertex n → ℝ → ℝ) {x : Vertex n}
    (hx : s.known x = none) : (hs.forest β).HiddenPath s.known x :=
  Classical.choice ((hs.forest β).hiddenPath_exists s.known x hx)

theorem Valid.hiddenPath_length_le (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) : H.length ≤ n := by
  have hr := (hs.forest β).up_rank (H.up_eq le_rfl)
  change s.stamp (H.node H.length) + H.length ≤ s.stamp x at hr
  exact (Nat.le_add_left _ _).trans (hr.trans (hs.stamp_le x))

theorem Valid.ancestors_eq_path_suffix (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) (fuel j : ℕ) (hj : j ≤ H.length)
    (hbound : H.length - j ≤ fuel) :
    s.ancestors fuel (H.node j) =
      List.ofFn (fun i : Fin (H.length - j) => H.node (j + i.val + 1)) := by
  induction fuel generalizing j with
  | zero =>
    have he : H.length - j = 0 := by omega
    simp [ancestors, he]
  | succ fuel ih =>
    by_cases hlast : j = H.length
    · subst j
      have hp := H.boundary_parent
      change s.parent (H.node H.length) = _ at hp
      cases hb : H.boundary with
      | none => simp [ancestors, hp, hb]
      | some boundary =>
        obtain ⟨p, b⟩ := boundary
        have hk := H.boundary_known p b hb
        simp [ancestors, hp, hb, hk]
    · have hlt : j < H.length := by omega
      have hp : s.parent (H.node j) = some (H.node (j + 1)) := H.step j hlt
      have hk := H.hidden (j + 1) (by omega)
      simp only [ancestors, hp, hk, Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [ih (j + 1) (by omega) (by omega)]
      have he : H.length - j = (H.length - (j + 1)) + 1 := by omega
      rw [he, List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      congr 1
      simp only [Fin.val_succ]
      omega

theorem Valid.ancestors_eq_hiddenPath (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) :
    s.ancestors n x = List.ofFn (fun j : Fin H.length => H.loadPath.ancestor j) := by
  have h := hs.ancestors_eq_path_suffix H n 0 (Nat.zero_le _) (by
    simpa only [Nat.sub_zero] using hs.hiddenPath_length_le H)
  simpa only [H.start, Nat.sub_zero, Nat.zero_add, H.loadPath_ancestor] using h

theorem Valid.path_eq_hiddenPath (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) :
    s.path x = List.ofFn (fun j => H.loadPath.node j) := by
  rw [State.path, hs.ancestors_eq_hiddenPath H, List.ofFn_succ]
  change x :: _ = H.loadPath.source :: _
  rw [H.loadPath_source]
  rfl

theorem Valid.ancestorCharge_eq_increment (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) (ρ : ℝ) (v : Vertex n) :
    s.ancestorCharge x ρ v = H.loadPath.increment ρ v := by
  unfold State.ancestorCharge
  rw [hs.ancestors_eq_hiddenPath H]
  unfold Disclosure.Load.Path.increment
  let f := fun j : Fin H.length => H.loadPath.ancestor j
  let l := List.ofFn f
  have he : l.length = H.length := List.length_ofFn
  change (∑ j : Fin l.length, if l.get j = v then ρ ^ (2 * (j.val + 1)) else 0) = _
  apply Fintype.sum_equiv (finCongr he)
  intro j
  suffices h : l.get j = f (Fin.cast he j) by
    change (if l.get j = v then ρ ^ (2 * (j.val + 1)) else 0) =
      (if f (Fin.cast he j) = v then ρ ^ (2 * (j.val + 1)) else 0)
    rw [h]
  simp [l]
  exact congrArg f (Fin.ext rfl)

theorem Valid.hiddenPath_level_step (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) (j : Fin H.length) :
    (levels (H.loadPath.ancestor j)).val ≤ (levels (H.loadPath.node j.castSucc)).val + 1 ∧
      (levels (H.loadPath.node j.castSucc)).val ≤ (levels (H.loadPath.ancestor j)).val + 1 := by
  have h := hs.parent_adjacent (H.step j j.isLt)
  change adjacentLevels (levels (H.node j)) (levels (H.node (j.val + 1))) at h
  change (levels (H.node (j.val + 1))).val ≤ (levels (H.node j)).val + 1 ∧
    (levels (H.node j)).val ≤ (levels (H.node (j.val + 1))).val + 1
  rcases h with h | h <;> omega

theorem Valid.hiddenPath_rank_step (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (H : (hs.forest β).HiddenPath s.known x) (j : Fin H.length) :
    s.stamp (H.loadPath.ancestor j) < s.stamp (H.loadPath.node j.castSucc) :=
  hs.parent_rank (H.step j j.isLt)

theorem Valid.hiddenPath_touched (hs : Valid levels s) {β : Vertex n → ℝ → ℝ} {x : Vertex n}
    (hx : x ∈ s.touched) (H : (hs.forest β).HiddenPath s.known x) (j : Fin (H.length + 1)) :
    H.loadPath.node j ∈ s.touched := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero => change H.node 0 ∈ s.touched; rwa [H.start]
  | succ j => exact hs.parent_touched (H.step j (by omega))

/-- Load is bounded even at a just-disclosed source: it never charges itself. -/
def BoundedLoads (ρ : ℝ) (s : State n) : Prop :=
  ∀ v, 0 ≤ s.load v ∧ s.load v < 1 + ρ ^ 2

theorem BoundedLoads.empty (ρ : ℝ) : BoundedLoads ρ (State.empty : State n) :=
  fun _ => ⟨le_rfl, by change 0 < 1 + ρ ^ 2; positivity⟩

theorem BoundedLoads.lt_two {ρ : ℝ} (h : BoundedLoads ρ s) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (v : Vertex n) : s.load v < 2 := by
  have hsq := (sq_lt_one_iff_abs_lt_one ρ).mpr (by rwa [abs_of_nonneg hρ₀])
  exact (h v).2.trans (by linarith)

/-- A normal disclosure is permitted only at quiescence. An extra
disclosure selects a saturated sign of minimum stamp. -/
def Selects (s : State n) (x : Vertex n) (extra : Bool) : Prop :=
  if extra then x ∈ s.overloaded ∧ (∀ v ∈ s.overloaded, s.stamp x ≤ s.stamp v) else s.Quiescent

theorem Selects.priority {x : Vertex n} {extra : Bool} (h : s.Selects x extra)
    {v : Vertex n} (hv : v ∈ s.overloaded) : extra = true ∧ s.stamp x ≤ s.stamp v := by
  cases extra
  · exact (h ⟨v, hv⟩).elim
  · exact ⟨rfl, h.2 v hv⟩

theorem Selects.firstOverloaded (h : s.overloaded.Nonempty) :
    s.Selects (s.firstOverloaded h) true :=
  ⟨s.firstOverloaded_mem h, s.firstOverloaded_min h⟩

theorem BoundedLoads.disclose {ρ : ℝ} (hb : BoundedLoads ρ s) (hs : Valid levels s)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {x : Vertex n} (hx : s.known x = none)
    {extra : Bool} (hsel : s.Selects x extra) (b : Bool) :
    BoundedLoads ρ (s.disclose x ρ b) := by
  let H := hs.hiddenPath (fun _ _ => 0) hx
  intro v
  change 0 ≤ s.load v + s.ancestorCharge x ρ v ∧ s.load v + s.ancestorCharge x ρ v < _
  have hi := hs.ancestorCharge_eq_increment H ρ v
  refine ⟨add_nonneg (hb v).1 (hi.symm ▸ H.loadPath.increment_nonneg ρ v), ?_⟩
  by_cases hv : v ∈ s.ancestors n x
  · obtain ⟨ht, hk, hlt⟩ := hs.ancestor_mem hv
    have hcap : s.load v < 1 :=
      lt_of_not_ge (fun h => (not_lt_of_ge (hsel.priority (mem_overloaded.mpr ⟨ht, hk, h⟩)).2) hlt)
    rw [hi]
    exact add_lt_add_of_lt_of_le hcap (H.loadPath.increment_le_sq hρ₀ hρ₁ v)
  · simpa only [ancestorCharge_eq_zero ρ hv, add_zero] using (hb v).2

end
end GreedyMIS.Oracle.State
