module

public import GreedyMIS.OraclePosterior
public import GreedyMIS.OracleInvariantPath
public import GreedyMIS.OracleScales
public import GreedyMIS.DisclosureForestPotential

@[expose] public section

namespace GreedyMIS.Oracle.State

noncomputable section

open Finset
open scoped Classical
open GreedyMIS.Disclosure

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

theorem pinned_of_level_pos {v : Vertex n} (hv : 0 < (levels v).val) :
    s.pinned levels v = s.known v := by simp [pinned, hv.ne']

theorem pinned_none_has_pos_level {v : Vertex n} (hv : s.pinned levels v = none) :
    0 < (levels v).val := by
  by_contra hn
  have hz : (levels v).val = 0 := by omega
  simp [pinned, hz] at hv

theorem known_none_of_pinned_none {v : Vertex n} (hv : s.pinned levels v = none) :
    s.known v = none := (pinned_of_level_pos (pinned_none_has_pos_level hv)).symm.trans hv

theorem Valid.isolated_of_level_zero (hs : s.Valid levels) {v : Vertex n} (hv : (levels v).val = 0) :
    s.Isolated v := by
  refine ⟨?_, ?_⟩
  · cases h : s.parent v with
    | none => rfl
    | some p =>
      obtain ⟨l, _, _, hl⟩ := hs.edge_of_parent h
      exact (Nat.not_lt_zero 0 (hv ▸ hl.child_positive)).elim
  · intro u h
    obtain ⟨l, _, rfl, hl⟩ := hs.edge_of_parent h
    exact Nat.not_lt_zero 0 (hv ▸ hl.parent_positive)

theorem ancestorCharge_of_root {x : Vertex n} (hx : s.parent x = none) (ρ : ℝ) (v : Vertex n) :
    s.ancestorCharge x ρ v = 0 := by
  have he (fuel : ℕ) : s.ancestors fuel x = [] := by cases fuel <;> simp [ancestors, hx]
  simp [ancestorCharge, he]

def terminalIncoming (s : State n) (k : ℕ) (v : Vertex n) : Bool :=
  match s.incoming v with
  | none => false
  | some l => decide (l.level = k)

theorem coeff_differentiable_and_deriv (s : State n) (B : BlockParameters k) {t : ℝ}
    (ht : |t| < 1 / 2) (v : Vertex n) :
    DifferentiableAt ℝ (s.coeff B v) t ∧
      |deriv (s.coeff B v) t| ≤ indicator (s.terminalIncoming k v) := by
  cases he : s.incoming v with
  | none =>
    have hc : s.coeff B v = fun _ => 0 := by funext u; simp [coeff, he]
    rw [hc]
    exact ⟨differentiableAt_const _, by simp [terminalIncoming, he, indicator]⟩
  | some l =>
    by_cases hl : l.level = k
    · have heq : s.coeff B v = fun u => GreedyMIS.sign l.positive * clipCoupling u := by
        funext u
        simp [coeff, he, BlockParameters.signedCoupling, hl]
      have hd := (hasDerivAt_clipCoupling ht).const_mul (GreedyMIS.sign l.positive)
      rw [heq]
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      simp [terminalIncoming, he, hl, indicator, GreedyMIS.sign_abs]
    · have heq : s.coeff B v = fun _ => GreedyMIS.sign l.positive * B.θ := by
        funext u
        simp [coeff, he, BlockParameters.signedCoupling, hl]
      rw [heq]
      exact ⟨differentiableAt_const _, by simp [terminalIncoming, he, hl, indicator]⟩

theorem forest_incomingBeta (s : State n) (B : BlockParameters k)
    (hr : ∀ {u p}, s.parent u = some p → s.stamp p < s.stamp u) (v : Vertex n) :
    (s.forest B hr).incomingBeta v = s.coeff B v := by
  funext t
  cases he : s.incoming v <;> simp [Forest.incomingBeta, State.forest, parent, coeff, he]

theorem forest_smoothAt (s : State n) (B : BlockParameters k)
    (hr : ∀ {u p}, s.parent u = some p → s.stamp p < s.stamp u) {t : ℝ} (ht : |t| < 1 / 2) :
    (s.forest B hr).SmoothAt t := fun v => (s.coeff_differentiable_and_deriv B ht v).1

/-- Potential as a total function of a state, so it can also label the
adaptive tree before the structural validity certificate is supplied. -/
def potential (s : State n) (B : BlockParameters k) (levels : Vertex n → Level k) (t : ℝ) : ℝ :=
  if hs : s.Valid levels then (s.forest B hs.parent_rank).potential (s.pinned levels) t s.load else 0

theorem potential_eq (hs : s.Valid levels) (B : BlockParameters k) (t : ℝ) :
    s.potential B levels t = (s.forest B hs.parent_rank).potential (s.pinned levels) t s.load := by
  simp [potential, hs]

theorem potential_nonneg (S : OracleScales n k) (hs : s.Valid levels)
    (hload : s.BoundedLoads (disclosureRho n k)) (B : BlockParameters k) (t : ℝ) :
    0 ≤ s.potential B levels t := by
  rw [potential_eq hs]
  unfold Forest.potential
  refine sum_nonneg fun v _ => ?_
  unfold Forest.potentialTerm
  split
  · exact mul_nonneg (by linarith [hload.lt_two S.rho_pos.le S.rho_lt_one v]) (sq_nonneg _)
  · exact le_rfl

theorem potential_empty (B : BlockParameters k) (levels : Vertex n → Level k) (t : ℝ) :
    (State.empty : State n).potential B levels t = 0 := by
  let F := (State.empty : State n).forest B (Valid.empty levels).parent_rank
  rw [potential_eq (Valid.empty levels)]
  change F.potential (State.empty.pinned levels) t State.empty.load = 0
  unfold Forest.potential
  refine sum_eq_zero fun v _ => ?_
  unfold Forest.potentialTerm
  split
  · rename_i hv
    have he : F.field (State.empty.pinned levels) v = fun _ => 0 := funext
      (F.field_of_fair_leaf hv (by simp [F, State.forest, State.empty, parent]))
    simp [he]
  · rfl

def disclosurePath (s : State n) (B : BlockParameters k) (levels : Vertex n → Level k)
    (x : Vertex n) (hs : s.Valid levels) (hx : s.pinned levels x = none) :
    (s.forest B hs.parent_rank).HiddenPath (s.pinned levels) x :=
  Classical.choice ((s.forest B hs.parent_rank).hiddenPath_exists _ x hx)

/-- The executable path uses `known` rather than `pinned`. They agree at any
actual parent on this path because links only join positive levels. -/
def Valid.asKnownPath (hs : s.Valid levels) {B : BlockParameters k} {x : Vertex n}
    (H : (s.forest B hs.parent_rank).HiddenPath (s.pinned levels) x) :
    (hs.forest (s.coeff B)).HiddenPath s.known x where
  length := H.length
  node := H.node
  start := H.start
  step := H.step
  hidden := fun j hj => known_none_of_pinned_none (H.hidden j hj)
  boundary := H.boundary
  boundary_parent := H.boundary_parent
  boundary_known := by
    intro p b he
    have hp : s.parent (H.node H.length) = some p := by
      simpa only [State.forest, he, Option.map_some] using H.boundary_parent
    obtain ⟨l, _, rfl, hl⟩ := hs.edge_of_parent hp
    simpa only [pinned_of_level_pos hl.parent_positive] using H.boundary_known l.parent b he

theorem Valid.disclose_load_eq_path (hs : s.Valid levels) {B : BlockParameters k} {x : Vertex n}
    (H : (s.forest B hs.parent_rank).HiddenPath (s.pinned levels) x) (ρ : ℝ) (b : Bool) :
    (s.disclose x ρ b).load = H.loadAfter ρ s.load := by
  funext v
  have he := hs.ancestorCharge_eq_increment (hs.asKnownPath H) ρ v
  change s.ancestorCharge x ρ v = H.toLoadPath.increment ρ v at he
  exact congrArg (s.load v + ·) he

theorem pinned_disclose_pos {x : Vertex n} (hx : 0 < (levels x).val) (ρ : ℝ) (b : Bool) :
    (s.disclose x ρ b).pinned levels = Forest.observe (s.pinned levels) x b := by
  funext v
  by_cases hv : v = x
  · subst v
    simp [pinned, disclose, Forest.observe, hx.ne']
  · simp [pinned, disclose, Forest.observe, Function.update_of_ne hv]

theorem pinned_disclose_zero {x : Vertex n} (hx : (levels x).val = 0) (ρ : ℝ) (b : Bool) :
    (s.disclose x ρ b).pinned levels = s.pinned levels := by
  funext v
  by_cases hv : v = x
  · subst v
    simp [pinned, hx]
  · simp [pinned, disclose, Function.update_of_ne hv]

theorem potential_disclose_eq (hs : s.Valid levels) (B : BlockParameters k) {x : Vertex n}
    (H : (s.forest B hs.parent_rank).HiddenPath (s.pinned levels) x) (hx : x ∈ s.touched)
    (ρ t : ℝ) (b : Bool) :
    (s.disclose x ρ b).potential B levels t =
      (s.forest B hs.parent_rank).potential (Forest.observe (s.pinned levels) x b) t (H.loadAfter ρ s.load) := by
  have hs' := hs.disclose hx (known_none_of_pinned_none H.source_hidden) ρ b
  rw [potential_eq hs', pinned_disclose_pos (pinned_none_has_pos_level H.source_hidden),
    hs.disclose_load_eq_path H]
  exact Forest.potential_eq_of_graph_eq _ _ rfl rfl _ _ _

theorem potential_disclose_zero (hs : s.Valid levels) (B : BlockParameters k) {x : Vertex n}
    (hx : x ∈ s.touched) (hk : s.known x = none) (hz : (levels x).val = 0) (ρ t : ℝ) (b : Bool) :
    (s.disclose x ρ b).potential B levels t = s.potential B levels t := by
  have hs' := hs.disclose hx hk ρ b
  have hload : (s.disclose x ρ b).load = s.load := by
    funext v
    change s.load v + s.ancestorCharge x ρ v = s.load v
    rw [ancestorCharge_of_root (hs.isolated_of_level_zero hz).1, add_zero]
  rw [potential_eq hs', potential_eq hs, pinned_disclose_zero hz, hload]
  exact Forest.potential_eq_of_graph_eq _ _ rfl rfl _ _ _

/-- Field energy at a proposed disclosure. An already pinned sign has no
disclosure energy (this includes all level-zero signs). -/
def disclosureD (s : State n) (B : BlockParameters k) (levels : Vertex n → Level k)
    (x : Vertex n) (t : ℝ) : ℝ :=
  if hs : s.Valid levels then
    if hx : s.pinned levels x = none then
      let H := s.disclosurePath B levels x hs hx
      ∑ j ∈ range (H.length + 1), disclosureRho n k ^ (2 * j) *
        (deriv ((s.forest B hs.parent_rank).field (s.pinned levels) (H.node j)) t) ^ 2
    else 0
  else 0

def disclosureJ (s : State n) (B : BlockParameters k) (levels : Vertex n → Level k)
    (x : Vertex n) : ℝ :=
  if hs : s.Valid levels then
    if hx : s.pinned levels x = none then
      let H := s.disclosurePath B levels x hs hx
      Path.linkEnergy H.length (disclosureRho n k) (Real.log n) (fun j => s.terminalIncoming k (H.node j))
    else 0
  else 0

theorem disclosureD_eq_fieldEnergy (hs : s.Valid levels) (B : BlockParameters k) {x : Vertex n}
    (hx : s.pinned levels x = none) {t : ℝ} (ht : (s.forest B hs.parent_rank).ValidAt t)
    (hm : (s.forest B hs.parent_rank).SmoothAt t) :
    s.disclosureD B levels x t =
      ((s.disclosurePath B levels x hs hx).derivatives ht hm).fieldEnergy (disclosureRho n k) := by
  simp [disclosureD, hs, hx, Path.Derivatives.fieldEnergy, Forest.HiddenPath.derivatives]

theorem disclosureJ_eq_linkEnergy (hs : s.Valid levels) (B : BlockParameters k) {x : Vertex n}
    (hx : s.pinned levels x = none) :
    s.disclosureJ B levels x =
      Path.linkEnergy (s.disclosurePath B levels x hs hx).length (disclosureRho n k) (Real.log n)
        (fun j => s.terminalIncoming k ((s.disclosurePath B levels x hs hx).node j)) := by
  simp [disclosureJ, hs, hx]

theorem disclosureD_eq_zero_of_pinned {B : BlockParameters k} {x : Vertex n} {t : ℝ}
    (hx : s.pinned levels x ≠ none) : s.disclosureD B levels x t = 0 := by
  by_cases hs : s.Valid levels <;> simp [disclosureD, hs, hx]

theorem disclosureJ_eq_zero_of_pinned {B : BlockParameters k} {x : Vertex n}
    (hx : s.pinned levels x ≠ none) : s.disclosureJ B levels x = 0 := by
  by_cases hs : s.Valid levels <;> simp [disclosureJ, hs, hx]

theorem disclosureD_nonneg (s : State n) (B : BlockParameters k) (levels : Vertex n → Level k)
    (x : Vertex n) (t : ℝ) : 0 ≤ s.disclosureD B levels x t := by
  unfold disclosureD
  split
  · split
    · refine sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    · exact le_rfl
  · exact le_rfl

theorem disclosureJ_nonneg (S : OracleScales n k) (s : State n) (B : BlockParameters k)
    (levels : Vertex n → Level k) (x : Vertex n) : 0 ≤ s.disclosureJ B levels x := by
  unfold disclosureJ
  split
  · split
    · exact Path.linkEnergy_nonneg S.rho_pos.le _ _
    · exact le_rfl
  · exact le_rfl

theorem Valid.disclosure_bounds (hs : s.Valid levels) (S : OracleScales n k)
    (B : BlockParameters k) (hB : B.θ = theta n k) {x : Vertex n}
    (H : (s.forest B hs.parent_rank).HiddenPath (s.pinned levels) x) {t : ℝ}
    (ht : |t| ≤ theta n k) (hv : (s.forest B hs.parent_rank).ValidAt t)
    (hm : (s.forest B hs.parent_rank).SmoothAt t) :
    Path.Bounds (H.derivatives hv hm) (theta n k) (Real.log n) (fun j => s.terminalIncoming k (H.node j)) := by
  apply H.bounds_of_beta hv hm S.theta_pos.le (by linarith [S.log_large]) S.theta_small
  · intro j _
    rw [s.forest_incomingBeta]
    calc
      _ ≤ B.θ := s.coeff_le_theta B t (by rwa [hB]) (hB ▸ S.theta_lt_half.le) _
      _ = _ := hB
  · intro j _
    rw [s.forest_incomingBeta]
    exact (s.coeff_differentiable_and_deriv B (ht.trans_lt S.theta_lt_half) _).2

end

end GreedyMIS.Oracle.State
