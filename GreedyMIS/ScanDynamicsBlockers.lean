module

public import GreedyMIS.ScanDynamics

/-!
# Adjacent-level avoidance factors

This file instantiates the external blocker bounds in the deterministic scan
argument with the two-sided rates of the paper. An absent neighbor is modeled
by `ScanNeighbor.empty`.
-/

@[expose] public section

namespace GreedyMIS

noncomputable section

private theorem scan_log_ratio_bounds {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : y - x ≤ Real.log (y / x) ∧ Real.log (y / x) ≤ 2 * (y - x) := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hxy
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hdiv1 : x / y - 1 = -(y - x) / y := by field_simp; ring
  have hdiv2 : y / x - 1 = (y - x) / x := by field_simp
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [hdiv1, neg_div, Real.log_div hx0.ne' hy0.ne'] at h
    rw [Real.log_div hy0.ne' hx0.ne']
    have h' : (y - x) * y ≤ y - x := mul_le_of_le_one_right hd hy
    have hh := (le_div_iff₀ hy0).mpr h'
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [hdiv2] at h
    apply h.trans
    rw [div_le_iff₀ hx0]
    nlinarith [mul_nonneg hd (show 0 ≤ 2 * x - 1 by linarith)]

private theorem scan_abs_diff_le_abs_log_ratio {x y : ℝ}
    (hx : 1 / 2 ≤ x) (hx' : x ≤ 1) (hy : 1 / 2 ≤ y) (hy' : y ≤ 1) :
    |x - y| ≤ |Real.log (x / y)| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (scan_log_ratio_bounds hy h hx').1.trans (le_abs_self _)
  · have hx0 : x ≠ 0 := by linarith
    have hy0 : y ≠ 0 := by linarith
    have hlog : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div hy0 hx0, Real.log_div hx0 hy0]
      ring
    rw [← abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr h), ← abs_neg (Real.log (x / y)),
      ← hlog]
    exact (scan_log_ratio_bounds hx h hy').1.trans (le_abs_self _)

/-- Count data and signed coupling of one neighboring level. -/
structure ScanNeighbor where
  counts : ScanCounts
  gamma : ℝ
  gamma_nonneg : 0 ≤ gamma
  gamma_le_one : gamma ≤ 1

namespace ScanNeighbor

def empty : ScanNeighbor := ⟨fun _ _ => 0, 0, le_rfl, zero_le_one⟩

def ofLevel {p : ℝ} (A : ScanLevel p) (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1) : ScanNeighbor :=
  ⟨A.counts, g, hg, hg'⟩

variable (N : ScanNeighbor)

def mass (p : ℝ) (t : ℕ) : ℝ := p * ((N.counts t true + N.counts t false : ℕ) : ℝ)

def lead (p : ℝ) (t : ℕ) : ℝ := p * N.counts t true - p * N.counts t false

@[simp] theorem mass_ofLevel {p : ℝ} (A : ScanLevel p) (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (t : ℕ) : (ofLevel A g hg hg').mass p t = A.mass t := rfl

@[simp] theorem lead_ofLevel {p : ℝ} (A : ScanLevel p) (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (t : ℕ) : (ofLevel A g hg hg').lead p t = A.lead t := rfl

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (t : ℕ) : 0 ≤ N.mass p t :=
  mul_nonneg hp (Nat.cast_nonneg _)

theorem abs_lead_le_mass {p : ℝ} (hp : 0 ≤ p) (t : ℕ) : |N.lead p t| ≤ N.mass p t := by
  unfold lead mass
  rw [Nat.cast_add, mul_add, abs_le]
  constructor <;> linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (N.counts t true)),
    mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (N.counts t false))]

def sameBase (p a : ℝ) : ℝ := 1 - p * a * (1 - N.gamma)

def oppBase (p a : ℝ) : ℝ := 1 - p * a * (1 + N.gamma)

def avoid (p a : ℝ) (t : ℕ) (u : Bool) : ℝ :=
  N.sameBase p a ^ N.counts t u * N.oppBase p a ^ N.counts t (!u)

@[simp] theorem avoid_empty (p a : ℝ) (t : ℕ) (u : Bool) :
    empty.avoid p a t u = 1 := by simp [avoid, empty]

@[simp] theorem mass_empty (p : ℝ) (t : ℕ) : empty.mass p t = 0 := by
  simp [mass, empty]

theorem avoid_eq_of_gamma_zero {p a : ℝ} {t : ℕ} (hg : N.gamma = 0) :
    N.avoid p a t true = N.avoid p a t false := by
  simp [avoid, sameBase, oppBase, hg, mul_comm]

/-- The coefficient of the scaled lead in the log availability ratio. -/
def slope (p a : ℝ) : ℝ := Real.log (N.sameBase p a / N.oppBase p a) / p

private theorem rate_bounds {p a : ℝ} (hpa : 0 ≤ p * a) :
    0 ≤ p * a * (1 - N.gamma) ∧
      p * a * (1 - N.gamma) ≤ p * a * (1 + N.gamma) ∧
      p * a * (1 + N.gamma) ≤ 2 * (p * a) := by
  refine ⟨mul_nonneg hpa (sub_nonneg.mpr N.gamma_le_one), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [N.gamma_nonneg]) hpa
  · have h := mul_le_mul_of_nonneg_left (show 1 + N.gamma ≤ 2 by linarith [N.gamma_le_one]) hpa
    linarith

private theorem base_bounds {p a : ℝ} (hpa : 0 ≤ p * a) (hq : p * a ≤ 1 / 4) :
    1 / 2 ≤ N.oppBase p a ∧ N.oppBase p a ≤ N.sameBase p a ∧ N.sameBase p a ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := N.rate_bounds hpa
  unfold sameBase oppBase
  exact ⟨by linarith, by linarith, by linarith⟩

theorem avoid_pos {p a : ℝ} (hpa : 0 ≤ p * a) (hq : p * a ≤ 1 / 4) (t : ℕ) (u : Bool) :
    0 < N.avoid p a t u := by
  obtain ⟨h0, h1, _⟩ := N.base_bounds hpa hq
  exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

theorem avoid_le_one {p a : ℝ} (hpa : 0 ≤ p * a) (hq : p * a ≤ 1 / 4) (t : ℕ) (u : Bool) :
    N.avoid p a t u ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := N.base_bounds hpa hq
  have hs : 0 ≤ N.sameBase p a := by linarith
  have ho : 0 ≤ N.oppBase p a := by linarith
  unfold avoid
  exact (mul_le_of_le_one_right (pow_nonneg hs _) (pow_le_one₀ ho (h1.trans h2))).trans
    (pow_le_one₀ hs h2)

theorem slope_bounds {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hq : p * a ≤ 1 / 4) :
    2 * a * N.gamma ≤ N.slope p a ∧ N.slope p a ≤ 4 * a * N.gamma := by
  obtain ⟨h0, h1, h2⟩ := N.base_bounds (mul_nonneg hp.le ha) hq
  obtain ⟨hl, hu⟩ := scan_log_ratio_bounds h0 h1 h2
  have hd : N.sameBase p a - N.oppBase p a = 2 * p * a * N.gamma := by
    unfold sameBase oppBase
    ring
  rw [hd] at hl hu
  unfold slope
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ hp]
    linarith

theorem logAvoid_ratio {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hq : p * a ≤ 1 / 4) (t : ℕ) :
    Real.log (N.avoid p a t true / N.avoid p a t false) = N.slope p a * N.lead p t := by
  have hpa := mul_nonneg hp.le ha
  obtain ⟨h0, h1, _⟩ := N.base_bounds hpa hq
  have hs : 0 < N.sameBase p a := by linarith
  have ho : 0 < N.oppBase p a := by linarith
  rw [Real.log_div (N.avoid_pos hpa hq t true).ne' (N.avoid_pos hpa hq t false).ne']
  simp only [avoid, Bool.not_true, Bool.not_false]
  rw [Real.log_mul (pow_pos hs _).ne' (pow_pos ho _).ne',
    Real.log_mul (pow_pos hs _).ne' (pow_pos ho _).ne']
  simp only [Real.log_pow, slope, lead, Real.log_div hs.ne' ho.ne']
  field_simp
  ring

theorem logAvoid_lower {p a : ℝ} (hpa : 0 ≤ p * a) (hq : p * a ≤ 1 / 4) (t : ℕ) (u : Bool) :
    -4 * a * N.mass p t ≤ Real.log (N.avoid p a t u) := by
  obtain ⟨h0, h1, h2⟩ := N.rate_bounds hpa
  have hs : 0 < N.sameBase p a := by unfold sameBase; linarith
  have ho : 0 < N.oppBase p a := by unfold oppBase; linarith
  have hlogS : -4 * (p * a) ≤ Real.log (N.sameBase p a) := by
    unfold sameBase
    exact (by linarith : -4 * (p * a) ≤ -2 * (p * a * (1 - N.gamma))).trans
      (scan_log_one_sub_lower h0 (by linarith))
  have hlogO : -4 * (p * a) ≤ Real.log (N.oppBase p a) := by
    unfold oppBase
    exact (by linarith : -4 * (p * a) ≤ -2 * (p * a * (1 + N.gamma))).trans
      (scan_log_one_sub_lower (h0.trans h1) (by linarith))
  unfold avoid
  rw [Real.log_mul (pow_pos hs _).ne' (pow_pos ho _).ne', Real.log_pow, Real.log_pow]
  calc
    _ = (N.counts t u : ℝ) * (-4 * (p * a)) + (N.counts t (!u) : ℝ) * (-4 * (p * a)) := by
      cases u <;> simp only [mass, Nat.cast_add, Bool.not_true, Bool.not_false] <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlogS (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hlogO (Nat.cast_nonneg _))

end ScanNeighbor

/-- Product of the two neighboring avoidance factors (possibly with one empty neighbor). -/
def scanExternal (p a : ℝ) (prev next : ScanNeighbor) (t : ℕ) (u : Bool) : ℝ :=
  prev.avoid p a t u * next.avoid p a t u

theorem scanExternal_null (p a : ℝ) (prev : ScanNeighbor) (hg : prev.gamma = 0) (t : ℕ) :
    scanExternal p a prev ScanNeighbor.empty t true =
      scanExternal p a prev ScanNeighbor.empty t false := by
  simp [scanExternal, prev.avoid_eq_of_gamma_zero hg]

theorem scanExternal_le_one {p a : ℝ} (prev next : ScanNeighbor)
    (hpa : 0 ≤ p * a) (hq : p * a ≤ 1 / 4) (t : ℕ) (u : Bool) :
    scanExternal p a prev next t u ≤ 1 :=
  (mul_le_of_le_one_right (prev.avoid_pos hpa hq t u).le (next.avoid_le_one hpa hq t u)).trans
    (prev.avoid_le_one hpa hq t u)

theorem scanExternal_half_le {p a : ℝ} (prev next : ScanNeighbor)
    (hpa : 0 ≤ p * a) (hq : p * a ≤ 1 / 4) (t : ℕ) (u : Bool)
    (hb : 4 * a * (prev.mass p t + next.mass p t) ≤ 1 / 2) :
    1 / 2 ≤ scanExternal p a prev next t u := by
  have hp := prev.avoid_pos hpa hq t u
  have hn := next.avoid_pos hpa hq t u
  have hlog : -(1 / 2 : ℝ) ≤ Real.log (scanExternal p a prev next t u) := by
    rw [scanExternal, Real.log_mul hp.ne' hn.ne']
    linarith [prev.logAvoid_lower hpa hq t u, next.logAvoid_lower hpa hq t u]
  have h := Real.exp_le_exp.mpr hlog
  have hpos : 0 < scanExternal p a prev next t u := mul_pos hp hn
  rw [Real.exp_log hpos] at h
  linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]

theorem scanExternal_log_ratio {p a : ℝ} (prev next : ScanNeighbor) (hp : 0 < p)
    (ha : 0 ≤ a) (hq : p * a ≤ 1 / 4) (t : ℕ) :
    Real.log (scanExternal p a prev next t true / scanExternal p a prev next t false) =
      prev.slope p a * prev.lead p t + next.slope p a * next.lead p t := by
  have hpa := mul_nonneg hp.le ha
  have hpos (u) : 0 < scanExternal p a prev next t u :=
    mul_pos (prev.avoid_pos hpa hq t u) (next.avoid_pos hpa hq t u)
  rw [← prev.logAvoid_ratio hp ha hq t, ← next.logAvoid_ratio hp ha hq t,
    Real.log_div (hpos true).ne' (hpos false).ne']
  unfold scanExternal
  have hA (u) := (prev.avoid_pos hpa hq t u).ne'
  have hB (u) := (next.avoid_pos hpa hq t u).ne'
  rw [Real.log_mul (hA true) (hB true), Real.log_mul (hA false) (hB false),
    Real.log_div (hA true) (hA false), Real.log_div (hB true) (hB false)]
  ring

/-- The early bias is bounded by the combined neighboring mass. Once the previous
level has a lead of `1/4`, the next level's small mass cannot cancel it. -/
theorem scanExternal_bias_bounds {p a previousCap : ℝ} (prev next : ScanNeighbor)
    (hp : 0 < p) (ha : 0 ≤ a) (hq : p * a ≤ 1 / 4) (hg : next.gamma ≤ prev.gamma)
    (t : ℕ) (hprev : prev.mass p t ≤ previousCap) (hnext : next.mass p t ≤ 1 / 16)
    (hbudget : 4 * a * (previousCap + 1 / 16) ≤ 1 / 2) :
    (∀ u, 1 / 2 ≤ scanExternal p a prev next t u) ∧
      |scanExternal p a prev next t true - scanExternal p a prev next t false| ≤
        4 * a * prev.gamma * (previousCap + 1 / 16) ∧
      (1 / 4 ≤ prev.lead p t → a * prev.gamma / 8 ≤
        scanExternal p a prev next t true - scanExternal p a prev next t false) := by
  have hpa := mul_nonneg hp.le ha
  have h4a : 0 ≤ 4 * a := by linarith
  have h4g : 0 ≤ 4 * a * prev.gamma := mul_nonneg h4a prev.gamma_nonneg
  have hhalf (u) := scanExternal_half_le prev next hpa hq t u
    ((mul_le_mul_of_nonneg_left (add_le_add hprev hnext) h4a).trans hbudget)
  have hone (u) := scanExternal_le_one prev next hpa hq t u
  have hr := scanExternal_log_ratio prev next hp ha hq t
  obtain ⟨hprevLo, hprevHi⟩ := prev.slope_bounds hp ha hq
  obtain ⟨hnextLo, hnextHi⟩ := next.slope_bounds hp ha hq
  have hnextHi' := hnextHi.trans (mul_le_mul_of_nonneg_left hg h4a)
  have hterm (N : ScanNeighbor) (h0 : 2 * a * N.gamma ≤ N.slope p a)
      (h1 : N.slope p a ≤ 4 * a * prev.gamma) {cap : ℝ} (hc : N.mass p t ≤ cap) :
      |N.slope p a * N.lead p t| ≤ 4 * a * prev.gamma * cap := by
    have hnonneg : 0 ≤ N.slope p a :=
      (mul_nonneg (by linarith) N.gamma_nonneg).trans h0
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul h1 ((N.abs_lead_le_mass hp.le t).trans hc) (abs_nonneg _) h4g
  have hp' := hterm prev hprevLo hprevHi hprev
  have hn' := hterm next hnextLo hnextHi' hnext
  refine ⟨hhalf, ?_, ?_⟩
  · apply (scan_abs_diff_le_abs_log_ratio (hhalf true) (hone true) (hhalf false) (hone false)).trans
    rw [hr]
    calc
      _ ≤ |prev.slope p a * prev.lead p t| + |next.slope p a * next.lead p t| := abs_add_le _ _
      _ ≤ 4 * a * prev.gamma * previousCap + 4 * a * prev.gamma * (1 / 16) :=
        add_le_add hp' hn'
      _ = _ := by ring
  · intro hlead
    have hprevTerm : 2 * a * prev.gamma * (1 / 4) ≤ prev.slope p a * prev.lead p t :=
      mul_le_mul hprevLo hlead (by norm_num)
        ((mul_nonneg (by linarith) prev.gamma_nonneg).trans hprevLo)
    have hnextTerm := (abs_le.mp hn').1
    have hlog : a * prev.gamma / 4 ≤
        Real.log (scanExternal p a prev next t true / scanExternal p a prev next t false) := by
      rw [hr]
      linarith
    have hprod : 0 ≤ a * prev.gamma := mul_nonneg ha prev.gamma_nonneg
    have horder : scanExternal p a prev next t false ≤ scanExternal p a prev next t true := by
      by_contra! h
      have hplus : 0 < scanExternal p a prev next t true := by linarith [hhalf true]
      have hminus := hplus.trans h
      rw [Real.log_div hplus.ne' hminus.ne'] at hlog
      linarith [Real.log_lt_log hplus h]
    linarith [(scan_log_ratio_bounds (hhalf false) horder (hone true)).2]

/-- Finite time and gain inequalities for one level with two-sided rates. -/
structure ScanTwoSidedBudget {p : ℝ} (A : ScanLevel p) (e a previousCap gamma gap target : ℝ)
    (start unit stop : ℕ) : Prop where
  start_le_unit : start ≤ unit
  unit_le_stop : unit ≤ stop
  gap_pos : 0 < gap
  unit_budget : p * (unit : ℝ) * A.z + e ≤ 2
  gap_budget : gap + e + (start : ℝ) * (p * A.z / 2 * (4 * a * gamma *
        (previousCap + 1 / 16))) ≤
      ((unit - start : ℕ) : ℝ) * (p * A.z / 4 * Real.exp (-4) * (a * gamma / 8))
  self_budget : A.c * target ≤ 1 / 4
  count_budget : target + e ≤ ((stop - unit : ℕ) : ℝ) * (p * A.z / 8 * gap)

/-- Supply the external-blocker fields of the amplification lemma from the
two-sided rates and use the explicit budgets for the remaining fields. -/
theorem ScanExposure.of_two_sided_blockers {p a e previousCap gap target : ℝ}
    (A : ScanLevel p) (prev next : ScanNeighbor) {start unit stop : ℕ}
    (hD : A.blockers = scanExternal p a prev next)
    (ha : 0 ≤ a) (hq : p * a ≤ 1 / 4) (hg : next.gamma ≤ prev.gamma)
    (hcap0 : 0 ≤ previousCap)
    (hprev : ∀ t < stop, prev.mass p t ≤ previousCap)
    (hnext : ∀ t < stop, next.mass p t ≤ 1 / 16)
    (hlead : ∀ t, start ≤ t → t < stop → 1 / 4 ≤ prev.lead p t)
    (hbudget : 4 * a * (previousCap + 1 / 16) ≤ 1 / 2)
    (hnum : ScanTwoSidedBudget A e a previousCap prev.gamma gap target start unit stop) :
    ScanExposure A e start unit stop (4 * a * prev.gamma * (previousCap + 1 / 16))
      (a * prev.gamma / 8) gap target := by
  have hb (t) (ht : t < stop) :=
    scanExternal_bias_bounds prev next A.p_pos ha hq hg t (hprev t ht) (hnext t ht) hbudget
  refine ⟨hnum.start_le_unit, hnum.unit_le_stop, ?_, ?_, hnum.gap_pos, ?_, ?_, ?_,
    hnum.unit_budget, hnum.gap_budget, hnum.self_budget, hnum.count_budget⟩
  · exact mul_nonneg (mul_nonneg (by linarith) prev.gamma_nonneg) (by linarith)
  · exact div_nonneg (mul_nonneg ha prev.gamma_nonneg) (by norm_num)
  · intro t ht
    unfold ScanLevel.bias
    rw [hD]
    exact (abs_le.mp (hb t (ht.trans_le (hnum.start_le_unit.trans hnum.unit_le_stop))).2.1).1
  · intro t ht ht'
    unfold ScanLevel.bias
    rw [hD]
    exact (hb t ht').2.2 (hlead t ht ht')
  · intro t _ ht
    rw [hD]
    exact (hb t ht).1 true

/-- The next neighbor, with no external blockers above the last level `k`. -/
def scanNextNeighbor {p : ℝ} (A : ℕ → ScanLevel p) (gamma : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ gamma i) (hg' : ∀ i, gamma i ≤ 1) (k i : ℕ) : ScanNeighbor :=
  if i < k then ScanNeighbor.ofLevel (A (i + 1)) (gamma (i + 1)) (hg _) (hg' _)
  else ScanNeighbor.empty

/-- Neighbor products for the paper's level chain, where `gamma i` is the coupling
between levels `i - 1` and `i`. This definition is used only at positive levels. -/
def scanStageBlockers {p : ℝ} (A : ℕ → ScanLevel p) (a : ℝ) (gamma : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ gamma i) (hg' : ∀ i, gamma i ≤ 1) (k i : ℕ) : ℕ → Bool → ℝ :=
  scanExternal p a (ScanNeighbor.ofLevel (A (i - 1)) (gamma i) (hg i) (hg' i))
    (scanNextNeighbor A gamma hg hg' k i)

/-- Full deterministic passage with the two-sided avoidance model. The forward
blocker cap is derived from the mass drift and the look-ahead exposure budget.
The seed, drift errors, caps and finite numerical budgets remain hypotheses. -/
theorem scan_alternative_two_sided {p L a : ℝ} {n k : ℕ} (A : ℕ → ScanLevel p) (hk : 0 < k)
    (deadline unit : ℕ → ℕ) (error gamma gap : ℕ → ℝ)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hq : p * a ≤ 1 / 4)
    (hg : ∀ i, 0 ≤ gamma i) (hg' : ∀ i, gamma i ≤ 1)
    (hdecreasing : ∀ i, 0 < i → i < k → gamma (i + 1) ≤ gamma i)
    (hD : ∀ i, 0 < i → i ≤ k → (A i).blockers = scanStageBlockers A a gamma hg hg' k i)
    (hstop : ∀ i ≤ k, deadline i ≤ n) (hlast : deadline k = n)
    (hbase : ∀ m, deadline 0 ≤ m → m ≤ n → 1 / 4 ≤ (A 0).lead m)
    (hgap : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (error i) (A i).gap (A i).gapDrift)
    (hmass : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (error i) (A i).mass (A i).massDrift)
    (hcapPrev : ∀ i < k, ∀ m ≤ n, (A i).mass m ≤ 12 * L ^ 3)
    (hcap : ∀ i, 0 < i → i < k → ∀ m ≤ n, (A i).minor m ≤ 10 * L)
    (hlookAhead : ∀ i, 0 < i → i < k →
      p * (deadline i : ℝ) * (A (i + 1)).z + error (i + 1) ≤ 1 / 16)
    (hbudget : 4 * a * (12 * L ^ 3 + 1 / 16) ≤ 1 / 2)
    (hnum : ∀ i, 0 < i → i ≤ k → ScanTwoSidedBudget (A i) (error i) a (12 * L ^ 3)
      (gamma i) (gap i) (if i < k then 100 * L else L ^ 5) (deadline (i - 1)) (unit i)
      (deadline i)) :
    (∀ i < k, ∀ m, deadline i ≤ m → m ≤ n → 1 / 4 ≤ (A i).lead m) ∧
      (∀ i, 0 < i → i < k → 100 * L ≤ (A i).mass (deadline i)) ∧ L ^ 5 ≤ (A k).mass n := by
  refine scan_alternative_passage A hk deadline unit error
    (fun i => 4 * a * gamma i * (12 * L ^ 3 + 1 / 16)) (fun i => a * gamma i / 8)
    gap hL hstop hlast hbase hgap hmass hcap ?_
  intro i hi hik hind
  let prev := ScanNeighbor.ofLevel (A (i - 1)) (gamma i) (hg i) (hg' i)
  let next := scanNextNeighbor A gamma hg hg' k i
  have hgamma : next.gamma ≤ prev.gamma := by
    by_cases h : i < k
    · simpa [next, prev, scanNextNeighbor, h, ScanNeighbor.ofLevel] using hdecreasing i hi h
    · simpa [next, prev, scanNextNeighbor, h, ScanNeighbor.empty, ScanNeighbor.ofLevel] using hg i
  have hprev (t) (ht : t < deadline i) : prev.mass p t ≤ 12 * L ^ 3 := by
    simpa [prev] using hcapPrev (i - 1) (by omega) t (ht.le.trans (hstop i hik))
  have hnext (t) (ht : t < deadline i) : next.mass p t ≤ 1 / 16 := by
    by_cases h : i < k
    · have htop : (A (i + 1)).mass (deadline i) ≤ 1 / 16 :=
        ((A (i + 1)).mass_le_exposure (hmass (i + 1) (by omega) (by omega)) (hstop i hik)).trans
          (hlookAhead i hi h)
      simpa [next, scanNextNeighbor, h] using ((A (i + 1)).mass_mono ht.le).trans htop
    · simp [next, scanNextNeighbor, h]
  have hlead (t) (ht : deadline (i - 1) ≤ t) (ht' : t < deadline i) : 1 / 4 ≤ prev.lead p t := by
    simpa [prev] using hind t ht (ht'.le.trans (hstop i hik))
  have hL0 : 0 ≤ L := by linarith
  exact ScanExposure.of_two_sided_blockers (A i) prev next (hD i hi hik)
    ha hq hgamma (by positivity) hprev hnext hlead hbudget (hnum i hi hik)

end

end GreedyMIS
