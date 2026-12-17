module

public import Mathlib

/-!
# Deterministic greedy scan

The counts at time `t` are the actual counts after `t` positions. A drift
at `t` is for the next position; its accumulated value at time `m` is the
sum over `Finset.range m`. No stochastic model or comparison trajectory
is used in this file.
-/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators

noncomputable section

/-- Acceptance counts indexed by prefix length and sign (`true` is plus). -/
abbrev ScanCounts := ℕ → Bool → ℕ

/-- Data for a single level. The external avoidance factors are independent inputs. -/
structure ScanLevel (p : ℝ) where
  counts : ScanCounts
  z : ℝ
  c : ℝ
  blockers : ℕ → Bool → ℝ
  p_pos : 0 < p
  p_le_half : p ≤ 1 / 2
  z_nonneg : 0 ≤ z
  c_nonneg : 0 ≤ c
  c_le_half : c ≤ 1 / 2
  blockers_nonneg : ∀ t u, 0 ≤ blockers t u
  blockers_le_one : ∀ t u, blockers t u ≤ 1
  counts_zero : ∀ u, counts 0 u = 0
  counts_mono : ∀ u, Monotone fun t => counts t u

/-- A bound on the error between a quantity (starting at zero) and accumulated ideal drift. -/
def ScanPrefixError (n : ℕ) (e : ℝ) (quantity drift : ℕ → ℝ) : Prop :=
  ∀ m ≤ n, |quantity m - ∑ t ∈ Finset.range m, drift t| ≤ e

theorem ScanPrefixError.lower {n m : ℕ} {e : ℝ} {quantity drift : ℕ → ℝ}
    (h : ScanPrefixError n e quantity drift) (hm : m ≤ n) :
    (∑ t ∈ Finset.range m, drift t) - e ≤ quantity m := by
  linarith [(abs_le.mp (h m hm)).1]

theorem ScanPrefixError.upper {n m : ℕ} {e : ℝ} {quantity drift : ℕ → ℝ}
    (h : ScanPrefixError n e quantity drift) (hm : m ≤ n) :
    quantity m ≤ (∑ t ∈ Finset.range m, drift t) + e := by
  linarith [(abs_le.mp (h m hm)).2]

private theorem scan_sum_const_lower (f : ℕ → ℝ) {m : ℕ} {l : ℝ}
    (h : ∀ t < m, l ≤ f t) :
    (m : ℝ) * l ≤ ∑ t ∈ Finset.range m, f t := by
  simpa using
    (Finset.sum_le_sum (s := Finset.range m)
      (f := fun _ => l) (g := f) fun t ht => h t (Finset.mem_range.mp ht))

private theorem scan_sum_split_lower (f : ℕ → ℝ) {a b : ℕ} {l r : ℝ}
    (hab : a ≤ b) (hpre : l ≤ ∑ t ∈ Finset.range a, f t)
    (hpost : ∀ t, a ≤ t → t < b → r ≤ f t) :
    l + ((b - a : ℕ) : ℝ) * r ≤ ∑ t ∈ Finset.range b, f t := by
  have hsum : (∑ t ∈ Finset.range b, f t) =
      (∑ t ∈ Finset.range a, f t) + ∑ t ∈ Finset.range (b - a), f (a + t) := by
    conv_lhs => rw [← Nat.add_sub_of_le hab, Finset.sum_range_add]
  rw [hsum]
  exact add_le_add hpre (scan_sum_const_lower _ fun t ht => hpost _ (by omega) (by omega))

/-- The elementary logarithmic bound used for the avoidance products. -/
theorem scan_log_one_sub_lower {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    -2 * q ≤ Real.log (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hratio : (1 - q)⁻¹ ≤ 1 + 2 * q := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hq (show 0 ≤ 1 - 2 * q by linarith)]
  linarith

theorem scan_avoidance_lower {q cap : ℝ} {m : ℕ}
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hm : q * (m : ℝ) ≤ cap) :
    Real.exp (-2 * cap) ≤ (1 - q) ^ m := by
  have hpos : 0 < 1 - q := by linarith
  calc
    Real.exp (-2 * cap) ≤ Real.exp ((m : ℝ) * Real.log (1 - q)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (scan_log_one_sub_lower hq hq')
        (Nat.cast_nonneg (α := ℝ) m)
      linarith
    _ = (1 - q) ^ m := by rw [Real.exp_nat_mul, Real.exp_log hpos]

namespace ScanLevel

variable {p : ℝ} (A : ScanLevel p)

def total (t : ℕ) : ℕ := A.counts t true + A.counts t false

def scaled (t : ℕ) (u : Bool) : ℝ := p * A.counts t u

def mass (t : ℕ) : ℝ := p * A.total t

def lead (t : ℕ) : ℝ := A.scaled t true - A.scaled t false

def minor (t : ℕ) : ℝ := min (A.scaled t true) (A.scaled t false)

@[simp] theorem mass_zero : A.mass 0 = 0 := by
  simp [mass, total, A.counts_zero]

@[simp] theorem lead_zero : A.lead 0 = 0 := by
  simp [lead, scaled, A.counts_zero]

theorem mass_eq_scaled (t : ℕ) : A.mass t = A.scaled t true + A.scaled t false := by
  simp [mass, total, scaled, Nat.cast_add, mul_add]

theorem mass_eq_abs_lead_add_two_minor (t : ℕ) :
    A.mass t = |A.lead t| + 2 * A.minor t := by
  rw [A.mass_eq_scaled]
  unfold lead minor
  rcases le_total (A.scaled t true) (A.scaled t false) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem scaled_mono (u : Bool) : Monotone fun t => A.scaled t u := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast A.counts_mono u hab) A.p_pos.le

theorem mass_mono : Monotone A.mass := by
  intro a b hab
  rw [A.mass_eq_scaled, A.mass_eq_scaled]
  exact add_le_add (A.scaled_mono true hab) (A.scaled_mono false hab)

theorem c_rate_le_p : p * A.c ≤ p := by
  have h : A.c ≤ 1 := by linarith [A.c_le_half]
  simpa using mul_le_mul_of_nonneg_left h A.p_pos.le

theorem base_pos : 0 < 1 - p * A.c := by
  linarith [A.c_rate_le_p, A.p_le_half]

def lambda : ℝ := (1 - p) / (1 - p * A.c)

theorem lambda_pos : 0 < A.lambda :=
  div_pos (by linarith [A.p_le_half]) A.base_pos

theorem one_sub_lambda_lower : p / 2 ≤ 1 - A.lambda := by
  have h : 1 - A.lambda = p * (1 - A.c) / (1 - p * A.c) := by
    unfold lambda
    field_simp [A.base_pos.ne']
    ring
  rw [h, le_div_iff₀ A.base_pos]
  nlinarith [mul_nonneg (show 0 ≤ p / 2 by linarith [A.p_pos])
    (mul_nonneg A.p_pos.le A.c_nonneg),
    mul_nonneg A.p_pos.le (sub_nonneg.mpr A.c_le_half)]

theorem one_sub_lambda_upper : 1 - A.lambda ≤ p := by
  unfold lambda
  rw [sub_le_comm, le_div_iff₀ A.base_pos]
  have h : 0 ≤ (1 - p) * (p * A.c) :=
    mul_nonneg (by linarith [A.p_le_half]) (mul_nonneg A.p_pos.le A.c_nonneg)
  nlinarith

theorem lambda_lt_one : A.lambda < 1 := by
  linarith [A.one_sub_lambda_lower, A.p_pos]

def C (t : ℕ) : ℝ := (1 - p * A.c) ^ A.total t

def R (t : ℕ) (u : Bool) : ℝ := A.lambda ^ A.counts t (!u)

def gap (t : ℕ) : ℝ := A.R t true - A.R t false

@[simp] theorem gap_zero : A.gap 0 = 0 := by
  simp [gap, R, A.counts_zero]

def bias (t : ℕ) : ℝ := A.blockers t true - A.blockers t false

def rate (t : ℕ) (u : Bool) : ℝ :=
  A.z / 2 * A.C t * A.R t u * A.blockers t u

theorem C_nonneg (t : ℕ) : 0 ≤ A.C t := pow_nonneg A.base_pos.le _

theorem C_le_one (t : ℕ) : A.C t ≤ 1 :=
  pow_le_one₀ A.base_pos.le (by linarith [mul_nonneg A.p_pos.le A.c_nonneg])

theorem R_nonneg (t : ℕ) (u : Bool) : 0 ≤ A.R t u := pow_nonneg A.lambda_pos.le _

theorem R_le_one (t : ℕ) (u : Bool) : A.R t u ≤ 1 :=
  pow_le_one₀ A.lambda_pos.le A.lambda_lt_one.le

/-- Factor the product for same- and opposite-sign blockers within the level. -/
theorem rate_eq_unfactored (t : ℕ) (u : Bool) :
    A.rate t u = A.z / 2 * (1 - p * A.c) ^ A.counts t u *
      (1 - p) ^ A.counts t (!u) * A.blockers t u := by
  have hb : (1 - p * A.c) * A.lambda = 1 - p := by
    unfold lambda
    field_simp [A.base_pos.ne']
  have ht : A.total t = A.counts t u + A.counts t (!u) := by
    cases u <;> simp [total, Nat.add_comm]
  unfold rate C R
  rw [ht, pow_add, ← hb, mul_pow]
  ring

theorem rate_nonneg (t : ℕ) (u : Bool) : 0 ≤ A.rate t u := by
  unfold rate
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [A.z_nonneg])
    (A.C_nonneg t)) (A.R_nonneg t u)) (A.blockers_nonneg t u)

theorem rate_le_half_z (t : ℕ) (u : Bool) : A.rate t u ≤ A.z / 2 := by
  have hz : 0 ≤ A.z / 2 := by linarith [A.z_nonneg]
  unfold rate
  calc
    _ ≤ A.z / 2 * A.C t * A.R t u * 1 := by
      exact mul_le_mul_of_nonneg_left (A.blockers_le_one t u)
        (mul_nonneg (mul_nonneg hz (A.C_nonneg t)) (A.R_nonneg t u))
    _ ≤ A.z / 2 * A.C t * 1 := by
      rw [mul_one (A.z / 2 * A.C t * A.R t u)]
      exact mul_le_mul_of_nonneg_left (A.R_le_one t u) (mul_nonneg hz (A.C_nonneg t))
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (A.C_le_one t) hz

/-- Change in the availability gap if the next position accepts the indicated sign. -/
def gapIncrement (t : ℕ) (u : Bool) : ℝ :=
  if u then (1 - A.lambda) * A.R t false else -(1 - A.lambda) * A.R t true

theorem gap_change (t : ℕ) (u : Bool)
    (hu : A.counts (t + 1) u = A.counts t u + 1)
    (hother : A.counts (t + 1) (!u) = A.counts t (!u)) :
    A.gap (t + 1) - A.gap t = A.gapIncrement t u := by
  cases u <;> simp_all [gap, R, gapIncrement, pow_succ] <;> ring

theorem abs_gapIncrement_le (t : ℕ) (u : Bool) : |A.gapIncrement t u| ≤ p := by
  have h0 : 0 ≤ 1 - A.lambda := by linarith [A.lambda_lt_one]
  have hu (v : Bool) : (1 - A.lambda) * A.R t v ≤ p :=
    (mul_le_of_le_one_right h0 (A.R_le_one t v)).trans A.one_sub_lambda_upper
  cases u
  · change |-(1 - A.lambda) * A.R t true| ≤ p
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg h0 (A.R_nonneg t true))]
    exact hu true
  · change |(1 - A.lambda) * A.R t false| ≤ p
    rw [abs_of_nonneg (mul_nonneg h0 (A.R_nonneg t false))]
    exact hu false

def gapDrift (t : ℕ) : ℝ :=
  A.rate t true * A.gapIncrement t true + A.rate t false * A.gapIncrement t false

def massDrift (t : ℕ) : ℝ := p * (A.rate t true + A.rate t false)

def leadDrift (t : ℕ) : ℝ := p * (A.rate t true - A.rate t false)

/-- Exact cancellation: the internal factor is the same for both signs. -/
theorem gapDrift_eq (t : ℕ) :
    A.gapDrift t = A.z / 2 * (1 - A.lambda) * A.C t * A.R t true * A.R t false *
      A.bias t := by
  simp [gapDrift, rate, gapIncrement, bias]
  ring

theorem commonFactor_eq (t : ℕ) : A.C t * A.R t true * A.R t false = (1 - p) ^ A.total t := by
  have hb : (1 - p * A.c) * A.lambda = 1 - p := by
    unfold lambda
    field_simp [A.base_pos.ne']
  simp only [C, R, Bool.not_true, Bool.not_false]
  rw [mul_assoc, ← pow_add, Nat.add_comm (A.counts t false), ← total, ← mul_pow, hb]

theorem gapDrift_eq_power (t : ℕ) :
    A.gapDrift t = A.z / 2 * (1 - A.lambda) * (1 - p) ^ A.total t * A.bias t := by
  rw [A.gapDrift_eq, ← A.commonFactor_eq]
  ring

theorem gap_pos_iff (t : ℕ) : 0 < A.gap t ↔ A.counts t false < A.counts t true := by
  change 0 < A.lambda ^ A.counts t false - A.lambda ^ A.counts t true ↔ _
  rw [sub_pos, pow_lt_pow_iff_right_of_lt_one₀ A.lambda_pos A.lambda_lt_one]

theorem gap_pos_iff_lead_pos (t : ℕ) : 0 < A.gap t ↔ 0 < A.lead t := by
  rw [A.gap_pos_iff, lead, sub_pos, scaled, scaled, mul_lt_mul_iff_right₀ A.p_pos]
  norm_cast

theorem massDrift_nonneg (t : ℕ) : 0 ≤ A.massDrift t :=
  mul_nonneg A.p_pos.le (add_nonneg (A.rate_nonneg t true) (A.rate_nonneg t false))

theorem massDrift_le (t : ℕ) : A.massDrift t ≤ p * A.z := by
  unfold massDrift
  apply mul_le_mul_of_nonneg_left _ A.p_pos.le
  linarith [A.rate_le_half_z t true, A.rate_le_half_z t false]

theorem mass_le_exposure {n m : ℕ} {e : ℝ}
    (h : ScanPrefixError n e A.mass A.massDrift) (hm : m ≤ n) :
    A.mass m ≤ p * (m : ℝ) * A.z + e := by
  have hsum : (∑ t ∈ Finset.range m, A.massDrift t) ≤ (m : ℝ) * (p * A.z) := by
    simpa using (Finset.sum_le_sum (s := Finset.range m)
      (f := A.massDrift) (g := fun _ => p * A.z) fun t _ => A.massDrift_le t)
  linarith [h.upper hm]

theorem null_gap_bound {n : ℕ} {e : ℝ}
    (hD : ∀ t < n, A.blockers t true = A.blockers t false)
    (herr : ScanPrefixError n e A.gap A.gapDrift) {m : ℕ} (hm : m ≤ n) :
    |A.gap m| ≤ e := by
  have hsum : (∑ t ∈ Finset.range m, A.gapDrift t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [A.gapDrift_eq, bias, hD t ((Finset.mem_range.mp ht).trans_le hm), sub_self, mul_zero]
  simpa [hsum] using herr m hm

theorem null_lead_bound {n : ℕ} {e : ℝ}
    (hD : ∀ t < n, A.blockers t true = A.blockers t false)
    (hgap : ScanPrefixError n e A.gap A.gapDrift)
    (hlead : ScanPrefixError n e A.lead A.leadDrift) :
    |A.lead n| ≤ (1 + p * (n : ℝ) * A.z / 2) * e := by
  have ht (t : ℕ) (ht : t < n) :
      |A.leadDrift t| ≤ p * (A.z / 2) * e := by
    have heq : A.leadDrift t =
        p * (A.z / 2) * (A.C t * A.blockers t false) * A.gap t := by
      simp only [leadDrift, rate, hD t ht, gap]
      ring
    have hpz : 0 ≤ p * (A.z / 2) := mul_nonneg A.p_pos.le (by linarith [A.z_nonneg])
    have hCD : 0 ≤ A.C t * A.blockers t false :=
      mul_nonneg (A.C_nonneg t) (A.blockers_nonneg t false)
    have hCD' : A.C t * A.blockers t false ≤ 1 :=
      (mul_le_of_le_one_right (A.C_nonneg t) (A.blockers_le_one t false)).trans
        (A.C_le_one t)
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hpz hCD)]
    exact mul_le_mul ((mul_le_of_le_one_right hpz hCD'))
      (A.null_gap_bound hD hgap ht.le) (abs_nonneg _) hpz
  have hsum : |∑ t ∈ Finset.range n, A.leadDrift t| ≤ (n : ℝ) * (p * (A.z / 2) * e) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.range n)
      (f := fun t => |A.leadDrift t|) (g := fun _ => p * (A.z / 2) * e)
      fun t ht' => ht t (Finset.mem_range.mp ht'))
  calc
    |A.lead n| ≤ |A.lead n - (∑ t ∈ Finset.range n, A.leadDrift t)| +
        |∑ t ∈ Finset.range n, A.leadDrift t| := by
      simpa only [sub_add_cancel] using
        abs_add_le (A.lead n - ∑ t ∈ Finset.range n, A.leadDrift t)
          (∑ t ∈ Finset.range n, A.leadDrift t)
    _ ≤ e + (n : ℝ) * (p * (A.z / 2) * e) :=
      add_le_add (hlead n le_rfl) hsum
    _ = _ := by ring

theorem null_mass_bound {n : ℕ} {e minority : ℝ}
    (hD : ∀ t < n, A.blockers t true = A.blockers t false)
    (hgap : ScanPrefixError n e A.gap A.gapDrift)
    (hlead : ScanPrefixError n e A.lead A.leadDrift)
    (hminor : A.minor n ≤ minority) :
    A.mass n ≤ (1 + p * (n : ℝ) * A.z / 2) * e + 2 * minority := by
  rw [A.mass_eq_abs_lead_add_two_minor]
  linarith [A.null_lead_bound hD hgap hlead]

/-- Level zero only uses a one-sign drift lower bound, not the two-sign formula. -/
theorem seed_lead {n start : ℕ} {e floor target : ℝ} (rate₀ : ℕ → ℝ)
    (hstart : start ≤ n) (hzero : ∀ t, A.counts t false = 0)
    (herr : ScanPrefixError n e A.mass (fun t => p * rate₀ t))
    (hrate : ∀ t < start, floor ≤ rate₀ t)
    (hbudget : target + e ≤ (start : ℝ) * (p * floor)) :
    ∀ m, start ≤ m → target ≤ A.lead m := by
  intro m hm
  have hsum := scan_sum_const_lower (m := start) (l := p * floor)
    (fun t => p * rate₀ t) (fun t ht => mul_le_mul_of_nonneg_left (hrate t ht) A.p_pos.le)
  have hseed : target ≤ A.mass start := by linarith [herr.lower hstart]
  have heq : A.lead m = A.mass m := by simp [lead, mass, scaled, total, hzero m]
  rw [heq]
  exact hseed.trans (A.mass_mono hm)

/-- A uniform upper edge-rate bound gives a constant floor through the seed deadline. -/
theorem seed_lead_of_avoidance {n start : ℕ} {e q target : ℝ} (rate₀ : ℕ → ℝ)
    (hstart : start ≤ n) (hzero : ∀ t, A.counts t false = 0)
    (herr : ScanPrefixError n e A.mass (fun t => p * rate₀ t))
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hrate : ∀ t < start, A.z * (1 - q) ^ t ≤ rate₀ t)
    (hbudget : target + e ≤ (start : ℝ) * (p * (A.z * (1 - q) ^ start))) :
    ∀ m, start ≤ m → target ≤ A.lead m := by
  refine A.seed_lead rate₀ hstart hzero herr (fun t ht => ?_) hbudget
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by linarith) (by linarith) ht.le) A.z_nonneg).trans (hrate t ht)

/-- Once plus has exceeded the minority cap, monotonicity makes the lead persistent. -/
theorem persistent_lead {start n : ℕ} {target minority wanted : ℝ}
    (hgap : 0 < A.gap start) (hmass : target ≤ A.mass start)
    (hcap : ∀ m ≤ n, A.minor m ≤ minority)
    (hstrict : minority < target / 2) (hbudget : wanted ≤ target / 2 - minority) :
    ∀ m, start ≤ m → m ≤ n → wanted ≤ A.lead m := by
  have hsign : A.scaled start false ≤ A.scaled start true :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast ((A.gap_pos_iff start).mp hgap).le) A.p_pos.le
  have hplus : target / 2 ≤ A.scaled start true := by
    rw [A.mass_eq_scaled] at hmass
    linarith
  intro m hstart hm
  have hplus' := hplus.trans (A.scaled_mono true hstart)
  have hminus : A.scaled m false ≤ minority := by
    by_contra! h
    have hc := (lt_min (hstrict.trans_le hplus') h).not_ge (hcap m hm)
    exact hc
  unfold lead
  linarith

end ScanLevel

/-- Finite-time budgets for passing a lead through one positive level.
`start` is the previous deadline, `unit` the first substantial exposure, and
`stop` the deadline at this level. The bias lower bound is only needed before
`stop`; after that only the minority cap is used. -/
structure ScanExposure {p : ℝ} (A : ScanLevel p) (e : ℝ)
    (start unit stop : ℕ) (early bias gap target : ℝ) : Prop where
  start_le_unit : start ≤ unit
  unit_le_stop : unit ≤ stop
  early_nonneg : 0 ≤ early
  bias_nonneg : 0 ≤ bias
  gap_pos : 0 < gap
  early_bound : ∀ t < start, -early ≤ A.bias t
  late_bound : ∀ t, start ≤ t → t < stop → bias ≤ A.bias t
  plus_floor : ∀ t, unit ≤ t → t < stop → 1 / 2 ≤ A.blockers t true
  unit_budget : p * (unit : ℝ) * A.z + e ≤ 2
  gap_budget : gap + e + (start : ℝ) * (p * A.z / 2 * early) ≤
    ((unit - start : ℕ) : ℝ) * (p * A.z / 4 * Real.exp (-4) * bias)
  self_budget : A.c * target ≤ 1 / 4
  count_budget : target + e ≤ ((stop - unit : ℕ) : ℝ) * (p * A.z / 8 * gap)

namespace ScanLevel

variable {p : ℝ} (A : ScanLevel p)

/-- The availability advantage persists throughout the amplification period. -/
theorem availability_gap {n start unit stop : ℕ} {e early bias gap target : ℝ}
    (hstop : stop ≤ n) (h : ScanExposure A e start unit stop early bias gap target)
    (hgap : ScanPrefixError n e A.gap A.gapDrift)
    (hmass : ScanPrefixError n e A.mass A.massDrift) :
    ∀ m, unit ≤ m → m ≤ stop → gap ≤ A.gap m := by
  have hp0 : 0 ≤ 1 - p := by linarith [A.p_le_half]
  have hp1 : 1 - p ≤ 1 := by linarith [A.p_pos]
  have hz : 0 ≤ A.z / 2 := by linarith [A.z_nonneg]
  have hl : 0 ≤ 1 - A.lambda := by linarith [A.lambda_lt_one]
  have hcost (t : ℕ) (ht : t < start) :
      -(p * A.z / 2 * early) ≤ A.gapDrift t := by
    have h0 : 0 ≤ A.z / 2 * (1 - A.lambda) * (1 - p) ^ A.total t :=
      mul_nonneg (mul_nonneg hz hl) (pow_nonneg hp0 _)
    have h1 : A.z / 2 * (1 - A.lambda) * (1 - p) ^ A.total t ≤ p * A.z / 2 := by
      calc
        _ ≤ A.z / 2 * (1 - A.lambda) :=
          mul_le_of_le_one_right (mul_nonneg hz hl) (pow_le_one₀ hp0 hp1)
        _ ≤ A.z / 2 * p := mul_le_mul_of_nonneg_left A.one_sub_lambda_upper hz
        _ = _ := by ring
    rw [A.gapDrift_eq_power]
    calc
      _ = p * A.z / 2 * (-early) := by ring
      _ ≤ A.z / 2 * (1 - A.lambda) * (1 - p) ^ A.total t * (-early) :=
        mul_le_mul_of_nonpos_right h1 (neg_nonpos.mpr h.early_nonneg)
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.early_bound t ht) h0
  have hgain (t : ℕ) (ha : start ≤ t) (ht : t < unit) :
      p * A.z / 4 * Real.exp (-4) * bias ≤ A.gapDrift t := by
    have hu : t ≤ n := ht.le.trans (h.unit_le_stop.trans hstop)
    have hexpo := A.mass_le_exposure hmass hu
    have hpt : p * (t : ℝ) * A.z ≤ p * (unit : ℝ) * A.z := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le) A.p_pos.le) A.z_nonneg
    have hm : p * (A.total t : ℝ) ≤ 2 := by
      change A.mass t ≤ _
      linarith [h.unit_budget]
    have hpow : Real.exp (-4) ≤ (1 - p) ^ A.total t := by
      convert scan_avoidance_lower A.p_pos.le A.p_le_half hm using 1
      norm_num
    rw [A.gapDrift_eq_power]
    calc
      _ = A.z / 2 * (p / 2) * Real.exp (-4) * bias := by ring
      _ ≤ _ := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left A.one_sub_lambda_lower hz) hpow
            (Real.exp_pos _).le (mul_nonneg hz hl))
          (h.late_bound t ha (ht.trans_le h.unit_le_stop)) h.bias_nonneg
          (mul_nonneg (mul_nonneg hz hl) (pow_nonneg hp0 _))
  have hafter (t : ℕ) (ht : unit ≤ t) (ht' : t < stop) : 0 ≤ A.gapDrift t := by
    rw [A.gapDrift_eq_power]
    exact mul_nonneg (mul_nonneg (mul_nonneg hz hl) (pow_nonneg hp0 _))
      (h.bias_nonneg.trans (h.late_bound t (h.start_le_unit.trans ht) ht'))
  intro m hunit hm
  have hsum0 := scan_sum_const_lower A.gapDrift hcost
  have hsum1 := scan_sum_split_lower A.gapDrift h.start_le_unit hsum0 hgain
  have hsum2 := scan_sum_split_lower A.gapDrift hunit hsum1
    (fun t ht ht' => hafter t ht (ht'.trans_le hm))
  linarith [hgap.lower (hm.trans hstop), h.gap_budget]

/-- A sustained availability advantage forces the desired count by the deadline. -/
theorem amplified_mass {n start unit stop : ℕ} {e early bias gap target : ℝ}
    (hstop : stop ≤ n) (h : ScanExposure A e start unit stop early bias gap target)
    (hgap : ScanPrefixError n e A.gap A.gapDrift)
    (hmass : ScanPrefixError n e A.mass A.massDrift) :
    target ≤ A.mass stop := by
  by_contra! hsmall
  have hlarge (t : ℕ) (ht : unit ≤ t) (ht' : t < stop) :
      p * A.z / 8 * gap ≤ A.massDrift t := by
    have hm := (A.mass_mono ht'.le).trans hsmall.le
    have hc : p * A.c * (A.total t : ℝ) ≤ 1 / 4 := by
      calc
        _ = A.c * A.mass t := by unfold mass; ring
        _ ≤ A.c * target := mul_le_mul_of_nonneg_left hm A.c_nonneg
        _ ≤ _ := h.self_budget
    have hC : 1 / 2 ≤ A.C t := by
      have hpow := scan_avoidance_lower (mul_nonneg A.p_pos.le A.c_nonneg)
        (A.c_rate_le_p.trans A.p_le_half) hc
      have he := Real.add_one_le_exp (-2 * (1 / 4 : ℝ))
      apply le_trans _ hpow
      linarith
    have hR : gap ≤ A.R t true := by
      have hg := A.availability_gap hstop h hgap hmass t ht ht'.le
      unfold ScanLevel.gap at hg
      linarith [A.R_nonneg t false]
    have hD := h.plus_floor t ht ht'
    have hr : A.z / 8 * gap ≤ A.rate t true := by
      unfold rate
      calc
        _ = A.z / 2 * (1 / 2) * gap * (1 / 2) := by ring
        _ ≤ _ := by
          have hz : 0 ≤ A.z / 2 := by linarith [A.z_nonneg]
          have hC0 := mul_nonneg hz (A.C_nonneg t)
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hC hz) hR h.gap_pos.le hC0)
            hD (by norm_num) (mul_nonneg hC0 (A.R_nonneg t true))
    unfold massDrift
    calc
      _ = p * (A.z / 8 * gap) := by ring
      _ ≤ p * A.rate t true := mul_le_mul_of_nonneg_left hr A.p_pos.le
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (A.rate_nonneg t false))
          A.p_pos.le
  have hsum0 := scan_sum_const_lower A.massDrift (m := unit) (l := 0)
    (fun t _ => A.massDrift_nonneg t)
  simp only [mul_zero] at hsum0
  have hsum := scan_sum_split_lower A.massDrift h.unit_le_stop hsum0 hlarge
  linarith [hmass.lower hstop, h.count_budget]

end ScanLevel

/-- The last-level null bound together with arbitrary upper bounds on earlier levels. -/
theorem scan_null_total_bound {p e minority earlier : ℝ} {n k : ℕ}
    (A : ℕ → ScanLevel p)
    (hD : ∀ t < n, (A k).blockers t true = (A k).blockers t false)
    (hgap : ScanPrefixError n e (A k).gap (A k).gapDrift)
    (hlead : ScanPrefixError n e (A k).lead (A k).leadDrift)
    (hminor : (A k).minor n ≤ minority) (hcap : ∀ i < k, (A i).mass n ≤ earlier) :
    ∑ i ∈ Finset.range (k + 1), (A i).mass n ≤
      (k : ℝ) * earlier + (1 + p * (n : ℝ) * (A k).z / 2) * e + 2 * minority := by
  have hsum : (∑ i ∈ Finset.range k, (A i).mass n) ≤ (k : ℝ) * earlier := by
    simpa using (Finset.sum_le_sum (s := Finset.range k)
      (f := fun i => (A i).mass n) (g := fun _ => earlier)
      fun i hi => hcap i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_succ]
  linarith [(A k).null_mass_bound hD hgap hlead hminor]

/-- Specialization of the null bound using `np zₖ² = 1` and `L/√d = L zₖ`.
The error multiplier `K` makes the accumulated-error constant explicit. -/
theorem scan_null_scaled_bound {p e L r K : ℝ} {n k : ℕ}
    (A : ℕ → ScanLevel p)
    (hD : ∀ t < n, (A k).blockers t true = (A k).blockers t false)
    (hgap : ScanPrefixError n e (A k).gap (A k).gapDrift)
    (hlead : ScanPrefixError n e (A k).lead (A k).leadDrift)
    (hminor : (A k).minor n ≤ 10 * L)
    (hcap : ∀ i < k, (A i).mass n ≤ 12 * L ^ 3)
    (hscale : p * (n : ℝ) * (A k).z ^ 2 = 1)
    (hz : (A k).z ≤ 1) (hr : 0 ≤ r) (hrL : r ≤ L) (hK : 0 ≤ K)
    (he : e ≤ K * (r * (A k).z + L * (A k).z)) :
    ∑ i ∈ Finset.range (k + 1), (A i).mass n ≤
      (k : ℝ) * (12 * L ^ 3) + (3 * K + 20) * L := by
  have hp := (A k).p_pos.le
  have hz0 := (A k).z_nonneg
  have hL := hr.trans hrL
  have hcoef : 0 ≤ 1 + p * (n : ℝ) * (A k).z / 2 := by positivity
  have hscale' : (1 + p * (n : ℝ) * (A k).z / 2) * (A k).z = (A k).z + 1 / 2 := by
    linear_combination (1 / 2 : ℝ) * hscale
  have herror : (1 + p * (n : ℝ) * (A k).z / 2) * e ≤ 3 * K * L := by
    calc
      _ ≤ (1 + p * (n : ℝ) * (A k).z / 2) * (K * (r * (A k).z + L * (A k).z)) :=
        mul_le_mul_of_nonneg_left he hcoef
      _ = K * (((1 + p * (n : ℝ) * (A k).z / 2) * (A k).z) * (r + L)) := by ring
      _ = K * (((A k).z + 1 / 2) * (r + L)) := by rw [hscale']
      _ ≤ K * ((3 / 2) * (2 * L)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (show (A k).z + 1 / 2 ≤ 3 / 2 by linarith)
          (show r + L ≤ 2 * L by linarith) (add_nonneg hr hL) (by norm_num)) hK
      _ = _ := by ring
  linarith [scan_null_total_bound A hD hgap hlead hminor hcap]

/-- Induction over positive levels. The exposure hypotheses at level `i` may
use the lead at `i-1` but not any conclusion about level `i` itself. -/
theorem scan_alternative_passage {p L : ℝ} {n k : ℕ} (A : ℕ → ScanLevel p) (hk : 0 < k)
    (deadline unit : ℕ → ℕ) (error early bias gap : ℕ → ℝ) (hL : 1 ≤ L)
    (hstop : ∀ i ≤ k, deadline i ≤ n) (hlast : deadline k = n)
    (hbase : ∀ m, deadline 0 ≤ m → m ≤ n → 1 / 4 ≤ (A 0).lead m)
    (hgap : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (error i) (A i).gap (A i).gapDrift)
    (hmass : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (error i) (A i).mass (A i).massDrift)
    (hcap : ∀ i, 0 < i → i < k → ∀ m ≤ n, (A i).minor m ≤ 10 * L)
    (hexposure : ∀ i, 0 < i → i ≤ k →
      (∀ m, deadline (i - 1) ≤ m → m ≤ n → 1 / 4 ≤ (A (i - 1)).lead m) →
      ScanExposure (A i) (error i) (deadline (i - 1)) (unit i) (deadline i)
        (early i) (bias i) (gap i) (if i < k then 100 * L else L ^ 5)) :
    (∀ i < k, ∀ m, deadline i ≤ m → m ≤ n → 1 / 4 ≤ (A i).lead m) ∧
      (∀ i, 0 < i → i < k → 100 * L ≤ (A i).mass (deadline i)) ∧ L ^ 5 ≤ (A k).mass n := by
  have hlead : ∀ i < k, ∀ m, deadline i ≤ m → m ≤ n → 1 / 4 ≤ (A i).lead m := by
    intro i hi
    induction i with
    | zero => exact hbase
    | succ i ih =>
      have hip : 0 < i + 1 := Nat.succ_pos _
      have hik := hi.le
      have h := hexposure (i + 1) hip hik (ih (by omega))
      rw [ite_eq_left hi] at h
      have hg := (A (i+1)).availability_gap (hstop _ hik) h (hgap _ hip hik) (hmass _ hip hik)
        (deadline (i+1)) h.unit_le_stop le_rfl
      have hm := (A (i+1)).amplified_mass (hstop _ hik) h (hgap _ hip hik) (hmass _ hip hik)
      exact (A (i+1)).persistent_lead (h.gap_pos.trans_le hg) hm
        (hcap _ hip hi) (by linarith) (by linarith)
  have h := hexposure k hk le_rfl (hlead (k - 1) (by omega))
  rw [ite_eq_right (lt_irrefl k)] at h
  have hm := (A k).amplified_mass (hstop k le_rfl) h (hgap k hk le_rfl) (hmass k hk le_rfl)
  refine ⟨hlead, ?_, hlast ▸ hm⟩
  intro i hi hik
  have h := hexposure i hi hik.le (hlead (i - 1) (by omega))
  rw [ite_eq_left hik] at h
  exact (A i).amplified_mass (hstop _ hik.le) h (hgap _ hi hik.le) (hmass _ hi hik.le)

end

end GreedyMIS
