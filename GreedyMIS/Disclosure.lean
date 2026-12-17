module

public import GreedyMIS.DisclosureFields

@[expose] public section

namespace GreedyMIS.Disclosure

noncomputable section

open Finset

def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem indicator_nonneg (b : Bool) : 0 ≤ indicator b := by cases b <;> norm_num [indicator]

def binaryMean (weights f : Bool → ℝ) : ℝ :=
  weights true * f true + weights false * f false

namespace Path

variable {p : Path} {t : ℝ} {m : ℕ}

def Derivatives.fieldEnergy (d : p.Derivatives t m) (ρ : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), ρ ^ (2 * j) * d.fieldDot j ^ 2

def linkEnergy (m : ℕ) (ρ L : ℝ) (terminal : ℕ → Bool) : ℝ :=
  L ^ 2 * ∑ j ∈ range (m + 1), ρ ^ (2 * j) * indicator (terminal j)

def Derivatives.energy (d : p.Derivatives t m) (ρ L : ℝ) (terminal : ℕ → Bool) : ℝ :=
  d.fieldEnergy ρ + linkEnergy m ρ L terminal

/-- Local fixed-past link bounds. The underlying fields may have arbitrary derivatives. -/
structure Bounds (d : p.Derivatives t m) (θ L : ℝ) (terminal : ℕ → Bool) : Prop where
  theta_nonneg : 0 ≤ θ
  large : 4 ≤ L
  decay : 2 * θ ≤ 1 / L
  link_abs : ∀ j ≤ m, |p.link j t| ≤ 2 * θ
  link_dot_abs : ∀ j ≤ m, |d.linkDot j| ≤ 2 * indicator (terminal j)

variable {d : p.Derivatives t m} {θ L : ℝ} {terminal : ℕ → Bool}

theorem Bounds.L_pos (h : Bounds d θ L terminal) : 0 < L :=
  lt_of_lt_of_le (by norm_num) h.large

theorem Bounds.rate_le_half (h : Bounds d θ L terminal) : 2 / L ≤ 1 / 2 := by
  apply (div_le_iff₀ h.L_pos).mpr
  linarith [h.large]

/-- The local link hypotheses follow from the noisy-product coefficients and
their derivatives (with nonterminal coefficients locally constant). -/
theorem Bounds.of_binary_links (d : p.Derivatives t m) (hθ : 0 ≤ θ) (hL : 4 ≤ L)
    (hdecay : 2 * θ ≤ 1 / L) (β : ℕ → ℝ → ℝ) (βdot : ℕ → ℝ)
    (hlink : ∀ j ≤ m, p.link j = fun z => linkField (β j z))
    (hβ : ∀ j ≤ m, |β j t| ≤ θ)
    (hβderiv : ∀ j ≤ m, HasDerivAt (β j) (βdot j) t)
    (hβdot : ∀ j ≤ m, |βdot j| ≤ indicator (terminal j)) :
    Bounds d θ L terminal := by
  have hsmall : θ ≤ 1 / 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hL]
  refine ⟨hθ, hL, hdecay, ?_, ?_⟩
  · intro j hj
    rw [hlink j hj]
    exact (linkField_abs_le ((hβ j hj).trans hsmall)).trans (by linarith [hβ j hj])
  · intro j hj
    have hloc := (hβ j hj).trans hsmall
    have hd : HasDerivAt (p.link j) (βdot j / (1 - (β j t) ^ 2)) t := by
      rw [hlink j hj]
      exact hasDerivAt_parameterized_linkField (hloc.trans_lt (by norm_num)) (hβderiv j hj)
    rw [(d.link_hasDerivAt j hj).deriv.symm.trans hd.deriv]
    exact (abs_linkField_derivative_le hloc).trans (by linarith [hβdot j hj])

theorem Derivatives.fieldEnergy_nonneg (d : p.Derivatives t m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ d.fieldEnergy ρ :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)

theorem linkEnergy_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℝ) (terminal : ℕ → Bool) :
    0 ≤ linkEnergy m ρ L terminal :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg hρ _) (indicator_nonneg _))

theorem Derivatives.energy_nonneg (d : p.Derivatives t m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L : ℝ) (terminal : ℕ → Bool) : 0 ≤ d.energy ρ L terminal :=
  add_nonneg (d.fieldEnergy_nonneg hρ) (linkEnergy_nonneg hρ L terminal)

theorem Derivatives.fieldDot_le_sqrt_energy (d : p.Derivatives t m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L : ℝ) (terminal : ℕ → Bool) {j : ℕ} (hj : j ≤ m) :
    ρ ^ j * |d.fieldDot j| ≤ Real.sqrt (d.energy ρ L terminal) := by
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (d.energy_nonneg hρ L terminal), mul_pow, ← pow_mul, Nat.mul_comm j 2, sq_abs]
  have h : ρ ^ (2 * j) * d.fieldDot j ^ 2 ≤ d.fieldEnergy ρ :=
    single_le_sum (fun i _ => mul_nonneg (pow_nonneg hρ _) (sq_nonneg _))
      (mem_range.mpr (by omega))
  exact h.trans (le_add_of_nonneg_right (linkEnergy_nonneg hρ L terminal))

theorem Bounds.linkDot_le_sqrt_energy (h : Bounds d θ L terminal) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {j : ℕ} (hj : j ≤ m) :
    ρ ^ j * |d.linkDot j| ≤ (2 / L) * Real.sqrt (d.energy ρ L terminal) := by
  cases hterm : terminal j with
  | false =>
    have hzero : |d.linkDot j| ≤ 0 := by simpa [indicator, hterm] using h.link_dot_abs j hj
    rw [le_antisymm hzero (abs_nonneg _), mul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) h.L_pos.le) (Real.sqrt_nonneg _)
  | true =>
    have hsingle : ρ ^ (2 * j) ≤ ∑ i ∈ range (m + 1), ρ ^ (2 * i) * indicator (terminal i) := by
      have hsum : ρ ^ (2 * j) * indicator (terminal j) ≤ _ :=
        single_le_sum (fun i _ => mul_nonneg (pow_nonneg hρ (2 * i)) (indicator_nonneg (terminal i)))
          (mem_range.mpr (by omega : j < m + 1))
      simpa [indicator, hterm] using hsum
    have hroot : L * ρ ^ j ≤ Real.sqrt (d.energy ρ L terminal) := by
      apply (sq_le_sq₀ (mul_nonneg h.L_pos.le (pow_nonneg hρ _)) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (d.energy_nonneg hρ L terminal), mul_pow, ← pow_mul, Nat.mul_comm j 2]
      exact (mul_le_mul_of_nonneg_left hsingle (sq_nonneg L)).trans
        (le_add_of_nonneg_left (d.fieldEnergy_nonneg hρ))
    have hdot : |d.linkDot j| ≤ 2 := by simpa [hterm, indicator] using h.link_dot_abs j hj
    calc
      ρ ^ j * |d.linkDot j| ≤ ρ ^ j * 2 := mul_le_mul_of_nonneg_left hdot (pow_nonneg hρ _)
      _ = (2 / L) * (L * ρ ^ j) := by field_simp [h.L_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (div_nonneg (by norm_num) h.L_pos.le)

private theorem Bounds.weighted_dot_bounds (h : Bounds d θ L terminal) {j : ℕ} (hj : j ≤ m) :
    let B := Real.sqrt (d.energy (L * θ) L terminal)
    (2 * (2 * θ) ^ j) * |d.fieldDot j| ≤ 2 * (2 / L) ^ j * B ∧
      (2 * (2 * θ) ^ j) * |d.linkDot j| ≤ 2 * (2 / L) ^ j * ((2 / L) * B) := by
  dsimp only
  have hρ := mul_nonneg h.L_pos.le h.theta_nonneg
  have hr : 0 ≤ 2 / L := div_nonneg (by norm_num) h.L_pos.le
  have hpower : (2 * θ) ^ j = (2 / L) ^ j * (L * θ) ^ j := by
    rw [← mul_pow]
    congr 1
    field_simp [h.L_pos.ne']
  rw [hpower]
  constructor
  · rw [← mul_assoc, mul_assoc (2 * (2 / L) ^ j)]
    exact mul_le_mul_of_nonneg_left (d.fieldDot_le_sqrt_energy hρ L terminal hj) (by positivity)
  · rw [← mul_assoc, mul_assoc (2 * (2 / L) ^ j)]
    exact mul_le_mul_of_nonneg_left (h.linkDot_le_sqrt_energy hρ hj) (by positivity)

private theorem Bounds.wSlope_bound (h : Bounds d θ L terminal) (y : Bool)
    {j : ℕ} (hj : j ≤ m + 1) (w : ℝ) :
    |p.wSlope y j t w| ≤ 2 * (2 * θ) ^ j :=
  p.wSlope_abs_le y j t w (p.update_abs_le y t j (by positivity [h.theta_nonneg])
    (fun i hi => h.link_abs i (by omega)))

/-- The conditional score has a fixed-field term and a term from the moving field and link. -/
theorem Derivatives.abs_score_step (d : p.Derivatives t m) (y : Bool) {j : ℕ} (hj : j ≤ m)
    (s : Bool) {K A : ℝ} (hK : |p.fixedSlope y j t (p.arg j s t)| ≤ K) (hA₀ : 0 ≤ A)
    (hA : |p.wSlope y j t (p.arg j s t)| ≤ A) :
    |p.score y j s t| ≤ K + A * (|d.fieldDot j| + |d.linkDot j|) := by
  rw [d.score_eq y hj s]
  refine (abs_add_le _ _).trans (add_le_add hK ?_)
  rw [abs_mul]
  refine mul_le_mul hA ?_ (abs_nonneg _) hA₀
  simpa only [abs_mul, abs_sign, one_mul] using
    abs_add_le (d.fieldDot j) (sign s * d.linkDot j)

/-- Taking the half difference of the two scores, the fixed-field term and the
common field derivative both gain a factor of the link magnitude. -/
theorem Derivatives.abs_change_step (d : p.Derivatives t m) (y : Bool) {j : ℕ} (hj : j ≤ m)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ w, |p.wSlope y j t w| ≤ A) :
    |p.change y (j + 1) t| ≤ |p.link j t| * |p.change y j t| +
      2 * |p.link j t| * A * |d.fieldDot j| + A * |d.linkDot j| := by
  let wPlus := p.arg j true t
  let wMinus := p.arg j false t
  let F := p.fixedSlope y j t
  let S := p.wSlope y j t
  have hdist : |wPlus - wMinus| = 2 * |p.link j t| := p.abs_arg_sub j t
  have heq : p.change y (j + 1) t = (F wPlus - F wMinus) / 2 +
      (S wPlus - S wMinus) * d.fieldDot j / 2 + (S wPlus + S wMinus) * d.linkDot j / 2 := by
    rw [d.change_eq y hj, d.score_eq y hj true, d.score_eq y hj false]
    simp only [halfDiff, sign, Bool.false_eq_true, ite_false, ite_true]
    unfold wPlus wMinus F S
    ring
  have hF := d.fixedSlope_lipschitz y (by omega : j ≤ m + 1) wMinus wPlus
  have hS := p.wSlope_lipschitz y j t wMinus wPlus A hA₀ hA
  have hsum : |S wPlus + S wMinus| ≤ 2 * A := by
    linarith [abs_add_le (S wPlus) (S wMinus), hA wPlus, hA wMinus]
  rw [hdist] at hF hS
  have h₁ : |(F wPlus - F wMinus) / 2| ≤ |p.link j t| * |p.change y j t| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    convert hF using 1
    ring
  have h₂ : |(S wPlus - S wMinus) * d.fieldDot j / 2| ≤
      2 * |p.link j t| * A * |d.fieldDot j| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    convert mul_le_mul_of_nonneg_right hS (abs_nonneg (d.fieldDot j)) using 1
    ring
  have h₃ : |(S wPlus + S wMinus) * d.linkDot j / 2| ≤ A * |d.linkDot j| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    convert mul_le_mul_of_nonneg_right hsum (abs_nonneg (d.linkDot j)) using 1
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

private theorem Bounds.partial_score_bound (h : Bounds d θ L terminal) (y : Bool)
    {j : ℕ} (hj : j ≤ m) :
    ∀ s, |p.score y j s t| ≤ 8 * Real.sqrt (d.energy (L * θ) L terminal) *
      (1 - (2 / L) ^ (j + 1)) := by
  let r := 2 / L
  let B := Real.sqrt (d.energy (L * θ) L terminal)
  change ∀ s, |p.score y j s t| ≤ 8 * B * (1 - r ^ (j + 1))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hr : 0 ≤ r := div_nonneg (by norm_num) h.L_pos.le
  have hθ : 0 ≤ 2 * θ := mul_nonneg (by norm_num) h.theta_nonneg
  have hr₁ : r ≤ 1 := h.rate_le_half.trans (by norm_num)
  have hstep (k : ℕ) (hk : k ≤ m) (hf : ∀ w, |p.fixedSlope y k t w| ≤ 8 * B * (1 - r ^ k))
      (s : Bool) : |p.score y k s t| ≤ 8 * B * (1 - r ^ (k + 1)) := by
    obtain ⟨hl, hb⟩ := h.weighted_dot_bounds hk
    have hdrive : (2 * (2 * θ) ^ k) * (|d.fieldDot k| + |d.linkDot k|) ≤ 4 * r ^ k * B := by
      have hBr : r * B ≤ B := by simpa using mul_le_mul_of_nonneg_right hr₁ hB
      rw [mul_add]
      calc
        _ ≤ 2 * r ^ k * B + 2 * r ^ k * (r * B) := add_le_add hl hb
        _ ≤ 2 * r ^ k * B + 2 * r ^ k * B :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hBr (by positivity))
        _ = _ := by ring
    calc
      _ ≤ 8 * B * (1 - r ^ k) + (2 * (2 * θ) ^ k) *
          (|d.fieldDot k| + |d.linkDot k|) :=
        d.abs_score_step y hk s (hf _) (by positivity) (h.wSlope_bound y (by omega) _)
      _ ≤ 8 * B * (1 - r ^ k) + 4 * r ^ k * B := add_le_add le_rfl hdrive
      _ ≤ _ := by
        have hgood := mul_nonneg (by positivity : 0 ≤ 4 * B * r ^ k)
          (show 0 ≤ 1 - 2 * r from by linarith [h.rate_le_half])
        rw [pow_succ]
        nlinarith only [hgood]
  induction j with
  | zero => exact hstep 0 hj (fun w => by simp [fixedSlope])
  | succ j ih =>
    exact hstep (j + 1) hj (fun w => p.abs_fixedSlope_succ_le y j t w (ih (by omega)))

theorem Bounds.score_bound (h : Bounds d θ L terminal) (y : Bool)
    {j : ℕ} (hj : j ≤ m) (s : Bool) :
    |p.score y j s t| ≤ 8 * Real.sqrt (d.energy (L * θ) L terminal) := by
  have hr : 0 ≤ 2 / L := div_nonneg (by norm_num) h.L_pos.le
  have hpower := pow_nonneg hr (j + 1)
  refine (h.partial_score_bound y hj s).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show 1 - (2 / L) ^ (j + 1) ≤ 1 by linarith)
    (show 0 ≤ 8 * Real.sqrt (d.energy (L * θ) L terminal) by positivity)

/-- The conditional Fisher contribution of the actual disclosure law. -/
theorem Bounds.fisherContribution_le (h : Bounds d θ L terminal) (s : Bool) :
    binaryMean (p.law (m + 1) s t) (fun y => p.score y m s t ^ 2) ≤
      64 * d.energy (L * θ) L terminal := by
  let E := d.energy (L * θ) L terminal
  have hE : 0 ≤ E := d.energy_nonneg (mul_nonneg h.L_pos.le h.theta_nonneg) L terminal
  have hscore (y : Bool) : p.score y m s t ^ 2 ≤ 64 * E := by
    rw [← sq_abs (p.score y m s t)]
    have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 8 * Real.sqrt E)).mpr
      (h.score_bound y le_rfl s)
    rwa [mul_pow, Real.sq_sqrt hE, show (8 : ℝ) ^ 2 = 64 by norm_num] at hs
  have hle := add_le_add (mul_le_mul_of_nonneg_left (hscore true) (p.law_nonneg (m + 1) s t true))
    (mul_le_mul_of_nonneg_left (hscore false) (p.law_nonneg (m + 1) s t false))
  unfold binaryMean
  rwa [← add_mul, p.law_normalized, one_mul] at hle

theorem Bounds.change_bound (h : Bounds d θ L terminal) (y : Bool)
    {j : ℕ} (hj : j ≤ m + 1) :
    |p.change y j t| ≤ 8 * (2 / L) ^ j * Real.sqrt (d.energy (L * θ) L terminal) := by
  let r := 2 / L
  let B := Real.sqrt (d.energy (L * θ) L terminal)
  change |p.change y j t| ≤ 8 * r ^ j * B
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hr : 0 ≤ r := div_nonneg (by norm_num) h.L_pos.le
  have hθ : 0 ≤ 2 * θ := mul_nonneg (by norm_num) h.theta_nonneg
  have hcontract : 2 * θ ≤ r / 2 := by
    exact h.decay.trans_eq (by unfold r; ring)
  induction j with
  | zero => simp only [change_zero, abs_zero]; positivity
  | succ j ih =>
    have hjm : j ≤ m := by omega
    let A := 2 * (2 * θ) ^ j
    have hA : 0 ≤ A := by unfold A; positivity
    obtain ⟨hl, hb⟩ := h.weighted_dot_bounds hjm
    have hbl := h.link_abs j hjm
    have hprev : |p.link j t| * |p.change y j t| ≤ 4 * r ^ (j + 1) * B := by
      calc
        _ ≤ (r / 2) * (8 * r ^ j * B) :=
          mul_le_mul (hbl.trans hcontract) (ih (by omega)) (abs_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have hdrive : (2 * |p.link j t| * A) * |d.fieldDot j| + A * |d.linkDot j| ≤
        4 * r ^ (j + 1) * B := by
      rw [mul_assoc (2 * |p.link j t|)]
      calc
        _ ≤ r * (2 * r ^ j * B) + 2 * r ^ j * (r * B) := by
          refine add_le_add (mul_le_mul ?_ hl (mul_nonneg hA (abs_nonneg _)) hr) hb
          linarith [hbl.trans hcontract]
        _ = _ := by rw [pow_succ]; ring
    have hstep := d.abs_change_step y hjm hA (h.wSlope_bound y (by omega : j ≤ m + 1))
    linarith [hprev, hdrive]

theorem Derivatives.score_mean_zero (d : p.Derivatives t m) {j : ℕ} (hj : j ≤ m) (s : Bool) :
    binaryMean (p.law (j + 1) s t) (fun y => p.score y j s t) = 0 := by
  have h : HasDerivAt (fun z => p.law (j + 1) s z true + p.law (j + 1) s z false)
      (binaryMean (p.law (j + 1) s t) (fun y => p.score y j s t)) t :=
    ((d.score_hasDerivAt true hj s).exp).add ((d.score_hasDerivAt false hj s).exp)
  rw [show (fun z => p.law (j + 1) s z true + p.law (j + 1) s z false) =
    (fun _ => 1) from funext (p.law_normalized (j + 1) s)] at h
  simpa using h.deriv.symm

/-- The changes are averaged under `R`, but each score is centered under its own
conditional law, not under `R`. This identity does not differentiate the weights. -/
theorem Derivatives.mean_change_identity (d : p.Derivatives t m) {j : ℕ} (hj : j ≤ m)
    (R : Bool → ℝ) :
    2 * binaryMean R (fun y => p.change y (j + 1) t) =
      binaryMean (fun y => R y - p.law (j + 1) true t y) (fun y => p.score y j true t) -
        binaryMean (fun y => R y - p.law (j + 1) false t y) (fun y => p.score y j false t) := by
  simp only [binaryMean, d.change_eq _ hj, halfDiff]
  have hp := d.score_mean_zero hj true
  have hm := d.score_mean_zero hj false
  unfold binaryMean at hp hm
  linear_combination hp - hm

theorem law_abs_sub_le (p : Path) (y : Bool) (j : ℕ) (t : ℝ) :
    |p.law (j + 1) true t y - p.law (j + 1) false t y| ≤ 2 * |p.update y (j + 1) t| := by
  have hpos : p.logLikelihood y j true t ≤ 0 :=
    Real.exp_le_one_iff.mp (p.law_le_one (j + 1) true t y)
  have hneg : p.logLikelihood y j false t ≤ 0 :=
    Real.exp_le_one_iff.mp (p.law_le_one (j + 1) false t y)
  have h := abs_exp_sub_le hneg hpos
  have heq : p.logLikelihood y j true t - p.logLikelihood y j false t =
      2 * p.update y (j + 1) t := by simp [update, halfDiff]; ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h

theorem Bounds.mean_change_bound (h : Bounds d θ L terminal) (s : Bool) {j : ℕ}
    (hj : j + 1 ≤ m) :
    |binaryMean (p.law (m + 1) s t) (fun y => p.change y (j + 1) t)| ≤
      64 * (2 * θ) ^ (j + 1) * Real.sqrt (d.energy (L * θ) L terminal) := by
  let R := p.law (m + 1) s t
  let B := Real.sqrt (d.energy (L * θ) L terminal)
  let A := 4 * (2 * θ) ^ (j + 1)
  have hθ : 0 ≤ 2 * θ := mul_nonneg (by norm_num) h.theta_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hjm : j ≤ m := by omega
  obtain ⟨q, hq₀, hq₁, hmix⟩ := p.law_mixture (by omega : j + 1 ≤ m + 1) s t
  have hprob (y : Bool) : |p.law (j + 1) true t y - p.law (j + 1) false t y| ≤ A := by
    have hu := p.update_abs_le y t (j + 1) hθ (fun i hi => h.link_abs i (by omega))
    exact (p.law_abs_sub_le y j t).trans (by unfold A; linarith)
  have hd (a y : Bool) : |R y - p.law (j + 1) a t y| ≤ A := by
    unfold R
    rw [hmix y]
    cases a with
    | false =>
      have heq : mix q (p.law (j + 1) true t y) (p.law (j + 1) false t y) -
          p.law (j + 1) false t y = q * (p.law (j + 1) true t y - p.law (j + 1) false t y) := by
        unfold mix
        ring
      rw [heq, abs_mul, abs_of_nonneg hq₀]
      exact (mul_le_mul_of_nonneg_left (hprob y) hq₀).trans (by
        simpa using mul_le_mul_of_nonneg_right hq₁ hA)
    | true =>
      have heq : mix q (p.law (j + 1) true t y) (p.law (j + 1) false t y) -
          p.law (j + 1) true t y = (1 - q) * -(p.law (j + 1) true t y - p.law (j + 1) false t y) := by
        unfold mix
        ring
      have hq' := sub_nonneg.mpr hq₁
      rw [heq, abs_mul, abs_of_nonneg hq', abs_neg]
      exact (mul_le_mul_of_nonneg_left (hprob y) hq').trans (by
        simpa using mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 from by linarith) hA)
  have hm (a : Bool) :
      |binaryMean (fun y => R y - p.law (j + 1) a t y) (fun y => p.score y j a t)| ≤
        2 * A * (8 * B) := by
    unfold binaryMean
    have hm' (y : Bool) :
        |(R y - p.law (j + 1) a t y) * p.score y j a t| ≤ A * (8 * B) := by
      rw [abs_mul]
      exact mul_le_mul (hd a y) (h.score_bound y hjm a) (abs_nonneg _) hA
    linarith [abs_add_le ((R true - p.law (j + 1) a t true) * p.score true j a t)
      ((R false - p.law (j + 1) a t false) * p.score false j a t), hm' true, hm' false]
  have hmean := congrArg abs (d.mean_change_identity hjm R)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hmean
  have htri := abs_add_le
    (binaryMean (fun y => R y - p.law (j + 1) true t y) (fun y => p.score y j true t))
    (-binaryMean (fun y => R y - p.law (j + 1) false t y) (fun y => p.score y j false t))
  rw [abs_neg] at htri
  unfold A at hm
  change |binaryMean R (fun y => p.change y (j + 1) t)| ≤ 64 * (2 * θ) ^ (j + 1) * B
  rw [sub_eq_add_neg] at hmean
  linarith [hm true, hm false]

/-- One disclosure: the score, outcome-wise field sensitivity change, and
mean field sensitivity change have different bounds. The law for the mean
is the actual top-of-path law, not either ancestor-conditioned law. -/
theorem one_disclosure (d : p.Derivatives t m) (h : Bounds d θ L terminal) (s : Bool) :
    let B := Real.sqrt (d.energy (L * θ) L terminal)
    (∀ y, |p.score y m s t| ≤ 8 * B) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∀ y, |p.change y j t| ≤ 8 * (2 / L) ^ j * B) ∧
    (∀ j, 1 ≤ j → j ≤ m →
      |binaryMean (p.law (m + 1) s t) (fun y => p.change y j t)| ≤ 64 * (2 * θ) ^ j * B) := by
  refine ⟨fun y => h.score_bound y le_rfl s, fun j _ hj y => h.change_bound y (by omega), ?_⟩
  intro j hj hjm
  cases j with
  | zero => omega
  | succ j => exact h.mean_change_bound s hjm

end Path
end

end GreedyMIS.Disclosure
