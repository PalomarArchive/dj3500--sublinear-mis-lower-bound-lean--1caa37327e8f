module

public import GreedyMIS.DisclosureCalculus

@[expose] public section

namespace GreedyMIS.Disclosure

noncomputable section

open Set

/-- Fields on the path from the disclosed node upwards, with their incoming links.
Only the indices `0, …, m` enter a path with `m` strict hidden ancestors. -/
structure Path where
  field : ℕ → ℝ → ℝ
  link : ℕ → ℝ → ℝ

namespace Path

def arg (p : Path) (j : ℕ) (s : Bool) (t : ℝ) : ℝ :=
  p.field j t + sign s * p.link j t

def logAvg (p : Path) (y : Bool) : ℕ → ℝ → ℝ → ℝ
  | 0, _, w => logAtom y w
  | j + 1, t, w =>
      logMix (p.logAvg y j t (p.arg j true t)) (p.logAvg y j t (p.arg j false t)) w

/-- Log likelihood conditioned on the parent of path node `j`.
At the last node this is the actual log likelihood (take a zero link at a root). -/
def logLikelihood (p : Path) (y : Bool) (j : ℕ) (s : Bool) (t : ℝ) : ℝ :=
  p.logAvg y j t (p.arg j s t)

/-- Law of the disclosure given the sign of path node `j`. -/
def law (p : Path) : ℕ → Bool → ℝ → Bool → ℝ
  | 0, s, _, y => if y = s then 1 else 0
  | j + 1, s, t, y => Real.exp (p.logLikelihood y j s t)

theorem law_succ (p : Path) (j : ℕ) (s : Bool) (t : ℝ) (y : Bool) :
    p.law (j + 1) s t y =
      mix (plusWeight (p.arg j s t)) (p.law j true t y) (p.law j false t y) := by
  cases j with
  | zero =>
    cases y <;> simp [law, logLikelihood, logAvg, mix, exp_logAtom_true, exp_logAtom_false]
  | succ j => simp only [law, logLikelihood, logAvg, exp_logMix]

theorem law_normalized (p : Path) (j : ℕ) (s : Bool) (t : ℝ) :
    p.law j s t true + p.law j s t false = 1 := by
  induction j generalizing s with
  | zero => cases s <;> norm_num [law]
  | succ j ih =>
    rw [law_succ, law_succ]
    let q := plusWeight (p.arg j s t)
    calc
      _ = q * (p.law j true t true + p.law j true t false) +
          (1 - q) * (p.law j false t true + p.law j false t false) := by
        unfold q mix
        ring
      _ = 1 := by rw [ih, ih]; ring

theorem law_nonneg (p : Path) (j : ℕ) (s : Bool) (t : ℝ) (y : Bool) :
    0 ≤ p.law j s t y := by
  cases j with
  | zero => by_cases h : y = s <;> simp [law, h]
  | succ j => exact (Real.exp_pos _).le

theorem law_le_one (p : Path) (j : ℕ) (s : Bool) (t : ℝ) (y : Bool) :
    p.law j s t y ≤ 1 := by
  have h := p.law_normalized j s t
  have h₁ := p.law_nonneg j s t true
  have h₂ := p.law_nonneg j s t false
  cases y <;> linarith

private theorem mixture_self (p : Path) (j : ℕ) (s : Bool) (t : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      ∀ y, p.law j s t y = mix q (p.law j true t y) (p.law j false t y) := by
  cases s with
  | false => exact ⟨0, by norm_num, by norm_num, fun y => by simp [mix]⟩
  | true => exact ⟨1, by norm_num, by norm_num, fun y => by simp [mix]⟩

/-- A single mixture weight, independent of the outcome, expresses the top law
as a mixture of the two laws conditioned at any lower node. -/
theorem law_mixture (p : Path) {j n : ℕ} (hj : j ≤ n) (s : Bool) (t : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      ∀ y, p.law n s t y = mix q (p.law j true t y) (p.law j false t y) := by
  induction n generalizing s with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact p.mixture_self 0 s t
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      exact p.mixture_self (n + 1) s t
    · have h' : j ≤ n := by omega
      obtain ⟨a, ha₀, ha₁, ha⟩ := ih h' true
      obtain ⟨b, hb₀, hb₁, hb⟩ := ih h' false
      let q := plusWeight (p.arg n s t)
      have hq₀ : 0 ≤ q := plusWeight_nonneg _
      have hq₁ : 0 ≤ 1 - q := sub_nonneg.mpr (plusWeight_le_one _)
      refine ⟨mix q a b, ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg hq₀ ha₀) (mul_nonneg hq₁ hb₀)
      · have hab := abs_mix_le hq₀ (plusWeight_le_one (p.arg n s t))
          (K := 1) (a := a) (b := b) (by rwa [abs_of_nonneg ha₀])
          (by rwa [abs_of_nonneg hb₀])
        exact (le_abs_self _).trans hab
      · intro y
        rw [law_succ, ha, hb]
        unfold q mix
        ring

/-- The field increment when outcome `y` is disclosed. The zero case is only a convention. -/
def update (p : Path) (y : Bool) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j + 1, t => halfDiff (p.logLikelihood y j true t) (p.logLikelihood y j false t)

theorem update_log_odds (p : Path) (y : Bool) (j : ℕ) (t : ℝ) :
    p.update y (j + 1) t =
      Real.log (p.law (j + 1) true t y / p.law (j + 1) false t y) / 2 := by
  simp [update, halfDiff, law, Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne']

def score (p : Path) (y : Bool) (j : ℕ) (s : Bool) (t : ℝ) : ℝ :=
  deriv (p.logLikelihood y j s) t

def change (p : Path) (y : Bool) (j : ℕ) (t : ℝ) : ℝ := deriv (p.update y j) t

def shiftedTanh (p : Path) (y : Bool) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => sign y
  | j + 1, t, w => Real.tanh (w + p.update y (j + 1) t)

def wSlope (p : Path) (y : Bool) (j : ℕ) (t w : ℝ) : ℝ :=
  p.shiftedTanh y j t w - Real.tanh w

def fixedSlope (p : Path) (y : Bool) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | j + 1, t, w =>
      (p.score y j true t + p.score y j false t) / 2 +
        p.shiftedTanh y (j + 1) t w * halfDiff (p.score y j true t) (p.score y j false t)

structure Derivatives (p : Path) (t : ℝ) (m : ℕ) where
  fieldDot : ℕ → ℝ
  linkDot : ℕ → ℝ
  field_hasDerivAt : ∀ j ≤ m, HasDerivAt (p.field j) (fieldDot j) t
  link_hasDerivAt : ∀ j ≤ m, HasDerivAt (p.link j) (linkDot j) t

variable {p : Path} {t : ℝ} {m : ℕ}

theorem Derivatives.arg_hasDerivAt (d : p.Derivatives t m) {j : ℕ} (hj : j ≤ m) (s : Bool) :
    HasDerivAt (p.arg j s) (d.fieldDot j + sign s * d.linkDot j) t :=
  (d.field_hasDerivAt j hj).add ((d.link_hasDerivAt j hj).const_mul (sign s))

theorem Derivatives.logAvg_hasDerivAt (d : p.Derivatives t m) (y : Bool) {j : ℕ} (hj : j ≤ m)
    {f : ℝ → ℝ} {df : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun z => p.logAvg y j z (f z))
      (p.fixedSlope y j t (f t) + p.wSlope y j t (f t) * df) t := by
  induction j generalizing f df with
  | zero => simpa [logAvg, fixedSlope, wSlope, shiftedTanh] using hasDerivAt_logAtom y hf
  | succ j ih =>
    have hd (s : Bool) :=
      ih (by omega : j ≤ m) (d.arg_hasDerivAt (by omega : j ≤ m) s)
    have hscore (s : Bool) : HasDerivAt (p.logLikelihood y j s) (p.score y j s t) t := by
      have h := hd s
      have heq : p.score y j s t = _ := h.deriv
      rw [heq]
      exact h
    exact hasDerivAt_logMix (hscore true) (hscore false) hf

theorem Derivatives.score_hasDerivAt (d : p.Derivatives t m) (y : Bool)
    {j : ℕ} (hj : j ≤ m) (s : Bool) :
    HasDerivAt (p.logLikelihood y j s) (p.score y j s t) t := by
  have h := d.logAvg_hasDerivAt y hj (d.arg_hasDerivAt hj s)
  have heq : p.score y j s t = _ := h.deriv
  rw [heq]
  exact h

theorem Derivatives.logLaw_hasDerivAt (d : p.Derivatives t m) (y : Bool) {j : ℕ}
    (hj : j ≤ m) (s : Bool) :
    HasDerivAt (fun z => Real.log (p.law (j + 1) s z y)) (p.score y j s t) t := by
  simp only [law, Real.log_exp]
  exact d.score_hasDerivAt y hj s

theorem Derivatives.score_eq (d : p.Derivatives t m) (y : Bool) {j : ℕ} (hj : j ≤ m)
    (s : Bool) :
    p.score y j s t = p.fixedSlope y j t (p.arg j s t) +
      p.wSlope y j t (p.arg j s t) * (d.fieldDot j + sign s * d.linkDot j) :=
  (d.logAvg_hasDerivAt y hj (d.arg_hasDerivAt hj s)).deriv

theorem Derivatives.update_hasDerivAt (d : p.Derivatives t m) (y : Bool) {j : ℕ}
    (hj : j ≤ m) :
    HasDerivAt (p.update y (j + 1))
      (halfDiff (p.score y j true t) (p.score y j false t)) t :=
  ((d.score_hasDerivAt y hj true).sub (d.score_hasDerivAt y hj false)).div_const 2

theorem Derivatives.change_eq (d : p.Derivatives t m) (y : Bool) {j : ℕ} (hj : j ≤ m) :
    p.change y (j + 1) t = halfDiff (p.score y j true t) (p.score y j false t) :=
  (d.update_hasDerivAt y hj).deriv

@[simp] theorem change_zero (p : Path) (y : Bool) (t : ℝ) : p.change y 0 t = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) t = 0
  simp

theorem hasDerivAt_shiftedTanh (p : Path) (y : Bool) (j : ℕ) (t w : ℝ) :
    HasDerivAt (p.shiftedTanh y j t) (1 - p.shiftedTanh y j t w ^ 2) w := by
  cases j with
  | zero => cases y <;> norm_num [shiftedTanh, sign] <;> exact hasDerivAt_const _ _
  | succ j =>
    change HasDerivAt (fun z => Real.tanh (z + p.update y (j + 1) t)) _ w
    simpa [Function.comp_def, shiftedTanh] using (hasDerivAt_tanh (w + p.update y (j + 1) t)).comp w
      ((hasDerivAt_id w).add_const (p.update y (j + 1) t))

theorem abs_shiftedTanh_le_one (p : Path) (y : Bool) (j : ℕ) (t w : ℝ) :
    |p.shiftedTanh y j t w| ≤ 1 := by
  cases j with
  | zero => cases y <;> norm_num [shiftedTanh, sign]
  | succ j => exact (Real.abs_tanh_lt_one _).le

theorem wSlope_lipschitz (p : Path) (y : Bool) (j : ℕ) (t w₁ w₂ A : ℝ) (hA₀ : 0 ≤ A)
    (hA : ∀ w, |p.wSlope y j t w| ≤ A) :
    |p.wSlope y j t w₂ - p.wSlope y j t w₁| ≤ (2 * A) * |w₂ - w₁| := by
  refine abs_sub_le_of_hasDerivAt (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ w₁) (mem_univ w₂)
    (fun w _ => (p.hasDerivAt_shiftedTanh y j t w).sub (hasDerivAt_tanh w)) ?_
  intro w _
  have heq : 1 - p.shiftedTanh y j t w ^ 2 - (1 - Real.tanh w ^ 2) =
      -(p.wSlope y j t w * (p.shiftedTanh y j t w + Real.tanh w)) := by
    unfold wSlope
    ring
  rw [heq, abs_neg, abs_mul, mul_comm 2 A]
  exact mul_le_mul (hA w) ((abs_add_le _ _).trans (by
    linarith [p.abs_shiftedTanh_le_one y j t w, (Real.abs_tanh_lt_one w).le]))
    (abs_nonneg _) hA₀

theorem wSlope_abs_le (p : Path) (y : Bool) (j : ℕ) (t w : ℝ) {r : ℝ}
    (h : |p.update y j t| ≤ 2 * r ^ j) : |p.wSlope y j t w| ≤ 2 * r ^ j := by
  cases j with
  | zero =>
    simp only [pow_zero, mul_one, wSlope, shiftedTanh]
    calc
      |sign y - Real.tanh w| ≤ |sign y| + |Real.tanh w| := by
        simpa [sub_eq_add_neg] using abs_add_le (sign y) (-Real.tanh w)
      _ ≤ 2 := by linarith [abs_sign y, (Real.abs_tanh_lt_one w).le]
  | succ j =>
    exact ((by simpa [wSlope, shiftedTanh] using
      abs_tanh_sub_le w (w + p.update y (j + 1) t)) :
      |p.wSlope y (j + 1) t w| ≤ |p.update y (j + 1) t|).trans h

theorem abs_arg_sub (p : Path) (j : ℕ) (t : ℝ) :
    |p.arg j true t - p.arg j false t| = 2 * |p.link j t| := by
  have h : p.arg j true t - p.arg j false t = 2 * p.link j t := by
    simp [arg, sign]
    ring
  rw [h, abs_mul]
  norm_num

theorem update_abs_le (p : Path) (y : Bool) (t : ℝ) (j : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hlink : ∀ i < j, |p.link i t| ≤ r) :
    |p.update y j t| ≤ 2 * r ^ j := by
  induction j with
  | zero => norm_num [update]
  | succ j ih =>
    have hu := ih (fun i hi => hlink i (by omega))
    have hA : 0 ≤ 2 * r ^ j := by positivity
    have hd (w : ℝ) : HasDerivAt (p.logAvg y j t) (p.wSlope y j t w) w := by
      cases j with
      | zero => simpa [logAvg, wSlope, shiftedTanh] using
          hasDerivAt_logAtom y (hasDerivAt_id w)
      | succ j =>
        simpa [logAvg, wSlope, shiftedTanh, update, logLikelihood, halfDiff] using
          hasDerivAt_logMix (hasDerivAt_const w (p.logLikelihood y j true t))
            (hasDerivAt_const w (p.logLikelihood y j false t)) (hasDerivAt_id w)
    have h := abs_sub_le_of_hasDerivAt (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ (p.arg j false t)) (mem_univ (p.arg j true t)) (fun w _ => hd w)
      (fun w _ => p.wSlope_abs_le y j t w hu)
    change |p.logLikelihood y j true t - p.logLikelihood y j false t| ≤ _ at h
    rw [p.abs_arg_sub j t] at h
    calc
      |p.update y (j + 1) t| ≤ (2 * r ^ j) * (2 * |p.link j t|) / 2 := by
        simpa [update, halfDiff, abs_div] using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
      _ = (2 * r ^ j) * |p.link j t| := by ring
      _ ≤ 2 * r ^ (j + 1) := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlink j (by omega)) hA

theorem abs_fixedSlope_succ_le (p : Path) (y : Bool) (j : ℕ) (t w : ℝ) {K : ℝ}
    (h : ∀ s, |p.score y j s t| ≤ K) : |p.fixedSlope y (j + 1) t w| ≤ K := by
  rw [fixedSlope, shiftedTanh, mean_tanh_mix]
  have hT := Real.abs_tanh_lt_one (w + p.update y (j + 1) t)
  exact abs_mix_le (by linarith [(abs_lt.mp hT).1]) (by linarith [(abs_lt.mp hT).2])
    (h true) (h false)

theorem Derivatives.fixedSlope_lipschitz (d : p.Derivatives t m) (y : Bool) {j : ℕ}
    (hj : j ≤ m + 1) (w₁ w₂ : ℝ) :
    |p.fixedSlope y j t w₂ - p.fixedSlope y j t w₁| ≤ |p.change y j t| * |w₂ - w₁| := by
  cases j with
  | zero => simp [fixedSlope]
  | succ j =>
    have heq : p.fixedSlope y (j + 1) t w₂ - p.fixedSlope y (j + 1) t w₁ =
        p.change y (j + 1) t * (Real.tanh (w₂ + p.update y (j + 1) t) -
        Real.tanh (w₁ + p.update y (j + 1) t)) := by
      rw [d.change_eq y (by omega : j ≤ m)]
      simp only [fixedSlope, shiftedTanh]
      ring
    rw [heq, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [add_sub_add_right_eq_sub] using
      abs_tanh_sub_le (w₁ + p.update y (j + 1) t) (w₂ + p.update y (j + 1) t)

end Path
end

end GreedyMIS.Disclosure
