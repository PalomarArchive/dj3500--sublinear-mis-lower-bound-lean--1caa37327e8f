module

public import Mathlib

@[expose] public section

namespace GreedyMIS.Disclosure

noncomputable section

open Set

def sign (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

def partition (w : ℝ) : ℝ := Real.exp w + Real.exp (-w)

def logZ (w : ℝ) : ℝ := Real.log (partition w)

def logAtom (y : Bool) (w : ℝ) : ℝ := sign y * w - logZ w

def halfDiff (a b : ℝ) : ℝ := (a - b) / 2

/-- Averaging two positive likelihoods (specified by their logarithms) over a sign. -/
def logMix (a b w : ℝ) : ℝ :=
  (a + b) / 2 + logZ (w + halfDiff a b) - logZ w

def mix (q a b : ℝ) : ℝ := q * a + (1 - q) * b

def plusWeight (w : ℝ) : ℝ := Real.exp w / partition w

theorem partition_pos (w : ℝ) : 0 < partition w := by unfold partition; positivity

theorem plusWeight_nonneg (w : ℝ) : 0 ≤ plusWeight w :=
  div_nonneg (Real.exp_pos _).le (partition_pos _).le

theorem plusWeight_le_one (w : ℝ) : plusWeight w ≤ 1 := by
  apply (div_le_one (partition_pos w)).mpr
  unfold partition
  have := Real.exp_pos (-w)
  linarith

theorem one_sub_plusWeight (w : ℝ) : 1 - plusWeight w = Real.exp (-w) / partition w := by
  have h := (partition_pos w).ne'
  unfold plusWeight
  field_simp [h]
  simp [partition]

theorem exp_logAtom_true (w : ℝ) : Real.exp (logAtom true w) = plusWeight w := by
  simp [logAtom, sign, Real.exp_sub, logZ, Real.exp_log (partition_pos w), plusWeight]

theorem exp_logAtom_false (w : ℝ) : Real.exp (logAtom false w) = 1 - plusWeight w := by
  rw [one_sub_plusWeight]
  simp [logAtom, sign, Real.exp_sub, logZ, Real.exp_log (partition_pos w)]

theorem exp_logMix (a b w : ℝ) :
    Real.exp (logMix a b w) = mix (plusWeight w) (Real.exp a) (Real.exp b) := by
  unfold logMix logZ
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (partition_pos _),
    Real.exp_log (partition_pos _)]
  unfold mix
  rw [one_sub_plusWeight]
  unfold plusWeight
  simp only [partition, mul_add, ← Real.exp_add]
  have ha : (a + b) / 2 + (w + halfDiff a b) = w + a := by unfold halfDiff; ring
  have hb : (a + b) / 2 + -(w + halfDiff a b) = -w + b := by unfold halfDiff; ring
  rw [ha, hb, Real.exp_add, Real.exp_add]
  ring

theorem abs_mix_le {q a b K : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : |a| ≤ K) (hb : |b| ≤ K) : |mix q a b| ≤ K := by
  unfold mix
  calc
    |q * a + (1 - q) * b| ≤ q * |a| + (1 - q) * |b| := by
      simpa [abs_mul, abs_of_nonneg hq, abs_of_nonneg (sub_nonneg.mpr hq')] using
        abs_add_le (q * a) ((1 - q) * b)
    _ ≤ q * K + (1 - q) * K :=
      add_le_add (mul_le_mul_of_nonneg_left ha hq)
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq'))
    _ = K := by ring

theorem mean_tanh_mix (w a b : ℝ) :
    (a + b) / 2 + Real.tanh w * halfDiff a b = mix ((1 + Real.tanh w) / 2) a b := by
  unfold halfDiff mix
  ring

theorem hasDerivAt_logZ (w : ℝ) : HasDerivAt logZ (Real.tanh w) w := by
  have h := (Real.hasDerivAt_exp w).add ((Real.hasDerivAt_exp (-w)).comp w
    (hasDerivAt_id w).neg)
  unfold logZ
  simpa [partition, Real.tanh_eq, sub_eq_add_neg] using
    h.log (partition_pos w).ne'

theorem hasDerivAt_tanh (w : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh w ^ 2) w := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  have h := (Real.hasDerivAt_sinh w).div (Real.hasDerivAt_cosh w) (Real.cosh_pos w).ne'
  convert h using 1
  field_simp [(Real.cosh_pos w).ne']

theorem abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {S : Set ℝ} {K x y : ℝ}
    (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
    (hf : ∀ w ∈ S, HasDerivAt f (f' w) w) (hK : ∀ w ∈ S, |f' w| ≤ K) :
    |f y - f x| ≤ K * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hf z hz).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hK z hz) hx hy

theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh y - Real.tanh x| ≤ |y - x| := by
  have h := abs_sub_le_of_hasDerivAt (K := 1) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ x) (mem_univ y) (fun w _ => hasDerivAt_tanh w) (by
      intro w _
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one w).le)]
      linarith [sq_nonneg (Real.tanh w)])
  simpa using h

theorem abs_exp_sub_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp y - Real.exp x| ≤ |y - x| := by
  have h := abs_sub_le_of_hasDerivAt (K := 1) (convex_Iic (0 : ℝ)) hx hy
    (fun z _ => Real.hasDerivAt_exp z) (by
      intro w hw
      rw [abs_of_pos (Real.exp_pos w)]
      exact Real.exp_le_one_iff.mpr hw)
  simpa using h

theorem hasDerivAt_logAtom {f : ℝ → ℝ} {x df : ℝ} (y : Bool)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => logAtom y (f t)) ((sign y - Real.tanh (f x)) * df) x := by
  convert (hf.const_mul (sign y)).sub ((hasDerivAt_logZ (f x)).comp x hf) using 1
  · rfl
  · ring

theorem hasDerivAt_logMix {a b w : ℝ → ℝ} {x da db dw : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hw : HasDerivAt w dw x) :
    HasDerivAt (fun t => logMix (a t) (b t) (w t))
      ((da + db) / 2 + Real.tanh (w x + halfDiff (a x) (b x)) * halfDiff da db +
        (Real.tanh (w x + halfDiff (a x) (b x)) - Real.tanh (w x)) * dw) x := by
  have h₁ := (ha.add hb).div_const 2
  have h₂ := hw.add ((ha.sub hb).div_const 2)
  have h₃ := ((hasDerivAt_logZ _).comp x h₂)
  have h₄ := ((hasDerivAt_logZ _).comp x hw)
  convert (h₁.add h₃).sub h₄ using 1
  · rfl
  · simp only [Pi.add_apply, Pi.sub_apply, halfDiff]
    ring

end

end GreedyMIS.Disclosure
