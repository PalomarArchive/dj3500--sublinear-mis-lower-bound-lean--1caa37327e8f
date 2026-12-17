module

public import GreedyMIS.BlockModel
public import GreedyMIS.Information
import Mathlib.Tactic

/-! The noisy product channel used by the enhanced oracle. -/

@[expose] public section

open scoped BigOperators

namespace GreedyMIS

noncomputable section

def productMass (γ : ℝ) (u v y : Bool) : ℝ :=
  (1 + sign y * γ * (sign u * sign v)) / 2

theorem sign_abs (u : Bool) : |sign u| = 1 := by cases u <;> norm_num [sign]

theorem productMass_lower (γ : ℝ) (u v y : Bool) :
    (1 - |γ|) / 2 ≤ productMass γ u v y := by
  have h := neg_abs_le (sign y * γ * (sign u * sign v))
  simp only [abs_mul, sign_abs, one_mul, mul_one] at h
  unfold productMass
  linarith

def productLaw (γ : ℝ) (hγ : |γ| ≤ 1) (u v : Bool) : FiniteLaw Bool where
  mass := productMass γ u v
  nonneg y := (by linarith : 0 ≤ (1 - |γ|) / 2).trans (productMass_lower γ u v y)
  total := by
    rw [Fintype.sum_bool]
    simp only [productMass, show sign true = 1 from rfl, show sign false = -1 from rfl]
    ring

def fairSign : FiniteLaw Bool := FiniteLaw.bernoulli (1 / 2) (by norm_num) (by norm_num)

theorem fresh_product_fair (γ : ℝ) (hγ : |γ| ≤ 1) (u y : Bool) :
    (fairSign.joint (productLaw γ hγ u)).prob (fun a => a.2 = y) = 1 / 2 := by
  simp only [FiniteLaw.prob_joint, FiniteLaw.prob_singleton, productLaw]
  rw [FiniteLaw.expect, Fintype.sum_bool]
  simp [productMass, sign, fairSign, FiniteLaw.bernoulli]
  ring

/-- Conditional on the observed noisy product, a fresh sign receives exactly one
link likelihood factor, with no change to the prior mass of the old sign. -/
theorem fresh_product_link (γ : ℝ) (hγ : |γ| ≤ 1) (u v y : Bool) :
    (fairSign.joint (productLaw γ hγ u)).mass (v, y) /
      (fairSign.joint (productLaw γ hγ u)).prob (fun a => a.2 = y) =
        (1 + sign y * γ * (sign u * sign v)) / 2 := by
  rw [fresh_product_fair]
  cases v <;> norm_num [FiniteLaw.joint, fairSign, productLaw, productMass, FiniteLaw.bernoulli]

def retentionAfterProduct (a : ℝ) (ha : 0 ≤ a) (ha' : 2 * a ≤ 1) (y : Bool) : FiniteLaw Bool :=
  FiniteLaw.bernoulli (if y then 0 else 2 * a)
    (by split <;> linarith) (by split <;> linarith)

theorem noisy_product_then_retention (a γ : ℝ) (ha : 0 ≤ a) (ha' : 2 * a ≤ 1)
    (hγ : |γ| ≤ 1) (u v : Bool) :
    ((productLaw γ hγ u v).joint (retentionAfterProduct a ha ha')).prob (fun ab => ab.2 = true) =
      a * (1 - γ * (sign u * sign v)) := by
  simp only [FiniteLaw.prob_joint, FiniteLaw.prob_singleton, FiniteLaw.expect, Fintype.sum_bool]
  simp [retentionAfterProduct, FiniteLaw.bernoulli, productLaw, productMass,
    show sign false = -1 from rfl]
  ring

theorem productMass_derivative {γ : ℝ → ℝ} {h γ' : ℝ} (hd : HasDerivAt γ γ' h) (u v y : Bool) :
    HasDerivAt (fun x => productMass (γ x) u v y) (sign y * γ' * (sign u * sign v) / 2) h := by
  simpa only [productMass] using (((hd.const_mul (sign y)).mul_const (sign u * sign v)).const_add 1).div_const 2

theorem product_score_bound {γ γ' : ℝ} (hγ : |γ| ≤ 1 / 2) (hd : |γ'| ≤ 1) (u v y : Bool) :
    |(sign y * γ' * (sign u * sign v) / 2) / productMass γ u v y| ≤ 2 := by
  have hp := productMass_lower γ u v y
  have hp₀ : 0 < productMass γ u v y := by linarith
  simp only [abs_div, abs_mul, sign_abs, one_mul, mul_one, abs_of_nonneg hp₀.le,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_iff₀ hp₀).mpr (by linarith)

end
end GreedyMIS
