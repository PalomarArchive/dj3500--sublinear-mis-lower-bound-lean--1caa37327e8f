module

public import GreedyMIS.DisclosurePath

@[expose] public section

namespace GreedyMIS.Disclosure

noncomputable section

open Set

/-- Field associated with unnormalized weights for the plus and minus signs. -/
def subtreeField (a b : ℝ) : ℝ := halfDiff (Real.log a) (Real.log b)

def linkField (β : ℝ) : ℝ := subtreeField (1 + β) (1 - β)

theorem subtreeField_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    subtreeField (a * c) (b * d) = subtreeField a b + subtreeField c d := by
  simp only [subtreeField, halfDiff, Real.log_mul ha.ne' hc.ne', Real.log_mul hb.ne' hd.ne']
  ring

theorem subtreeField_exp_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, a = Real.exp c * Real.exp (subtreeField a b) ∧
      b = Real.exp c * Real.exp (-subtreeField a b) := by
  refine ⟨(Real.log a + Real.log b) / 2, ?_, ?_⟩
  · rw [← Real.exp_add, show (Real.log a + Real.log b) / 2 + subtreeField a b = Real.log a by
      unfold subtreeField halfDiff
      ring, Real.exp_log ha]
  · rw [← Real.exp_add, show (Real.log a + Real.log b) / 2 + -subtreeField a b = Real.log b by
      unfold subtreeField halfDiff
      ring, Real.exp_log hb]

theorem subtreeField_tanh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.tanh (subtreeField a b) = (a - b) / (a + b) := by
  obtain ⟨c, heq₁, heq₂⟩ := subtreeField_exp_weights ha hb
  let w := subtreeField a b
  change Real.tanh w = _
  change a = Real.exp c * Real.exp w at heq₁
  change b = Real.exp c * Real.exp (-w) at heq₂
  rw [Real.tanh_eq]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [heq₁, heq₂]
  ring

theorem plusWeight_subtreeField {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    plusWeight (subtreeField a b) = a / (a + b) := by
  obtain ⟨c, heq₁, heq₂⟩ := subtreeField_exp_weights ha hb
  let w := subtreeField a b
  change plusWeight w = _
  change a = Real.exp c * Real.exp w at heq₁
  change b = Real.exp c * Real.exp (-w) at heq₂
  apply (div_eq_div_iff (partition_pos w).ne' (by positivity)).mpr
  rw [heq₁, heq₂]
  unfold partition
  ring

theorem linkField_eq_artanh {β : ℝ} (hβ : |β| < 1) : linkField β = Real.artanh β := by
  have hp : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have hm : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  rw [Real.artanh_eq_half_log ⟨(abs_lt.mp hβ).1.le, (abs_lt.mp hβ).2.le⟩,
    Real.log_div hp.ne' hm.ne']
  unfold linkField subtreeField halfDiff
  ring

/-- Marginalizing the child sign across one noisy-product factor. -/
theorem sum_child_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) (s : Bool) :
    a * (1 + β * sign s) + b * (1 - β * sign s) =
      (a + b) * (1 + β * sign s * Real.tanh (subtreeField a b)) := by
  rw [subtreeField_tanh ha hb]
  field_simp [show a + b ≠ 0 from (add_pos ha hb).ne']
  ring

/-- Conditioning a node on its parent's sign adds the signed incoming link field. -/
theorem subtreeField_incoming_link {a b β : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : |β| < 1)
    (s : Bool) :
    subtreeField (a * (1 + β * sign s)) (b * (1 - β * sign s)) =
      subtreeField a b + sign s * linkField β := by
  have hp : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have hm : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  cases s with
  | true => simpa [sign, linkField] using subtreeField_mul ha hb hp hm
  | false =>
    have h₁ : 1 + β * (-1) = 1 - β := by ring
    have h₂ : 1 - β * (-1) = 1 + β := by ring
    simp only [sign, Bool.false_eq_true, ite_false, h₁, h₂]
    rw [subtreeField_mul ha hb hm hp]
    unfold linkField subtreeField halfDiff
    ring

theorem hasDerivAt_linkField {β : ℝ} (hβ : |β| < 1) :
    HasDerivAt linkField (1 / (1 - β ^ 2)) β := by
  have hp : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have hm : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  have hsq := (sq_lt_one_iff_abs_lt_one β).mpr hβ
  have hden : 0 < 1 - β ^ 2 := sub_pos.mpr hsq
  have h₁ := ((hasDerivAt_id β).const_add (1 : ℝ)).log hp.ne'
  have h₂ := ((hasDerivAt_const β (1 : ℝ)).sub (hasDerivAt_id β)).log hm.ne'
  convert (h₁.sub h₂).div_const 2 using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, zero_sub]
    field_simp [hp.ne', hm.ne', hden.ne']
    ring

private theorem sq_le_quarter {β : ℝ} (hβ : |β| ≤ 1 / 2) : β ^ 2 ≤ 1 / 4 := by
  have h := (sq_le_sq₀ (abs_nonneg β) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hβ
  rw [sq_abs] at h
  linarith

theorem linkField_abs_le {β : ℝ} (hβ : |β| ≤ 1 / 2) : |linkField β| ≤ 2 * |β| := by
  have hLip := abs_sub_le_of_hasDerivAt (K := 2) (convex_Icc (-(1 / 2) : ℝ) (1 / 2))
    (by norm_num : (0 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2)) (abs_le.mp hβ)
    (fun z hz => hasDerivAt_linkField (show |z| < 1 from
      (abs_le.mpr hz).trans_lt (by norm_num))) (by
      intro z hz
      have hsq := sq_le_quarter (abs_le.mpr hz)
      have hden : 0 < 1 - z ^ 2 := by linarith
      rw [abs_of_nonneg (div_nonneg (by norm_num) hden.le)]
      exact (div_le_iff₀ hden).mpr (by linarith))
  simpa [linkField, subtreeField, halfDiff] using hLip

theorem hasDerivAt_parameterized_linkField {β : ℝ → ℝ} {β' t : ℝ}
    (hβ : |β t| < 1) (hd : HasDerivAt β β' t) :
    HasDerivAt (fun z => linkField (β z)) (β' / (1 - (β t) ^ 2)) t := by
  convert (hasDerivAt_linkField hβ).comp t hd using 1
  · rfl
  · ring

theorem abs_linkField_derivative_le {β b : ℝ} (hβ : |β| ≤ 1 / 2) :
    |b / (1 - β ^ 2)| ≤ 2 * |b| := by
  have hsq := sq_le_quarter hβ
  have hden : 0 < 1 - β ^ 2 := by linarith
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  calc
    |b| = 1 * |b| := (one_mul _).symm
    _ ≤ (2 * (1 - β ^ 2)) * |b| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := by ring

/-- Bayes updating the two positive subtree weights adds exactly `update`. -/
theorem Path.subtreeField_after_disclosure (p : Path) (y : Bool) (j : ℕ) (t : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    subtreeField (a * p.law (j + 1) true t y) (b * p.law (j + 1) false t y) =
      subtreeField a b + p.update y (j + 1) t := by
  rw [Path.law, Path.law, subtreeField_mul ha hb (Real.exp_pos _) (Real.exp_pos _)]
  simp [subtreeField, Path.update]

/-- The derivative of the posterior subtree field differs by `change`. -/
theorem Path.Derivatives.subtreeField_after_hasDerivAt {p : Path} {t : ℝ} {m : ℕ}
    (d : p.Derivatives t m) (y : Bool) {j : ℕ} (hj : j ≤ m) {a b : ℝ → ℝ} {df : ℝ}
    (ha : ∀ z, 0 < a z) (hb : ∀ z, 0 < b z)
    (hf : HasDerivAt (fun z => subtreeField (a z) (b z)) df t) :
    HasDerivAt (fun z => subtreeField (a z * p.law (j + 1) true z y)
      (b z * p.law (j + 1) false z y)) (df + p.change y (j + 1) t) t := by
  have heq : (fun z => subtreeField (a z * p.law (j + 1) true z y)
      (b z * p.law (j + 1) false z y)) =
      (fun z => subtreeField (a z) (b z)) + p.update y (j + 1) :=
    funext fun z => p.subtreeField_after_disclosure y j z (ha z) (hb z)
  rw [heq, d.change_eq y hj]
  exact hf.add (d.update_hasDerivAt y hj)

end

end GreedyMIS.Disclosure
