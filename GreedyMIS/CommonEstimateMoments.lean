module

public import GreedyMIS.CommonEstimateScan
public import GreedyMIS.StochasticScanLevels

/-! Finite stopped-potential form of the ER waiting-time argument. -/

@[expose] public section

namespace GreedyMIS

open Classical Concentration
open scoped BigOperators

noncomputable section

variable {n k : ℕ}

def commonTypeSize (types : Vertex n → Kind k) (τ : Kind k) : ℕ :=
  typeCount types Finset.univ τ

namespace BlockParameters

variable (B : BlockParameters k) (types : Vertex n → Kind k) (τ : Kind k)

def commonEdgeRate : ℝ := B.p * within B.L k τ.1

theorem commonRetain_eq : B.commonRetain τ = 1 - B.commonEdgeRate τ := rfl

theorem commonEdgeRate_pos (hp : 0 < B.p) : 0 < B.commonEdgeRate τ := by
  have hL : 0 < B.L := by linarith [B.log_ge_two]
  unfold commonEdgeRate within
  split <;> positivity

theorem commonEdgeRate_le_half : B.commonEdgeRate τ ≤ 1 / 2 :=
  (mul_le_of_le_one_left (B.scanWithin_nonneg τ.1) B.p_le_one).trans (B.scanWithin_le_half τ.1)

theorem commonRetain_pos : 0 < B.commonRetain τ := by
  rw [B.commonRetain_eq]
  linarith [B.commonEdgeRate_le_half τ]

theorem commonRetain_lt_one (hp : 0 < B.p) : B.commonRetain τ < 1 :=
  sub_lt_self _ (B.commonEdgeRate_pos τ hp)

def commonWaitStep : ℝ := (B.commonRetain τ)⁻¹ - 1

theorem commonWaitStep_eq : B.commonWaitStep τ = B.commonEdgeRate τ / (1 - B.commonEdgeRate τ) := by
  have hr := B.commonRetain_pos τ
  unfold commonWaitStep
  rw [B.commonRetain_eq] at hr ⊢
  field_simp [hr.ne']
  ring

theorem commonEdgeRate_le_waitStep (hp : 0 < B.p) : B.commonEdgeRate τ ≤ B.commonWaitStep τ := by
  have h := B.commonEdgeRate_pos τ hp
  have hr := B.commonRetain_pos τ
  rw [B.commonRetain_eq] at hr
  rw [B.commonWaitStep_eq, le_div_iff₀ hr]
  nlinarith [sq_nonneg (B.commonEdgeRate τ)]

theorem commonWaitStep_le (hp : 0 < B.p) : B.commonWaitStep τ ≤ 2 * B.commonEdgeRate τ := by
  have h := B.commonEdgeRate_pos τ hp
  have hr := B.commonRetain_pos τ
  rw [B.commonRetain_eq] at hr
  rw [B.commonWaitStep_eq, div_le_iff₀ hr]
  nlinarith [mul_nonneg h.le (show 0 ≤ 1 - 2 * B.commonEdgeRate τ by
    linarith [B.commonEdgeRate_le_half τ])]

private theorem sum_commonArrives :
    (∑ t ∈ Finset.range n, (if commonArrives types τ t then (1 : ℝ) else 0)) = commonTypeSize types τ := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h (v : Vertex n) : commonArrives types τ v.val ↔ types v = τ :=
    ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨v.isLt, hv⟩⟩
  unfold commonTypeSize typeCount typeSlice
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun v _ => by by_cases hv : types v = τ <;> simp [h, hv]

private theorem commonExpect_sum (f : ℕ → ℝ) (m : ℕ) :
    (B.fixedGraphLaw types).expect (fun G => f (commonPrefixCount types τ G m)) =
      f 0 + ∑ t ∈ Finset.range m, if commonArrives types τ t then (B.fixedGraphLaw types).expect
        (fun G => (f (commonPrefixCount types τ G t + 1) - f (commonPrefixCount types τ G t)) *
          B.commonRetain τ ^ commonPrefixCount types τ G t) else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [B.commonExpect_succ types τ m f, ih, Finset.sum_range_succ, add_assoc]

private theorem commonInv_increment (j : ℕ) :
    (((B.commonRetain τ)⁻¹) ^ (j + 1) - ((B.commonRetain τ)⁻¹) ^ j) *
        B.commonRetain τ ^ j = B.commonWaitStep τ := by
  let r := B.commonRetain τ
  have hr : r ≠ 0 := (B.commonRetain_pos τ).ne'
  change ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ j) * r ^ j = r⁻¹ - 1
  have h : (r⁻¹) ^ j * r ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
  rw [pow_succ]
  calc
    _ = ((r⁻¹) ^ j * r ^ j) * (r⁻¹ - 1) := by ring
    _ = _ := by rw [h, one_mul]

/-- The expected exponential potential after scanning the whole block;
the drift per candidate in this block is `b/(1-b)`. -/
theorem commonExpect_potential :
    (B.fixedGraphLaw types).expect (fun G => ((B.commonRetain τ)⁻¹) ^ commonPrefixCount types τ G n) =
      1 + B.commonWaitStep τ * commonTypeSize types τ := by
  rw [B.commonExpect_sum types τ (fun j => ((B.commonRetain τ)⁻¹) ^ j) n, pow_zero]
  simp_rw [B.commonInv_increment τ, FiniteLaw.expect_const]
  rw [← sum_commonArrives types τ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by
    by_cases h : commonArrives types τ t <;> simp [h]

private theorem commonStopped_increment (j m : ℕ) :
    (((B.commonRetain τ)⁻¹) ^ (min (j + 1) m) - ((B.commonRetain τ)⁻¹) ^ (min j m)) *
        B.commonRetain τ ^ j = if j < m then B.commonWaitStep τ else 0 := by
  by_cases h : j < m
  · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), ite_eq_left h,
      B.commonInv_increment τ]
  · rw [min_eq_right (Nat.le_of_not_gt h), min_eq_right (by omega), ite_eq_right h, sub_self, zero_mul]

private theorem commonExpect_stopped_potential (m : ℕ) :
    (B.fixedGraphLaw types).expect
        (fun G => ((B.commonRetain τ)⁻¹) ^ min (commonPrefixCount types τ G n) m) =
      1 + ∑ t ∈ Finset.range n, if commonArrives types τ t then B.commonWaitStep τ *
        (B.fixedGraphLaw types).prob (fun G => commonPrefixCount types τ G t < m) else 0 := by
  rw [B.commonExpect_sum types τ (fun j => ((B.commonRetain τ)⁻¹) ^ min j m) n, zero_min, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : commonArrives types τ t
  · simp only [h, ↓reduceIte, B.commonStopped_increment τ]
    rw [FiniteLaw.prob, ← FiniteLaw.expect_mul]
    apply congrArg (B.fixedGraphLaw types).expect
    funext G
    by_cases hg : commonPrefixCount types τ G t < m <;> simp [hg]
  · simp [h]

theorem common_prob_potential_ge {x : ℝ} (hx : 0 < x) :
    (B.fixedGraphLaw types).prob (fun G => x ≤ ((B.commonRetain τ)⁻¹) ^ commonPrefixCount types τ G n) ≤
      (1 + B.commonWaitStep τ * commonTypeSize types τ) / x := by
  rw [← B.commonExpect_potential types τ]
  exact eventProb_ge_le (B.fixedGraphLaw types).nonneg
    (fun G => pow_nonneg (inv_nonneg.mpr (B.commonRetain_pos τ).le) _) hx

/-- Lower-tail waiting-time bound, using the expected number of candidates
while the process is below the target, with no infinite extension. -/
theorem common_prob_count_lt_le (hp : 0 < B.p) (hN : 0 < commonTypeSize types τ) (m : ℕ) :
    (B.fixedGraphLaw types).prob (fun G => commonPrefixCount types τ G n < m) ≤
      ((B.commonRetain τ)⁻¹) ^ m / (B.commonWaitStep τ * commonTypeSize types τ) := by
  let P := B.fixedGraphLaw types
  let Q : ℝ := (B.commonRetain τ)⁻¹
  let a := B.commonWaitStep τ
  let E (t : ℕ) (G : Graph n) := commonPrefixCount types τ G t < m
  have hQ : 1 ≤ Q := (one_le_inv₀ (B.commonRetain_pos τ)).mpr (B.commonRetain_lt_one τ hp).le
  have ha : 0 < a := (B.commonEdgeRate_pos τ hp).trans_le (B.commonEdgeRate_le_waitStep τ hp)
  have hz : 0 < a * (commonTypeSize types τ : ℝ) := mul_pos ha (by exact_mod_cast hN)
  have hpot : P.expect (fun G => Q ^ min (commonPrefixCount types τ G n) m) ≤ Q ^ m :=
    (P.expect_mono (g := fun _ => Q ^ m)
      (fun G => pow_le_pow_right₀ hQ (min_le_right _ _))).trans_eq (P.expect_const _)
  have hsum : P.prob (E n) * (a * (commonTypeSize types τ : ℝ)) ≤
      ∑ t ∈ Finset.range n, if commonArrives types τ t then a * P.prob (E t) else 0 := by
    rw [← sum_commonArrives types τ, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    by_cases h : commonArrives types τ t
    · simp only [h, ↓reduceIte, mul_one]
      rw [mul_comm (P.prob (E n))]
      exact mul_le_mul_of_nonneg_left (P.prob_mono (fun G hG =>
        (commonPrefixCount_mono types τ G (Finset.mem_range.mp ht).le).trans_lt hG)) ha.le
    · simp [h]
  rw [le_div_iff₀ hz]
  refine hsum.trans ?_
  have h := B.commonExpect_stopped_potential types τ m
  linarith

end BlockParameters
end
end GreedyMIS
