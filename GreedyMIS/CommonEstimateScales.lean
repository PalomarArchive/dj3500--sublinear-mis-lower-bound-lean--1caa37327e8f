module

public import GreedyMIS.CommonEstimateCompletion
public import GreedyMIS.ScanDynamicsScales
public import GreedyMIS.ConcentrationGraphScales
import Mathlib.Tactic

/-! Size and waiting-time scales for the terminal-plus block. -/

@[expose] public section

open Filter

namespace GreedyMIS

noncomputable section

def commonTerminalRate (n : ℕ) : ℝ := hitRate n * (Real.log n ^ 6)⁻¹

def commonMISScale (n : ℕ) : ℝ := Real.log n / (6 * commonTerminalRate n)

def commonBlockMean (n k : ℕ) : ℝ :=
  (n : ℝ) * kindMass (ratio n k) (commonTerminalKind k)

variable {n k : ℕ}

theorem commonMISScale_eq (hn : 0 < n) (hL : 0 < Real.log n) :
    commonMISScale n = (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ 7 / 6 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < degreeScale n := Real.rpow_pos_of_pos hnR _
  have he : degreeScale n ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [degreeScale, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    norm_num
  rw [← he, commonMISScale, commonTerminalRate, hitRate]
  field_simp [hd.ne', hL.ne']

namespace PaperScanScales

variable (S : PaperScanScales n k)

include S

theorem commonTerminalRate_pos : 0 < commonTerminalRate n :=
  mul_pos S.valid.hit_pos (inv_pos.mpr (pow_pos S.log_pos _))

theorem commonBlockMean_pos : 0 < commonBlockMean n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  have hk : k ≠ 0 := S.k_pos.ne'
  simpa only [commonBlockMean, commonTerminalKind, Fin.val_last, kindMass, hk, ↓reduceIte, levelMass] using
    (mul_pos hnR (div_pos (pow_pos S.valid.ratio_pos k) (by norm_num : (0 : ℝ) < 2)))

theorem commonBlockMean_mul_rate :
    commonBlockMean n k * commonTerminalRate n =
      Real.exp (Real.log n / 6) / (2 * Real.log n ^ 6) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  have hk : k ≠ 0 := S.k_pos.ne'
  have hscale : degreeScale n * ratio n k ^ k = Real.exp (Real.log n / 6) := by
    rw [ratio_last S.n_pos S.k_pos, degreeScale, ← Real.rpow_add hnR, Real.rpow_def_of_pos hnR]
    congr 1
    ring
  calc
    _ = ((n : ℝ) * hitRate n) * ratio n k ^ k / (2 * Real.log n ^ 6) := by
      simp only [commonBlockMean, commonTerminalRate, commonTerminalKind, kindMass, hk,
        ↓reduceIte, levelMass, Fin.val_last]
      ring
    _ = _ := by rw [S.vertex_mul_hit, hscale]

variable {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k))

omit S in theorem commonEdgeRate_terminal (V : ValidScales n k) :
    (V.block hh).commonEdgeRate (commonTerminalKind k) = commonTerminalRate n := by
  simp [BlockParameters.commonEdgeRate, ValidScales.block, commonTerminalKind, within, commonTerminalRate]

/-- Quantitative block-size-conditioned version of the logarithmic waiting-time estimate. -/
theorem commonTerminalCount_failure {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hbsmall : commonTerminalRate n ≤ η / 16) (types : Vertex n → Kind k)
    (hN₀ : commonBlockMean n k / 2 ≤ commonTypeSize types (commonTerminalKind k))
    (hN₁ : (commonTypeSize types (commonTerminalKind k) : ℝ) ≤ 2 * commonBlockMean n k) :
    let b := commonTerminalRate n
    let L := Real.log n
    let X G := b * (commonPrefixCount types (commonTerminalKind k) G n : ℝ)
    ((S.valid.block hh).fixedGraphLaw types).prob (fun G =>
      ¬ ((1 - η) * (L / 6) ≤ X G ∧ X G ≤ (1 + η) * (L / 6))) ≤
      5 * Real.exp (-η * (L / 6)) + 4 * L ^ 6 * Real.exp (-(η / 2) * (L / 6)) := by
  let B := S.valid.block hh
  let τ := commonTerminalKind k
  let b := commonTerminalRate n
  let r := B.commonRetain τ
  let a := B.commonWaitStep τ
  let ℓ := -Real.log r
  let L := Real.log n
  let d := L / 6
  let N := commonTypeSize types τ
  let μ := commonBlockMean n k
  let P := B.fixedGraphLaw types
  let X G := commonPrefixCount types τ G n
  have hd : 1 ≤ d := by dsimp [d, L]; linarith [S.log_large]
  have hd0 : 0 ≤ d := by linarith
  have hbr : B.commonEdgeRate τ = b := commonEdgeRate_terminal hh S.valid
  have hb : 0 < b := S.commonTerminalRate_pos
  have hr : 0 < r := B.commonRetain_pos τ
  have hre : r = 1 - b := (B.commonRetain_eq τ).trans (congrArg (1 - ·) hbr)
  have ha₀ : b ≤ a := by rw [← hbr]; exact B.commonEdgeRate_le_waitStep τ S.valid.hit_pos
  have ha₁ : a ≤ 2 * b := by rw [← hbr]; exact B.commonWaitStep_le τ S.valid.hit_pos
  have hℓ₀ : b ≤ ℓ := by linarith [Real.log_le_sub_one_of_pos hr]
  have hℓ₁ : ℓ ≤ a := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rwa [Real.log_inv] at h
  have hpot (m : ℕ) : (r⁻¹) ^ m = Real.exp (ℓ * m) := by
    rw [mul_comm, Real.exp_nat_mul]
    have e : Real.exp ℓ = r⁻¹ := by
      dsimp [ℓ]
      rw [← Real.log_inv, Real.exp_log (inv_pos.mpr hr)]
    rw [e]
  have hScale : μ * b = Real.exp d / (2 * L ^ 6) := S.commonBlockMean_mul_rate
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ S.log_one
  have hD₁ : μ * b ≤ Real.exp d := by
    rw [hScale]
    exact div_le_self (Real.exp_nonneg d) (show (1 : ℝ) ≤ 2 * L ^ 6 by linarith)
  have hNpos : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N from
      (div_pos S.commonBlockMean_pos (by norm_num)).trans_le hN₀)
  have hEN : 1 + a * (N : ℝ) ≤ 5 * Real.exp d := by
    have h1 := mul_le_mul ha₁ hN₁ (Nat.cast_nonneg N) (by positivity : 0 ≤ 2 * b)
    have hExp : 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    nlinarith
  have hUp : P.prob (fun G => (1 + η) * d < b * (X G : ℝ)) ≤ 5 * Real.exp (-η * d) := by
    refine (P.prob_mono (F := fun G => Real.exp ((1 + η) * d) ≤ (r⁻¹) ^ X G) (fun G hG => ?_)).trans
      ((B.common_prob_potential_ge types τ (Real.exp_pos ((1 + η) * d))).trans ?_)
    · rw [hpot]
      exact Real.exp_le_exp.mpr (hG.le.trans (mul_le_mul_of_nonneg_right hℓ₀ (Nat.cast_nonneg _)))
    · calc
        _ ≤ (5 * Real.exp d) / Real.exp ((1 + η) * d) :=
          div_le_div_of_nonneg_right hEN (Real.exp_nonneg _)
        _ = _ := by rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  let m := ⌈(1 - η) * d / b⌉₊
  have hM : (1 - η) * d / b ≤ (m : ℝ) := Nat.le_ceil _
  have hceil : (m : ℝ) < (1 - η) * d / b + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) hd0) hb.le)
  have hmb : b * (m : ℝ) ≤ (1 - η) * d + b := by
    calc
      _ ≤ b * ((1 - η) * d / b + 1) := mul_le_mul_of_nonneg_left hceil.le hb.le
      _ = _ := by field_simp [hb.ne']
  have hb' : b ≤ (η / 16) * d := hbsmall.trans (le_mul_of_one_le_right (by positivity) hd)
  have hmb' : b * (m : ℝ) ≤ (1 - η + η / 16) * d := by linarith
  have hfac : ℓ ≤ b * (1 + 2 * b) := by
    have hbr' : 0 < 1 - b := by rwa [← hre]
    have hhalf : b ≤ 1 / 2 := by rw [← hbr]; exact B.commonEdgeRate_le_half τ
    have hi : (1 - b)⁻¹ ≤ 1 + 2 * b := by
      rw [inv_eq_one_div, div_le_iff₀ hbr']
      nlinarith [mul_nonneg hb.le (show 0 ≤ 1 - 2 * b by linarith)]
    refine hℓ₁.trans ?_
    change B.commonWaitStep τ ≤ _
    rw [B.commonWaitStep_eq τ, hbr, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hi hb.le
  have hExpLo : ℓ * (m : ℝ) ≤ (1 - η / 2) * d := by
    have hcoef : (1 + 2 * b) * (1 - η + η / 16) ≤ 1 - η / 2 := by
      calc
        _ ≤ (1 + η / 8) * (1 - η + η / 16) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ _ := by nlinarith [sq_nonneg η]
    calc
      _ ≤ (1 + 2 * b) * (b * (m : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg m)]
      _ ≤ (1 + 2 * b) * ((1 - η + η / 16) * d) := mul_le_mul_of_nonneg_left hmb' (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hd0
  have hDen : Real.exp d / (4 * L ^ 6) ≤ a * (N : ℝ) := by
    calc
      _ = b * (μ / 2) := by
        rw [show (4 : ℝ) * L ^ 6 = (2 * L ^ 6) * 2 by ring, ← div_div, ← hScale]
        ring
      _ ≤ _ := mul_le_mul ha₀ hN₀ (div_nonneg S.commonBlockMean_pos.le (by norm_num))
        (hb.le.trans ha₀)
  have hLo : P.prob (fun G => b * (X G : ℝ) < (1 - η) * d) ≤
      4 * L ^ 6 * Real.exp (-(η / 2) * d) := by
    refine (P.prob_mono (F := fun G => X G < m) (fun G hg => ?_)).trans
      ((B.common_prob_count_lt_le types τ S.valid.hit_pos hNpos m).trans ?_)
    · have hreal : (X G : ℝ) < (m : ℝ) :=
        ((lt_div_iff₀ hb).mpr (by rwa [mul_comm])).trans_le hM
      exact_mod_cast hreal
    · rw [hpot]
      calc
        _ ≤ Real.exp ((1 - η / 2) * d) / (a * (N : ℝ)) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hExpLo)
            (mul_nonneg (hb.le.trans ha₀) (Nat.cast_nonneg _))
        _ ≤ Real.exp ((1 - η / 2) * d) / (Real.exp d / (4 * L ^ 6)) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hDen
        _ = _ := by rw [div_div_eq_mul_div, mul_comm (Real.exp _), mul_div_assoc, ← Real.exp_sub]
                    congr 2
                    ring
  change P.prob (fun G => ¬ ((1 - η) * d ≤ b * (X G : ℝ) ∧ b * (X G : ℝ) ≤ (1 + η) * d)) ≤ _
  refine (P.prob_mono (F := fun G => (1 + η) * d < b * (X G : ℝ) ∨
    b * (X G : ℝ) < (1 - η) * d) (fun G h => ?_)).trans ((P.prob_or_le _ _).trans (add_le_add hUp hLo))
  by_cases hg : (1 - η) * d ≤ b * (X G : ℝ)
  · exact Or.inl (lt_of_not_ge (fun hu => h ⟨hg, hu⟩))
  · exact Or.inr (lt_of_not_ge hg)

end PaperScanScales
end
end GreedyMIS
