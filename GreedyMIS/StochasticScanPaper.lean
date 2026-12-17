module

public import GreedyMIS.StochasticScan
public import GreedyMIS.ScanDynamicsScalesPassage
public import GreedyMIS.AdaptiveHitsScales
public import GreedyMIS.ConcentrationGraphScales
import Mathlib.Tactic

/-! Normalize the stochastic scan interface to the paper's parameters. -/

@[expose] public section

namespace GreedyMIS

open Filter
open scoped BigOperators

noncomputable section

namespace PaperScanScales

variable {n k : ℕ} {α : Type*} (S : PaperScanScales n k)
variable (T : Tree n α) (order : α → Order n) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k))

def actualScanLevels (w : World n k) : ℕ → ScanLevel (hitRate n) :=
  w.scanLevel T order (S.valid.block hh) S.valid.hit_pos S.hit_le_half

@[simp] theorem actualScanLevels_z (w : World n k) {i : ℕ} (hi : i ≤ k) :
    (S.actualScanLevels T order hh w i).z = paperScanZ n k i := by
  change levelMass (ratio n k) (World.scanIndex k i) = _
  rw [← paperScanZ_fin, World.scanIndex_val hi]

@[simp] theorem actualScanLevels_c (w : World n k) {i : ℕ} (hi : i ≤ k) :
    (S.actualScanLevels T order hh w i).c = paperScanC n k i := by
  change within (Real.log n) k (World.scanIndex k i) = _
  rw [← paperScanC_fin, World.scanIndex_val hi]

@[simp] theorem actualScanError_eq {i : ℕ} (hi : i ≤ k) :
    World.scanError (S.valid.block hh) (queryBudget n k) (degreeScale n) i = paperScanError n k i := by
  unfold World.scanError paperScanError
  simp only [ValidScales.block, ← paperScanZ_fin, World.scanIndex_val hi]

theorem actualScanLevels_kernelMatch (w : World n k) :
    PaperScanKernelMatch S h hh (S.actualScanLevels T order hh w) :=
  fun _ hi hik => w.scanLevel_stageBlockers T order (S.valid.block hh) S.valid.hit_pos
    S.hit_le_half hi hik

end PaperScanScales

private theorem scan_level_card_le_vertices {n k : ℕ} (hn : (0 : ℝ) < n)
    (hlog : Real.exp 1 ≤ Real.log n) (hk : allowedLevelCount n k) : (k : ℝ) + 1 ≤ n := by
  have hL1 : 1 ≤ Real.log n := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL0 : 0 ≤ Real.log n := by linarith
  have hloglog : 1 ≤ Real.log (Real.log n) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog
  have hk' : (k : ℝ) ≤ Real.sqrt (Real.log n) :=
    hk.2.trans (Real.sqrt_le_sqrt (div_le_self hL0 hloglog))
  have hs : Real.sqrt (Real.log n) ≤ Real.log n :=
    Real.sqrt_le_iff.mpr ⟨hL0, by nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hL1)]⟩
  linarith [hk'.trans hs, Real.log_le_sub_one_of_pos hn]

/-- In the paper's scaling the explicit scan fluctuation tail is eventually
smaller than any fixed inverse power, uniformly over the allowed levels. -/
theorem eventually_scanFluctuationFailure_le_rpow (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k → ∀ B : BlockParameters k,
      B.L = Real.log n → B.scanFluctuationFailure n ≤ (n : ℝ) ^ (-A) := by
  filter_upwards [eventually_ge_atTop (6 : ℕ),
    tendsto_log_of_vertices.eventually_ge_atTop (Real.exp 1),
    tendsto_log_of_vertices.eventually_ge_atTop (8 * (A + 3))]
    with n hn hlog hlarge k hk B hL
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hkn := scan_level_card_le_vertices hn0 hlog hk
  have hcoef : 6 * ((k : ℝ) + 1) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h := mul_le_mul hnR hkn (by positivity) hn0.le
    nlinarith [mul_le_mul_of_nonneg_right h hn0.le]
  have hexp : Real.exp (-(Real.log n) ^ 2 / 8) ≤ Real.exp (-(A + 3) * Real.log n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hlarge hL0]
  unfold BlockParameters.scanFluctuationFailure
  rw [hL]
  calc
    _ ≤ (n : ℝ) ^ 3 * Real.exp (-(A + 3) * Real.log n) :=
      mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add]
      congr 1
      ring

/-- Uniform polynomial failure bound for the complete stochastic scan event. -/
theorem eventually_worldLaw_prob_paper_scan_failure_le (Out : ℕ → Type*) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : PaperScanScales n k) {h : ℝ}
      (hh : h ∈ Set.Icc 0 (alternative n k)) (T : Tree n (Out n)) (order : Out n → Order n),
      T.depth ≤ queryBudget n k →
      (S.valid.block hh).worldLaw.prob (fun w : World n k => ¬
        (0 < (S.valid.block hh).worldLaw.mass w ∧
          (S.valid.block hh).HasIndependentSetCaps w.1 w.graph ∧
          w.HasScanPrefixErrors T order (S.valid.block hh) S.valid.hit_pos S.hit_le_half
            (queryBudget n k) (degreeScale n))) ≤ 3 * (n : ℝ) ^ (-16 : ℝ) := by
  filter_upwards [eventually_hit_level_ge_log_mul (4 * (16 + 1)),
    eventually_scanFluctuationFailure_le_rpow 16, eventually_ge_atTop (3 : ℕ),
    tendsto_log_of_vertices.eventually_ge_atTop (Real.exp 1)]
    with n hhit hfluc hn hlog k S h hh T order hq
  let B := S.valid.block hh
  have hBound := B.worldLaw_prob_scan_failure_le_of_hitRate T order S.valid.hit_pos
    S.hit_le_half hq S.n_pos rfl
  have hHit := S.valid.adaptive_count_failure_le_rpow hh 16 (hhit k S.valid)
  have hFluc := hfluc k S.valid.levels B rfl
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hCap : B.capFailureBound n ≤ (n : ℝ) ^ (-16 : ℝ) := by
    have hn' := scan_level_card_le_vertices hn0 hlog S.valid.levels
    refine (B.capFailureBound_le_poly S.n_pos rfl S.valid.hit_pos hn').trans ?_
    change 3 * (n : ℝ) * Real.exp (-18 * Real.log n) ≤ _
    have hProd : (n : ℝ) * n = Real.exp (Real.log n + Real.log n) := by
      rw [Real.exp_add, Real.exp_log hn0]
    calc
      _ ≤ ((n : ℝ) * n) * Real.exp (-18 * Real.log n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnR hn0.le) (Real.exp_nonneg _)
      _ = _ := by
        rw [hProd, ← Real.exp_add, Real.rpow_def_of_pos hn0]
        congr 1
        ring
  refine hBound.trans ?_
  change B.hitCountFailure (queryBudget n k) +
    (∑ i : Level k, B.touchedCountFailure (queryBudget n k) i) + B.capFailureBound n +
    B.scanFluctuationFailure n ≤ 3 * (n : ℝ) ^ (-16 : ℝ)
  change B.hitCountFailure (queryBudget n k) +
    (∑ i : Level k, B.touchedCountFailure (queryBudget n k) i) ≤ (n : ℝ) ^ (-16 : ℝ) at hHit
  linarith

end
end GreedyMIS
