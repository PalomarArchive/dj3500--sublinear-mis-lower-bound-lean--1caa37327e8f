module

public import GreedyMIS.AdaptiveHitsSecondMoments
public import GreedyMIS.Rates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Uniform quantitative specialization of the adaptive query bounds. -/

open Filter
open scoped BigOperators Topology

@[expose] public section

namespace GreedyMIS

noncomputable section

variable {n k : ℕ} {α : Type*}

private theorem positiveMassSum_add_terminal_le {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1 / 2) (k : ℕ) : positiveMassSum s k + s ^ k ≤ 1 := by
  induction k with
  | zero => simp [positiveMassSum]
  | succ k ih =>
    rw [positiveMassSum_succ, pow_succ]
    calc
      _ = s * (1 + (positiveMassSum s k + s ^ k)) := by ring
      _ ≤ s * 2 := mul_le_mul_of_nonneg_left (by linarith) hs₀
      _ ≤ _ := by linarith

theorem levelMass_ge_terminal {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) (i : Level k) :
    s ^ k ≤ levelMass s i := by
  unfold levelMass
  split
  · linarith [positiveMassSum_add_terminal_le hs₀ hs₁ k]
  · exact pow_le_pow_of_le_one hs₀ (by linarith) (Nat.le_of_lt_succ i.isLt)

theorem levelMass_le_one {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) (i : Level k) :
    levelMass s i ≤ 1 := by
  rw [← levelMass_total k s]
  exact Finset.single_le_sum (f := levelMass s) (fun j _ => levelMass_nonneg hs₀ hs₁ j)
    (Finset.mem_univ _)

/-- Uniform lower bound on the touched mean scale, including the floor in
`queryBudget`. The exponent `1/8` leaves room for the logarithmic denominator. -/
theorem queryBudget_hit_level_ge_exp (hn : 0 < n) (S : ValidScales n k)
    (hs : Real.log (Real.log n) / Real.log n ≤ 1 / 36864)
    (hlarge : 8 * Real.log 2 ≤ Real.log n) (i : Level k) :
    Real.exp (Real.log n / 8) / 2 ≤ hitRate n * queryBudget n k * levelMass (ratio n k) i := by
  let L := Real.log n
  let l := Real.log L
  let p := hitRate n
  let s := ratio n k
  let u := Real.sqrt (L / l)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : 0 < k := by have := S.levels.1; omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast S.levels.1
  have hL : 0 < L := by linarith [S.log_ge_two]
  have hl : 0 < l := Real.log_pos (by linarith [S.log_ge_two])
  have hs₀ : 0 ≤ s := S.ratio_pos.le
  have hp : 0 < p := S.hit_pos
  have hu : (192 : ℝ) ≤ u := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    apply (le_div_iff₀ hl).mpr
    have h := (div_le_iff₀ hL).mp hs
    change l ≤ _ at h
    norm_num
    linarith
  have hlog : 24 * (k : ℝ) * l ≤ L / 8 := by
    have h : 192 * (k : ℝ) * l ≤ L := calc
      _ ≤ u ^ 2 * l := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hu S.levels.2 hk'.le (Real.sqrt_nonneg _)) hl.le
      _ = L := by dsimp [u]; rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
    linarith
  have hpInv : p⁻¹ = Real.exp (2 * L / 3) := by
    dsimp [p, L]
    rw [hitRate, inv_inv, degreeScale, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
      Real.rpow_def_of_pos hn']
    congr 1
    norm_num
    ring
  have hsThree : s ^ 3 = Real.exp (-(L / (2 * k))) := by
    dsimp [s, L]
    rw [ratio, Real.rpow_def_of_pos hn', ← Real.exp_nat_mul]
    congr 1
    field_simp [hk'.ne']
    ring
  have hsLast : s ^ k = Real.exp (-(L / 6)) := by
    rw [show s ^ k = (n : ℝ) ^ (-1 / 6 : ℝ) from ratio_last hn hk,
      Real.rpow_def_of_pos hn']
    dsimp [L]
    congr 1
    ring
  have hLpow : L ^ (24 * k) = Real.exp (24 * (k : ℝ) * l) := by
    rw [show (24 : ℝ) * k = ((24 * k : ℕ) : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log hL]
  have hprod :
      p * preciseRate n k * s ^ k = Real.exp (L / 2 - L / (2 * k) - 24 * (k : ℝ) * l) := by
    calc
      _ = p⁻¹ * s ^ 3 * s ^ k / L ^ (24 * k) := by
        rw [preciseRate_eq_budget_expression hn hk]
        change p * ((p ^ 2)⁻¹ * s ^ 3 / L ^ (24 * k)) * s ^ k = _
        field_simp [hp.ne', hL.ne']
      _ = _ := by
        rw [hpInv, hsThree, hsLast, hLpow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
        congr 1
        ring
  have hfrac : L / (2 * (k : ℝ)) ≤ L / 4 := by
    gcongr
    linarith
  have hprec : Real.exp (L / 8) ≤ p * preciseRate n k * s ^ k := by
    rw [hprod]
    exact Real.exp_le_exp.mpr (by linarith)
  have hr₂ : 2 ≤ preciseRate n k := by
    have hle : p * s ^ k ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hs₀ (by linarith [S.ratio_le_half])) hp.le).trans (by simpa using S.hit_le_one)
    have hr₀ : 0 ≤ preciseRate n k := by
      unfold preciseRate
      change 0 ≤ (n : ℝ) ^ (4 / 3 - 1 / (2 * k) : ℝ) / L ^ (24 * k)
      positivity
    calc
      2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L / 8) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ p * preciseRate n k * s ^ k := hprec
      _ = (p * s ^ k) * preciseRate n k := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hle hr₀
  have hq : preciseRate n k / 2 ≤ (queryBudget n k : ℝ) := by
    linarith [preciseRate_le_twice_queryBudget hr₂]
  calc
    _ ≤ (p * preciseRate n k * s ^ k) / 2 := div_le_div_of_nonneg_right hprec (by norm_num)
    _ = p * (preciseRate n k / 2) * s ^ k := by ring
    _ ≤ p * queryBudget n k * s ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hp.le) (pow_nonneg hs₀ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (levelMass_ge_terminal hs₀ S.ratio_le_half i) (by positivity)

/-- Eventually the smallest touched mean exceeds every fixed multiple of `log n`,
uniformly over the allowed numbers of levels. -/
theorem eventually_hit_level_ge_log_mul (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k (_S : ValidScales n k) (i : Level k),
      A * Real.log n ≤ hitRate n * queryBudget n k * levelMass (ratio n k) i := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_log_of_vertices.eventually_ge_atTop (max (8 * Real.log 2) (512 * A)),
    tendsto_log_ratio_of_vertices.eventually_lt_const (show (0 : ℝ) < 1 / 36864 by norm_num)]
    with n hn hL hs k S i
  let L := Real.log n
  have hL₀ : 0 ≤ L := by linarith [S.log_ge_two]
  have hAL : 512 * A ≤ L := (le_max_right _ _).trans hL
  have he : L / 16 ≤ Real.exp (L / 16) := by linarith [Real.add_one_le_exp (L / 16)]
  have he₂ : (L / 16) ^ 2 ≤ Real.exp (L / 8) := by
    calc
      _ ≤ Real.exp (L / 16) ^ 2 := pow_le_pow_left₀ (by positivity) he 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc
    _ ≤ (L / 16) ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hAL hL₀]
    _ ≤ Real.exp (L / 8) / 2 := div_le_div_of_nonneg_right he₂ (by norm_num)
    _ ≤ _ := queryBudget_hit_level_ge_exp hn S hs.le ((le_max_left _ _).trans hL) i

private theorem allowedLevelCount_add_two_le_vertices (S : ValidScales n k) :
    (k : ℝ) + 2 ≤ n := by
  let L := Real.log n
  have hL : 0 ≤ L := by linarith [S.log_ge_two]
  have hl : (1 / 2 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) S.log_ge_two
    linarith [Real.log_two_gt_d9]
  have hs : Real.sqrt (L / Real.log L) ≤ L := by
    have hd : L / Real.log L ≤ L ^ 2 := by
      refine (div_le_iff₀ (by linarith)).mpr ?_
      calc
        L ≤ L ^ 2 * (1 / 2 : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_right S.log_ge_two hL]
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (sq_nonneg L)
    simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt hd
  have h₁ : (k : ℝ) ≤ L := S.levels.2.trans hs
  have hn : (0 : ℝ) < n := by
    by_contra! h
    have he : (n : ℝ) = 0 := le_antisymm h (by positivity)
    have hh := S.log_ge_two
    rw [he, Real.log_zero] at hh
    norm_num at hh
  calc
    _ ≤ 2 * L := by linarith [S.log_ge_two]
    _ ≤ Real.exp (L / 2) ^ 2 := by
      have hh := Real.add_one_le_exp (L / 2)
      nlinarith [sq_nonneg (L / 2 - 1), pow_le_pow_left₀ (show 0 ≤ L / 2 + 1 by positivity) hh 2]
    _ = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ = _ := Real.exp_log hn

theorem ValidScales.adaptive_count_failure_le_rpow (S : ValidScales n k) {h : ℝ}
    (hh : h ∈ Set.Icc 0 (alternative n k)) (A : ℝ)
    (hscale : ∀ i : Level k,
      4 * (A + 1) * Real.log n ≤ hitRate n * queryBudget n k * levelMass (ratio n k) i) :
    (S.block hh).hitCountFailure (queryBudget n k) +
      ∑ i : Level k, (S.block hh).touchedCountFailure (queryBudget n k) i ≤
      (n : ℝ) ^ (-A) := by
  let L := Real.log n
  let t := hitRate n * queryBudget n k
  let z := levelMass (k := k) (ratio n k)
  let M := Real.exp (-(A + 1) * L)
  have ht : 0 ≤ t := mul_nonneg S.hit_pos.le (by positivity)
  have hz (i : Level k) : 0 ≤ z i := levelMass_nonneg S.ratio_pos.le S.ratio_le_half i
  have hlog : (5 / 8 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK : 4 * (A + 1) * L ≤ t :=
    (hscale (0 : Level k)).trans (by
      simpa using mul_le_mul_of_nonneg_left (levelMass_le_one S.ratio_pos.le S.ratio_le_half
        (0 : Level k)) ht)
  have hhit : Real.exp ((1 - 2 * Real.log 2) * t) ≤ M := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (-(1 / 4 : ℝ)) * t := mul_le_mul_of_nonneg_right (by linarith) ht
      _ ≤ _ := by linarith
  have htouch (i : Level k) : Real.exp ((3 - 10 * Real.log 2) * (t * z i)) ≤ M := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (-(1 / 4 : ℝ)) * (t * z i) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ht (hz i))
      _ ≤ _ := by have hi := hscale i; dsimp [M, L, t, z] at *; linarith
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity)
    (allowedLevelCount_add_two_le_vertices S)
  calc
    _ ≤ M + ∑ _i : Level k, M := add_le_add hhit (Finset.sum_le_sum fun i _ => htouch i)
    _ = ((k : ℝ) + 2) * M := by simp [Level]; ring
    _ ≤ (n : ℝ) * M :=
      mul_le_mul_of_nonneg_right (allowedLevelCount_add_two_le_vertices S) (Real.exp_nonneg _)
    _ = Real.exp (L * (-A)) := by
      rw [show (n : ℝ) = Real.exp L from (Real.exp_log hn).symm]
      dsimp [M]
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := (Real.rpow_def_of_pos hn _).symm

/-- A polynomially small simultaneous failure bound, uniform in the allowed
level count, the interpolation parameter and the fixed ordinary tree.
The output type may vary with the number of vertices. -/
theorem eventually_worldLaw_prob_adaptive_count_failure_le_dependent (Out : ℕ → Type*) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k))
      (T : Tree n (Out n)), T.depth ≤ queryBudget n k →
      (S.block hh).worldLaw.prob (fun w : World n k =>
        ¬ ((w.queryHitCount T : ℝ) ≤ 2 * (hitRate n * queryBudget n k) ∧
          ∀ i, (w.touchedCount T i : ℝ) ≤
            10 * (hitRate n * queryBudget n k * levelMass (ratio n k) i))) ≤ (n : ℝ) ^ (-A) := by
  filter_upwards [eventually_hit_level_ge_log_mul (4 * (A + 1))] with n hn k S h hh T hT
  exact ((S.block hh).worldLaw_prob_adaptive_count_failure T hT).trans
    (S.adaptive_count_failure_le_rpow hh A (hn k S))

/-- Uniform failure bound for a fixed output type. -/
theorem eventually_worldLaw_prob_adaptive_count_failure_le (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k))
      (T : Tree n α), T.depth ≤ queryBudget n k →
      (S.block hh).worldLaw.prob (fun w : World n k =>
        ¬ ((w.queryHitCount T : ℝ) ≤ 2 * (hitRate n * queryBudget n k) ∧
          ∀ i, (w.touchedCount T i : ℝ) ≤
            10 * (hitRate n * queryBudget n k * levelMass (ratio n k) i))) ≤ (n : ℝ) ^ (-A) :=
  eventually_worldLaw_prob_adaptive_count_failure_le_dependent (fun _ => α) A

/-- Uniform error-free mixed-moment bound for old hits at the actual query budget. -/
theorem eventually_worldLaw_expect_oldHitCount_le_dependent (Out : ℕ → Type*) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k))
      (T : Tree n (Out n)), T.depth ≤ queryBudget n k → ∀ i j,
      (S.block hh).worldLaw.expect
          (fun w : World n k => (w.oldHitCount T (queryBudget n k) i j : ℝ)) ≤
        hitRate n *
          (8 * (hitRate n * queryBudget n k * levelMass (ratio n k) i) *
            (hitRate n * queryBudget n k * levelMass (ratio n k) j)) := by
  filter_upwards [eventually_hit_level_ge_log_mul 1] with n hn k S h hh T hT i j
  have hl : (1 : ℝ) ≤ 1 * Real.log n := by linarith [S.log_ge_two]
  exact (S.block hh).worldLaw_expect_oldHitCount_le_scaled T hT i j
    (hl.trans (hn k S i)) (hl.trans (hn k S j))

/-- Uniform old-hit bound for a fixed output type. -/
theorem eventually_worldLaw_expect_oldHitCount_le :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k))
      (T : Tree n α), T.depth ≤ queryBudget n k → ∀ i j,
      (S.block hh).worldLaw.expect
          (fun w : World n k => (w.oldHitCount T (queryBudget n k) i j : ℝ)) ≤
        hitRate n *
          (8 * (hitRate n * queryBudget n k * levelMass (ratio n k) i) *
            (hitRate n * queryBudget n k * levelMass (ratio n k) j)) :=
  eventually_worldLaw_expect_oldHitCount_le_dependent (fun _ => α)

end
end GreedyMIS
