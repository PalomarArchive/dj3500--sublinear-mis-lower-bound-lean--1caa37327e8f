module

public import GreedyMIS.StochasticScanPaper
public import GreedyMIS.Result
import Mathlib.Tactic

/-! Separation of the actual graph laws in the order selected by a bounded tree. -/

@[expose] public section

open Filter
open scoped BigOperators

namespace GreedyMIS

noncomputable section

variable {n k : ℕ}

private theorem scan_null_count (S : PaperScanScales n k) (T : Tree n (Output n))
    (w : World n k) (hh : (0 : ℝ) ∈ Set.Icc 0 (alternative n k))
    (hc : (S.valid.block hh).HasIndependentSetCaps w.1 w.graph)
    (he : w.HasScanPrefixErrors T Output.order (S.valid.block hh) S.valid.hit_pos S.hit_le_half
      (queryBudget n k) (degreeScale n)) :
    hitRate n * orderedTarget w.graph (T.eval w.graph) ≤ 77 * (k : ℝ) * Real.log n ^ 3 := by
  let B := S.valid.block hh
  let A := S.actualScanLevels T Output.order hh w
  have hgap := he.gap k S.k_pos le_rfl
  have hlead := he.lead k S.k_pos le_rfl
  rw [S.actualScanError_eq hh le_rfl] at hgap hlead
  have h := S.null_scaled_count A (S.actualScanLevels_z T Output.order hh w le_rfl)
    (S.actualScanLevels_kernelMatch T Output.order hh w) hgap hlead
    (fun _ hi => w.scanLevel_mass_cap T Output.order B S.valid.hit_pos S.hit_le_half hc hi n)
    (w.scanLevel_minor_cap T Output.order B S.valid.hit_pos S.hit_le_half hc k n)
  exact (w.scanLevel_sum_mass_end T Output.order B S.valid.hit_pos S.hit_le_half).symm.le.trans h

private theorem scan_alt_count (S : PaperScanScales n k) (T : Tree n (Output n)) (w : World n k)
    (hh : alternative n k ∈ Set.Icc 0 (alternative n k))
    (hw : 0 < (S.valid.block hh).worldLaw.mass w)
    (hc : (S.valid.block hh).HasIndependentSetCaps w.1 w.graph)
    (he : w.HasScanPrefixErrors T Output.order (S.valid.block hh) S.valid.hit_pos S.hit_le_half
      (queryBudget n k) (degreeScale n)) :
    Real.log n ^ 5 ≤ hitRate n * orderedTarget w.graph (T.eval w.graph) := by
  let B := S.valid.block hh
  let A := S.actualScanLevels T Output.order hh w
  have hseed := he.seed
  rw [S.actualScanError_eq hh (Nat.zero_le k)] at hseed
  have hgap (i : ℕ) (hi : 0 < i) (hik : i ≤ k) :
      ScanPrefixError n (paperScanError n k i) (A i).gap (A i).gapDrift := by
    have h := he.gap i hi hik
    rwa [S.actualScanError_eq hh hik] at h
  have hmass (i : ℕ) (hi : 0 < i) (hik : i ≤ k) :
      ScanPrefixError n (paperScanError n k i) (A i).mass (A i).massDrift := by
    have h := he.mass i hi hik
    rwa [S.actualScanError_eq hh hik] at h
  have h := S.alternative_passage A (fun _ => S.actualScanLevels_z T Output.order hh w)
    (fun _ => S.actualScanLevels_c T Output.order hh w) (S.actualScanLevels_kernelMatch T Output.order hh w)
    (w.scanSeedRate T Output.order B)
    (World.scanLevel_seed_false T Output.order B S.valid.hit_pos S.hit_le_half hw)
    hseed (fun t _ => World.scanLevel_seed_lower T Output.order B S.valid.hit_pos S.hit_le_half hw t)
    hgap hmass (fun _ hi t _ => w.scanLevel_mass_cap T Output.order B S.valid.hit_pos S.hit_le_half hc hi t)
    (fun i _ _ t _ => w.scanLevel_minor_cap T Output.order B S.valid.hit_pos S.hit_le_half hc i t)
  exact h.2.2.trans ((last_scan_mass_le_total A n k).trans_eq
    (w.scanLevel_sum_mass_end T Output.order B S.valid.hit_pos S.hit_le_half))

private theorem BlockParameters.graphLaw_prob_bad_of_world {B : BlockParameters k}
    {E : World n k → Prop} {C : Graph n → Prop} {ε₁ ε₂ : ℝ}
    (hworld : B.worldLaw.prob (fun w => ¬ E w) ≤ ε₁)
    (hpromise : B.graphLaw.prob (fun G : Graph n => ¬ Promised G) ≤ ε₂)
    (hC : ∀ w, E w → C w.graph) :
    B.graphLaw.prob (fun G => ¬ (Promised G ∧ C G)) ≤ ε₁ + ε₂ := by
  have hcount : B.graphLaw.prob (fun G => ¬ C G) ≤ ε₁ := by
    rw [graphLaw, FiniteLaw.prob_map]
    exact (B.worldLaw.prob_mono (fun w hw hgood => hw (hC w hgood))).trans hworld
  calc
    _ = B.graphLaw.prob (fun G => ¬ C G ∨ ¬ Promised G) :=
      B.graphLaw.prob_congr (fun _ => by tauto)
    _ ≤ _ := (B.graphLaw.prob_or_le _ _).trans (add_le_add hcount hpromise)

/-- Simultaneous promise and count guarantees for every bounded ordinary tree,
with the absolute null constant `77`. -/
structure PaperChosenOrderSeparation (S : ValidScales n k) (ε : ℝ) : Prop where
  null_failure : ∀ T : Tree n (Output n), T.depth ≤ queryBudget n k →
    (nullGraphLaw S).prob (fun G => ¬ (Promised G ∧
      hitRate n * orderedTarget G (T.eval G) ≤ 77 * (k : ℝ) * Real.log n ^ 3)) ≤ ε
  alt_failure : ∀ T : Tree n (Output n), T.depth ≤ queryBudget n k →
    (altGraphLaw S).prob (fun G => ¬ (Promised G ∧
      Real.log n ^ 5 ≤ hitRate n * orderedTarget G (T.eval G))) ≤ ε

namespace PaperChosenOrderSeparation

variable {S : ValidScales n k} {ε ε' : ℝ} (H : PaperChosenOrderSeparation S ε)

include H

theorem mono (h : ε ≤ ε') : PaperChosenOrderSeparation S ε' :=
  ⟨fun T hT => (H.null_failure T hT).trans h, fun T hT => (H.alt_failure T hT).trans h⟩

theorem null_good (T : Tree n (Output n)) (hT : T.depth ≤ queryBudget n k) :
    1 - ε ≤ (nullGraphLaw S).prob (fun G => Promised G ∧
      hitRate n * orderedTarget G (T.eval G) ≤ 77 * (k : ℝ) * Real.log n ^ 3) := by
  have h := H.null_failure T hT
  rw [FiniteLaw.prob_not] at h
  linarith

theorem alt_good (T : Tree n (Output n)) (hT : T.depth ≤ queryBudget n k) :
    1 - ε ≤ (altGraphLaw S).prob (fun G => Promised G ∧
      Real.log n ^ 5 ≤ hitRate n * orderedTarget G (T.eval G)) := by
  have h := H.alt_failure T hT
  rw [FiniteLaw.prob_not] at h
  linarith

end PaperChosenOrderSeparation

theorem eventually_paper_chosen_order_separation_strong :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k),
      PaperChosenOrderSeparation S (4 * (n : ℝ) ^ (-16 : ℝ)) := by
  filter_upwards [eventually_paperScanScales, eventually_worldLaw_prob_paper_scan_failure_le Output,
    eventually_graphLaw_prob_not_promised_le_poly] with n hSS hw hp k S
  let SS := hSS k S.levels
  let hh₀ : (0 : ℝ) ∈ Set.Icc 0 (alternative n k) := ⟨le_rfl, S.alternative_nonneg⟩
  let hh₁ : alternative n k ∈ Set.Icc 0 (alternative n k) := ⟨S.alternative_nonneg, le_rfl⟩
  constructor
  · intro T hT
    have h := BlockParameters.graphLaw_prob_bad_of_world
      (hw k SS hh₀ T Output.order hT) (hp k S hh₀) (C := fun G =>
        hitRate n * orderedTarget G (T.eval G) ≤ 77 * (k : ℝ) * Real.log n ^ 3)
      (fun w h => scan_null_count SS T w hh₀ h.2.1 h.2.2)
    exact h.trans (by linarith)
  · intro T hT
    have h := BlockParameters.graphLaw_prob_bad_of_world
      (hw k SS hh₁ T Output.order hT) (hp k S hh₁) (C := fun G =>
        Real.log n ^ 5 ≤ hitRate n * orderedTarget G (T.eval G))
      (fun w h => scan_alt_count SS T w hh₁ h.1 h.2.1 h.2.2)
    exact h.trans (by linarith)

/-- Chosen-order separation with a uniform `n⁻¹²` failure bound. The
`null_good` and `alt_good` fields supply `paperTestingPair`. -/
theorem eventually_paper_chosen_order_separation :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k),
      PaperChosenOrderSeparation S ((n : ℝ) ^ (-12 : ℝ)) := by
  filter_upwards [eventually_paper_chosen_order_separation_strong, eventually_ge_atTop (2 : ℕ)]
    with n H hn k S
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  refine (H k S).mono ?_
  calc
    _ ≤ (n : ℝ) ^ (4 : ℕ) * (n : ℝ) ^ (-16 : ℝ) := by
      have h : (4 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) :=
        (by norm_num : (4 : ℝ) ≤ 2 ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hnR _)
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hnp.le _)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hnp]; norm_num

end
end GreedyMIS
