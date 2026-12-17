module

public import GreedyMIS.Testing
public import GreedyMIS.Rates
import Mathlib.Tactic

/-! Lower-bound consequences of the two distribution-specific estimates. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace GreedyMIS

variable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}

noncomputable def nullGraphLaw (S : ValidScales n k) : FiniteLaw (Graph n) :=
  (S.block ⟨le_rfl, S.alternative_nonneg⟩).graphLaw

noncomputable def altGraphLaw (S : ValidScales n k) : FiniteLaw (Graph n) :=
  (S.block ⟨S.alternative_nonneg, le_rfl⟩).graphLaw

/-- Convert the count separation and testing estimates for the actual block laws
to the input required by the finite two-point reduction. -/
noncomputable def paperTestingPair (S : ValidScales n k) {A C ε η : ℝ} (hA : 0 ≤ A)
    (hcut : A * (C * k * Real.log n ^ 3) ≤ Real.log n ^ 4)
    (hnull : ∀ T : Tree n (Output n), T.depth ≤ queryBudget n k →
      1 - ε ≤ (nullGraphLaw S).prob (fun G => Promised G ∧
        hitRate n * orderedTarget G (T.eval G) ≤ C * k * Real.log n ^ 3))
    (halt : ∀ T : Tree n (Output n), T.depth ≤ queryBudget n k →
      1 - ε ≤ (altGraphLaw S).prob (fun G => Promised G ∧
        Real.log n ^ 5 ≤ hitRate n * orderedTarget G (T.eval G)))
    (hinfo : ∀ T : Tree n Bool, T.depth ≤ queryBudget n k →
      |(altGraphLaw S).prob (fun G => T.eval G = true) -
        (nullGraphLaw S).prob (fun G => T.eval G = true)| ≤ η) :
    TestingPair n (queryBudget n k) orderedTarget A ε η where
  nullLaw := nullGraphLaw S
  altLaw := altGraphLaw S
  cut := Real.log n ^ 4 / hitRate n
  null_small T hT := (hnull T hT).trans ((nullGraphLaw S).prob_mono (fun G hG => by
    refine ⟨hG.1, (le_div_iff₀ S.hit_pos).mpr ?_⟩
    calc
      A * orderedTarget G (T.eval G) * hitRate n =
          A * (hitRate n * orderedTarget G (T.eval G)) := by ring
      _ ≤ A * (C * k * Real.log n ^ 3) := mul_le_mul_of_nonneg_left hG.2 hA
      _ ≤ _ := hcut))
  alt_large T hT := (halt T hT).trans ((altGraphLaw S).prob_mono (fun G hG => by
    refine ⟨hG.1, (div_lt_iff₀ S.hit_pos).mpr ?_⟩
    have hL : 0 < Real.log n := by linarith [S.log_ge_two]
    have h : Real.log n ^ 4 < Real.log n ^ 5 := by
      rw [pow_succ (Real.log n) 4]
      exact lt_mul_of_one_lt_right (pow_pos hL _) (by linarith [S.log_ge_two])
    rw [mul_comm]
    exact h.trans_le hG.2))
  indistinguishable := hinfo

theorem RandomStrategy.orderedTarget_measurable (T : RandomStrategy Ω n) (G : Graph n) :
    Measurable (fun ω => orderedTarget G ((T.tree ω).eval G)) := by
  let _ : MeasurableSpace (Order n) := ⊤
  let _ : DiscreteMeasurableSpace (Order n) := ⟨fun _ => trivial⟩
  exact (Measurable.of_discrete (f := fun π : Order n => (greedyCount G π : ℝ))).comp
    (T.orderMeasurable G)

theorem RandomStrategy.meanTarget_measurable (T : RandomStrategy Ω n) (G : Graph n) :
    Measurable (fun ω => meanTarget G ((T.tree ω).eval G)) :=
  measurable_const

theorem explicit_rate_of_testing_pair {A δ ε η : ℝ} {target : Graph n → Output n → ℝ}
    (D : TestingPair n (queryBudget n k) target A ε η)
    (hrate : 2 ≤ preciseRate n k) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hgap : η + 4 * ε < δ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : RandomStrategy Ω n) (hMeas : ∀ G, Measurable (fun ω => target G ((T.tree ω).eval G)))
    (hSuccess : ∀ G, Promised G →
      1 / 2 + δ ≤ μ.real {ω | succeeds target A G ((T.tree ω).eval G)}) :
    ∃ G, Promised G ∧ ENNReal.ofReal (δ / 4 * preciseRate n k) < expectedCost μ T G := by
  have hq : 0 < queryBudget n k := Nat.floor_pos.mpr (by linarith)
  obtain ⟨G, hG, hGcost⟩ :=
    lower_bound_of_testing_pair target D hq hδ hδ' hgap μ T hMeas hSuccess
  refine ⟨G, hG, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hGcost⟩
  have h := mul_le_mul_of_nonneg_left (preciseRate_le_twice_queryBudget hrate)
    (show 0 ≤ δ / 4 by positivity)
  nlinarith

theorem ordered_explicit_rate_of_testing_pair {A δ ε η : ℝ}
    (D : TestingPair n (queryBudget n k) orderedTarget A ε η)
    (hrate : 2 ≤ preciseRate n k) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hgap : η + 4 * ε < δ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : RandomStrategy Ω n)
    (hSuccess : ∀ G, Promised G →
      1 / 2 + δ ≤ μ.real {ω | succeeds orderedTarget A G ((T.tree ω).eval G)}) :
    ∃ G, Promised G ∧ ENNReal.ofReal (δ / 4 * preciseRate n k) < expectedCost μ T G :=
  explicit_rate_of_testing_pair D hrate hδ hδ' hgap μ T T.orderedTarget_measurable hSuccess

theorem ordered_optimized_rate_of_testing_pair {A δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᶠ n : ℕ in atTop, ∀ {ε η : ℝ},
      TestingPair n (queryBudget n (optimizedLevelCount n)) orderedTarget A ε η →
      η + 4 * ε < δ → ∀ T : RandomStrategy Ω n,
      (∀ G, Promised G →
        1 / 2 + δ ≤ μ.real {ω | succeeds orderedTarget A G ((T.tree ω).eval G)}) →
      ∃ G, Promised G ∧ ENNReal.ofReal (δ / 4 * nearOptimalRate n) < expectedCost μ T G := by
  filter_upwards [eventually_optimizedLevelCount_rates] with n hn
  intro ε η D hgap T hSuccess
  obtain ⟨G, hG, hcost⟩ := ordered_explicit_rate_of_testing_pair D hn.2.2 hδ hδ' hgap μ T hSuccess
  exact ⟨G, hG, lt_of_le_of_lt
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn.2.1 (by positivity))) hcost⟩

end GreedyMIS
