module

public import GreedyMIS.Model
public import GreedyMIS.FiniteLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! The two-point testing reduction, including private randomness and truncation. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace GreedyMIS

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

variable (target : Graph n → Output n → ℝ)

/-- The two distribution-specific properties are hypotheses of the testing reduction.
`η` bounds tests of the transcript, expressed as decision trees with Boolean leaves. -/
structure TestingPair (n q : ℕ) (target : Graph n → Output n → ℝ) (A ε η : ℝ) where
  nullLaw : FiniteLaw (Graph n)
  altLaw : FiniteLaw (Graph n)
  cut : ℝ
  null_small : ∀ T : Tree n (Output n), T.depth ≤ q →
    1 - ε ≤ nullLaw.prob (fun G => Promised G ∧ A * target G (T.eval G) ≤ cut)
  alt_large : ∀ T : Tree n (Output n), T.depth ≤ q →
    1 - ε ≤ altLaw.prob (fun G => Promised G ∧ cut < target G (T.eval G))
  indistinguishable : ∀ T : Tree n Bool, T.depth ≤ q →
    |altLaw.prob (fun G => T.eval G = true) - nullLaw.prob (fun G => T.eval G = true)| ≤ η

namespace FiniteLaw

variable {α : Type*} [Fintype α] (P : FiniteLaw α) (μ : Measure Ω)

omit [Fintype α] in
private theorem integrable_indicator_event [IsFiniteMeasure μ] (E : Ω → α → Prop)
    (hE : ∀ x, MeasurableSet {ω | E ω x}) (x : α) :
    Integrable (fun ω => if E ω x then (1 : ℝ) else 0) μ := by
  exact (integrable_const 1).indicator (hE x)

theorem integrable_prob [IsFiniteMeasure μ] (E : Ω → α → Prop)
    (hE : ∀ x, MeasurableSet {ω | E ω x}) : Integrable (fun ω => P.prob (E ω)) μ := by
  apply integrable_finsetSum
  intro x _
  exact (integrable_indicator_event μ E hE x).const_mul _

theorem integral_prob [IsFiniteMeasure μ] (E : Ω → α → Prop)
    (hE : ∀ x, MeasurableSet {ω | E ω x}) :
    (∫ ω, P.prob (E ω) ∂μ) = P.expect (fun x => μ.real {ω | E ω x}) := by
  unfold prob expect
  rw [integral_finsetSum _ (fun x _ => (integrable_indicator_event μ E hE x).const_mul _)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_const_mul]
  change P.mass x * (∫ ω, Set.indicator {ω | E ω x} 1 ω ∂μ) = P.mass x * μ.real {ω | E ω x}
  rw [integral_indicator_one (hE x)]

end FiniteLaw

private theorem success_on_good_side {G : Graph n} {T : Tree n (Output n)} {A cut : ℝ}
    (hs : succeeds target A G (T.eval G)) :
    (A * target G (T.eval G) ≤ cut → ¬ cut < (T.eval G).estimate) ∧
      (cut < target G (T.eval G) → cut < (T.eval G).estimate) :=
  ⟨fun h => not_lt_of_ge (hs.2.trans h), fun h => h.trans_le hs.1⟩

theorem TestingPair.bounded_impossible {q : ℕ} {A ε η s : ℝ}
    (D : TestingPair n q target A ε η) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Tree n (Output n)) (hdepth : ∀ ω, (T ω).depth ≤ q)
    (hEstimate : ∀ G, Measurable (fun ω => ((T ω).eval G).estimate))
    (hTarget : ∀ G, Measurable (fun ω => target G ((T ω).eval G)))
    (hSuccess : ∀ G, Promised G → s ≤ μ.real {ω | succeeds target A G ((T ω).eval G)})
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hgap : η < 2 * s - 1 - 4 * ε) : False := by
  let E : Ω → Graph n → Prop := fun ω G => D.cut < ((T ω).eval G).estimate
  let S : Ω → Graph n → Prop := fun ω G => Promised G ∧ succeeds target A G ((T ω).eval G)
  have hE (G : Graph n) : MeasurableSet {ω | E ω G} :=
    measurableSet_lt measurable_const (hEstimate G)
  have hS (G : Graph n) : MeasurableSet {ω | S ω G} := by
    by_cases h : Promised G
    · simp only [S, h, true_and, succeeds, inFactor]
      exact (measurableSet_le (hTarget G) (hEstimate G)).inter
        (measurableSet_le (hEstimate G) (measurable_const.mul (hTarget G)))
    · simp [S, h]
  have hPromise (P : FiniteLaw (Graph n)) (hP : 1 - ε ≤ P.prob Promised) :
      s - ε ≤ ∫ ω, P.prob (S ω) ∂μ := by
    rw [P.integral_prob μ S hS]
    have h₀ := P.expect_mono (f := fun G => s * if Promised G then 1 else 0)
      (g := fun G => μ.real {ω | S ω G}) (by
        intro G
        by_cases h : Promised G
        · simpa [S, h] using hSuccess G h
        · simp [S, h])
    rw [P.expect_mul] at h₀
    have hε : 0 ≤ ε := by linarith [P.prob_le_one Promised]
    exact (by nlinarith [mul_le_mul_of_nonneg_right hs₁ hε] : s - ε ≤ s * (1 - ε)).trans
      ((mul_le_mul_of_nonneg_left hP hs₀).trans h₀)
  have hp0 (ω : Ω) : 1 - ε ≤ D.nullLaw.prob Promised :=
    (D.null_small (T ω) (hdepth ω)).trans (D.nullLaw.prob_mono (fun _ h => h.1))
  have hp1 (ω : Ω) : 1 - ε ≤ D.altLaw.prob Promised :=
    (D.alt_large (T ω) (hdepth ω)).trans (D.altLaw.prob_mono (fun _ h => h.1))
  have hnull (ω : Ω) : D.nullLaw.prob (S ω) ≤ (1 - D.nullLaw.prob (E ω)) + ε := by
    let Good := fun G => Promised G ∧ A * target G ((T ω).eval G) ≤ D.cut
    have hg : 1 - ε ≤ D.nullLaw.prob Good := D.null_small (T ω) (hdepth ω)
    have hp := D.nullLaw.prob_mono (E := S ω) (F := fun G => ¬ E ω G ∨ ¬ Good G) (by
      intro G hs
      by_cases hgG : Good G
      · exact Or.inl ((success_on_good_side target hs.2).1 hgG.2)
      · exact Or.inr hgG)
    refine hp.trans ((D.nullLaw.prob_or_le _ _).trans ?_)
    rw [D.nullLaw.prob_not, D.nullLaw.prob_not]
    linarith
  have halt (ω : Ω) : D.altLaw.prob (S ω) ≤ D.altLaw.prob (E ω) + ε := by
    let Good := fun G => Promised G ∧ D.cut < target G ((T ω).eval G)
    have hg : 1 - ε ≤ D.altLaw.prob Good := D.alt_large (T ω) (hdepth ω)
    have hp := D.altLaw.prob_mono (E := S ω) (F := fun G => E ω G ∨ ¬ Good G) (by
      intro G hs
      by_cases hgG : Good G
      · exact Or.inl ((success_on_good_side target hs.2).2 hgG.2)
      · exact Or.inr hgG)
    refine hp.trans ((D.altLaw.prob_or_le _ _).trans ?_)
    rw [D.altLaw.prob_not]
    linarith
  have hinfo (ω : Ω) : D.altLaw.prob (E ω) - D.nullLaw.prob (E ω) ≤ η := by
    let test : Tree n Bool := (T ω).map (fun out => decide (D.cut < out.estimate))
    have ht : test.depth ≤ q := by simpa [test] using hdepth ω
    exact le_of_abs_le (by simpa [test, E] using D.indistinguishable test ht)
  have hsum (ω : Ω) : D.nullLaw.prob (S ω) + D.altLaw.prob (S ω) ≤ 1 + 2 * ε + η := by
    linarith [hnull ω, halt ω, hinfo ω]
  have hi0 := D.nullLaw.integrable_prob μ S hS
  have hi1 := D.altLaw.integrable_prob μ S hS
  have havg := integral_mono (hi0.add hi1) (integrable_const (1 + 2 * ε + η)) hsum
  simp only [Pi.add_apply] at havg
  rw [integral_add hi0 hi1, integral_const, probReal_univ, one_smul] at havg
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
  linarith [hPromise _ (hp0 ω), hPromise _ (hp1 ω)]

private theorem measureReal_over_budget_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : RandomStrategy Ω n) (G : Graph n) {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a)
    (hb : expectedCost μ T G ≤ ENNReal.ofReal (a * q)) :
    μ.real {ω | q < (T.tree ω).cost G} ≤ a := by
  let f : Ω → ℝ≥0∞ := fun ω => ((T.tree ω).cost G : ℝ≥0∞)
  have hf : Measurable f := (Measurable.of_discrete (f := fun a : ℕ => (a : ℝ≥0∞))).comp
    (T.costMeasurable G)
  have hmon : μ {ω | q < (T.tree ω).cost G} ≤ μ {ω | (q : ℝ≥0∞) ≤ f ω} :=
    measure_mono (fun ω (hω : q < (T.tree ω).cost G) => by
      change (q : ℝ≥0∞) ≤ ((T.tree ω).cost G : ℝ≥0∞)
      exact_mod_cast hω.le)
  have h := (mul_le_mul_of_nonneg_left hmon (zero_le : 0 ≤ (q : ℝ≥0∞))).trans
    ((mul_meas_ge_le_lintegral₀ hf.aemeasurable (q : ℝ≥0∞)).trans hb)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h'
  rw [← measureReal_def] at h'
  exact le_of_mul_le_mul_left (by simpa only [mul_comm a] using h') (by exact_mod_cast hq : (0 : ℝ) < q)

theorem lower_bound_of_testing_pair {q : ℕ} {A δ ε η : ℝ}
    (D : TestingPair n q target A ε η) (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hgap : η + 4 * ε < δ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : RandomStrategy Ω n)
    (hUnchangedMeas : ∀ G, Measurable (fun ω => target G ((T.tree ω).eval G)))
    (hSuccess : ∀ G, Promised G →
      1 / 2 + δ ≤ μ.real {ω | succeeds target A G ((T.tree ω).eval G)}) :
    ∃ G, Promised G ∧ ENNReal.ofReal (δ / 2 * q) < expectedCost μ T G := by
  by_contra! hbudget
  let T' := fun ω => (T.tree ω).truncate (fallback n) q
  have hdepth (ω : Ω) : (T' ω).depth ≤ q := Tree.depth_truncate_le _ _ _
  have hcost (G : Graph n) : MeasurableSet {ω | (T.tree ω).cost G ≤ q} :=
    measurableSet_le (T.costMeasurable G) measurable_const
  have hm (G : Graph n) (f : Output n → ℝ)
      (hf : Measurable (fun ω => f ((T.tree ω).eval G))) :
      Measurable (fun ω => f ((T' ω).eval G)) := by
    simp only [T', Tree.eval_truncate, apply_ite f]
    exact hf.ite (hcost G) measurable_const
  have hsucc' (G : Graph n) (hG : Promised G) :
      1 / 2 + δ / 2 ≤ μ.real {ω | succeeds target A G ((T' ω).eval G)} := by
    let E := {ω | succeeds target A G ((T' ω).eval G)}
    let Bad := {ω | q < (T.tree ω).cost G}
    have hmono : {ω | succeeds target A G ((T.tree ω).eval G)} ⊆ E ∪ Bad := by
      intro ω hω
      by_cases h : (T.tree ω).cost G ≤ q
      · exact Or.inl (by simpa [E, T', Tree.eval_truncate_of_cost_le _ _ G q h] using hω)
      · exact Or.inr (lt_of_not_ge h)
    have hU := (measureReal_mono (μ := μ) hmono).trans (measureReal_union_le E Bad)
    have hB := measureReal_over_budget_le μ T G hq (by positivity : 0 ≤ δ / 2) (hbudget _ hG)
    exact (by linarith [hSuccess G hG] : 1 / 2 + δ / 2 ≤ μ.real E)
  exact D.bounded_impossible target μ T' hdepth (fun G => hm G Output.estimate
    (T.estimateMeasurable G)) (fun G => hm G (target G) (hUnchangedMeas G)) hsucc'
    (by linarith) (by linarith) (by linarith)

end
end GreedyMIS
