module

public import GreedyMIS.CommonEstimateScales
public import GreedyMIS.Result
import Mathlib.Tactic

/-! The two block laws admit the same zero-query answer when the estimated
maximal independent set need not be specified. -/

@[expose] public section

open Filter Classical

namespace GreedyMIS

noncomputable section

variable {n k : ℕ}

private def CommonTerminalWindow (types : Vertex n → Kind k) (G : Graph n) (η : ℝ) : Prop :=
  let d := Real.log n / 6
  let x := commonTerminalRate n * (commonPrefixCount types (commonTerminalKind k) G n : ℝ)
  (1 - η) * d ≤ x ∧ x ≤ (1 + η) * d

private theorem worldLaw_commonTerminal_failure (S : PaperScanScales n k)
    {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k)) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hb : commonTerminalRate n ≤ η / 16)
    (hPow : Real.log n ^ 6 ≤ Real.exp (η * (Real.log n / 24))) :
    (S.valid.block hh).worldLaw.prob (fun w : World n k => ¬ CommonTerminalWindow w.1 w.graph η) ≤
      2 * Real.exp (-(Real.log n / 240)) + 5 * Real.exp (-η * (Real.log n / 6)) +
        4 * Real.exp (-(η / 4) * (Real.log n / 6)) := by
  let B := S.valid.block hh
  let τ := commonTerminalKind k
  let b := commonTerminalRate n
  let L := Real.log n
  let d := L / 6
  let μ := commonBlockMean n k
  let P := B.typeAssignmentLaw (n := n)
  let BadSize (types : Vertex n → Kind k) := ¬ (μ / 2 ≤ commonTypeSize types τ ∧
    (commonTypeSize types τ : ℝ) ≤ 2 * μ)
  let z := 5 * Real.exp (-η * d) + 4 * Real.exp (-(η / 4) * d)
  have hD₀ : Real.exp (L / 12) / 2 ≤ μ * b := by
    rw [S.commonBlockMean_mul_rate]
    have hL0 : 0 ≤ L := S.log_pos.le
    change L ^ 6 ≤ Real.exp (η * (L / 24)) at hPow
    have hL12 : L ^ 6 ≤ Real.exp (L / 12) := hPow.trans (Real.exp_le_exp.mpr (calc
      _ ≤ (1 / 4 : ℝ) * (L / 24) := mul_le_mul_of_nonneg_right hη' (div_nonneg hL0 (by norm_num))
      _ ≤ _ := by linarith))
    have hpw : 0 < 2 * L ^ 6 := mul_pos (by norm_num) (pow_pos S.log_pos _)
    rw [le_div_iff₀ hpw]
    change Real.exp (L / 12) / 2 * (2 * L ^ 6) ≤ Real.exp d
    calc
      _ = Real.exp (L / 12) * L ^ 6 := by ring
      _ ≤ Real.exp (L / 12) * Real.exp (L / 12) :=
        mul_le_mul_of_nonneg_left hL12 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [d]; ring
  have hb₁ : b ≤ 1 := by
    have h := B.commonEdgeRate_le_half τ
    change (S.valid.block hh).commonEdgeRate (commonTerminalKind k) ≤ 1 / 2 at h
    rw [PaperScanScales.commonEdgeRate_terminal hh S.valid] at h
    linarith
  have hμ : L / 24 ≤ μ := by
    have h := mul_le_of_le_one_right S.commonBlockMean_pos.le hb₁
    linarith [hD₀.trans h, Real.add_one_le_exp (L / 12)]
  have hSize : P.prob BadSize ≤ 2 * Real.exp (-(L / 240)) := by
    have h := B.commonTypeSize_failure (n := n) τ
    change P.prob BadSize ≤ 2 * Real.exp (-μ / 10) at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hTail (types : Vertex n → Kind k) (ht : ¬ BadSize types) :
      (B.fixedGraphLaw types).prob (fun G => ¬ CommonTerminalWindow types G η) ≤ z := by
    obtain ⟨hl, hu⟩ := not_not.mp ht
    refine (S.commonTerminalCount_failure hh hη hη' hb types hl hu).trans ?_
    apply add_le_add le_rfl
    calc
      _ ≤ 4 * Real.exp (η * (L / 24)) * Real.exp (-(η / 2) * d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num))
          (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [d]; ring
  rw [B.worldLaw_prob_types_graph (fun types G => ¬ CommonTerminalWindow types G η)]
  calc
    _ ≤ P.expect (fun types => (if BadSize types then (1 : ℝ) else 0) + z) := by
      apply P.expect_mono
      intro types
      by_cases ht : BadSize types
      · rw [ite_eq_left ht]
        exact ((B.fixedGraphLaw types).prob_le_one _).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right ht, zero_add]
        exact hTail types ht
    _ = P.prob BadSize + z := by
      rw [P.expect_add (fun types => if BadSize types then 1 else 0), P.expect_const]
      apply congrArg (· + z)
      unfold FiniteLaw.prob
      apply congrArg P.expect
      funext types
      exact congrArg (fun inst : Decidable (BadSize types) => @ite ℝ _ inst 1 0) (Subsingleton.elim _ _)
    _ ≤ _ := by dsimp [z, d, L] at *; linarith

/-- Existence of an MIS of size within a relative tolerance of the common scale. -/
def HasCommonMIS (G : Graph n) (ε : ℝ) : Prop :=
  ∃ I : Finset (Vertex n), IsMIS G I ∧ (1 - ε) * commonMISScale n ≤ (I.card : ℝ) ∧
    (I.card : ℝ) ≤ (1 + ε) * commonMISScale n

private theorem commonMIS_of_window (S : PaperScanScales n k)
    {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k)) {η ε : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (hε : 2 * η ≤ ε) (hR : 22 ≤ η * (Real.log n / 6))
    (hkL : (k : ℝ) ≤ Real.log n) {types : Vertex n → Kind k} {G : Graph n}
    (hwin : CommonTerminalWindow types G η)
    (hc : (S.valid.block hh).HasIndependentSetCaps types G) :
    HasCommonMIS G ε := by
  let B := S.valid.block hh
  let τ := commonTerminalKind k
  let L := Real.log n
  let d := L / 6
  let b := commonTerminalRate n
  let c := (L ^ 6)⁻¹
  let X := commonPrefixCount types τ G n
  let I := commonCompletion types τ G
  change (1 - η) * d ≤ b * (X : ℝ) ∧ b * (X : ℝ) ≤ (1 + η) * d at hwin
  have hb : 0 < b := S.commonTerminalRate_pos
  have hL : 0 < L := S.log_pos
  have hd : 0 ≤ d := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hcinv : c ≤ L⁻¹ := S.inv_log_pow_le_inv (by decide)
  have hsc (x : ℝ) : c * (B.p * x) = b * x := by
    change (L ^ 6)⁻¹ * (hitRate n * x) = (hitRate n * (L ^ 6)⁻¹) * x
    ring
  have hlarge : 10 * L < B.p * (X : ℝ) := by
    by_contra! h
    have hc' : c ≤ (120 : ℝ)⁻¹ :=
      hcinv.trans (S.inv_log_le (x := 120) (by norm_num) (by linarith [S.log_large]))
    have hh := (mul_le_mul_of_nonneg_left h hc0).trans
      (mul_le_mul_of_nonneg_right hc' (show 0 ≤ 10 * L by positivity))
    rw [hsc] at hh
    have hl := hwin.1
    change (1 - η) * (L / 6) ≤ b * (X : ℝ) at hl
    have hηL := mul_le_mul_of_nonneg_right hη' (div_nonneg hL.le (by norm_num : (0 : ℝ) ≤ 6))
    linarith
  have hfinish := B.commonCompletion_card_le types G hc hlarge
  have h10 : c * (10 * L) ≤ 10 := by
    calc
      _ ≤ L⁻¹ * (10 * L) := mul_le_mul_of_nonneg_right hcinv (by positivity)
      _ = _ := by field_simp [hL.ne']
  have h12 : c * (12 * (k : ℝ) * L ^ 3) ≤ 12 := by
    have hh : 12 * (k : ℝ) * L ^ 3 ≤ 12 * L ^ 6 := by
      calc
        _ ≤ 12 * L * L ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkL (by norm_num)) (by positivity)
        _ = 12 * L ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.log_one (by decide)) (by norm_num)
    calc
      _ ≤ c * (12 * L ^ 6) := mul_le_mul_of_nonneg_left hh hc0
      _ = _ := by dsimp [c]; field_simp [hL.ne']
  have hiUpper : b * (I.card : ℝ) ≤ (1 + ε) * d := by
    have hm := mul_le_mul_of_nonneg_left hfinish hc0
    rw [mul_add, mul_add, hsc, hsc] at hm
    change b * (I.card : ℝ) ≤ b * (X : ℝ) + c * (10 * L) + c * (12 * (k : ℝ) * L ^ 3) at hm
    change 22 ≤ η * d at hR
    calc
      _ ≤ _ := hm
      _ ≤ (1 + η) * d + 10 + 12 := add_le_add (add_le_add hwin.2 h10) h12
      _ ≤ (1 + 2 * η) * d := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd
  have hiLower : (1 - ε) * d ≤ b * (I.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) hd).trans
      (hwin.1.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast BlockParameters.commonCompletion_card_ge types τ G) hb.le))
  have hmStar : b * commonMISScale n = d := by
    change b * (L / (6 * b)) = L / 6
    field_simp [hb.ne']
  refine ⟨I, commonCompletion_isMIS types τ G, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hb).mp
    rwa [mul_left_comm b (1 - ε), hmStar]
  · apply (mul_le_mul_iff_right₀ hb).mp
    rwa [mul_left_comm b (1 + ε), hmStar]

private theorem eventually_common_exp_small {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(c * Real.log n)) ≤ z := by
  filter_upwards [tendsto_log_of_vertices.eventually_ge_atTop (z⁻¹ / c)] with n hn
  have hl := (div_le_iff₀ hc).mp hn
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hz]
  linarith [Real.add_one_le_exp (c * Real.log n)]

/-- Uniformly over the paper's two laws (indeed throughout the interpolation),
the graph has an MIS of relative size `1 + o(1)` compared to `m_*`, in probability. -/
theorem eventually_commonMIS_failure_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k (V : ValidScales n k) {h : ℝ} (hh : h ∈ Set.Icc 0 (alternative n k)),
      (V.block hh).graphLaw.prob (fun G : Graph n => ¬ HasCommonMIS G ε) ≤ δ := by
  let η := min (ε / 2) (1 / 4 : ℝ)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1 / 4 := min_le_right _ _
  have hηε : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
  have hz : 0 < δ / 14 := by positivity
  filter_upwards [eventually_paperScanScales, tendsto_log_of_vertices.eventually_ge_atTop (Real.exp 1),
    tendsto_log_of_vertices.eventually_ge_atTop (132 / η),
    tendsto_log_ratio_of_vertices.eventually_lt_const (show 0 < η / 144 by positivity),
    eventually_common_exp_small (c := 1 / 240) (by norm_num) hz,
    eventually_common_exp_small (c := η / 6) (by positivity) hz,
    eventually_common_exp_small (c := η / 24) (by positivity) hz,
    eventually_common_exp_small (c := 17) (by norm_num) hz]
    with n hSS hlog hnL hratio htail₀ htail₁ htail₂ htail₃ k V h hh
  let S := hSS k V.levels
  let B := S.valid.block hh
  let L := Real.log n
  have hL : 0 < L := S.log_pos
  have hb : commonTerminalRate n ≤ η / 16 := by
    calc
      _ ≤ (L ^ 6)⁻¹ := mul_le_of_le_one_left (by positivity) S.valid.hit_le_one
      _ ≤ L⁻¹ := S.inv_log_pow_le_inv (by decide)
      _ ≤ (16 / η)⁻¹ := S.inv_log_le (by positivity)
        ((div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 132) hη.le).trans hnL)
      _ = _ := by rw [inv_div]
  have hPow : L ^ 6 ≤ Real.exp (η * (L / 24)) := by
    have h := (div_lt_iff₀ hL).mp hratio
    rw [← Real.exp_log (pow_pos hL 6), Real.log_pow]
    exact Real.exp_le_exp.mpr (by linarith)
  have hloglog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog
  have hkL : (k : ℝ) ≤ L := V.levels.2.trans
    ((Real.sqrt_le_sqrt (div_le_self hL.le hloglog)).trans
      (Real.sqrt_le_iff.mpr ⟨hL.le, by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr S.log_one)]⟩))
  have hnR : (0 : ℝ) < n := by exact_mod_cast S.n_pos
  have hkN : (k : ℝ) + 1 ≤ n := by linarith [Real.log_le_sub_one_of_pos hnR]
  have hcap : B.worldLaw.prob (fun w : World n k => ¬ B.HasIndependentSetCaps w.1 w.graph) ≤
      3 * Real.exp (-(17 * L)) := by
    refine (B.worldLaw_prob_not_independentSetCaps_le S.valid.hit_pos).trans
      ((B.capFailureBound_le_poly S.n_pos rfl S.valid.hit_pos hkN).trans_eq ?_)
    change 3 * (n : ℝ) * Real.exp (-18 * L) = _
    conv_lhs => rw [← Real.exp_log hnR]
    change 3 * Real.exp L * Real.exp (-18 * L) = _
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hblock := worldLaw_commonTerminal_failure S hh hη hη' hb hPow
  have hrem : 22 ≤ η * (L / 6) := by linarith [(div_le_iff₀ hη).mp hnL]
  change B.graphLaw.prob (fun G => ¬ HasCommonMIS G ε) ≤ δ
  rw [BlockParameters.graphLaw, FiniteLaw.prob_map]
  refine (B.worldLaw.prob_mono (F := fun w : World n k =>
    ¬ CommonTerminalWindow w.1 w.graph η ∨ ¬ B.HasIndependentSetCaps w.1 w.graph)
    (fun w hbad => ?_)).trans ((B.worldLaw.prob_or_le _ _).trans ?_)
  · by_cases hm : CommonTerminalWindow w.1 w.graph η
    · exact Or.inr fun hc => hbad (commonMIS_of_window S hh hη hη' hηε hrem hkL hm hc)
    · exact Or.inl hm
  · have htail₀' : Real.exp (-(L / 240)) ≤ δ / 14 := by convert htail₀ using 2; dsimp [L]; ring
    have htail₁' : Real.exp (-η * (L / 6)) ≤ δ / 14 := by convert htail₁ using 2; dsimp [L]; ring
    have htail₂' : Real.exp (-(η / 4) * (L / 6)) ≤ δ / 14 := by convert htail₂ using 2; dsimp [L]; ring
    linarith [hblock, hcap]

def commonZeroQueryTree (n : ℕ) (A : ℝ) : Tree n ℝ :=
  .stop ((1 + A) * commonMISScale n / 2)

@[simp] theorem commonZeroQueryTree_cost (A : ℝ) (G : Graph n) :
    (commonZeroQueryTree n A).cost G = 0 := rfl

def CommonEstimateSucceeds (A : ℝ) (G : Graph n) : Prop :=
  ∃ I : Finset (Vertex n), IsMIS G I ∧
    inFactor A (I.card : ℝ) ((commonZeroQueryTree n A).eval G)

private theorem commonEstimateSucceeds_of_MIS (S : ValidScales n k) {A : ℝ} (hA : 1 < A)
    {G : Graph n} (H : HasCommonMIS G ((A - 1) / (2 * A))) : CommonEstimateSucceeds A G := by
  obtain ⟨I, hI, hlo, hhi⟩ := H
  have hA₀ : 0 < A := by linarith
  have hM : 0 ≤ commonMISScale n := by
    unfold commonMISScale commonTerminalRate
    exact div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg S.hit_pos.le (inv_nonneg.mpr (pow_nonneg (Real.log_natCast_nonneg _) _))))
  have hε : (A - 1) / (2 * A) ≤ (A - 1) / 2 := by
    rw [← div_div]
    exact div_le_self (by linarith) hA.le
  refine ⟨I, hI, ?_, ?_⟩
  · refine hhi.trans ?_
    change (1 + (A - 1) / (2 * A)) * commonMISScale n ≤ (1 + A) * commonMISScale n / 2
    linarith [mul_le_mul_of_nonneg_right hε hM]
  · change (1 + A) * commonMISScale n / 2 ≤ A * I.card
    have h := mul_le_mul_of_nonneg_left hlo hA₀.le
    calc
      _ = A * ((1 - (A - 1) / (2 * A)) * commonMISScale n) := by
        field_simp [hA₀.ne']
        ring
      _ ≤ _ := h

/-- The same zero-query number succeeds under both of the lower-bound laws. -/
theorem eventually_commonZeroQuery_succeeds {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k),
      (nullGraphLaw S).prob (fun G => ¬ CommonEstimateSucceeds A G) ≤ δ ∧
        (altGraphLaw S).prob (fun G => ¬ CommonEstimateSucceeds A G) ≤ δ := by
  have hε : 0 < (A - 1) / (2 * A) := div_pos (by linarith) (by linarith)
  filter_upwards [eventually_commonMIS_failure_le hε hδ] with n H k S
  constructor
  · exact ((nullGraphLaw S).prob_mono
      (fun _ hw hw' => hw (commonEstimateSucceeds_of_MIS S hA hw'))).trans
      (H k S ⟨le_rfl, S.alternative_nonneg⟩)
  · exact ((altGraphLaw S).prob_mono
      (fun _ hw hw' => hw (commonEstimateSucceeds_of_MIS S hA hw'))).trans
      (H k S ⟨S.alternative_nonneg, le_rfl⟩)

end
end GreedyMIS
