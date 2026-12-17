module

public import GreedyMIS.StochasticScanDrift
public import GreedyMIS.AdaptiveHitsBounds
public import GreedyMIS.ConcentrationGraphPromise

/-! The stochastic scan bridge: actual prefix errors on the adaptive hit
event, with a finite probability bound uniform in the decision tree. -/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators
open Classical

noncomputable section

variable {n k : ℕ} {α : Type*}

namespace FiniteLaw

theorem prob_nonpositive_mass {X : Type*} [Fintype X] (P : FiniteLaw X) :
    P.prob (fun x => ¬ 0 < P.mass x) = 0 := by
  unfold prob expect
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : 0 < P.mass x
  · simp [hx]
  · have h : P.mass x = 0 := le_antisymm (le_of_not_gt hx) (P.nonneg _)
    rw [h, zero_mul]

end FiniteLaw

namespace World

variable (T : Tree n α) (order : α → Order n) (B : BlockParameters k)
variable (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)

def HasScanHitBounds (w : World n k) (q : ℕ) : Prop :=
  (w.queryHitCount T : ℝ) ≤ 2 * (B.p * q) ∧
    ∀ i, (w.touchedCount T i : ℝ) ≤ 10 * (B.p * q * levelMass B.s i)

def scanError (q : ℕ) (d : ℝ) (i : ℕ) : ℝ :=
  15 * (B.p ^ 2 * q) * levelMass B.s (scanIndex k i) + B.L / Real.sqrt d

structure HasScanPrefixErrors (w : World n k) (q : ℕ) (d : ℝ) : Prop where
  seed : ScanPrefixError n (scanError B q d 0) (scanLevel T order B w hp hp' 0).mass
    (fun t => B.p * scanSeedRate T order B w t)
  mass : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (scanError B q d i)
    (scanLevel T order B w hp hp' i).mass (scanLevel T order B w hp hp' i).massDrift
  lead : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (scanError B q d i)
    (scanLevel T order B w hp hp' i).lead (scanLevel T order B w hp hp' i).leadDrift
  gap : ∀ i, 0 < i → i ≤ k → ScanPrefixError n (scanError B q d i)
    (scanLevel T order B w hp hp' i).gap (scanLevel T order B w hp hp' i).gapDrift

theorem scanLevel_seed_false {w : World n k} (hw : 0 < B.worldLaw.mass w) (t : ℕ) :
    (scanLevel T order B w hp hp' 0).counts t false = 0 := by
  exact scanCounts_seed_false T order B w hw t

theorem scanLevel_seed_lower {w : World n k} (hw : 0 < B.worldLaw.mass w) (t : ℕ) :
    (scanLevel T order B w hp hp' 0).z *
      (1 - B.p * ((scanLevel T order B w hp hp' 0).c + 2 * cross B.L)) ^ t ≤
      scanSeedRate T order B w t :=
  scanSeedRate_lower T order B w hw t

private theorem scan_ideal_prefix_error {w : World n k} (hw : 0 < B.worldLaw.mass w)
    {q : ℕ} (hq : T.depth ≤ q) {d : ℝ}
    (hH : HasScanHitBounds T B w q)
    (hF : HasScanFluctuations T order B hp hp' w (B.L / Real.sqrt d))
    (i : Level k) (o : ScanObservable) :
    ScanPrefixError n (scanError B q d i.val)
      (o.quantity (scanLevelAt T order B w hp hp' i))
      (ScanErrorData.drift (fun t u => scanIdeal T order B w t (i, u))
        (o.increment (scanLevelAt T order B w hp hp' i))) := by
  let D := scanErrorData T order B w hw i
  let A := scanLevelAt T order B w hp hp' i
  have hQ : D.queried.card ≤ q := (scanQueriedPositions_card_le T order w).trans hq
  have hT : D.totalTouched n ≤ 2 * w.queryHitCount T := by
    rw [scanErrorData_totalTouched]
    exact w.queryMask_types_card_le_twice_hits T
  have hI : (D.levelTouched n : ℝ) ≤ 10 * (B.p * q) * D.z := by
    rw [scanErrorData_z, scanErrorData_levelTouched]
    simpa only [touchedCount, touchedLevel, mul_assoc] using hH.2 i
  have h := D.paper_prefix_error (o.increment A) hQ hH.1 hT hI
    (fun t _ u => o.abs_increment_le A t u) (hF i o)
  have hIdeal : D.ideal = fun t u => scanIdeal T order B w t (i, u) := rfl
  rw [hIdeal] at h
  simpa only [D, A, scanErrorData_z, scanError, scanIndex_coe] using h

private theorem scan_positive_prefix_errors {w : World n k} (hw : 0 < B.worldLaw.mass w)
    {q : ℕ} (hq : T.depth ≤ q) {d : ℝ}
    (hH : HasScanHitBounds T B w q)
    (hF : HasScanFluctuations T order B hp hp' w (B.L / Real.sqrt d))
    {i : ℕ} (hi : 0 < i) (hik : i ≤ k) (o : ScanObservable) :
    ScanPrefixError n (scanError B q d i) (o.quantity (scanLevel T order B w hp hp' i))
      (ScanErrorData.drift (scanLevel T order B w hp hp' i).rate
        (o.increment (scanLevel T order B w hp hp' i))) := by
  let j : Level k := ⟨i, by omega⟩
  have hJ : 0 < j.val := hi
  have hIndex : scanIndex k i = j := Fin.ext (scanIndex_val hik)
  have h := scan_ideal_prefix_error T order B hp hp' hw hq hH hF j o
  have he : (fun t u => scanIdeal T order B w t (j, u)) =
      (scanLevelAt T order B w hp hp' j).rate := funext fun t => funext fun u =>
    scanIdeal_eq_rate T order B w hp hp' j hJ t u
  rw [he] at h
  simpa only [scanLevel, hIndex] using h

/-- On the hit and fluctuation events, all the necessary ideal-drift errors
hold for the actual prefix counts. Level zero uses its one-sign rate. -/
theorem hasScanPrefixErrors_of_fluctuations {w : World n k} (hw : 0 < B.worldLaw.mass w)
    {q : ℕ} (hq : T.depth ≤ q) {d : ℝ}
    (hH : HasScanHitBounds T B w q)
    (hF : HasScanFluctuations T order B hp hp' w (B.L / Real.sqrt d)) :
    HasScanPrefixErrors T order B hp hp' w q d := by
  refine ⟨?_, fun i hi hik => ?_, fun i hi hik => ?_, fun i hi hik => ?_⟩
  · have h := scan_ideal_prefix_error T order B hp hp' hw hq hH hF 0 .mass
    have he : ScanErrorData.drift (fun t u => scanIdeal T order B w t (0, u))
        (ScanObservable.mass.increment (scanLevelAt T order B w hp hp' 0)) =
        (fun t => B.p * scanSeedRate T order B w t) := by
      funext t
      simp [ScanErrorData.drift, ScanObservable.increment, scanSeedRate]
    rw [he] at h
    exact h
  · let A := scanLevel T order B w hp hp' i
    have he : ScanErrorData.drift A.rate (ScanObservable.mass.increment A) = A.massDrift := by
      funext t
      simp [ScanErrorData.drift, ScanObservable.increment, ScanLevel.massDrift, mul_add]
    have h := scan_positive_prefix_errors T order B hp hp' hw hq hH hF hi hik .mass
    change ScanPrefixError n (scanError B q d i) A.mass
      (ScanErrorData.drift A.rate (ScanObservable.mass.increment A)) at h
    rwa [he] at h
  · let A := scanLevel T order B w hp hp' i
    have he : ScanErrorData.drift A.rate (ScanObservable.lead.increment A) = A.leadDrift := by
      funext t
      simp [ScanErrorData.drift, ScanObservable.increment, ScanLevel.leadDrift, sign]
      ring
    have h := scan_positive_prefix_errors T order B hp hp' hw hq hH hF hi hik .lead
    change ScanPrefixError n (scanError B q d i) A.lead
      (ScanErrorData.drift A.rate (ScanObservable.lead.increment A)) at h
    rwa [he] at h
  · let A := scanLevel T order B w hp hp' i
    have he : ScanErrorData.drift A.rate (ScanObservable.gap.increment A) = A.gapDrift := by
      funext t
      simp only [ScanErrorData.drift, ScanObservable.increment, ScanLevel.gapDrift, Fintype.sum_bool]
      ring
    have h := scan_positive_prefix_errors T order B hp hp' hw hq hH hF hi hik .gap
    change ScanPrefixError n (scanError B q d i) A.gap
      (ScanErrorData.drift A.rate (ScanObservable.gap.increment A)) at h
    rwa [he] at h

end World

namespace BlockParameters

variable (B : BlockParameters k) (T : Tree n α) (order : α → Order n)
variable (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)

def scanFluctuationFailure (n : ℕ) : ℝ :=
  6 * (k + 1 : ℝ) * (n : ℝ) * Real.exp (-B.L ^ 2 / 8)

theorem worldLaw_prob_scan_error_on_hit_bounds_le {q : ℕ} (hq : T.depth ≤ q) {d : ℝ}
    (hd : 0 < d) (hscale : (n : ℝ) * B.p ^ 2 = 1 / d) :
    B.worldLaw.prob (fun w : World n k => w.HasScanHitBounds T B q ∧
      ¬ w.HasScanPrefixErrors T order B hp hp' q d) ≤ B.scanFluctuationFailure n := by
  let P := B.worldLaw (n := n)
  let E (w : World n k) := ¬ 0 < P.mass w
  let F (w : World n k) := ¬ w.HasScanFluctuations T order B hp hp' (B.L / Real.sqrt d)
  refine (P.prob_mono (F := fun w => E w ∨ F w) (fun w hw => ?_)).trans
    ((P.prob_or_le E F).trans ?_)
  · by_cases h : 0 < P.mass w
    · exact Or.inr fun hf => hw.2 (World.hasScanPrefixErrors_of_fluctuations T order B hp hp' h hq hw.1 hf)
    · exact Or.inl h
  · rw [P.prob_nonpositive_mass, zero_add]
    exact World.scan_fluctuations_tail T order B hp hp' hd hscale

/-- The scan errors and the graph-independent-set caps hold jointly. The
explicit error term separates the adaptive hits, the cap event, and Azuma. -/
theorem worldLaw_prob_scan_failure_le {q : ℕ} (hq : T.depth ≤ q) {d : ℝ}
    (hd : 0 < d) (hscale : (n : ℝ) * B.p ^ 2 = 1 / d) :
    B.worldLaw.prob (fun w : World n k => ¬ (0 < B.worldLaw.mass w ∧
      B.HasIndependentSetCaps w.1 w.graph ∧ w.HasScanPrefixErrors T order B hp hp' q d)) ≤
      B.hitCountFailure q + (∑ i : Level k, B.touchedCountFailure q i) +
        B.capFailureBound n + B.scanFluctuationFailure n := by
  let P := B.worldLaw (n := n)
  let E (w : World n k) := ¬ 0 < P.mass w
  let C (w : World n k) := ¬ B.HasIndependentSetCaps w.1 w.graph
  let H (w : World n k) := ¬ w.HasScanHitBounds T B q
  let F (w : World n k) := w.HasScanHitBounds T B q ∧ ¬ w.HasScanPrefixErrors T order B hp hp' q d
  refine (P.prob_mono (F := fun w => E w ∨ C w ∨ H w ∨ F w) (fun w hw => ?_)).trans ?_
  · by_cases hE : 0 < P.mass w
    · by_cases hC : B.HasIndependentSetCaps w.1 w.graph
      · by_cases hH : w.HasScanHitBounds T B q
        · exact Or.inr (Or.inr (Or.inr ⟨hH, fun hf => hw ⟨hE, hC, hf⟩⟩))
        · exact Or.inr (Or.inr (Or.inl hH))
      · exact Or.inr (Or.inl hC)
    · exact Or.inl hE
  · have hBound := P.prob_or_le E (fun w => C w ∨ H w ∨ F w)
    have hC := P.prob_or_le C (fun w => H w ∨ F w)
    have hH := P.prob_or_le H F
    have hCap : P.prob C ≤ B.capFailureBound n := B.worldLaw_prob_not_independentSetCaps_le hp
    have hHit : P.prob H ≤ B.hitCountFailure q + ∑ i : Level k, B.touchedCountFailure q i :=
      B.worldLaw_prob_adaptive_count_failure T hq
    have hFluc : P.prob F ≤ B.scanFluctuationFailure n :=
      B.worldLaw_prob_scan_error_on_hit_bounds_le T order hp hp' hq hd hscale
    have hSupport : P.prob E = 0 := P.prob_nonpositive_mass
    linarith

end BlockParameters

theorem vertexCount_mul_hitRate_sq {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * hitRate n ^ 2 = 1 / degreeScale n := by
  have hd : 0 < degreeScale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  calc
    _ = ((n : ℝ) * hitRate n) * hitRate n := by ring
    _ = _ := by
      rw [BlockParameters.vertexCount_mul_hitRate hn, hitRate]
      field_simp [hd.ne']

theorem BlockParameters.worldLaw_prob_scan_failure_le_of_hitRate (B : BlockParameters k)
    (T : Tree n α) (order : α → Order n) (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)
    {q : ℕ} (hq : T.depth ≤ q) (hn : 0 < n) (hpeq : B.p = hitRate n) :
    B.worldLaw.prob (fun w : World n k => ¬ (0 < B.worldLaw.mass w ∧
      B.HasIndependentSetCaps w.1 w.graph ∧ w.HasScanPrefixErrors T order B hp hp' q (degreeScale n))) ≤
      B.hitCountFailure q + (∑ i : Level k, B.touchedCountFailure q i) +
        B.capFailureBound n + B.scanFluctuationFailure n := by
  have hd : 0 < degreeScale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact B.worldLaw_prob_scan_failure_le T order hp hp' hq hd
    (by rw [hpeq, vertexCount_mul_hitRate_sq hn])

end
end GreedyMIS
