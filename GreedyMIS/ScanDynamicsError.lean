module

public import GreedyMIS.ScanDynamics

/-!
# Deterministic discrepancy of accumulated scan drifts

The actual acceptance probabilities are inputs. At untouched arrivals the
interface requires the cylinder-conditioning identity: omit precisely the
known-absent blockers from the ideal product, keeping the actual earlier
acceptances and the same type mass. A prefix error for the actual drift is
also an input, not a probabilistic conclusion of this file.
-/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators

noncomputable section

/-- Telescoping products with all factors in `[0,1]`. -/
theorem scan_prod_abs_sub_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf₀ : ∀ j ∈ s, 0 ≤ f j) (hf₁ : ∀ j ∈ s, f j ≤ 1)
    (hg₀ : ∀ j ∈ s, 0 ≤ g j) (hg₁ : ∀ j ∈ s, g j ≤ 1) :
    |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| ≤ ∑ j ∈ s, |f j - g j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : s ⊆ insert a s := Finset.subset_insert _ _
    have hfa₀ := hf₀ a (Finset.mem_insert_self _ _)
    have hfa₁ := hf₁ a (Finset.mem_insert_self _ _)
    have hgp₀ := Finset.prod_nonneg (fun j hj => hg₀ j (hs hj))
    have hgp₁ := Finset.prod_le_one₀ (fun j hj => hg₀ j (hs hj)) (fun j hj => hg₁ j (hs hj))
    have hrec := ih (fun j hj => hf₀ j (hs hj)) (fun j hj => hf₁ j (hs hj))
      (fun j hj => hg₀ j (hs hj)) (fun j hj => hg₁ j (hs hj))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have heq : f a * (∏ j ∈ s, f j) - g a * (∏ j ∈ s, g j) =
        f a * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f a - g a) * (∏ j ∈ s, g j) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hfa₀, abs_of_nonneg hgp₀, add_comm |f a - g a|]
    exact add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) hfa₁).trans hrec)
      (mul_le_of_le_one_right (abs_nonneg _) hgp₁)

/-- Dropping known-absent blockers costs at most the sum of their individual
edge probabilities, hence at most `p` times their number. -/
theorem scan_omit_blockers_bound {ι : Type*} [DecidableEq ι] {s absent : Finset ι}
    (f : ι → ℝ) {p : ℝ} (hsub : absent ⊆ s)
    (hf₀ : ∀ j ∈ s, 0 ≤ f j) (hf₁ : ∀ j ∈ s, f j ≤ 1)
    (hcost : ∀ j ∈ absent, 1 - f j ≤ p) :
    |(∏ j ∈ s \ absent, f j) - ∏ j ∈ s, f j| ≤ (absent.card : ℝ) * p := by
  have hg : |1 - ∏ j ∈ absent, f j| ≤ ∑ j ∈ absent, |1 - f j| := by
    simpa using scan_prod_abs_sub_le_sum absent (fun _ => 1) f
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
      (fun j hj => hf₀ j (hsub hj)) (fun j hj => hf₁ j (hsub hj))
  have hsum : (∑ j ∈ absent, |1 - f j|) ≤ (absent.card : ℝ) * p := by
    calc
      _ ≤ ∑ _j ∈ absent, p := by
        apply Finset.sum_le_sum
        intro j hj
        simpa [abs_of_nonneg (sub_nonneg.mpr (hf₁ j (hsub hj)))] using hcost j hj
      _ = _ := by simp
  have hf'₀ : 0 ≤ ∏ j ∈ s \ absent, f j :=
    Finset.prod_nonneg (fun j hj => hf₀ j (Finset.mem_sdiff.mp hj).1)
  have hf'₁ : (∏ j ∈ s \ absent, f j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => hf₀ j (Finset.mem_sdiff.mp hj).1)
      (fun j hj => hf₁ j (Finset.mem_sdiff.mp hj).1)
  have h : (∏ j ∈ s \ absent, f j) - ∏ j ∈ s, f j =
      (∏ j ∈ s \ absent, f j) * (1 - ∏ j ∈ absent, f j) := by
    rw [← Finset.prod_sdiff (f := f) hsub]
    ring
  rw [h, abs_mul, abs_of_nonneg hf'₀]
  exact ((mul_le_of_le_one_left (abs_nonneg _) hf'₁).trans hg).trans hsum

/-- Conditioning interface for a fixed level `i` and a scan of `n` positions.
Positions are zero-based. The first coordinate of each queried pair is the
earlier position and the second is the arrival, so a charged pair determines
the step that charges it. The two actual-probability hypotheses are
`touched_actual_bound` and `untouched_actual_eq`. -/
structure ScanErrorData (n i : ℕ) (p : ℝ) where
  mu : Bool → ℝ
  actual : ℕ → Bool → ℝ
  touched : ℕ → Bool
  level : ℕ → ℕ
  accepted : ℕ → Finset ℕ
  absent : ℕ → Finset ℕ
  queried : Finset (ℕ × ℕ)
  avoid : ℕ → ℕ → Bool → ℝ
  p_nonneg : 0 ≤ p
  mu_nonneg : ∀ u, 0 ≤ mu u
  actual_nonneg : ∀ t < n, ∀ u, 0 ≤ actual t u
  avoid_nonneg : ∀ t < n, ∀ b ∈ accepted t, ∀ u, 0 ≤ avoid t b u
  avoid_le_one : ∀ t < n, ∀ b ∈ accepted t, ∀ u, avoid t b u ≤ 1
  absent_subset : ∀ t < n, touched t = false → absent t ⊆ accepted t
  absent_cost : ∀ t < n, touched t = false → ∀ b ∈ absent t, ∀ u, 1 - avoid t b u ≤ p
  absent_queried : ∀ t < n, touched t = false → ∀ b ∈ absent t, (b, t) ∈ queried
  touched_actual_bound : ∀ t < n, touched t = true →
    (∑ u : Bool, actual t u) ≤ if level t = i then 1 else 0
  untouched_actual_eq : ∀ t < n, touched t = false → ∀ u,
    actual t u = mu u * ∏ b ∈ accepted t \ absent t, avoid t b u

namespace ScanErrorData

variable {n i : ℕ} {p : ℝ} (D : ScanErrorData n i p)

def z : ℝ := ∑ u : Bool, D.mu u

theorem z_nonneg : 0 ≤ D.z := Finset.sum_nonneg fun u _ => D.mu_nonneg u

def ideal (t : ℕ) (u : Bool) : ℝ := D.mu u * ∏ b ∈ D.accepted t, D.avoid t b u

def probabilityGap (t : ℕ) : ℝ := ∑ u : Bool, |D.actual t u - D.ideal t u|

def totalTouched (m : ℕ) : ℕ := ((Finset.range m).filter fun t => D.touched t = true).card

def levelTouched (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun t => D.touched t = true ∧ D.level t = i).card

def chargedBlockers (t : ℕ) : Finset ℕ := if D.touched t then ∅ else D.absent t

def chargedPairs (t : ℕ) : Finset (ℕ × ℕ) :=
  (D.chargedBlockers t).map ⟨fun b => (b, t), fun _ _ h => congrArg Prod.fst h⟩

private theorem chargedPairs_subset {t : ℕ} (ht : t < n) :
    D.chargedPairs t ⊆ D.queried := by
  intro v hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
  cases h : D.touched t
  · exact D.absent_queried t ht h b (by simpa [chargedBlockers, h] using hb)
  · simp [chargedBlockers, h] at hb

/-- Every known-absent blocker charged in the prefix uses a distinct queried pair. -/
theorem charged_count_le {m : ℕ} (hm : m ≤ n) :
    ∑ t ∈ Finset.range m, (D.chargedBlockers t).card ≤ D.queried.card := by
  have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint D.chargedPairs := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr ?_
    intro v hva hvb
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hva
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hvb
    exact hab ((congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm)
  have hsub : (Finset.range m).biUnion D.chargedPairs ⊆ D.queried := by
    intro v hv
    obtain ⟨t, ht, hv'⟩ := Finset.mem_biUnion.mp hv
    exact D.chargedPairs_subset ((Finset.mem_range.mp ht).trans_le hm) hv'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  simpa [chargedPairs] using hcard

theorem ideal_nonneg {t : ℕ} (ht : t < n) (u : Bool) : 0 ≤ D.ideal t u :=
  mul_nonneg (D.mu_nonneg u) (Finset.prod_nonneg fun b hb => D.avoid_nonneg t ht b hb u)

theorem ideal_le_mu {t : ℕ} (ht : t < n) (u : Bool) : D.ideal t u ≤ D.mu u :=
  mul_le_of_le_one_right (D.mu_nonneg u) (Finset.prod_le_one₀
    (fun b hb => D.avoid_nonneg t ht b hb u) (fun b hb => D.avoid_le_one t ht b hb u))

theorem probability_gap_touched {t : ℕ} (ht : t < n) (h : D.touched t = true) :
    D.probabilityGap t ≤ (if D.level t = i then 1 else 0) + D.z := by
  calc
    _ ≤ ∑ u : Bool, (D.actual t u + D.ideal t u) := by
      apply Finset.sum_le_sum
      intro u _
      rw [abs_le]
      constructor <;> linarith [D.actual_nonneg t ht u, D.ideal_nonneg ht u]
    _ = (∑ u : Bool, D.actual t u) + (∑ u : Bool, D.ideal t u) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (D.touched_actual_bound t ht h)
      (Finset.sum_le_sum fun u _ => D.ideal_le_mu ht u)

theorem probability_gap_untouched {t : ℕ} (ht : t < n) (h : D.touched t = false) :
    D.probabilityGap t ≤ p * (D.absent t).card * D.z := by
  have hsign (u) : |D.actual t u - D.ideal t u| ≤ p * (D.absent t).card * D.mu u := by
    rw [D.untouched_actual_eq t ht h u, ideal, ← mul_sub, abs_mul, abs_of_nonneg (D.mu_nonneg u)]
    calc
      _ ≤ D.mu u * ((D.absent t).card * p) := mul_le_mul_of_nonneg_left
        (scan_omit_blockers_bound (fun b => D.avoid t b u) (D.absent_subset t ht h)
          (fun b hb => D.avoid_nonneg t ht b hb u) (fun b hb => D.avoid_le_one t ht b hb u)
          (fun b hb => D.absent_cost t ht h b hb u)) (D.mu_nonneg u)
      _ = _ := by ring
  unfold probabilityGap z
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => hsign u

private theorem probability_gap_le {t : ℕ} (ht : t < n) :
    D.probabilityGap t ≤
      (if D.touched t = true ∧ D.level t = i then 1 else 0) +
      (if D.touched t = true then D.z else 0) + p * (D.chargedBlockers t).card * D.z := by
  cases h : D.touched t
  · simpa [chargedBlockers, h] using D.probability_gap_untouched ht h
  · simpa [chargedBlockers, h] using D.probability_gap_touched ht h

/-- Sum of absolute probability discrepancies, with the type mass `z` on both
the touched-arrival baseline term and the known-absent-pair term. -/
theorem probability_gap_sum_le {m : ℕ} (hm : m ≤ n) :
    ∑ t ∈ Finset.range m, D.probabilityGap t ≤
      (D.levelTouched m : ℝ) + (D.totalTouched m : ℝ) * D.z + p * D.queried.card * D.z := by
  have hTouch : (∑ t ∈ Finset.range m, if D.touched t = true then D.z else 0) =
      (D.totalTouched m : ℝ) * D.z := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, totalTouched]
  have hCharge : (∑ t ∈ Finset.range m, p * (D.chargedBlockers t).card * D.z) ≤
      p * D.queried.card * D.z := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast D.charged_count_le hm) D.p_nonneg) D.z_nonneg
  refine (Finset.sum_le_sum fun t ht => D.probability_gap_le
    ((Finset.mem_range.mp ht).trans_le hm)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, hTouch]
  exact add_le_add le_rfl hCharge

theorem probability_gap_sum_mono :
    Monotone fun m => ∑ t ∈ Finset.range m, D.probabilityGap t := by
  intro m m' hm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Conditional drift for a quantity whose only changes are the two
per-sign increments at the chosen level. -/
def drift (prob increment : ℕ → Bool → ℝ) (t : ℕ) : ℝ :=
  ∑ u : Bool, increment t u * prob t u

theorem drift_gap_le (increment : ℕ → Bool → ℝ) {t : ℕ}
    (hinc : ∀ u, |increment t u| ≤ p) :
    |drift D.actual increment t - drift D.ideal increment t| ≤ p * D.probabilityGap t := by
  unfold drift probabilityGap
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hinc u) (abs_nonneg _)

theorem accumulated_drift_gap_le (increment : ℕ → Bool → ℝ) {m : ℕ} (hm : m ≤ n)
    (hinc : ∀ t < n, ∀ u, |increment t u| ≤ p) :
    |(∑ t ∈ Finset.range m, drift D.actual increment t) -
        ∑ t ∈ Finset.range m, drift D.ideal increment t| ≤
      p * ∑ t ∈ Finset.range m, D.probabilityGap t := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht =>
    D.drift_gap_le increment (hinc t ((Finset.mem_range.mp ht).trans_le hm)))

/-- Transfer an externally supplied prefix error for actual drift to ideal drift. -/
theorem ideal_prefix_error (increment : ℕ → Bool → ℝ) {quantity : ℕ → ℝ} {w B : ℝ}
    (hinc : ∀ t < n, ∀ u, |increment t u| ≤ p)
    (hactual : ScanPrefixError n w quantity (drift D.actual increment))
    (hbudget : (∑ t ∈ Finset.range n, D.probabilityGap t) ≤ B) :
    ScanPrefixError n (p * B + w) quantity (drift D.ideal increment) := by
  intro m hm
  let actualSum := ∑ t ∈ Finset.range m, drift D.actual increment t
  let idealSum := ∑ t ∈ Finset.range m, drift D.ideal increment t
  have hg : |actualSum - idealSum| ≤ p * B :=
    (D.accumulated_drift_gap_le increment hm hinc).trans
      (mul_le_mul_of_nonneg_left ((D.probability_gap_sum_mono hm).trans hbudget) D.p_nonneg)
  have he : |quantity m - actualSum| ≤ w := hactual m hm
  change |quantity m - idealSum| ≤ _
  rw [show quantity m - idealSum = (quantity m - actualSum) + (actualSum - idealSum) by ring,
    add_comm (p * B) w]
  exact (abs_add_le _ _).trans (add_le_add he hg)

/-- Lemma Error's probability budget, using `t = pq`, `Nᵢ ≤ 10tz`,
at most `2K` touched arrivals, and `K ≤ 2t`. -/
theorem paper_probability_budget {q K : ℕ}
    (hq : D.queried.card ≤ q) (hK : (K : ℝ) ≤ 2 * (p * q))
    (htouch : D.totalTouched n ≤ 2 * K)
    (hlevel : (D.levelTouched n : ℝ) ≤ 10 * (p * q) * D.z) :
    ∑ t ∈ Finset.range n, D.probabilityGap t ≤ 15 * (p * q) * D.z := by
  have htouch' : (D.totalTouched n : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast htouch
  have hT : (D.totalTouched n : ℝ) * D.z ≤ (4 * (p * q)) * D.z :=
    mul_le_mul_of_nonneg_right (by linarith) D.z_nonneg
  have hQ : p * (D.queried.card : ℝ) * D.z ≤ p * q * D.z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hq) D.p_nonneg) D.z_nonneg
  linarith [D.probability_gap_sum_le (m := n) le_rfl]

/-- The deterministic actual-to-ideal discrepancy is at most `15 p² q z`
on every prefix, without any control of the realized fluctuations. -/
theorem paper_accumulated_drift_gap (increment : ℕ → Bool → ℝ) {m q K : ℕ} (hm : m ≤ n)
    (hq : D.queried.card ≤ q) (hK : (K : ℝ) ≤ 2 * (p * q))
    (htouch : D.totalTouched n ≤ 2 * K)
    (hlevel : (D.levelTouched n : ℝ) ≤ 10 * (p * q) * D.z)
    (hinc : ∀ t < n, ∀ u, |increment t u| ≤ p) :
    |(∑ t ∈ Finset.range m, drift D.actual increment t) -
        ∑ t ∈ Finset.range m, drift D.ideal increment t| ≤ 15 * (p ^ 2 * q) * D.z := by
  calc
    _ ≤ p * ∑ t ∈ Finset.range m, D.probabilityGap t := D.accumulated_drift_gap_le increment hm hinc
    _ ≤ p * (15 * (p * q) * D.z) := mul_le_mul_of_nonneg_left
      ((D.probability_gap_sum_mono hm).trans (D.paper_probability_budget hq hK htouch hlevel))
      D.p_nonneg
    _ = _ := by ring

/-- The accumulated ideal-drift error is `15 r z + w`, for `r = p²q`,
given a prefix fluctuation bound `w` around the actual drift. -/
theorem paper_prefix_error (increment : ℕ → Bool → ℝ) {q K : ℕ} {quantity : ℕ → ℝ} {w : ℝ}
    (hq : D.queried.card ≤ q) (hK : (K : ℝ) ≤ 2 * (p * q))
    (htouch : D.totalTouched n ≤ 2 * K)
    (hlevel : (D.levelTouched n : ℝ) ≤ 10 * (p * q) * D.z)
    (hinc : ∀ t < n, ∀ u, |increment t u| ≤ p)
    (hactual : ScanPrefixError n w quantity (drift D.actual increment)) :
    ScanPrefixError n (15 * (p ^ 2 * q) * D.z + w) quantity (drift D.ideal increment) := by
  have h := D.ideal_prefix_error increment hinc hactual (D.paper_probability_budget hq hK htouch hlevel)
  have he : p * (15 * (p * q) * D.z) + w = 15 * (p ^ 2 * q) * D.z + w := by ring
  rwa [he] at h

end ScanErrorData

end

end GreedyMIS
