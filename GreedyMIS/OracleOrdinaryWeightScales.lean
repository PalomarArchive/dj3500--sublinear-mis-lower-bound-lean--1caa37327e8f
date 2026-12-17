module

public import GreedyMIS.OracleMachine
public import GreedyMIS.AdaptiveHitsSecondMoments
import Mathlib.Tactic

/-! Analytic bounds for the envelopes of ordinary disclosure and terminal rewards. -/

open scoped BigOperators Classical

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {α : Type*}

def disclosureWeight (ω : ℝ) (i : Level k) : ℝ :=
  1 / ω ^ (2 * i.val)

def adjacentDisclosureWeight (ω : ℝ) (i j : Level k) : ℝ :=
  if interaction i j then disclosureWeight ω i + disclosureWeight ω j else 0

def oneLevel (hk : 1 ≤ k) : Level k := ⟨1, by omega⟩

def penultimateLevel (hk : 1 ≤ k) : Level k := ⟨k - 1, by omega⟩

def ordinaryWeightBound (ω : ℝ) (i₁ : Level k) (w : World n k) (T : Tree n α) (q : ℕ) : ℝ :=
  disclosureWeight ω i₁ * (w.touchedCount T i₁ : ℝ) +
    ∑ i : Level k, ∑ j : Level k,
      adjacentDisclosureWeight ω i j * (w.oldHitCount T q i j : ℝ)

def terminalCountBound (hk : 1 ≤ k) (w : World n k) (T : Tree n α) (q : ℕ) : ℝ :=
  (w.oldHitCount T q (penultimateLevel hk) (Fin.last k) : ℝ) +
    (w.oldHitCount T q (Fin.last k) (penultimateLevel hk) : ℝ)

theorem disclosureWeight_nonneg {ω : ℝ} (hω : 0 ≤ ω) (i : Level k) :
    0 ≤ disclosureWeight ω i := by unfold disclosureWeight; positivity

theorem adjacentDisclosureWeight_nonneg {ω : ℝ} (hω : 0 ≤ ω) (i j : Level k) :
    0 ≤ adjacentDisclosureWeight ω i j := by
  unfold adjacentDisclosureWeight
  split
  · exact add_nonneg (disclosureWeight_nonneg hω i) (disclosureWeight_nonneg hω j)
  · exact le_rfl

theorem interaction_comm (i j : Level k) : interaction i j ↔ interaction j i := by
  simp only [interaction, adjacentLevels]
  tauto

private theorem levelMass_eq_pow {s : ℝ} {i : Level k} (hi : 0 < i.val) :
    levelMass s i = s ^ i.val := by simp [levelMass, Nat.ne_of_gt hi]

private theorem neighborMass_sum_le (B : BlockParameters k) (hs : 0 < B.s) (i : Level k) :
    (∑ j : Level k, if interaction i j then levelMass B.s j else 0) ≤
      3 * (levelMass B.s i / B.s) := by
  let J := (Finset.univ : Finset (Level k)).filter (interaction i)
  have hcard : J.card ≤ 3 := by
    have h := Finset.card_le_card_of_injOn (s := J) (t := Finset.Icc (i.val - 1) (i.val + 1))
      Fin.val (fun j hj => ?_) Fin.val_injective.injOn
    · rw [Nat.card_Icc] at h
      omega
    · have hJ : interaction i j := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Icc.mpr
      rcases hJ.2.2 with he | he
      · subst j
        omega
      · rcases he with he | he <;> omega
  have hj (j : Level k) (hj : j ∈ J) : levelMass B.s j ≤ levelMass B.s i / B.s := by
    have hJ : interaction i j := (Finset.mem_filter.mp hj).2
    rw [levelMass_eq_pow hJ.1, levelMass_eq_pow hJ.2.1, le_div_iff₀ hs, ← pow_succ]
    apply pow_le_pow_of_le_one hs.le (by linarith [B.ratio_le_half])
    rcases hJ.2.2 with he | he
    · subst j
      omega
    · rcases he with he | he <;> omega
  calc
    _ = ∑ j ∈ J, levelMass B.s j := (Finset.sum_filter ..).symm
    _ ≤ ∑ _j ∈ J, levelMass B.s i / B.s := Finset.sum_le_sum hj
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg (levelMass_nonneg hs.le B.ratio_le_half i) hs.le)

private theorem disclosure_square_sum_le (B : BlockParameters k) (hs : 0 < B.s)
    {ω : ℝ} (hω : 2 * B.s ≤ ω) :
    (∑ i : Level k, if 0 < i.val then disclosureWeight ω i * levelMass B.s i ^ 2 else 0) ≤ 1 := by
  have hω₀ : 0 < ω := by linarith
  have hfrac : B.s / ω ≤ 1 / 2 := (div_le_iff₀ hω₀).mpr (by linarith)
  have hi (i : Level k) (hi : 0 < i.val) :
      disclosureWeight ω i * levelMass B.s i ^ 2 ≤ (1 / 2 : ℝ) ^ i.val := by
    calc
      _ = (B.s / ω) ^ (2 * i.val) := by
        rw [levelMass_eq_pow hi, disclosureWeight, div_pow, ← pow_mul, Nat.mul_comm i.val 2]
        ring
      _ ≤ (1 / 2 : ℝ) ^ (2 * i.val) :=
        pow_le_pow_left₀ (div_nonneg hs.le hω₀.le) hfrac _
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ ∑ i : Level k, if 0 < i.val then (1 / 2 : ℝ) ^ i.val else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : 0 < i.val
      · simpa [h] using hi i h
      · simp [h]
    _ = positiveMassSum (1 / 2) k := by
      rw [Fin.sum_univ_succ]
      simp [positiveMassSum]
    _ ≤ _ := positiveMassSum_le_one (by norm_num) (by norm_num) k

/-- Sum of the weights of both ends of all interacting ordered pairs, with
their independent type masses. -/
theorem weightedInteraction_sum_le (B : BlockParameters k) (hs : 0 < B.s) {ω : ℝ}
    (hω : 2 * B.s ≤ ω) :
    (∑ i : Level k, ∑ j : Level k,
      adjacentDisclosureWeight ω i j * (levelMass B.s i * levelMass B.s j)) ≤ 6 / B.s := by
  let z := levelMass (k := k) B.s
  let f (i j : Level k) := if interaction i j then disclosureWeight ω i * z i * z j else 0
  have hω₀ : 0 ≤ ω := by linarith
  have hz (i : Level k) : 0 ≤ z i := levelMass_nonneg hs.le B.ratio_le_half _
  have hsplit (i j : Level k) :
      adjacentDisclosureWeight ω i j * (z i * z j) = f i j + f j i := by
    by_cases h : interaction i j
    · have h' := (interaction_comm i j).mp h
      simp [adjacentDisclosureWeight, f, h, h']
      ring
    · have h' : ¬ interaction j i := fun h' => h ((interaction_comm i j).mpr h')
      simp [adjacentDisclosureWeight, f, h, h']
  have hrow (i : Level k) :
      (∑ j : Level k, f i j) ≤ (3 / B.s) *
        (if 0 < i.val then disclosureWeight ω i * z i ^ 2 else 0) := by
    by_cases hi : 0 < i.val
    · have hf : (∑ j : Level k, f i j) =
          disclosureWeight ω i * z i * (∑ j : Level k, if interaction i j then z j else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by by_cases h : interaction i j <;> simp [f, h])
      rw [hf, ite_eq_left hi]
      exact (mul_le_mul_of_nonneg_left (neighborMass_sum_le B hs i)
        (mul_nonneg (disclosureWeight_nonneg hω₀ i) (hz i))).trans_eq (by ring)
    · have hh (j : Level k) : ¬ interaction i j := fun h => hi h.1
      simp [hi, f, hh]
  calc
    _ = ∑ i : Level k, ∑ j : Level k, (f i j + f j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i : Level k, ∑ j : Level k, f i j) + ∑ i : Level k, ∑ j : Level k, f j i := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ i : Level k, ∑ j : Level k, f i j := by
      have h : (∑ i : Level k, ∑ j : Level k, f j i) = ∑ i : Level k, ∑ j : Level k, f i j :=
        Finset.sum_comm
      rw [h, two_mul]
    _ ≤ 2 * ∑ i : Level k, (3 / B.s) *
        (if 0 < i.val then disclosureWeight ω i * z i ^ 2 else 0) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by norm_num)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_assoc, show (2 : ℝ) * (3 / B.s) = 6 / B.s by ring]
      simpa using mul_le_mul_of_nonneg_left (disclosure_square_sum_le B hs hω) (by positivity)

theorem expect_ordinaryWeightBound_le (B : BlockParameters k) (T : Tree n α) {q : ℕ}
    (hq : T.depth ≤ q) (i₁ : Level k) (hi₁ : i₁.val = 1) {ω : ℝ} (hs : 0 < B.s)
    (hω : 2 * B.s ≤ ω) (hr : B.p * (B.p * q) ≤ 1)
    (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    B.worldLaw.expect (fun w : World n k => ordinaryWeightBound ω i₁ w T q) ≤
      50 * (B.p * q) / B.s := by
  let t := B.p * q
  let z := levelMass (k := k) B.s
  let a : Level k → Level k → ℝ := adjacentDisclosureWeight ω
  let P := B.worldLaw (n := n)
  have hp := B.p_nonneg
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hω₀ : 0 < ω := by linarith
  have hfirst : disclosureWeight ω i₁ * P.expect (fun w => (w.touchedCount T i₁ : ℝ)) ≤
      2 * t / B.s := by
    calc
      _ ≤ disclosureWeight ω i₁ * (2 * (t * z i₁)) :=
        mul_le_mul_of_nonneg_left (B.worldLaw_expect_touchedCount_le T hq i₁)
          (disclosureWeight_nonneg hω₀.le _)
      _ = (2 * t) * (B.s / ω ^ 2) := by
        dsimp [z]
        rw [disclosureWeight, levelMass_eq_pow (by rw [hi₁]; decide), hi₁]
        ring
      _ ≤ (2 * t) * (1 / B.s) := by
        refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) hs).mpr ?_) (by positivity)
        simpa [pow_two] using pow_le_pow_left₀ hs.le (by linarith : B.s ≤ ω) 2
      _ = _ := by ring
  have hOld (i j : Level k) :
      a i j * P.expect (fun w => (w.oldHitCount T q i j : ℝ)) ≤
        (8 * B.p * t ^ 2) * (a i j * (z i * z j)) := by
    exact (mul_le_mul_of_nonneg_left
      (B.worldLaw_expect_oldHitCount_le_scaled T hq i j (hmean i) (hmean j))
      (adjacentDisclosureWeight_nonneg hω₀.le i j)).trans_eq (by ring)
  have hOld' : (∑ i : Level k, ∑ j : Level k,
      a i j * P.expect (fun w => (w.oldHitCount T q i j : ℝ))) ≤ 48 * t / B.s := by
    calc
      _ ≤ ∑ i : Level k, ∑ j : Level k, (8 * B.p * t ^ 2) * (a i j * (z i * z j)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hOld i j))
      _ = (8 * B.p * t ^ 2) * ∑ i : Level k, ∑ j : Level k, a i j * (z i * z j) := by
        simp only [Finset.mul_sum]
      _ ≤ (8 * B.p * t ^ 2) * (6 / B.s) :=
        mul_le_mul_of_nonneg_left (weightedInteraction_sum_le B hs hω) (by positivity)
      _ = (B.p * t) * (48 * t / B.s) := by ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right hr (show 0 ≤ 48 * t / B.s by positivity)
  have hsum (f : Level k → World n k → ℝ) :
      P.expect (fun w => ∑ i, f i w) = ∑ i, P.expect (f i) :=
    Concentration.expect_sum P.mass _ _
  change P.expect (fun w => ordinaryWeightBound ω i₁ w T q) ≤ _
  unfold ordinaryWeightBound
  simp only [P.expect_add, P.expect_mul, hsum]
  exact (add_le_add hfirst hOld').trans_eq (by dsimp [t]; ring)

theorem expect_terminalCountBound_le (B : BlockParameters k) (T : Tree n α) {q : ℕ}
    (hq : T.depth ≤ q) (hk : 2 ≤ k) {ω : ℝ} (hω : B.s ≤ ω)
    (hr : B.p * (B.p * q) ≤ 1)
    (hmean : ∀ i : Level k, 1 ≤ B.p * q * levelMass B.s i) :
    B.worldLaw.expect (fun w : World n k => terminalCountBound (by omega : 1 ≤ k) w T q) ≤
      16 * (B.p * q) * ω ^ (2 * (k - 1)) := by
  let t := B.p * q
  let z := levelMass (k := k) B.s
  let i₀ : Level k := penultimateLevel (by omega)
  let i₁ : Level k := Fin.last k
  have h₀ : z i₀ = B.s ^ (k - 1) := levelMass_eq_pow (by dsimp [i₀, penultimateLevel]; omega)
  have h₁ : z i₁ = B.s ^ k := levelMass_eq_pow (by dsimp [i₁]; omega)
  have hs := B.ratio_nonneg
  have ht : 0 ≤ t := mul_nonneg B.p_nonneg (by positivity)
  have hsp : B.s ^ k ≤ B.s ^ (k - 1) :=
    pow_le_pow_of_le_one hs (by linarith [B.ratio_le_half]) (by omega)
  change B.worldLaw.expect (fun w : World n k => (w.oldHitCount T q i₀ i₁ : ℝ) +
    (w.oldHitCount T q i₁ i₀ : ℝ)) ≤ _
  rw [FiniteLaw.expect_add]
  calc
    _ ≤ B.p * (8 * (t * z i₀) * (t * z i₁)) + B.p * (8 * (t * z i₁) * (t * z i₀)) :=
      add_le_add (B.worldLaw_expect_oldHitCount_le_scaled T hq i₀ i₁ (hmean i₀) (hmean i₁))
        (B.worldLaw_expect_oldHitCount_le_scaled T hq i₁ i₀ (hmean i₁) (hmean i₀))
    _ = (B.p * t) * (16 * t * (B.s ^ (k - 1) * B.s ^ k)) := by rw [h₀, h₁]; ring
    _ ≤ 16 * t * (B.s ^ (k - 1) * B.s ^ k) := by
      simpa using mul_le_mul_of_nonneg_right hr
        (by positivity : 0 ≤ 16 * t * (B.s ^ (k - 1) * B.s ^ k))
    _ ≤ 16 * t * (B.s ^ (k - 1) * B.s ^ (k - 1)) := by gcongr
    _ ≤ _ := by
      rw [← pow_add, show k - 1 + (k - 1) = 2 * (k - 1) by omega]
      gcongr

end
end GreedyMIS.Oracle
