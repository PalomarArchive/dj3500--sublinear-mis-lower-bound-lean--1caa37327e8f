module

public import GreedyMIS.StochasticScanProbability
public import GreedyMIS.ScanDynamicsBlockers

/-! Factor the ideal acceptance rate using actual block counts. -/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators
open Classical

noncomputable section

variable {n k : ℕ} {α : Type*}

namespace BlockParameters

variable (B : BlockParameters k)

theorem scanCoupling_nonneg (i : ℕ) : 0 ≤ largestCoupling B.θ B.h k i := by
  unfold largestCoupling
  split
  · exact B.h_nonneg
  · exact B.theta_nonneg

theorem scanCoupling_le_one (i : ℕ) : largestCoupling B.θ B.h k i ≤ 1 := by
  unfold largestCoupling
  split
  · exact B.h_le_one
  · exact B.theta_le_one

theorem scanWithin_nonneg (i : Level k) : 0 ≤ within B.L k i := by
  have hL : 0 ≤ B.L := by linarith [B.log_ge_two]
  unfold within
  split <;> positivity

theorem scanWithin_le_half (i : Level k) : within B.L k i ≤ 1 / 2 := by
  have hL : 0 < B.L := by linarith [B.log_ge_two]
  have hpow (m : ℕ) (hm : 2 ≤ (2 : ℝ) ^ m) : (B.L ^ m)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (pow_pos hL _) (by norm_num)]
    norm_num
    exact hm.trans (pow_le_pow_left₀ (by norm_num) B.log_ge_two _)
  unfold within
  split
  · exact hpow 6 (by norm_num)
  · exact hpow 2 (by norm_num)

theorem scanCross_nonneg : 0 ≤ cross B.L := by
  have hL : 0 ≤ B.L := by linarith [B.log_ge_two]
  unfold cross
  positivity

theorem scanCross_le_sixteenth : cross B.L ≤ 1 / 16 := by
  have hL : 0 < B.L := by linarith [B.log_ge_two]
  rw [cross, inv_le_comm₀ (pow_pos hL _) (by norm_num)]
  norm_num
  exact (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) B.log_ge_two _)

theorem scanCross_rate_le : B.p * cross B.L ≤ 1 / 4 :=
  (mul_le_of_le_one_left B.scanCross_nonneg B.p_le_one).trans
    (B.scanCross_le_sixteenth.trans (by norm_num))

theorem scanSeed_edgeRate_le_one : B.p * (within B.L k 0 + 2 * cross B.L) ≤ 1 := by
  have h : 0 ≤ within B.L k 0 + 2 * cross B.L := by
    linarith [B.scanWithin_nonneg 0, B.scanCross_nonneg]
  exact (mul_le_of_le_one_left h B.p_le_one).trans (by
    linarith [B.scanWithin_le_half 0, B.scanCross_le_sixteenth])

end BlockParameters

namespace World

variable (T : Tree n α) (order : α → Order n) (B : BlockParameters k) (w : World n k)

def scanLowerNeighbor (i : Level k) : ScanNeighbor :=
  if hi : 0 < i.val then
    ⟨scanCounts T order w ⟨i.val - 1, by omega⟩, largestCoupling B.θ B.h k i.val,
      B.scanCoupling_nonneg _, B.scanCoupling_le_one _⟩
  else ScanNeighbor.empty

def scanUpperNeighbor (i : Level k) : ScanNeighbor :=
  if hi : i.val < k then
    ⟨scanCounts T order w ⟨i.val + 1, by omega⟩, largestCoupling B.θ B.h k (i.val + 1),
      B.scanCoupling_nonneg _, B.scanCoupling_le_one _⟩
  else ScanNeighbor.empty

def scanLevelAt (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (i : Level k) : ScanLevel B.p where
  counts := scanCounts T order w i
  z := levelMass B.s i
  c := within B.L k i
  blockers := scanExternal B.p (cross B.L) (scanLowerNeighbor T order B w i)
    (scanUpperNeighbor T order B w i)
  p_pos := hp
  p_le_half := hp'
  z_nonneg := levelMass_nonneg B.ratio_nonneg B.ratio_le_half i
  c_nonneg := B.scanWithin_nonneg i
  c_le_half := B.scanWithin_le_half i
  blockers_nonneg t u := by
    have hpa := mul_nonneg B.p_nonneg B.scanCross_nonneg
    exact mul_nonneg ((scanLowerNeighbor T order B w i).avoid_pos hpa B.scanCross_rate_le t u).le
      ((scanUpperNeighbor T order B w i).avoid_pos hpa B.scanCross_rate_le t u).le
  blockers_le_one := scanExternal_le_one _ _ (mul_nonneg B.p_nonneg B.scanCross_nonneg)
    B.scanCross_rate_le
  counts_zero := scanCounts_zero T order w i
  counts_mono := scanCounts_mono T order w i

/-- Natural indexing for the deterministic chain, clipped at the last level. -/
def scanIndex (k i : ℕ) : Level k := ⟨min i k, Nat.lt_succ_of_le (min_le_right _ _)⟩

@[simp] theorem scanIndex_val {i : ℕ} (hi : i ≤ k) : (scanIndex k i).val = i :=
  min_eq_left hi

@[simp] theorem scanIndex_coe (i : Level k) : scanIndex k i.val = i :=
  Fin.ext (scanIndex_val (by omega))

def scanLevel (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (i : ℕ) : ScanLevel B.p :=
  scanLevelAt T order B w hp hp' (scanIndex k i)

@[simp] theorem scanLevel_val (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (i : Level k) :
    scanLevel T order B w hp hp' i.val = scanLevelAt T order B w hp hp' i := by simp [scanLevel]

@[simp] theorem scanLevel_z (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (i : ℕ) :
    (scanLevel T order B w hp hp' i).z = levelMass B.s (scanIndex k i) := rfl

@[simp] theorem scanLevel_c (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (i : ℕ) :
    (scanLevel T order B w hp hp' i).c = within B.L k (scanIndex k i) := rfl

theorem scanLevel_stageBlockers (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)
    {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    (scanLevel T order B w hp hp' i).blockers =
      scanStageBlockers (scanLevel T order B w hp hp') (cross B.L) (largestCoupling B.θ B.h k)
        B.scanCoupling_nonneg B.scanCoupling_le_one k i := by
  have he : scanIndex k i = ⟨i, by omega⟩ := Fin.ext (scanIndex_val hik)
  change scanExternal B.p (cross B.L) (scanLowerNeighbor T order B w (scanIndex k i))
    (scanUpperNeighbor T order B w (scanIndex k i)) = _
  rw [he, scanStageBlockers, scanLowerNeighbor, dite_eq_left hi, scanUpperNeighbor]
  have hl : scanIndex k (i - 1) = ⟨i - 1, by omega⟩ := Fin.ext (scanIndex_val (by omega))
  by_cases hn : i < k
  · have hu : scanIndex k (i + 1) = ⟨i + 1, by omega⟩ := Fin.ext (scanIndex_val (by omega))
    simp [scanNextNeighbor, hn, ScanNeighbor.ofLevel, scanLevel, hl, hu, scanLevelAt]
  · simp [scanNextNeighbor, hn, ScanNeighbor.ofLevel, scanLevel, hl, scanLevelAt]

theorem scanLevel_null_blockers (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (hk : 0 < k)
    (hh : B.h = 0) (t : ℕ) :
    (scanLevel T order B w hp hp' k).blockers t true =
      (scanLevel T order B w hp hp' k).blockers t false := by
  rw [scanLevel_stageBlockers T order B w hp hp' hk le_rfl]
  simp only [scanStageBlockers, scanNextNeighbor, lt_irrefl, ↓reduceIte]
  apply scanExternal_null
  simp [ScanNeighbor.ofLevel, largestCoupling, hh]

theorem scanIdeal_eq_kind_product (t : ℕ) (τ : Kind k) :
    scanIdeal T order B w t τ = kindMass B.s τ *
      ∏ ν : Kind k, (1 - B.p * kernel B.L B.θ B.h τ ν) ^ scanCounts T order w ν.1 t ν.2 := by
  let f : Kind k → ℝ := fun ν => 1 - B.p * kernel B.L B.θ B.h τ ν
  rw [scanIdeal, scanAcceptedPositions, Finset.prod_map]
  congr 1
  calc
    _ = ∏ v ∈ scanAccepted T order w t, f (w.1 v) := by
      apply Finset.prod_congr rfl
      intro v _
      simp [scanAvoid, scanKindAt, f]
    _ = ∏ ν : Kind k, ∏ _v ∈ (scanAccepted T order w t).filter (fun v => w.1 v = ν), f ν :=
      (Finset.prod_fiberwise' _ w.1 f).symm
    _ = _ := by simp only [Finset.prod_const, scanCounts, typeCount, typeSlice, f]

private def scanBlockFactor (i j : Level k) (t : ℕ) (u : Bool) : ℝ :=
  ∏ v : Bool, (1 - B.p * kernel B.L B.θ B.h (i, u) (j, v)) ^ scanCounts T order w j t v

private theorem scanBlockFactor_self (i : Level k) (t : ℕ) (u : Bool) :
    scanBlockFactor T order B w i i t u =
      (1 - B.p * within B.L k i) ^ scanCounts T order w i t u *
        (1 - B.p) ^ scanCounts T order w i t (!u) := by
  rw [scanBlockFactor, Fintype.prod_bool]
  cases u <;> simp [kernel, mul_comm]

private theorem scanBlockFactor_neighbor {i j : Level k} (hne : i ≠ j)
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (t : ℕ) (u : Bool) :
    scanBlockFactor T order B w i j t u =
      (⟨scanCounts T order w j, largestCoupling B.θ B.h k (max i.val j.val),
        B.scanCoupling_nonneg _, B.scanCoupling_le_one _⟩ : ScanNeighbor).avoid B.p (cross B.L) t u := by
  have hk (v : Bool) : kernel B.L B.θ B.h (i, u) (j, v) =
      cross B.L * (1 - largestCoupling B.θ B.h k (max i.val j.val) * (sign u * sign v)) := by
    simp only [kernel, hne, hadj, ↓reduceIte]
  rw [scanBlockFactor, Fintype.prod_bool, hk, hk, ScanNeighbor.avoid, ScanNeighbor.sameBase,
    ScanNeighbor.oppBase]
  cases u <;> simp [sign, mul_assoc, mul_comm, sub_neg_eq_add]

private theorem scanBlockFactor_far {i j : Level k} (hne : i ≠ j)
    (hprev : j.val + 1 ≠ i.val) (hnext : i.val + 1 ≠ j.val) (t : ℕ) (u : Bool) :
    scanBlockFactor T order B w i j t u = 1 := by
  simp [scanBlockFactor, kernel, hne, hprev, hnext]

private theorem scanBlockFactor_prod (i : Level k) (t : ℕ) (u : Bool) :
    (∏ j : Level k, scanBlockFactor T order B w i j t u) =
      scanBlockFactor T order B w i i t u *
        scanExternal B.p (cross B.L) (scanLowerNeighbor T order B w i)
          (scanUpperNeighbor T order B w i) t u := by
  let f := fun j => scanBlockFactor T order B w i j t u
  have hself : (∏ j : Level k, if j = i then f j else 1) = f i := by simp
  have hprev : (∏ j : Level k, if j.val + 1 = i.val then f j else 1) =
      (scanLowerNeighbor T order B w i).avoid B.p (cross B.L) t u := by
    by_cases hi : 0 < i.val
    · let j : Level k := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hne : i ≠ j := by intro h; rw [← h] at hj; omega
      rw [Fintype.prod_eq_single j, ite_eq_left hj, scanLowerNeighbor, dite_eq_left hi]
      · have hm : max i.val j.val = i.val := max_eq_left (by omega)
        simpa only [f, hm, j] using scanBlockFactor_neighbor T order B w hne (Or.inr hj) t u
      · intro j' hj'
        exact ite_eq_right (fun he => hj' (Fin.ext (by omega)))
    · have hnot (j : Level k) : j.val + 1 ≠ i.val := by omega
      simp [hnot, scanLowerNeighbor, hi]
  have hnext : (∏ j : Level k, if i.val + 1 = j.val then f j else 1) =
      (scanUpperNeighbor T order B w i).avoid B.p (cross B.L) t u := by
    by_cases hi : i.val < k
    · let j : Level k := ⟨i.val + 1, by omega⟩
      have hj : i.val + 1 = j.val := rfl
      have hne : i ≠ j := by intro h; rw [← h] at hj; omega
      rw [Fintype.prod_eq_single j, ite_eq_left hj, scanUpperNeighbor, dite_eq_left hi]
      · have hm : max i.val j.val = i.val + 1 := (max_eq_right (by omega)).trans hj.symm
        simpa only [f, hm, j] using scanBlockFactor_neighbor T order B w hne (Or.inl hj) t u
      · intro j' hj'
        exact ite_eq_right (fun he => hj' (Fin.ext (by omega)))
    · have hnot (j : Level k) : i.val + 1 ≠ j.val := by omega
      simp [hnot, scanUpperNeighbor, hi]
  change (∏ j, f j) = f i * scanExternal B.p (cross B.L) (scanLowerNeighbor T order B w i)
    (scanUpperNeighbor T order B w i) t u
  rw [scanExternal, ← hself, ← hprev, ← hnext, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp
  · by_cases hp : j.val + 1 = i.val
    · have hn : i.val + 1 ≠ j.val := by omega
      simp [h, hp, hn]
    · by_cases hn : i.val + 1 = j.val
      · simp [h, hp, hn]
      · simp [h, hp, hn, f, scanBlockFactor_far T order B w (Ne.symm h) hp hn t u]

theorem scanIdeal_eq_rate (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (i : Level k)
    (hi : 0 < i.val) (t : ℕ) (u : Bool) :
    scanIdeal T order B w t (i, u) = (scanLevelAt T order B w hp hp' i).rate t u := by
  rw [scanIdeal_eq_kind_product, Fintype.prod_prod_type, (scanLevelAt T order B w hp hp' i).rate_eq_unfactored]
  change kindMass B.s (i, u) * (∏ j, scanBlockFactor T order B w i j t u) = _
  rw [scanBlockFactor_prod, scanBlockFactor_self]
  simp only [kindMass, hi.ne', ↓reduceIte, scanLevelAt, mul_assoc]

/-- Level zero has only its plus-sign ideal rate. -/
def scanSeedRate (t : ℕ) : ℝ := scanIdeal T order B w t (0, true)

@[simp] theorem scanIdeal_seed_false (t : ℕ) : scanIdeal T order B w t (0, false) = 0 := by
  simp [scanIdeal, kindMass]

private theorem scanSeed_type_ne_false (hw : 0 < B.worldLaw.mass w) (v : Vertex n) :
    w.1 v ≠ (0, false) := by
  intro h
  have hz : kindMass B.s (w.1 v) = 0 := by simp [h, kindMass]
  rw [B.world_mass, Finset.prod_eq_zero (Finset.mem_univ v) hz, zero_mul, zero_mul] at hw
  exact (lt_irrefl _ hw)

theorem scanCounts_seed_false (hw : 0 < B.worldLaw.mass w) (t : ℕ) :
    scanCounts T order w 0 t false = 0 := by
  simp only [scanCounts, typeCount, typeSlice, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ => scanSeed_type_ne_false B w hw v

private theorem scanSeed_kernel_le {ν : Kind k} (hν : ν ≠ (0, false)) :
    kernel B.L B.θ B.h (0, true) ν ≤ within B.L k 0 + 2 * cross B.L := by
  by_cases hi : ν.1 = 0
  · have hu : ν.2 = true := by
      cases h : ν.2
      · exact (hν (Prod.ext hi h)).elim
      · rfl
    simp only [kernel, hi, hu, ↓reduceIte]
    linarith [B.scanCross_nonneg]
  · have hi' : (0 : Level k) ≠ ν.1 := Ne.symm hi
    simp only [kernel, hi', ↓reduceIte]
    split
    · have hγ := B.scanCoupling_le_one ν.1.val
      have hγ' := B.scanCoupling_nonneg ν.1.val
      have hsign : 1 - largestCoupling B.θ B.h k (max (0 : Level k).val ν.1.val) *
          (sign true * sign ν.2) ≤ 2 := by cases ν.2 <;> simp [sign] <;> linarith
      linarith [B.scanWithin_nonneg 0, mul_le_mul_of_nonneg_left hsign B.scanCross_nonneg]
    · linarith [B.scanWithin_nonneg 0, B.scanCross_nonneg]

theorem scanSeedRate_lower (hw : 0 < B.worldLaw.mass w) (t : ℕ) :
    levelMass B.s (0 : Level k) * (1 - B.p * (within B.L k 0 + 2 * cross B.L)) ^ t ≤
      scanSeedRate T order B w t := by
  let c := 1 - B.p * (within B.L k 0 + 2 * cross B.L)
  have hc : 0 ≤ c := sub_nonneg.mpr B.scanSeed_edgeRate_le_one
  have hc' : c ≤ 1 := sub_le_self _ (mul_nonneg B.p_nonneg (by
    linarith [B.scanWithin_nonneg 0, B.scanCross_nonneg]))
  let s := scanAcceptedPositions T order w t
  have hs : s.card ≤ t := by
    simpa using Finset.card_le_card (show s ⊆ Finset.range t from
      fun b hb => Finset.mem_range.mpr (scanAcceptedPositions_lt T order w hb))
  have hav (b : ℕ) (hb : b ∈ s) : c ≤ scanAvoid T order B w b (0, true) := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hb
    have htype : scanKindAt T order w (scanPosition (scanOrder T order w) v) ≠ (0, false) := by
      simpa [scanKindAt, scanPosition_lt] using scanSeed_type_ne_false B w hw v
    unfold c scanAvoid
    linarith [mul_le_mul_of_nonneg_left (scanSeed_kernel_le B htype) B.p_nonneg]
  unfold scanSeedRate scanIdeal
  simp only [kindMass, Fin.val_zero, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (levelMass_nonneg B.ratio_nonneg B.ratio_le_half _)
  change c ^ t ≤ ∏ b ∈ s, scanAvoid T order B w b (0, true)
  calc
    c ^ t ≤ c ^ s.card := pow_le_pow_of_le_one hc hc' hs
    _ = ∏ _b ∈ s, c := (Finset.prod_const c).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc) hav

theorem scanLevelAt_caps (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)
    (hc : B.HasIndependentSetCaps w.1 w.graph) (i : Level k) (t : ℕ) :
    (scanLevelAt T order B w hp hp' i).mass t ≤ 12 * B.L / within B.L k i ∧
      (scanLevelAt T order B w hp hp' i).minor t ≤ 10 * B.L := by
  have h := hc (scanAccepted T order w t) (greedyPrefix_indep w.graph (scanOrder T order w) t) i
  constructor
  · simpa only [scanLevelAt, ScanLevel.mass, ScanLevel.total, scanCounts, Nat.cast_add, add_comm] using h.1
  · rcases le_total (typeCount w.1 (scanAccepted T order w t) (i, false))
      (typeCount w.1 (scanAccepted T order w t) (i, true)) with hl | hl
    · have h' : B.p * (typeCount w.1 (scanAccepted T order w t) (i, false) : ℝ) ≤ 10 * B.L := by
        simpa only [min_eq_left hl] using h.2
      exact (min_le_right _ _).trans h'
    · have h' : B.p * (typeCount w.1 (scanAccepted T order w t) (i, true) : ℝ) ≤ 10 * B.L := by
        simpa only [min_eq_right hl] using h.2
      exact (min_le_left _ _).trans h'

theorem scanLevel_mass_cap (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)
    (hc : B.HasIndependentSetCaps w.1 w.graph) {i : ℕ} (hi : i < k) (t : ℕ) :
    (scanLevel T order B w hp hp' i).mass t ≤ 12 * B.L ^ 3 := by
  have h := (scanLevelAt_caps T order B w hp hp' hc (scanIndex k i) t).1
  have hi' : i ≠ k := hi.ne
  simpa only [within, scanIndex_val hi.le, hi', ↓reduceIte, div_inv_eq_mul, scanLevel, mul_assoc,
    ← pow_succ', show 2 + 1 = 3 by decide] using h

theorem scanLevel_minor_cap (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)
    (hc : B.HasIndependentSetCaps w.1 w.graph) (i t : ℕ) :
    (scanLevel T order B w hp hp' i).minor t ≤ 10 * B.L :=
  (scanLevelAt_caps T order B w hp hp' hc (scanIndex k i) t).2

theorem scanLevel_sum_mass (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) (t : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (scanLevel T order B w hp hp' i).mass t =
      B.p * (scanAccepted T order w t).card := by
  let I := scanAccepted T order w t
  have ih : (∑ ν : Kind k, typeCount w.1 I ν) = I.card := by
    have h := Finset.sum_fiberwise' I w.1 (fun _ => (1 : ℕ))
    simpa only [typeCount, typeSlice, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using h
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [scanLevel_val, ScanLevel.mass, ScanLevel.total, scanLevelAt, scanCounts,
    ← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, I] using ih

theorem scanLevel_sum_mass_end (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2) :
    ∑ i ∈ Finset.range (k + 1), (scanLevel T order B w hp hp' i).mass n =
      B.p * greedyCount w.graph (scanOrder T order w) := by
  rw [scanLevel_sum_mass, scanAccepted, greedyPrefix_end, greedyCount]

end World
end
end GreedyMIS
