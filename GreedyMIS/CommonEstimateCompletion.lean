module

public import GreedyMIS.CommonEstimateMoments

/-! Completing the one-type scan to an MIS and concentrating the block size. -/

@[expose] public section

namespace GreedyMIS

open Classical Concentration
open scoped BigOperators

noncomputable section

variable {n k : ℕ}

def commonTerminalKind (k : ℕ) : Kind k := (Fin.last k, true)

private theorem commonSeed_indep (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    G.simple.IsIndepSet (commonPrefixSet types τ G n : Set (Vertex n)) := by
  have h := greedyPrefix_indep (commonRestriction types τ G) (Equiv.refl _) n
  intro u hu v hv hne ha
  exact h ((mem_typeSlice _ _ _ _).mp hu).1 ((mem_typeSlice _ _ _ _).mp hv).1 hne
    ((commonRestriction_adj _ _ _ _ _).mpr
      ⟨commonPrefixSet_type types τ G hu, commonPrefixSet_type types τ G hv, ha⟩)

private theorem commonSeed_dominates (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n)
    {v : Vertex n} (hv : types v = τ) : v ∈ commonPrefixSet types τ G n ∨
      ∃ u ∈ commonPrefixSet types τ G n, G.simple.Adj u v := by
  let R := commonRestriction types τ G
  rcases (greedySet_isMIS R (Equiv.refl _)).dominates v with h | ⟨u, hu, ha⟩
  · exact Or.inl ((mem_typeSlice _ _ _ _).mpr ⟨by simpa only [greedyPrefix_end] using h, hv⟩)
  · have hh := (commonRestriction_adj types τ G u v).mp ha
    exact Or.inr ⟨u, (mem_typeSlice _ _ _ _).mpr ⟨by simpa only [greedyPrefix_end] using hu, hh.1⟩, hh.2.2⟩

/-- Continue the hidden-type scan with all remaining vertices. Starting the
second scan on the full label list is harmless, since the seed dominates its type. -/
def commonCompletion (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) : Finset (Vertex n) :=
  scanFrom G (commonPrefixSet types τ G n) (List.ofFn id)

theorem commonCompletion_seed_subset (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    commonPrefixSet types τ G n ⊆ commonCompletion types τ G :=
  (scanFrom_properties G _ _ (commonSeed_indep types τ G)).1

theorem commonCompletion_isMIS (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    IsMIS G (commonCompletion types τ G) := by
  obtain ⟨_, hInd, hDom⟩ := scanFrom_properties G (List.ofFn id) _ (commonSeed_indep types τ G)
  refine ⟨hInd, ?_⟩
  intro U hU hsub v hv
  rcases hDom v (List.mem_ofFn.mpr ⟨v, rfl⟩) with h | ⟨u, hu, ha⟩
  · exact h
  · exact (hU (hsub hu) hv ha.ne ha).elim

theorem commonCompletion_typeCount (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    typeCount types (commonCompletion types τ G) τ = commonPrefixCount types τ G n := by
  unfold typeCount commonPrefixCount
  congr 1
  ext v
  rw [mem_typeSlice]
  refine ⟨fun ⟨hv, hvτ⟩ => ?_, fun hv =>
    ⟨commonCompletion_seed_subset types τ G hv, commonPrefixSet_type types τ G hv⟩⟩
  rcases commonSeed_dominates types τ G hvτ with h | ⟨u, hu, ha⟩
  · exact h
  · exact ((commonCompletion_isMIS types τ G).1 (commonCompletion_seed_subset types τ G hu) hv ha.ne ha).elim

private theorem common_count_sum (types : Vertex n → Kind k) (I : Finset (Vertex n)) :
    (I.card : ℝ) = ∑ i : Level k, ((typeCount types I (i, false) : ℝ) + typeCount types I (i, true)) := by
  have h := Finset.sum_fiberwise' I types (fun _ => (1 : ℝ))
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_const, nsmul_eq_mul, mul_one,
    add_comm, typeCount, typeSlice] using h.symm

namespace BlockParameters

variable (B : BlockParameters k)

theorem commonCompletion_card_le (types : Vertex n → Kind k) (G : Graph n)
    (hc : B.HasIndependentSetCaps types G)
    (hlarge : 10 * B.L < B.p * commonPrefixCount types (commonTerminalKind k) G n) :
    B.p * (commonCompletion types (commonTerminalKind k) G).card ≤
      B.p * commonPrefixCount types (commonTerminalKind k) G n + 10 * B.L + 12 * (k : ℝ) * B.L ^ 3 := by
  let τ := commonTerminalKind k
  let I := commonCompletion types τ G
  have hI := (commonCompletion_isMIS types τ G).1
  have hτ : typeCount types I (Fin.last k, true) = commonPrefixCount types τ G n :=
    commonCompletion_typeCount types τ G
  have hmin := (hc I hI (Fin.last k)).2
  have hlt : typeCount types I (Fin.last k, false) < typeCount types I (Fin.last k, true) := by
    by_contra! h
    rw [min_eq_right h, hτ] at hmin
    exact (not_le_of_gt hlarge) hmin
  have hminor : B.p * (typeCount types I (Fin.last k, false) : ℝ) ≤ 10 * B.L := by
    simpa only [min_eq_left hlt.le] using hmin
  have hearlier (i : Fin k) : B.p *
      ((typeCount types I (i.castSucc, false) : ℝ) + typeCount types I (i.castSucc, true)) ≤
        12 * B.L ^ 3 := by
    have h := (hc I hI i.castSucc).1
    simpa only [within, Fin.val_castSucc, ne_of_lt i.isLt, ↓reduceIte, div_inv_eq_mul, mul_assoc,
      ← pow_succ', show 2 + 1 = 3 by decide] using h
  have hs : (∑ i : Fin k, B.p *
      ((typeCount types I (i.castSucc, false) : ℝ) + typeCount types I (i.castSucc, true))) ≤
      12 * (k : ℝ) * B.L ^ 3 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hearlier i)
    refine h.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  change B.p * I.card ≤ _
  rw [common_count_sum types I, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum, mul_add, hτ]
  linarith

theorem commonCompletion_card_ge (types : Vertex n → Kind k) (τ : Kind k) (G : Graph n) :
    commonPrefixCount types τ G n ≤ (commonCompletion types τ G).card :=
  Finset.card_le_card (commonCompletion_seed_subset types τ G)

private theorem commonTypeSize_mgf (τ : Kind k) (x : ℝ) :
    (B.typeAssignmentLaw (n := n)).expect (fun types => Real.exp (x * commonTypeSize types τ)) =
      (1 + kindMass B.s τ * (Real.exp x - 1)) ^ n := by
  let f (z : Kind k) : ℝ := if z = τ then Real.exp x else 1
  let Q := kindLaw k B.ratio_nonneg B.ratio_le_half
  let P := B.typeAssignmentLaw (n := n)
  have hprod (types : Vertex n → Kind k) :
      Real.exp (x * commonTypeSize types τ) = ∏ v, f (types v) := by
    rw [mul_comm, Real.exp_nat_mul]
    simp only [f, ← Finset.prod_filter, Finset.prod_const, commonTypeSize, typeCount, typeSlice]
  have hsingle : Q.expect f = 1 + kindMass B.s τ * (Real.exp x - 1) := by
    have he : f = fun z => 1 + if z = τ then Real.exp x - 1 else 0 := by
      funext z
      by_cases h : z = τ <;> simp [f, h]
    have hre : Q.expect (fun z => if z = τ then Real.exp x - 1 else 0) =
        (Real.exp x - 1) * Q.prob (· = τ) := by
      rw [FiniteLaw.prob, ← FiniteLaw.expect_mul]
      apply congrArg Q.expect
      funext z
      by_cases h : z = τ <;> simp [h]
    rw [he, Q.expect_add (fun _ => 1), Q.expect_const, hre, Q.prob_singleton]
    change 1 + (Real.exp x - 1) * kindMass B.s τ = _
    ring
  change P.expect _ = _
  simp_rw [hprod]
  change (FiniteLaw.pi (fun _ : Vertex n => Q)).expect (fun types => ∏ v, f (types v)) = _
  rw [FiniteLaw.expect_pi_prod]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem commonTypeSize_mgf_le (τ : Kind k) (x : ℝ) :
    (B.typeAssignmentLaw (n := n)).expect (fun types => Real.exp (x * commonTypeSize types τ)) ≤
      Real.exp ((n : ℝ) * kindMass B.s τ * (Real.exp x - 1)) := by
  let Q := kindLaw k B.ratio_nonneg B.ratio_le_half
  have hμ : 0 ≤ kindMass B.s τ := Q.nonneg τ
  have hμ' : kindMass B.s τ ≤ 1 := by
    have h := Q.prob_le_one (· = τ)
    rwa [Q.prob_singleton] at h
  have hbase : 0 ≤ 1 + kindMass B.s τ * (Real.exp x - 1) := by
    linarith [mul_nonneg hμ (Real.exp_pos x).le]
  rw [B.commonTypeSize_mgf τ x]
  calc
    _ ≤ Real.exp (kindMass B.s τ * (Real.exp x - 1)) ^ n := by
      have h := Real.add_one_le_exp (kindMass B.s τ * (Real.exp x - 1))
      exact pow_le_pow_left₀ hbase (by linarith) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_assoc]

/-- A factor-two block-size estimate suffices for the logarithmic waiting-time scale. -/
theorem commonTypeSize_failure (τ : Kind k) :
    let μ := (n : ℝ) * kindMass B.s τ
    (B.typeAssignmentLaw (n := n)).prob (fun types =>
      ¬ (μ / 2 ≤ commonTypeSize types τ ∧ (commonTypeSize types τ : ℝ) ≤ 2 * μ)) ≤
        2 * Real.exp (-μ / 10) := by
  let P := B.typeAssignmentLaw (n := n)
  let μ := (n : ℝ) * kindMass B.s τ
  let X (types : Vertex n → Kind k) : ℝ := commonTypeSize types τ
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _)
    ((kindLaw k B.ratio_nonneg B.ratio_le_half).nonneg τ)
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogLo : (5 / 8 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogHi : Real.log 2 ≤ (4 / 5 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hUp : P.prob (fun types => 2 * μ ≤ X types) ≤ Real.exp (-μ / 10) := by
    refine (exp_tail_le P.nonneg X hlog0 (2 * μ)).trans ?_
    have he : P.expect (fun types => Real.exp (Real.log 2 * X types)) ≤ Real.exp μ := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) - 1 = 1 by norm_num,
        mul_one] using B.commonTypeSize_mgf_le τ (Real.log 2)
    refine (div_le_div_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hlogLo hμ]
  have hLo : P.prob (fun types => -μ / 2 ≤ -X types) ≤ Real.exp (-μ / 10) := by
    refine (exp_tail_le P.nonneg (fun types => -X types) hlog0 (-μ / 2)).trans ?_
    have he : P.expect (fun types => Real.exp (Real.log 2 * -X types)) ≤ Real.exp (-(μ / 2)) := by
      simpa only [mul_neg, neg_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ)⁻¹ - 1 = -(1 / 2) by norm_num, mul_one_div] using
        B.commonTypeSize_mgf_le τ (-Real.log 2)
    refine (div_le_div_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hlogHi hμ]
  change P.prob (fun types => ¬ (μ / 2 ≤ X types ∧ X types ≤ 2 * μ)) ≤ _
  refine (P.prob_mono (F := fun types => (-μ / 2 ≤ -X types) ∨ (2 * μ ≤ X types))
    (fun types ht => ?_)).trans ((P.prob_or_le _ _).trans ?_)
  · by_cases h : μ / 2 ≤ X types
    · exact Or.inr (le_of_not_ge (fun h' => ht ⟨h, h'⟩))
    · exact Or.inl (by linarith [lt_of_not_ge h])
  · linarith

end BlockParameters
end
end GreedyMIS
