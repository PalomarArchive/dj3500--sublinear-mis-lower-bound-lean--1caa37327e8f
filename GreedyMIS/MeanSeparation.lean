module

public import GreedyMIS.Separation
import Mathlib.Tactic

/-! Transfer chosen-order separation to the uniform mean greedy count. -/

@[expose] public section

open Filter Classical
open scoped BigOperators

namespace GreedyMIS

noncomputable section

variable {n k : ℕ}

private theorem order_card_ne_zero (n : ℕ) : (Fintype.card (Order n) : ℝ) ≠ 0 := by
  have : Nonempty (Order n) := ⟨Equiv.refl _⟩
  exact_mod_cast Fintype.card_ne_zero

private def uniformOrderLaw (n : ℕ) : FiniteLaw (Order n) where
  mass _ := (Fintype.card (Order n) : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_inv_cancel₀ (order_card_ne_zero n)]

private theorem uniformOrder_scaled_mean (G : Graph n) (out : Output n) (p : ℝ) :
    (uniformOrderLaw n).expect (fun π => p * (greedyCount G π : ℝ)) = p * meanTarget G out := by
  rw [FiniteLaw.expect_mul, meanTarget, FiniteLaw.expect]
  change p * (∑ π : Order n, (Fintype.card (Order n) : ℝ)⁻¹ * greedyCount G π) = _
  rw [← Finset.mul_sum]
  ring

private theorem expect_prob_swap {X Y : Type*} [Fintype X] [Fintype Y]
    (P : FiniteLaw X) (Q : FiniteLaw Y) (E : X → Y → Prop) :
    P.expect (fun x => Q.prob (E x)) = Q.expect (fun y => P.prob (fun x => E x y)) := by
  simp only [FiniteLaw.prob, FiniteLaw.expect]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem prob_large_bad_order_fraction (P : FiniteLaw (Graph n))
    (Good : Graph n → Order n → Prop) {ε y : ℝ} (hy : 0 < y)
    (h : ∀ π, P.prob (fun G => ¬ (Promised G ∧ Good G π)) ≤ ε) :
    P.prob (fun G => ¬ (Promised G ∧
      (uniformOrderLaw n).prob (fun π => ¬ Good G π) ≤ y)) ≤ ε + ε / y := by
  let F (G : Graph n) := (uniformOrderLaw n).prob (fun π => ¬ Good G π)
  have hmean : P.expect F ≤ ε := by
    change P.expect (fun G => (uniformOrderLaw n).prob (fun π => ¬ Good G π)) ≤ ε
    rw [expect_prob_swap]
    exact ((uniformOrderLaw n).expect_mono (g := fun _ => ε) (fun π =>
      (P.prob_mono (fun _ hf hg => hf hg.2)).trans (h π))).trans_eq
      ((uniformOrderLaw n).expect_const ε)
  have htail : P.prob (fun G => y < F G) ≤ ε / y := by
    refine (P.prob_mono (F := fun G => y ≤ F G) (fun _ h => h.le)).trans
      ((le_div_iff₀ hy).mpr ?_)
    rw [mul_comm]
    exact (P.expect_ge_mul_prob (v := y)
      (fun G => (uniformOrderLaw n).prob_nonneg (fun π => ¬ Good G π))).trans hmean
  have hp : P.prob (fun G => ¬ Promised G) ≤ ε :=
    (P.prob_mono (fun _ hbad hg => hbad hg.1)).trans (h (Equiv.refl _))
  calc
    _ = P.prob (fun G => ¬ Promised G ∨ y < F G) :=
      P.prob_congr (fun G => by
        change ¬ (Promised G ∧ F G ≤ y) ↔ ¬ Promised G ∨ y < F G
        by_cases hg : Promised G <;> simp [hg])
    _ ≤ _ := (P.prob_or_le _ _).trans (add_le_add hp htail)

private theorem scaled_mean_upper (G : Graph n) (out : Output n) {p M y : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M)
    (h : (uniformOrderLaw n).prob (fun π => ¬ p * (greedyCount G π : ℝ) ≤ M) ≤ y) :
    p * meanTarget G out ≤ M + p * (n : ℝ) * y := by
  rw [← uniformOrder_scaled_mean]
  let U := uniformOrderLaw n
  let E (π : Order n) := ¬ p * (greedyCount G π : ℝ) ≤ M
  have hbound (π : Order n) :
      p * (greedyCount G π : ℝ) ≤ M + p * (n : ℝ) * (if E π then 1 else 0) := by
    by_cases hπ : E π
    · rw [ite_eq_left hπ, mul_one]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast greedyCount_le G π) hp).trans
        (le_add_of_nonneg_left hM)
    · have hπ' : p * (greedyCount G π : ℝ) ≤ M := not_not.mp hπ
      simpa only [ite_eq_right hπ, mul_zero, add_zero] using hπ'
  calc
    _ ≤ U.expect (fun π => M + p * (n : ℝ) * (if E π then 1 else 0)) := U.expect_mono hbound
    _ = M + p * (n : ℝ) * U.prob E := by
      rw [U.expect_add (fun _ => M), U.expect_const, U.expect_mul, FiniteLaw.prob]
      apply congrArg (fun r : ℝ => M + p * (n : ℝ) * r)
      apply congrArg U.expect
      funext π
      exact congrArg (fun d : Decidable (E π) => @ite ℝ (E π) d 1 0) (Subsingleton.elim _ _)
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show U.prob E ≤ y from h) (mul_nonneg hp (Nat.cast_nonneg _)))

private theorem scaled_mean_lower (G : Graph n) (out : Output n) {p M y : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M)
    (h : (uniformOrderLaw n).prob (fun π => ¬ M ≤ p * (greedyCount G π : ℝ)) ≤ y) :
    M * (1 - y) ≤ p * meanTarget G out := by
  rw [← uniformOrder_scaled_mean]
  rw [FiniteLaw.prob_not] at h
  have hgood : 1 - y ≤ (uniformOrderLaw n).prob (fun π => M ≤ p * (greedyCount G π : ℝ)) := by
    linarith
  exact (mul_le_mul_of_nonneg_left hgood hM).trans
    ((uniformOrderLaw n).expect_ge_mul_prob (fun π => mul_nonneg hp (Nat.cast_nonneg (greedyCount G π))))

/-- The mean is independent of the reported order. Both guarantees include
the graph promise, and use the same laws as chosen-order separation. -/
structure PaperMeanSeparation (S : ValidScales n k) (ε : ℝ) : Prop where
  null_failure : (nullGraphLaw S).prob (fun G => ¬ (Promised G ∧
    hitRate n * meanTarget G (fallback n) ≤ 78 * (k : ℝ) * Real.log n ^ 3)) ≤ ε
  alt_failure : (altGraphLaw S).prob (fun G => ¬ (Promised G ∧
    Real.log n ^ 5 / 2 ≤ hitRate n * meanTarget G (fallback n))) ≤ ε

theorem paperMeanSeparation_of_chosenOrder (S : ValidScales n k) (hn : 4 ≤ n)
    (H : PaperChosenOrderSeparation S (4 * (n : ℝ) ^ (-16 : ℝ))) :
    PaperMeanSeparation S ((n : ℝ) ^ (-12 : ℝ)) := by
  let y := ((n : ℝ) ^ 2)⁻¹
  let ε := 4 * (n : ℝ) ^ (-16 : ℝ)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hs : (8 : ℝ) ≤ (n : ℝ) ^ 2 :=
    (by norm_num : (8 : ℝ) ≤ 4 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hnR _)
  have hy : 0 < y := inv_pos.mpr (pow_pos hnp _)
  have hy' : y ≤ 1 / 2 := by
    change ((n : ℝ) ^ 2)⁻¹ ≤ 1 / 2
    rw [inv_eq_one_div, div_le_div_iff_of_pos_left zero_lt_one (pow_pos hnp _) (by norm_num)]
    linarith
  have hbudget : ε + ε / y ≤ (n : ℝ) ^ (-12 : ℝ) := by
    calc
      _ = (4 + 4 * (n : ℝ) ^ 2) * (n : ℝ) ^ (-16 : ℝ) := by
        dsimp [ε, y]
        rw [div_inv_eq_mul]
        ring
      _ ≤ (n : ℝ) ^ (4 : ℕ) * (n : ℝ) ^ (-16 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hnp.le _)
        calc
          _ ≤ 8 * (n : ℝ) ^ 2 := by linarith
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hnp]; norm_num
  have hpy : hitRate n * (n : ℝ) * y ≤ 1 := by
    have hn' : (n : ℝ) * y ≤ 1 := by
      change (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one₀ (pow_pos hnp _)]
      exact le_self_pow₀ (by linarith) (by decide)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) S.hit_le_one).trans hn'
  have hL : 1 ≤ Real.log n := by linarith [S.log_ge_two]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from le_trans (by decide) S.levels.1)
  have hkL : (1 : ℝ) ≤ (k : ℝ) * Real.log n ^ 3 := by
    simpa using mul_le_mul hk (one_le_pow₀ hL (n := 3)) (by norm_num) (by linarith)
  let M := 77 * (k : ℝ) * Real.log n ^ 3
  let N := Real.log n ^ 5
  constructor
  · let Gd (G : Graph n) (π : Order n) := hitRate n * (greedyCount G π : ℝ) ≤ M
    have hπ (π : Order n) : (nullGraphLaw S).prob (fun G => ¬ (Promised G ∧ Gd G π)) ≤ ε :=
      H.null_failure (.stop ⟨π, 0⟩) (Nat.zero_le _)
    refine ((nullGraphLaw S).prob_mono
      (F := fun G => ¬ (Promised G ∧ (uniformOrderLaw n).prob (fun π => ¬ Gd G π) ≤ y))
      (fun G hbad hg => ?_)).trans ((prob_large_bad_order_fraction _ Gd hy hπ).trans hbudget)
    apply hbad
    refine ⟨hg.1, ?_⟩
    have h := scaled_mean_upper G (fallback n) S.hit_pos.le (by positivity : 0 ≤ M) hg.2
    dsimp [M] at h
    linarith
  · let Gd (G : Graph n) (π : Order n) := N ≤ hitRate n * (greedyCount G π : ℝ)
    have hπ (π : Order n) : (altGraphLaw S).prob (fun G => ¬ (Promised G ∧ Gd G π)) ≤ ε :=
      H.alt_failure (.stop ⟨π, 0⟩) (Nat.zero_le _)
    refine ((altGraphLaw S).prob_mono
      (F := fun G => ¬ (Promised G ∧ (uniformOrderLaw n).prob (fun π => ¬ Gd G π) ≤ y))
      (fun G hbad hg => ?_)).trans ((prob_large_bad_order_fraction _ Gd hy hπ).trans hbudget)
    apply hbad
    refine ⟨hg.1, ?_⟩
    have h := scaled_mean_lower G (fallback n) S.hit_pos.le (by positivity : 0 ≤ N) hg.2
    exact (show N / 2 ≤ N * (1 - y) by
      linarith [mul_le_mul_of_nonneg_left hy' (show 0 ≤ N by positivity)]).trans h

theorem eventually_paper_mean_separation :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k), PaperMeanSeparation S ((n : ℝ) ^ (-12 : ℝ)) := by
  filter_upwards [eventually_paper_chosen_order_separation_strong, eventually_ge_atTop (4 : ℕ)]
    with n H hn k S
  exact paperMeanSeparation_of_chosenOrder S hn (H k S)

/-- The same threshold as for the chosen order, now testing the uniform mean. -/
def paperMeanTestingPair (S : ValidScales n k) {A ε η : ℝ} (H : PaperMeanSeparation S ε)
    (hA : 0 ≤ A) (hcut : A * (78 * (k : ℝ) * Real.log n ^ 3) ≤ Real.log n ^ 4)
    (hL : 2 < Real.log n)
    (hinfo : ∀ T : Tree n Bool, T.depth ≤ queryBudget n k →
      |(altGraphLaw S).prob (fun G => T.eval G = true) -
        (nullGraphLaw S).prob (fun G => T.eval G = true)| ≤ η) :
    TestingPair n (queryBudget n k) meanTarget A ε η where
  nullLaw := nullGraphLaw S
  altLaw := altGraphLaw S
  cut := Real.log n ^ 4 / hitRate n
  null_small T _ := by
    have h := H.null_failure
    rw [FiniteLaw.prob_not] at h
    refine (show 1 - ε ≤ _ by linarith [h]).trans ((nullGraphLaw S).prob_mono (fun G hG => ?_))
    refine ⟨hG.1, (le_div_iff₀ S.hit_pos).mpr ?_⟩
    calc
      A * meanTarget G (T.eval G) * hitRate n = A * (hitRate n * meanTarget G (fallback n)) := by
        change A * meanTarget G (fallback n) * hitRate n = _
        ring
      _ ≤ A * (78 * (k : ℝ) * Real.log n ^ 3) := mul_le_mul_of_nonneg_left hG.2 hA
      _ ≤ _ := hcut
  alt_large T _ := by
    have h := H.alt_failure
    rw [FiniteLaw.prob_not] at h
    refine (show 1 - ε ≤ _ by linarith [h]).trans ((altGraphLaw S).prob_mono (fun G hG => ?_))
    refine ⟨hG.1, (div_lt_iff₀ S.hit_pos).mpr ?_⟩
    have hp : 0 < Real.log n ^ 4 := pow_pos (by linarith) _
    have hlog : Real.log n ^ 4 < Real.log n ^ 5 / 2 := by
      rw [pow_succ (Real.log n) 4]
      linarith [mul_lt_mul_of_pos_left hL hp]
    rw [mul_comm]
    exact hlog.trans_le hG.2
  indistinguishable := hinfo

theorem eventually_paper_mean_thresholds {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ k (S : ValidScales n k),
      PaperMeanSeparation S ((n : ℝ) ^ (-12 : ℝ)) ∧ 2 < Real.log n ∧
        A * (78 * (k : ℝ) * Real.log n ^ 3) ≤ Real.log n ^ 4 := by
  have hA' : 0 ≤ (78 / 77 : ℝ) * A := by positivity
  filter_upwards [eventually_paper_mean_separation, eventually_paperScan_count_cut hA',
    tendsto_log_of_vertices.eventually_ge_atTop 3] with n H hcut hlog k S
  refine ⟨H k S, by linarith, ?_⟩
  convert hcut k S.levels using 1
  ring

end
end GreedyMIS
