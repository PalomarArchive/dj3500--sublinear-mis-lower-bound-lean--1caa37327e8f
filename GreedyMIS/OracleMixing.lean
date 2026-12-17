module

public import GreedyMIS.OracleAccounting
import Mathlib.Tactic

/-! Mixing the conditional oracle experiments over the parameter-independent
level assignment. A single bound on the averaged information suffices. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace FiniteLaw

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

theorem sum_expect_by_class (P : FiniteLaw Ω) (tag : Ω → ι) (f : ι → Ω → ℝ) :
    (∑ i, P.expect (fun ω => if tag ω = i then f i ω else 0)) = P.expect (fun ω => f (tag ω) ω) := by
  simp only [expect]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [mul_ite, mul_zero, eq_comm (a := tag ω), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem average_test_sub_le_of_information {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (levels : FiniteLaw ι) (P : ∀ i, ℝ → FiniteLaw (Y i))
    (s : ∀ i, ℝ → Y i → ℝ) (E : ∀ i, Y i → Prop)
    {H I : ℝ} (hH : 0 ≤ H) (hS : ∀ t ∈ Set.Icc 0 H, ∀ i, HasScore (P i) t (s i t))
    (hI : ∀ t ∈ Set.Icc 0 H, levels.expect (fun i => (P i t).information (s i t)) ≤ I) :
    |levels.expect (fun i => (P i H).prob (E i)) -
      levels.expect (fun i => (P i 0).prob (E i))| ≤ Real.sqrt I / 2 * H := by
  let d := fun t i => (P i t).expect (fun a =>
    s i t a * @ite ℝ (E i a) (Classical.propDecidable _) 1 0)
  let Q := fun t => levels.expect (fun i => (P i t).prob (E i))
  have hd : ∀ t ∈ Set.Icc 0 H, HasDerivWithinAt Q (levels.expect (d t)) (Set.Icc 0 H) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    exact HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) (fun i _ =>
      ((hS t ht i).prob_derivative (E i)).const_mul (levels.mass i))
  have hb : ∀ t ∈ Set.Ico 0 H, ‖levels.expect (d t)‖ ≤ Real.sqrt I / 2 := by
    intro t ht
    have ht' : t ∈ Set.Icc 0 H := ⟨ht.1, ht.2.le⟩
    let b := fun i => (P i t).information (s i t)
    have hb0 (i : ι) : 0 ≤ b i := Finset.sum_nonneg fun a _ => mul_nonneg ((P i t).nonneg a) (sq_nonneg _)
    have hmean := levels.abs_expect_signed_score_le (fun i => Real.sqrt (b i)) (fun _ => 1)
      (fun _ => by norm_num)
    have hmean' : levels.expect (fun i => Real.sqrt (b i)) ≤ Real.sqrt (levels.expect b) := by
      apply (le_abs_self _).trans
      simpa only [mul_one, information, Real.sq_sqrt (hb0 _)] using hmean
    rw [Real.norm_eq_abs]
    calc
      _ ≤ levels.expect (fun i => |d t i|) := by
        simpa only [expect, abs_mul, abs_of_nonneg (levels.nonneg _)] using
          Finset.abs_sum_le_sum_abs (fun i => levels.mass i * d t i) Finset.univ
      _ ≤ levels.expect (fun i => Real.sqrt (b i) / 2) := levels.expect_mono fun i =>
        (P i t).abs_event_score_le (s i t) ((hS t ht' i).expect_zero) (E i)
      _ = levels.expect (fun i => Real.sqrt (b i)) / 2 := by
        simp [expect, div_eq_mul_inv, mul_assoc, Finset.sum_mul]
      _ ≤ _ := div_le_div_of_nonneg_right
        (hmean'.trans (Real.sqrt_le_sqrt (hI t ht'))) (by norm_num)
  simpa only [Q, Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb H ⟨hH, le_rfl⟩

end FiniteLaw

namespace Script

variable {Ω ι Label α : Type*} [Fintype Ω] [Fintype ι]

theorem averageClass_test (S : ι → Script Ω Label α) (P : ℝ → FiniteLaw Ω)
    (score : Label → (Ω → Prop) → (Ω → Bool) → ℝ → Bool → ℝ) (t : ℝ)
    (tag : Ω → ι) (E : α → Prop) :
    ((P t).map tag).expect (fun i =>
      let R := (S i).experiment P score (fun ω => tag ω = i)
      (R.leafLaw t).prob (E ∘ R.output)) =
      (P t).prob (fun ω => E ((S (tag ω)).run ω)) := by
  unfold FiniteLaw.expect
  simp only [FiniteLaw.mass_map_eq_prob]
  calc
    _ = ∑ i, (P t).expect (fun ω => if tag ω = i then
            @ite ℝ (E ((S i).run ω)) (Classical.propDecidable _) 1 0 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (S i).expect_experiment P score t (fun ω => tag ω = i)
        (fun a => @ite ℝ (E a) (Classical.propDecidable _) 1 0)
    _ = _ := (P t).sum_expect_by_class tag (fun i ω =>
      @ite ℝ (E ((S i).run ω)) (Classical.propDecidable _) 1 0)

theorem averageClass_reward (S : ι → Script Ω Label α) (P : FiniteLaw Ω)
    (r : ι → Reward Ω Label) (tag : Ω → ι) :
    (P.map tag).expect (fun i => (S i).expectedReward P (r i) (fun ω => tag ω = i)) =
      P.expect (fun ω => (S (tag ω)).rewardRun (r (tag ω)) (fun z => tag z = tag ω) ω) := by
  unfold FiniteLaw.expect
  simp only [FiniteLaw.mass_map_eq_prob]
  calc
    _ = ∑ i, P.expect (fun ω => if tag ω = i then
          (S i).rewardRun (r i) (fun z => tag z = i) ω else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (S i).expectedReward_eq P (r i) _
    _ = _ := P.sum_expect_by_class tag (fun i ω => (S i).rewardRun (r i) (fun z => tag z = i) ω)

end Script
end
end GreedyMIS
