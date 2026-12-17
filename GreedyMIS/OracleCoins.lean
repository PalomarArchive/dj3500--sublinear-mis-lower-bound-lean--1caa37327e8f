module

public import GreedyMIS.Channel
public import GreedyMIS.ConcentrationGraph
import Mathlib.Tactic

/-! Pre-sampled observations for the enhanced adjacency oracle. Forgetting the
extra noisy products gives exactly the original two-stage world law. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace FiniteLaw

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem eq_of_mass_eq {P Q : FiniteLaw α} (h : ∀ a, P.mass a = Q.mass a) : P = Q := by
  cases P
  cases Q
  cases funext h
  rfl

def point (a : α) : FiniteLaw α :=
  ⟨fun b => if b = a then 1 else 0, fun _ => by split <;> norm_num, by simp⟩

theorem mass_map_eq_prob (P : FiniteLaw α) (f : α → β) (b : β) :
    (P.map f).mass b = P.prob (fun a => f a = b) := by
  simp only [map, prob, expect, mul_ite, mul_one, mul_zero]

@[simp] theorem expect_point (a : α) (f : α → ℝ) : (point a).expect f = f a := by
  simp [expect, point, ite_mul]

theorem map_comp (P : FiniteLaw α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply eq_of_mass_eq
  intro c
  simp only [mass_map_eq_prob, prob_map, Function.comp_apply]
  rfl

theorem eq_bool_of_true_mass_eq {P Q : FiniteLaw Bool} (h : P.mass true = Q.mass true) : P = Q := by
  have hp := P.total
  have hq := Q.total
  rw [Fintype.sum_bool] at hp hq
  apply eq_of_mass_eq
  intro b
  cases b
  · linarith
  · exact h

theorem map_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (P : ∀ i, FiniteLaw (X i)) (f : ∀ i, X i → Y i) :
    (pi P).map (fun x i => f i (x i)) = pi (fun i => (P i).map (f i)) := by
  apply eq_of_mass_eq
  intro y
  rw [mass_map_eq_prob]
  have he : ∀ x : (i : ι) → X i,
      (fun i => f i (x i)) = y ↔ ∀ i ∈ (Finset.univ : Finset ι), f i (x i) = y i := by
    intro x
    simp [funext_iff]
  rw [prob_congr _ he, prob_pi_all_coords _ _ (fun i x => f i x = y i)]
  simp only [pi, mass_map_eq_prob]

theorem joint_map_right {κ : Type*} [Fintype κ] (P : FiniteLaw α) (Q : α → FiniteLaw β)
    (f : β → κ) :
    (P.joint Q).map (fun ab => (ab.1, f ab.2)) = P.joint (fun a => (Q a).map f) := by
  apply eq_of_mass_eq
  rintro ⟨a, c⟩
  rw [mass_map_eq_prob]
  have h : ∀ ab : α × β, (ab.1, f ab.2) = (a, c) ↔ ab.1 = a ∧ f ab.2 = c := by simp
  rw [prob_congr _ h, prob_joint_and P Q (· = a) (fun _ b => f b = c)]
  simp only [expect, joint, mass_map_eq_prob, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

end FiniteLaw

namespace Query

abbrev left {n : ℕ} (e : Query n) : Vertex n := e.val.out.1
abbrev right {n : ℕ} (e : Query n) : Vertex n := e.val.out.2

theorem left_ne_right {n : ℕ} (e : Query n) : e.left ≠ e.right := by
  intro h
  have hd := Sym2.mk_isDiag_iff.mpr h
  exact e.property (Sym2.mk_fst_out_snd_out e.val ▸ hd)

theorem pair_left_right {n : ℕ} (e : Query n) : pair e.left e.right e.left_ne_right = e :=
  Subtype.ext (Sym2.mk_fst_out_snd_out e.val)

end Query

/-- Boolean sign multiplication, with `true` representing +1. -/
def signMul (u v : Bool) : Bool := u == v

@[simp] theorem sign_signMul (u v : Bool) : sign (signMul u v) = sign u * sign v := by
  cases u <;> cases v <;> norm_num [sign, signMul]

@[simp] theorem signMul_cancel_right (u v : Bool) : signMul (signMul u v) v = u := by
  cases u <;> cases v <;> rfl

@[simp] theorem signMul_true (u : Bool) : signMul u true = u := by cases u <;> rfl

theorem signMul_comm (u v : Bool) : signMul u v = signMul v u := by
  cases u <;> cases v <;> rfl

theorem signMul_assoc (u v w : Bool) : signMul (signMul u v) w = signMul u (signMul v w) := by
  cases u <;> cases v <;> cases w <;> rfl

def adjacentLevels {k : ℕ} (i j : Level k) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

def positiveNeighbor {k : ℕ} (i j : Level k) : Prop :=
  0 < i.val ∧ 0 < j.val ∧ adjacentLevels i j

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

theorem twice_cross_le_one : 2 * cross B.L ≤ 1 := by
  have hp : 0 < B.L ^ 4 := pow_pos (by linarith [B.log_ge_two]) _
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) B.log_ge_two 4
  unfold cross
  rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
  norm_num at h4
  linarith

def coupling (i j : Level k) : ℝ := largestCoupling B.θ B.h k (max i.val j.val)

theorem coupling_mem_Icc (i j : Level k) : B.coupling i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coupling largestCoupling
  split
  · exact ⟨B.h_nonneg, B.h_le_one⟩
  · exact ⟨B.theta_nonneg, B.theta_le_one⟩

def edgeObservation (types : Vertex n → Kind k) (e : Query n) : FiniteLaw (Bool × Bool) :=
  let τ := types e.left
  let ν := types e.right
  if positiveNeighbor τ.1 ν.1 then
    (productLaw (B.coupling τ.1 ν.1)
      (by rw [abs_of_nonneg (B.coupling_mem_Icc τ.1 ν.1).1]; exact (B.coupling_mem_Icc τ.1 ν.1).2)
      τ.2 ν.2).joint (retentionAfterProduct (cross B.L) (by unfold cross; positivity) B.twice_cross_le_one)
  else
    (FiniteLaw.point (signMul τ.2 ν.2)).joint (fun _ => B.retentionLaw types e)

theorem edgeObservation_retention (types : Vertex n → Kind k) (e : Query n) :
    (B.edgeObservation types e).map Prod.snd = B.retentionLaw types e := by
  apply FiniteLaw.eq_bool_of_true_mass_eq
  rw [FiniteLaw.mass_map_eq_prob, edgeObservation]
  split
  · rename_i h
    rw [noisy_product_then_retention]
    have hne : (types e.left).1 ≠ (types e.right).1 := by
      intro he
      rcases h.2.2 with he' | he' <;> rw [he] at he' <;> omega
    have hK : pairKernel B.L B.θ B.h types e = kernel B.L B.θ B.h (types e.left) (types e.right) :=
      (congrArg _ e.pair_left_right.symm).trans (pairKernel_pair _ _ _ _ _ _ _)
    change cross B.L * (1 - B.coupling _ _ * _) = pairKernel B.L B.θ B.h types e
    rw [hK, kernel, ite_eq_right hne, ite_eq_left (show
      (types e.left).1.val + 1 = (types e.right).1.val ∨
        (types e.right).1.val + 1 = (types e.left).1.val from h.2.2)]
    rfl
  · simp [FiniteLaw.prob_joint, FiniteLaw.prob_singleton]

/-- Hit bit, product observation and retention bit, sampled independently over
pairs given the types. On a miss only the first coordinate is read. -/
abbrev OraclePair := Bool × (Bool × Bool)

abbrev OracleWorld (n k : ℕ) := (Vertex n → Kind k) × (Query n → OraclePair)

def oraclePairLaw (types : Vertex n → Kind k) (e : Query n) : FiniteLaw OraclePair :=
  (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).joint (fun _ => B.edgeObservation types e)

def oracleWorldLaw : FiniteLaw (OracleWorld n k) :=
  B.typeAssignmentLaw.joint (fun types => FiniteLaw.pi (B.oraclePairLaw types))

def OracleWorld.forget (w : OracleWorld n k) : World n k :=
  (w.1, fun e => (w.2 e).1, fun e => (w.2 e).2.2)

theorem oracleWorldLaw_forget : (B.oracleWorldLaw (n := n)).map OracleWorld.forget = B.worldLaw := by
  let f (x : Query n → OraclePair) : Graph n × Graph n :=
    (fun e => (x e).1, fun e => (x e).2.2)
  change (B.typeAssignmentLaw.joint (fun types => FiniteLaw.pi (B.oraclePairLaw types))).map
    (fun ab => (ab.1, f ab.2)) = _
  rw [FiniteLaw.joint_map_right]
  have h (types : Vertex n → Kind k) :
      (FiniteLaw.pi (B.oraclePairLaw types)).map f =
      B.hitGraphLaw.joint (fun _ => FiniteLaw.pi (B.retentionLaw types)) := by
    let g : OraclePair → Bool × Bool := fun x => (x.1, x.2.2)
    let F := Equiv.arrowProdEquivProdArrow (Query n) (fun _ => Bool) (fun _ => Bool)
    have hf : f = F ∘ (fun (x : Query n → OraclePair) e => g (x e)) := rfl
    rw [hf, ← FiniteLaw.map_comp, FiniteLaw.map_pi_apply]
    have hpair (e : Query n) :
        (B.oraclePairLaw types e).map g =
        (FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one).joint (fun _ => B.retentionLaw types e) := by
      unfold oraclePairLaw g
      rw [FiniteLaw.joint_map_right, B.edgeObservation_retention]
    simp only [hpair]
    apply FiniteLaw.eq_of_mass_eq
    intro a
    rw [FiniteLaw.mass_map_eq_prob]
    have he (x : Query n → Bool × Bool) :
        F x = a ↔ x = F.symm a := F.eq_symm_apply.symm
    rw [FiniteLaw.prob_congr _ he, FiniteLaw.prob_singleton]
    simp only [F, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, hitGraphLaw,
      FiniteLaw.pi, FiniteLaw.joint, Finset.prod_mul_distrib]
  simp only [h]
  rfl

end BlockParameters
end
end GreedyMIS
