module

public import GreedyMIS.Model
public import GreedyMIS.FiniteLaw
import Mathlib.Tactic

/-! The two-stage stochastic block model in Section 3. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

abbrev Level (k : ℕ) := Fin (k + 1)

abbrev Kind (k : ℕ) := Level k × Bool

def hitRate (n : ℕ) : ℝ := (degreeScale n ^ 2)⁻¹

def ratio (n k : ℕ) : ℝ := (n : ℝ) ^ (-1 / (6 * k) : ℝ)

def queryBudget (n k : ℕ) : ℕ := ⌊preciseRate n k⌋₊

def within (L : ℝ) (k : ℕ) (i : Level k) : ℝ :=
  if i.val = k then (L ^ 6)⁻¹ else (L ^ 2)⁻¹

def cross (L : ℝ) : ℝ := (L ^ 4)⁻¹

def theta (n k : ℕ) : ℝ := (Real.log n) ^ 10 * ratio n k

def alternative (n k : ℕ) : ℝ := (Real.log n) ^ 10 * (ratio n k) ^ k

def largestCoupling (θ h : ℝ) (k i : ℕ) : ℝ := if i = k then h else θ

def sign (u : Bool) : ℝ := if u then 1 else -1

def positiveMassSum (s : ℝ) (k : ℕ) : ℝ := ∑ j : Fin k, s ^ (j.val + 1)

theorem positiveMassSum_succ (s : ℝ) (k : ℕ) :
    positiveMassSum s (k + 1) = s * (1 + positiveMassSum s k) := by
  simp only [positiveMassSum, Fin.sum_univ_succ, Fin.val_zero, zero_add, pow_one, Fin.val_succ]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, mul_comm]

theorem positiveMassSum_le_one {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1 / 2) (k : ℕ) :
    positiveMassSum s k ≤ 1 := by
  induction k with
  | zero => simp [positiveMassSum]
  | succ k ih =>
    rw [positiveMassSum_succ]
    calc
      s * (1 + positiveMassSum s k) ≤ s * 2 := by gcongr; linarith
      _ ≤ 1 := by linarith

def levelMass {k : ℕ} (s : ℝ) (i : Level k) : ℝ :=
  if i.val = 0 then 1 - positiveMassSum s k else s ^ i.val

theorem levelMass_nonneg {k : ℕ} {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1 / 2) (i : Level k) :
    0 ≤ levelMass s i := by
  unfold levelMass
  split
  · exact sub_nonneg.mpr (positiveMassSum_le_one h₀ h₁ k)
  · positivity

theorem levelMass_total (k : ℕ) (s : ℝ) : ∑ i : Level k, levelMass s i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [levelMass, positiveMassSum]

def kindMass {k : ℕ} (s : ℝ) (τ : Kind k) : ℝ :=
  if τ.1.val = 0 then (if τ.2 then levelMass s τ.1 else 0)
  else levelMass s τ.1 / 2

def kindLaw (k : ℕ) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1 / 2) : FiniteLaw (Kind k) where
  mass := kindMass s
  nonneg τ := by
    have h := levelMass_nonneg h₀ h₁ τ.1
    unfold kindMass
    split_ifs <;> positivity
  total := by
    rw [Fintype.sum_prod_type, ← levelMass_total k s]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    by_cases h : i.val = 0 <;> simp [kindMass, h]

def kernel {k : ℕ} (L θ h : ℝ) (τ ν : Kind k) : ℝ :=
  if τ.1 = ν.1 then
    if τ.2 = ν.2 then within L k τ.1 else 1
  else if τ.1.val + 1 = ν.1.val ∨ ν.1.val + 1 = τ.1.val then
    cross L * (1 - largestCoupling θ h k (max τ.1.val ν.1.val) * (sign τ.2 * sign ν.2))
  else 0

theorem kernel_symm {k : ℕ} (L θ h : ℝ) (τ ν : Kind k) :
    kernel L θ h τ ν = kernel L θ h ν τ := by
  unfold kernel
  by_cases hi : τ.1 = ν.1
  · simp [hi, eq_comm (a := τ.2)]
  · have hi' : ν.1 ≠ τ.1 := Ne.symm hi
    simp [hi, hi', or_comm, max_comm, mul_comm (sign τ.2) (sign ν.2)]

theorem kernel_mem_Icc {k : ℕ} {L θ h : ℝ} (hL : 2 ≤ L) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (τ ν : Kind k) :
    kernel L θ h τ ν ∈ Set.Icc (0 : ℝ) 1 := by
  have hLpos : 0 < L := by linarith
  have ha : 0 ≤ cross L := by unfold cross; positivity
  have ha' : cross L ≤ 1 / 2 := by
    unfold cross
    apply (inv_le_comm₀ (pow_pos hLpos 4) (by norm_num)).mpr
    norm_num
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 4]
  unfold kernel
  split_ifs
  · unfold within
    have h2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
    have h6 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
    split <;> change _ ≤ _ ∧ _ ≤ _
    · exact ⟨by positivity, inv_le_one_of_one_le₀ h6⟩
    · exact ⟨by positivity, inv_le_one_of_one_le₀ h2⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · let γ := largestCoupling θ h k (max τ.1.val ν.1.val)
    have hγ : 0 ≤ γ ∧ γ ≤ 1 := by
      simp only [γ, largestCoupling]
      split
      · exact ⟨hh₀, hh₁⟩
      · exact ⟨hθ₀, hθ₁⟩
    have hB : 0 ≤ 1 - γ * (sign τ.2 * sign ν.2) ∧
        1 - γ * (sign τ.2 * sign ν.2) ≤ 2 := by
      rcases τ with ⟨i, u⟩
      rcases ν with ⟨j, v⟩
      cases u <;> cases v <;> simp [sign] <;> constructor <;> linarith [hγ.1, hγ.2]
    exact ⟨mul_nonneg ha hB.1, by
      calc
        _ ≤ cross L * 2 := mul_le_mul_of_nonneg_left hB.2 ha
        _ ≤ 1 := by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

def pairKernel {n k : ℕ} (L θ h : ℝ) (types : Vertex n → Kind k) (e : Query n) : ℝ :=
  Sym2.lift ⟨fun u v => kernel L θ h (types u) (types v),
    fun u v => kernel_symm L θ h (types u) (types v)⟩ e.val

@[simp] theorem pairKernel_pair {n k : ℕ} (L θ h : ℝ) (types : Vertex n → Kind k)
    (u v : Vertex n) (hne : u ≠ v) :
    pairKernel L θ h types (pair u v hne) = kernel L θ h (types u) (types v) :=
  Sym2.lift_mk _ _ _

theorem pairKernel_mem_Icc {n k : ℕ} {L θ h : ℝ} (hL : 2 ≤ L) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (types : Vertex n → Kind k) (e : Query n) :
    pairKernel L θ h types e ∈ Set.Icc (0 : ℝ) 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v => exact kernel_mem_Icc hL hθ₀ hθ₁ hh₀ hh₁ (types u) (types v)

/-- Data sampled before ordinary queries: types, first-stage hits, and retention bits. -/
abbrev World (n k : ℕ) := (Vertex n → Kind k) × (Graph n × Graph n)

def World.graph {n k : ℕ} (w : World n k) : Graph n :=
  fun e => w.2.1 e && w.2.2 e

structure BlockParameters (k : ℕ) where
  L : ℝ
  p : ℝ
  s : ℝ
  θ : ℝ
  h : ℝ
  log_ge_two : 2 ≤ L
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  ratio_nonneg : 0 ≤ s
  ratio_le_half : s ≤ 1 / 2
  theta_nonneg : 0 ≤ θ
  theta_le_one : θ ≤ 1
  h_nonneg : 0 ≤ h
  h_le_one : h ≤ 1

def BlockParameters.retentionLaw {n k : ℕ} (B : BlockParameters k)
    (types : Vertex n → Kind k) (e : Query n) : FiniteLaw Bool :=
  let hw := pairKernel_mem_Icc B.log_ge_two B.theta_nonneg B.theta_le_one B.h_nonneg B.h_le_one types e
  FiniteLaw.bernoulli (pairKernel B.L B.θ B.h types e) hw.1 hw.2

def BlockParameters.worldLaw {n k : ℕ} (B : BlockParameters k) : FiniteLaw (World n k) :=
  (FiniteLaw.pi (fun _ : Vertex n => kindLaw k B.ratio_nonneg B.ratio_le_half)).joint fun types =>
    (FiniteLaw.pi (fun _ : Query n => FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one)).joint
      (fun _ => FiniteLaw.pi (B.retentionLaw types))

def BlockParameters.graphLaw {n k : ℕ} (B : BlockParameters k) : FiniteLaw (Graph n) :=
  B.worldLaw.map World.graph

theorem BlockParameters.world_mass {n k : ℕ} (B : BlockParameters k) (w : World n k) :
    B.worldLaw.mass w =
      (∏ v, kindMass B.s (w.1 v)) *
        (∏ e, if w.2.1 e then B.p else 1 - B.p) *
          (∏ e, if w.2.2 e then pairKernel B.L B.θ B.h w.1 e
              else 1 - pairKernel B.L B.θ B.h w.1 e) := by
  simp only [worldLaw, retentionLaw, FiniteLaw.joint, FiniteLaw.pi, kindLaw,
    FiniteLaw.bernoulli, mul_assoc]

end
end GreedyMIS
