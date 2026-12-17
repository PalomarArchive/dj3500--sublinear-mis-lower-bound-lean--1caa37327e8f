module

public import GreedyMIS.Information
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Adaptive finite experiments. Each binary observation can have a different
law at every history. Leaves record the entire history, not just the output. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS

noncomputable section

namespace FiniteLaw

def choose {α β : Type*} [Fintype α] [Fintype β] (P : FiniteLaw Bool)
    (F : FiniteLaw α) (T : FiniteLaw β) : FiniteLaw (α ⊕ β) where
  mass := Sum.elim (fun a => P.mass false * F.mass a) (fun b => P.mass true * T.mass b)
  nonneg x := by
    rcases x with a | b
    · exact mul_nonneg (P.nonneg false) (F.nonneg a)
    · exact mul_nonneg (P.nonneg true) (T.nonneg b)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, F.total, T.total, mul_one]
    rw [add_comm, ← Fintype.sum_bool, P.total]

theorem expect_choose {α β : Type*} [Fintype α] [Fintype β] (P : FiniteLaw Bool)
    (F : FiniteLaw α) (T : FiniteLaw β) (g : α ⊕ β → ℝ) :
    (P.choose F T).expect g =
      P.mass false * F.expect (g ∘ Sum.inl) + P.mass true * T.expect (g ∘ Sum.inr) := by
  rw [expect, Fintype.sum_sum_type]
  simp only [expect, choose, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum,
    Function.comp_apply]

theorem HasScore.choose {α β : Type*} [Fintype α] [Fintype β]
    {P : ℝ → FiniteLaw Bool} {F : ℝ → FiniteLaw α} {T : ℝ → FiniteLaw β}
    {h : ℝ} {s : Bool → ℝ} {f : α → ℝ} {t : β → ℝ}
    (hs : HasScore P h s) (hf : HasScore F h f) (ht : HasScore T h t) :
    HasScore (fun h => (P h).choose (F h) (T h)) h
      (Sum.elim (fun a => s false + f a) (fun b => s true + t b)) := by
  intro x
  rcases x with a | b
  · convert (hs false).fun_mul (hf a) using 1
    · rfl
    · change (P h).mass false * (F h).mass a * (s false + f a) = _
      ring
  · convert (hs true).fun_mul (ht b) using 1
    · rfl
    · change (P h).mass true * (T h).mass b * (s true + t b) = _
      ring

private theorem expect_shifted_sq {ι : Type*} [Fintype ι] (R : FiniteLaw ι)
    (g : ι → ℝ) (hg : R.expect g = 0) (c : ℝ) :
    R.expect (fun a => (c + g a) ^ 2) = c ^ 2 + R.information g := by
  have he : (fun a => (c + g a) ^ 2) = fun a => (c ^ 2 + (2 * c) * g a) + g a ^ 2 := by
    funext a
    ring
  rw [he, expect_add, expect_add, expect_const, expect_mul, hg, mul_zero, add_zero, information]

theorem information_choose {α β : Type*} [Fintype α] [Fintype β]
    (P : FiniteLaw Bool) (F : FiniteLaw α) (T : FiniteLaw β)
    (s : Bool → ℝ) (f : α → ℝ) (t : β → ℝ) (hf : F.expect f = 0) (ht : T.expect t = 0) :
    (P.choose F T).information (Sum.elim (fun a => s false + f a) (fun b => s true + t b)) =
      P.information s + P.mass false * F.information f + P.mass true * T.information t := by
  unfold information
  rw [expect_choose]
  change P.mass false * F.expect (fun a => (s false + f a) ^ 2) +
    P.mass true * T.expect (fun a => (s true + t a) ^ 2) = _
  rw [expect_shifted_sq F f hf, expect_shifted_sq T t ht, expect, Fintype.sum_bool]
  unfold information
  ring

end FiniteLaw

inductive Experiment (α : Type*) where
  | finish (out : α)
  | sample (law : ℝ → FiniteLaw Bool) (score : ℝ → Bool → ℝ) (next : Bool → Experiment α)

namespace Experiment

variable {α : Type*}

def Leaf : Experiment α → Type
  | .finish _ => Unit
  | .sample _ _ next => Leaf (next false) ⊕ Leaf (next true)

@[instance_reducible] def leafFintype : (E : Experiment α) → Fintype E.Leaf
  | .finish _ => inferInstanceAs (Fintype Unit)
  | .sample _ _ next =>
    letI := leafFintype (next false)
    letI := leafFintype (next true)
    inferInstanceAs (Fintype ((next false).Leaf ⊕ (next true).Leaf))

instance (E : Experiment α) : Fintype E.Leaf := E.leafFintype

def output : (E : Experiment α) → E.Leaf → α
  | .finish out, _ => out
  | .sample _ _ next, .inl a => (next false).output a
  | .sample _ _ next, .inr a => (next true).output a

def leafLaw : (E : Experiment α) → ℝ → FiniteLaw E.Leaf
  | .finish _, _ => ⟨fun _ => 1, fun _ => zero_le_one, by
      change (∑ _ : Unit, (1 : ℝ)) = 1
      simp⟩
  | .sample law _ next, h => (law h).choose ((next false).leafLaw h) ((next true).leafLaw h)

def leafScore : (E : Experiment α) → ℝ → E.Leaf → ℝ
  | .finish _, _, _ => 0
  | .sample _ score next, h, .inl a => score h false + (next false).leafScore h a
  | .sample _ score next, h, .inr b => score h true + (next true).leafScore h b

theorem leafScore_sample (P : ℝ → FiniteLaw Bool) (s : ℝ → Bool → ℝ)
    (next : Bool → Experiment α) (h : ℝ) :
    (sample P s next).leafScore h =
      Sum.elim (fun a => s h false + (next false).leafScore h a)
        (fun a => s h true + (next true).leafScore h a) := by
  funext x
  rcases x with _ | _ <;> rfl

def Differentiates (h : ℝ) : Experiment α → Prop
  | .finish _ => True
  | .sample law score next =>
      FiniteLaw.HasScore law h (score h) ∧ Differentiates h (next false) ∧ Differentiates h (next true)

theorem hasScore (E : Experiment α) (h : ℝ) (hd : E.Differentiates h) :
    FiniteLaw.HasScore E.leafLaw h (E.leafScore h) := by
  induction E with
  | finish out =>
    intro x
    simpa [leafLaw, leafScore] using (hasDerivAt_const (𝕜 := ℝ) h (1 : ℝ))
  | sample P s next ih =>
    rw [leafScore_sample]
    exact FiniteLaw.HasScore.choose hd.1 (ih false hd.2.1) (ih true hd.2.2)

/-- Rewards can be concrete functions of the law and score of the current
node, or can be supplied externally by a related, labelled execution. -/
def cumulative (h : ℝ)
    (reward : (ℝ → FiniteLaw Bool) → (ℝ → Bool → ℝ) → ℝ) : Experiment α → ℝ
  | .finish _ => 0
  | .sample P s next =>
    reward P s + (P h).mass false * cumulative h reward (next false) +
      (P h).mass true * cumulative h reward (next true)

theorem information_eq_cumulative (E : Experiment α) (h : ℝ) (hd : E.Differentiates h) :
    (E.leafLaw h).information (E.leafScore h) =
      E.cumulative h (fun P s => (P h).information (s h)) := by
  induction E with
  | finish out => simp [leafLaw, leafScore, FiniteLaw.information, FiniteLaw.expect, cumulative]
  | sample P s next ih =>
    have hF := (hasScore (next false) h hd.2.1).expect_zero
    have hT := (hasScore (next true) h hd.2.2).expect_zero
    calc
      _ = ((P h).choose ((next false).leafLaw h) ((next true).leafLaw h)).information
          (Sum.elim (fun a => s h false + (next false).leafScore h a)
            (fun a => s h true + (next true).leafScore h a)) := by
        rw [leafScore_sample]
        rfl
      _ = _ := by
        rw [FiniteLaw.information_choose _ _ _ _ _ _ hF hT, ih false hd.2.1, ih true hd.2.2]
        rfl

theorem abs_test_sub_le_of_cumulative_information (E : Experiment α) {H I : ℝ} (hH : 0 ≤ H)
    (hd : ∀ h ∈ Set.Icc 0 H, E.Differentiates h)
    (hb : ∀ h ∈ Set.Icc 0 H, E.cumulative h (fun P s => (P h).information (s h)) ≤ I)
    (test : α → Prop) :
    |(E.leafLaw H).prob (test ∘ E.output) - (E.leafLaw 0).prob (test ∘ E.output)| ≤
      Real.sqrt I / 2 * H :=
  FiniteLaw.abs_prob_sub_le_of_information E.leafLaw E.leafScore hH
    (fun h hh => E.hasScore h (hd h hh))
    (fun h hh => by rw [E.information_eq_cumulative h (hd h hh)]; exact hb h hh) _

end Experiment
end
end GreedyMIS
