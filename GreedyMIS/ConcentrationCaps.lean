module

public import GreedyMIS.Concentration
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Independent-set cap estimates

The probability weights may already be conditional on a fixed type assignment.
Only the absent-edge marginals and their mutual independence are needed.
-/

open Classical
open scoped BigOperators

@[expose] public section

namespace GreedyMIS.Concentration

noncomputable section

variable {Ω E W V : Type*} [Fintype Ω]

/-- Bounds the probability of simultaneous absences from their independent
marginals, using `1 - r ≤ exp (-r)`. -/
theorem eventProb_all_le_exp_neg_sum {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {absent : E → Ω → Prop} (hind : IndependentEvents p absent)
    (s : Finset E) (rate : E → ℝ)
    (hprob : ∀ e ∈ s, eventProb p (absent e) ≤ 1 - rate e) :
    eventProb p (fun ω => ∀ e ∈ s, absent e ω) ≤ Real.exp (-∑ e ∈ s, rate e) := by
  rw [hind s, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun e _ => eventProb_nonneg hp (absent e)) fun e he => ?_
  exact (hprob e he).trans (by simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-rate e))

/-- Union bound for bad witnesses each requiring `k` independent absences. -/
theorem eventProb_exists_witness_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {absent : E → Ω → Prop} (hind : IndependentEvents p absent)
    (witnesses : Finset W) (edges : W → Finset E) (bad : W → Ω → Prop) (k : ℕ) (rate : ℝ)
    (hbad : ∀ a ∈ witnesses, ∀ ω, bad a ω → ∀ e ∈ edges a, absent e ω)
    (hcard : ∀ a ∈ witnesses, (edges a).card = k)
    (hprob : ∀ a ∈ witnesses, ∀ e ∈ edges a, eventProb p (absent e) ≤ 1 - rate) :
    eventProb p (fun ω => ∃ a ∈ witnesses, bad a ω) ≤
      (witnesses.card : ℝ) * Real.exp (-(k : ℝ) * rate) := by
  refine (eventProb_exists_finset_le hp witnesses bad).trans ?_
  calc
    _ ≤ ∑ _a ∈ witnesses, Real.exp (-(k : ℝ) * rate) := by
      refine Finset.sum_le_sum fun a ha => (eventProb_mono hp (hbad a ha)).trans ?_
      simpa only [Finset.sum_const, nsmul_eq_mul, hcard a ha, neg_mul] using
        eventProb_all_le_exp_neg_sum hp hind (edges a) (fun _ => rate) (hprob a ha)
    _ = _ := by simp

/-- The unordered pairs of distinct vertices inside a set. -/
def withinEdges (s : Finset V) : Finset (Sym2 V) :=
  s.offDiag.image Sym2.mk.uncurry

/-- The unordered pairs between two sets. -/
def crossEdges (s t : Finset V) : Finset (Sym2 V) :=
  (s ×ˢ t).image Sym2.mk.uncurry

theorem card_withinEdges (s : Finset V) : (withinEdges s).card = s.card.choose 2 :=
  Sym2.card_image_offDiag s

theorem card_crossEdges {s t : Finset V} (hst : Disjoint s t) :
    (crossEdges s t).card = s.card * t.card := by
  rw [crossEdges, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  change Sym2.mk a b = Sym2.mk c d at he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (Finset.disjoint_left.mp hst (Finset.mem_product.mp hab).1
      (Finset.mem_product.mp hcd).2).elim

/-- No edge is present between distinct members of `s`. -/
def IsIndependent (absent : Sym2 V → Ω → Prop) (s : Finset V) (ω : Ω) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → absent (Sym2.mk u v) ω

/-- No edge is present between `s` and `t`. -/
def HasNoCrossEdge (absent : Sym2 V → Ω → Prop) (s t : Finset V) (ω : Ω) : Prop :=
  ∀ u ∈ s, ∀ v ∈ t, absent (Sym2.mk u v) ω

omit [Fintype Ω] in
private theorem IsIndependent.all_withinEdges {absent : Sym2 V → Ω → Prop}
    {s : Finset V} {ω : Ω} (h : IsIndependent absent s ω) :
    ∀ e ∈ withinEdges s, absent e ω := by
  intro e he
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huv
  exact h u hu v hv hne

omit [Fintype Ω] in
private theorem HasNoCrossEdge.all_crossEdges {absent : Sym2 V → Ω → Prop}
    {s t : Finset V} {ω : Ω} (h : HasNoCrossEdge absent s t ω) :
    ∀ e ∈ crossEdges s t, absent e ω := by
  intro e he
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
  exact h u (Finset.mem_product.mp huv).1 v (Finset.mem_product.mp huv).2

/-- Within a fixed vertex set (e.g. a type class), the chance of an independent
subset of size at least `m` is bounded by the number of size-`m` subsets
times `exp (-rate * (m.choose 2))`. -/
theorem eventProb_large_independent_subset_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {absent : Sym2 V → Ω → Prop} (hind : IndependentEvents p absent)
    (s : Finset V) (m : ℕ) (rate : ℝ)
    (hprob : ∀ e ∈ withinEdges s, eventProb p (absent e) ≤ 1 - rate) :
    eventProb p (fun ω => ∃ t ⊆ s, m ≤ t.card ∧ IsIndependent absent t ω) ≤
      (s.card.choose m : ℝ) * Real.exp (-(m.choose 2 : ℝ) * rate) := by
  have hreduce (ω : Ω) (h : ∃ t ⊆ s, m ≤ t.card ∧ IsIndependent absent t ω) :
      ∃ t ∈ s.powersetCard m, IsIndependent absent t ω := by
    obtain ⟨t, hts, htm, ht⟩ := h
    obtain ⟨a, hat, ham⟩ := Finset.exists_subset_card_eq htm
    exact ⟨a, Finset.mem_powersetCard.mpr ⟨hat.trans hts, ham⟩,
      fun u hu v hv huv => ht u (hat hu) v (hat hv) huv⟩
  refine (eventProb_mono hp hreduce).trans ?_
  rw [← Finset.card_powersetCard]
  refine eventProb_exists_witness_le hp hind _ withinEdges (IsIndependent absent) _ rate
    (fun _ _ _ h => h.all_withinEdges) (fun a ha => ?_) (fun a ha e he => ?_)
  · rw [card_withinEdges, (Finset.mem_powersetCard.mp ha).2]
  · exact hprob e (Finset.image_subset_image
      (Finset.offDiag_mono (Finset.mem_powersetCard.mp ha).1) he)

/-- Between two disjoint vertex sets (e.g. opposite signs at one level), the
chance of two subsets of size at least `m` with no edge across them. -/
theorem eventProb_large_cross_free_subsets_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {absent : Sym2 V → Ω → Prop} (hind : IndependentEvents p absent)
    {s t : Finset V} (hst : Disjoint s t) (m : ℕ) (rate : ℝ)
    (hprob : ∀ e ∈ crossEdges s t, eventProb p (absent e) ≤ 1 - rate) :
    eventProb p (fun ω => ∃ a ⊆ s, ∃ b ⊆ t, m ≤ a.card ∧ m ≤ b.card ∧
      HasNoCrossEdge absent a b ω) ≤
        (s.card.choose m : ℝ) * (t.card.choose m : ℝ) * Real.exp (-((m * m : ℕ) : ℝ) * rate) := by
  let witnesses := s.powersetCard m ×ˢ t.powersetCard m
  have hreduce (ω : Ω) (h : ∃ a ⊆ s, ∃ b ⊆ t, m ≤ a.card ∧ m ≤ b.card ∧
      HasNoCrossEdge absent a b ω) :
      ∃ z ∈ witnesses, HasNoCrossEdge absent z.1 z.2 ω := by
    obtain ⟨a, has, b, hbt, ham, hbm, hab⟩ := h
    obtain ⟨a', ha', ha'm⟩ := Finset.exists_subset_card_eq ham
    obtain ⟨b', hb', hb'm⟩ := Finset.exists_subset_card_eq hbm
    exact ⟨(a', b'), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨ha'.trans has, ha'm⟩,
      Finset.mem_powersetCard.mpr ⟨hb'.trans hbt, hb'm⟩⟩,
      fun u hu v hv => hab u (ha' hu) v (hb' hv)⟩
  refine (eventProb_mono hp hreduce).trans ?_
  have hw (z : Finset V × Finset V) (hz : z ∈ witnesses) :
      (z.1 ⊆ s ∧ z.1.card = m) ∧ (z.2 ⊆ t ∧ z.2.card = m) :=
    ⟨Finset.mem_powersetCard.mp (Finset.mem_product.mp hz).1,
      Finset.mem_powersetCard.mp (Finset.mem_product.mp hz).2⟩
  calc
    _ ≤ (witnesses.card : ℝ) * Real.exp (-((m * m : ℕ) : ℝ) * rate) := by
      refine eventProb_exists_witness_le hp hind witnesses (fun z => crossEdges z.1 z.2)
        (fun z => HasNoCrossEdge absent z.1 z.2) (m * m) rate
        (fun _ _ _ h => h.all_crossEdges) (fun z hz => ?_) (fun z hz e he => ?_)
      · rw [card_crossEdges (hst.mono (hw z hz).1.1 (hw z hz).2.1),
          (hw z hz).1.2, (hw z hz).2.2]
      · exact hprob e (Finset.image_subset_image
          (Finset.product_subset_product (hw z hz).1.1 (hw z hz).2.1) he)
    _ = _ := by simp [witnesses]

section Types

variable [Fintype V] {T : Type*}

/-- Vertices of a fixed type after conditioning on the type assignment. -/
def typeClass (typeOf : V → T) (t : T) : Finset V :=
  Finset.univ.filter (fun v => typeOf v = t)

theorem disjoint_typeClass (typeOf : V → T) {t₁ t₂ : T} (h : t₁ ≠ t₂) :
    Disjoint (typeClass typeOf t₁) (typeClass typeOf t₂) := by
  refine Finset.disjoint_left.mpr fun v h₁ h₂ => h ?_
  exact ((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2

private theorem choose_card_le (s : Finset V) (m : ℕ) :
    (s.card.choose m : ℝ) ≤ (Fintype.card V : ℝ) ^ m := by
  exact_mod_cast (Nat.choose_le_pow s.card m).trans
    (Nat.pow_le_pow_left (Finset.card_le_univ s) m)

/-- Same-type cap in the form `n^m exp (-rate * (m.choose 2))`. -/
theorem eventProb_large_independent_type_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {absent : Sym2 V → Ω → Prop} (hind : IndependentEvents p absent)
    (typeOf : V → T) (t : T) (m : ℕ) (rate : ℝ)
    (hprob : ∀ e ∈ withinEdges (typeClass typeOf t), eventProb p (absent e) ≤ 1 - rate) :
    eventProb p (fun ω => ∃ s ⊆ typeClass typeOf t, m ≤ s.card ∧ IsIndependent absent s ω) ≤
      (Fintype.card V : ℝ) ^ m * Real.exp (-(m.choose 2 : ℝ) * rate) :=
  (eventProb_large_independent_subset_le hp hind _ m rate hprob).trans
    (mul_le_mul_of_nonneg_right (choose_card_le _ m) (Real.exp_nonneg _))

/-- Two-type cap in the form `n^(2m) exp (-rate * m²)`. -/
theorem eventProb_large_cross_free_types_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {absent : Sym2 V → Ω → Prop} (hind : IndependentEvents p absent)
    (typeOf : V → T) {t₁ t₂ : T} (h : t₁ ≠ t₂) (m : ℕ) (rate : ℝ)
    (hprob : ∀ e ∈ crossEdges (typeClass typeOf t₁) (typeClass typeOf t₂),
      eventProb p (absent e) ≤ 1 - rate) :
    eventProb p (fun ω => ∃ a ⊆ typeClass typeOf t₁, ∃ b ⊆ typeClass typeOf t₂,
      m ≤ a.card ∧ m ≤ b.card ∧ HasNoCrossEdge absent a b ω) ≤
        (Fintype.card V : ℝ) ^ (2 * m) * Real.exp (-((m * m : ℕ) : ℝ) * rate) := by
  refine (eventProb_large_cross_free_subsets_le hp hind (disjoint_typeClass typeOf h)
    m rate hprob).trans ?_
  rw [two_mul, pow_add]
  gcongr <;> apply choose_card_le

end Types
end
end GreedyMIS.Concentration
