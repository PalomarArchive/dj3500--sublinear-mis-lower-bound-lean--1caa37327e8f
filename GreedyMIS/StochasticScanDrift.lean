module

public import GreedyMIS.StochasticScanLevels

/-! Prefix concentration around the actual finite conditional drift. -/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators
open Classical
open Concentration

noncomputable section

variable {n k : ℕ} {α : Type*}

inductive ScanObservable where
  | mass
  | lead
  | gap
  deriving DecidableEq

instance : Fintype ScanObservable where
  elems := {.mass, .lead, .gap}
  complete := by intro o; cases o <;> simp

namespace ScanObservable

variable {p : ℝ}

def quantity (o : ScanObservable) (A : ScanLevel p) (t : ℕ) : ℝ :=
  match o with
  | mass => A.mass t
  | lead => A.lead t
  | gap => A.gap t

def increment (o : ScanObservable) (A : ScanLevel p) (t : ℕ) (u : Bool) : ℝ :=
  match o with
  | mass => p
  | lead => p * sign u
  | gap => A.gapIncrement t u

@[simp] theorem quantity_zero (o : ScanObservable) (A : ScanLevel p) : o.quantity A 0 = 0 := by
  cases o <;> simp [quantity]

theorem abs_increment_le (o : ScanObservable) (A : ScanLevel p) (t : ℕ) (u : Bool) :
    |o.increment A t u| ≤ p := by
  cases o
  · simp [increment, abs_of_nonneg A.p_pos.le]
  · cases u <;> simp [increment, sign, abs_of_nonneg A.p_pos.le]
  · exact A.abs_gapIncrement_le t u

private theorem change_when_accept (o : ScanObservable) (A : ScanLevel p) (t : ℕ) (u : Bool)
    (hu : A.counts (t + 1) u = A.counts t u + 1)
    (ho : A.counts (t + 1) (!u) = A.counts t (!u)) :
    o.quantity A (t + 1) - o.quantity A t = o.increment A t u := by
  cases o
  · cases u <;> simp only [Bool.not_false, Bool.not_true] at ho
    all_goals
      simp only [quantity, increment, A.mass_eq_scaled, ScanLevel.scaled, hu, ho, Nat.cast_add,
        Nat.cast_one]
      ring
  · cases u <;> simp only [Bool.not_false, Bool.not_true] at ho
    all_goals
      simp only [quantity, increment, ScanLevel.lead, ScanLevel.scaled, hu, ho, Nat.cast_add,
        Nat.cast_one]
      norm_num [sign]
      ring
  · exact A.gap_change t u hu ho

private theorem change_when_reject (o : ScanObservable) (A : ScanLevel p) (t : ℕ)
    (h : ∀ u, A.counts (t + 1) u = A.counts t u) :
    o.quantity A (t + 1) - o.quantity A t = 0 := by
  cases o <;> simp [quantity, ScanLevel.mass, ScanLevel.total, ScanLevel.lead, ScanLevel.scaled,
    ScanLevel.gap, ScanLevel.R, h]

end ScanObservable

namespace World

variable (T : Tree n α) (order : α → Order n) (B : BlockParameters k)
variable (hp : 0 < B.p) (hp' : B.p ≤ 1 / 2)

def scanChange (i : Level k) (o : ScanObservable) (t : ℕ) (w : World n k) : ℝ :=
  o.quantity (scanLevelAt T order B w hp hp' i) (t + 1) -
    o.quantity (scanLevelAt T order B w hp hp' i) t

private theorem scanAcceptEvent_type_unique (w : World n k) (t : ℕ) {τ ν : Kind k}
    (hτ : scanAcceptEvent T order w t τ) (hν : scanAcceptEvent T order w t ν) : τ = ν := by
  by_cases ht : t < n
  · simp only [scanAcceptEvent, dite_eq_left ht] at hτ hν
    exact hτ.2.symm.trans hν.2
  · simp [scanAcceptEvent, ht] at hτ

theorem scanChange_eq_sum (i : Level k) (o : ScanObservable) (t : ℕ) (w : World n k) :
    scanChange T order B hp hp' i o t w =
      ∑ u : Bool, o.increment (scanLevelAt T order B w hp hp' i) t u *
        indicator (fun x => scanAcceptEvent T order x t (i, u)) w := by
  let A := scanLevelAt T order B w hp hp' i
  have hcnt (u : Bool) : A.counts (t + 1) u = A.counts t u +
      if scanAcceptEvent T order w t (i, u) then 1 else 0 := scanCounts_succ T order w i t u
  have hak (u : Bool) (h : scanAcceptEvent T order w t (i, u)) :
      scanChange T order B hp hp' i o t w = o.increment A t u := by
    apply o.change_when_accept A t u
    · simpa only [h, ↓reduceIte] using hcnt u
    · have hnot : ¬ scanAcceptEvent T order w t (i, !u) := by
        intro h'
        have he := congrArg Prod.snd (scanAcceptEvent_type_unique T order w t h h')
        cases u <;> contradiction
      simpa only [hnot, ↓reduceIte, Nat.add_zero] using hcnt (!u)
  by_cases hT : scanAcceptEvent T order w t (i, true)
  · have hF : ¬ scanAcceptEvent T order w t (i, false) := by
      intro h
      cases congrArg Prod.snd (scanAcceptEvent_type_unique T order w t hT h)
    rw [hak true hT]
    simp [indicator, hT, hF, A]
  · by_cases hF : scanAcceptEvent T order w t (i, false)
    · rw [hak false hF]
      simp [indicator, hT, hF, A]
    · have hh (u : Bool) : A.counts (t + 1) u = A.counts t u := by
        cases u
        · simpa only [hF, ↓reduceIte, Nat.add_zero] using hcnt false
        · simpa only [hT, ↓reduceIte, Nat.add_zero] using hcnt true
      rw [scanChange, o.change_when_reject A t hh]
      simp [indicator, hT, hF]

theorem abs_scanChange_le (i : Level k) (o : ScanObservable) (t : ℕ) (w : World n k) :
    |scanChange T order B hp hp' i o t w| ≤ B.p := by
  rw [scanChange_eq_sum, Fintype.sum_bool]
  by_cases hT : scanAcceptEvent T order w t (i, true)
  · have hF : ¬ scanAcceptEvent T order w t (i, false) := by
      intro h
      cases congrArg Prod.snd (scanAcceptEvent_type_unique T order w t hT h)
    simpa [indicator, hT, hF] using o.abs_increment_le (scanLevelAt T order B w hp hp' i) t true
  · by_cases hF : scanAcceptEvent T order w t (i, false)
    · simpa [indicator, hT, hF] using o.abs_increment_le (scanLevelAt T order B w hp hp' i) t false
    · simpa [indicator, hT, hF] using B.p_nonneg

private theorem scanIncrement_eq_of_matches (i : Level k) (o : ScanObservable) {t : ℕ}
    {w x : World n k} (h : (scanMask T order w t).Matches w x) (u : Bool) :
    o.increment (scanLevelAt T order B x hp hp' i) t u =
      o.increment (scanLevelAt T order B w hp hp' i) t u := by
  cases o
  · rfl
  · rfl
  · simp only [ScanObservable.increment, ScanLevel.gapIncrement, ScanLevel.R, ScanLevel.lambda,
      scanLevelAt, scanCounts_eq_of_matches T order h]

private theorem scanQuantity_eq_of_matches (i : Level k) (o : ScanObservable) {t : ℕ}
    {w x : World n k} (h : (scanMask T order w t).Matches w x) :
    o.quantity (scanLevelAt T order B x hp hp' i) t =
      o.quantity (scanLevelAt T order B w hp hp' i) t := by
  cases o <;> simp only [ScanObservable.quantity, ScanLevel.mass, ScanLevel.total, ScanLevel.lead,
    ScanLevel.scaled, ScanLevel.gap, ScanLevel.R, ScanLevel.lambda, scanLevelAt,
    scanCounts_eq_of_matches T order h]

def scanActualDrift (w : World n k) (i : Level k) (o : ScanObservable) (t : ℕ) : ℝ :=
  ScanErrorData.drift (fun s u => scanActual T order B w s (i, u))
    (o.increment (scanLevelAt T order B w hp hp' i)) t

theorem scanConditionalMean_eq_actualDrift (w : World n k) (i : Level k) (o : ScanObservable)
    (t : ℕ) :
    conditionalMean B.worldLaw.mass (scanHistory T order t) (scanChange T order B hp hp' i o t)
      (scanHistory T order t w) = scanActualDrift T order B hp hp' w i o t := by
  let A := scanLevelAt T order B w hp hp' i
  let s := historyFiber (scanHistory T order t) (scanHistory T order t w)
  let Y := fun (u : Bool) => indicator (fun x => scanAcceptEvent T order x t (i, u))
  let P := B.worldLaw (n := n)
  have hStep (x : World n k) (hx : x ∈ s) :
      scanChange T order B hp hp' i o t x = ∑ u : Bool, o.increment A t u * Y u x := by
    have hMatch := (scanHistory_eq_iff T order).mp ((Finset.mem_filter.mp hx).2)
    rw [scanChange_eq_sum]
    simp only [scanIncrement_eq_of_matches T order B hp hp' i o hMatch, Y, A]
  simp only [scanActualDrift, ScanErrorData.drift, scanActual_eq_conditionalMean, conditionalMean]
  change ((∑ x ∈ s, P.mass x * scanChange T order B hp hp' i o t x) / ∑ x ∈ s, P.mass x) =
    ∑ u : Bool, o.increment A t u * ((∑ x ∈ s, P.mass x * Y u x) / ∑ x ∈ s, P.mass x)
  have hs : (∑ x ∈ s, P.mass x * scanChange T order B hp hp' i o t x) =
      ∑ u : Bool, ∑ x ∈ s, P.mass x * (o.increment A t u * Y u x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => by rw [hStep x hx, Finset.mul_sum]
  rw [hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem scanChange_prefixSum (w : World n k) (i : Level k) (o : ScanObservable) (m : ℕ) :
    prefixSum (scanChange T order B hp hp' i o) m w =
      o.quantity (scanLevelAt T order B w hp hp' i) m := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih =>
    rw [prefixSum, Finset.sum_range_succ, ← prefixSum, ih, scanChange]
    ring

private theorem scanCentered_eq_of_history (i : Level k) (o : ScanObservable) {m : ℕ}
    {w x : World n k} (h : scanHistory T order m x = scanHistory T order m w) :
    prefixSum (centeredStep B.worldLaw.mass (scanHistory T order)
        (scanChange T order B hp hp' i o)) m x =
      prefixSum (centeredStep B.worldLaw.mass (scanHistory T order)
        (scanChange T order B hp hp' i o)) m w := by
  simp only [prefix_centeredStep_eq, scanChange_prefixSum,
    scanQuantity_eq_of_matches T order B hp hp' i o ((scanHistory_eq_iff T order).mp h)]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by
    rw [scanHistory_mono T order ((Finset.mem_range.mp ht).le) h]

private theorem scanCentered_prefix (w : World n k) (i : Level k) (o : ScanObservable) (m : ℕ) :
    prefixSum (centeredStep B.worldLaw.mass (scanHistory T order) (scanChange T order B hp hp' i o))
      m w = o.quantity (scanLevelAt T order B w hp hp' i) m -
        ∑ t ∈ Finset.range m, scanActualDrift T order B hp hp' w i o t := by
  simp only [prefix_centeredStep_eq, scanChange_prefixSum, scanConditionalMean_eq_actualDrift]

def HasScanFluctuations (w : World n k) (r : ℝ) : Prop :=
  ∀ (i : Level k) (o : ScanObservable), ScanPrefixError n r
    (o.quantity (scanLevelAt T order B w hp hp' i)) (scanActualDrift T order B hp hp' w i o)

private theorem scan_fluctuation_tail (i : Level k) (o : ScanObservable)
    {d : ℝ} (hd : 0 < d) (hscale : (n : ℝ) * B.p ^ 2 = 1 / d) :
    B.worldLaw.prob (fun w : World n k => ¬ ScanPrefixError n (B.L / Real.sqrt d)
        (o.quantity (scanLevelAt T order B w hp hp' i)) (scanActualDrift T order B hp hp' w i o)) ≤
      2 * (n : ℝ) * Real.exp (-B.L ^ 2 / 8) := by
  let P := B.worldLaw (n := n)
  let Hist := scanHistory (k := k) T order
  let Y := scanChange T order B hp hp' i o
  let Z := centeredStep P.mass Hist Y
  let read (j : ℕ) (h : Set (World n k)) :=
    if h' : ∃ w, Hist j w = h then prefixSum Z j h'.choose else 0
  have hread (j : ℕ) (w : World n k) : read j (Hist j w) = prefixSum Z j w := by
    have h : ∃ x, Hist j x = Hist j w := ⟨w, rfl⟩
    dsimp only [read]
    rw [dite_eq_left h]
    exact scanCentered_eq_of_history T order B hp hp' i o h.choose_spec
  refine (P.prob_mono (F := fun ω => ∃ m ≤ n, B.L / Real.sqrt d ≤ |prefixSum Z m ω|)
    (fun ω h => ?_)).trans ?_
  · unfold ScanPrefixError at h
    push Not at h
    obtain ⟨m, hm, he⟩ := h
    exact ⟨m, hm, by rw [scanCentered_prefix]; exact he.le⟩
  · rw [FiniteLaw.prob_eq_eventProb]
    exact maximal_drift_error_tail_le_paper P.nonneg P.total Y Hist read hp hd
      (by linarith [B.log_ge_two]) hscale (fun j _ => hread j)
      (fun j _ w => abs_scanChange_le T order B hp hp' i o j w)

/-- Simultaneous concentration for mass, lead and gap at all prefixes and all
levels, without conditioning on a future cap or the quality of the queries. -/
theorem scan_fluctuations_tail {d : ℝ} (hd : 0 < d) (hscale : (n : ℝ) * B.p ^ 2 = 1 / d) :
    B.worldLaw.prob (fun w : World n k => ¬ HasScanFluctuations T order B hp hp' w (B.L / Real.sqrt d)) ≤
      6 * (k + 1 : ℝ) * (n : ℝ) * Real.exp (-B.L ^ 2 / 8) := by
  let P := B.worldLaw (n := n)
  let E (a : Level k × ScanObservable) (w : World n k) :=
    ¬ ScanPrefixError n (B.L / Real.sqrt d) (a.2.quantity (scanLevelAt T order B w hp hp' a.1))
      (scanActualDrift T order B hp hp' w a.1 a.2)
  refine (P.prob_mono (F := fun w => ∃ a, E a w) (fun w h => ?_)).trans
    ((P.prob_exists_fintype_le E).trans ?_)
  · unfold HasScanFluctuations at h
    push Not at h
    obtain ⟨i, o, h⟩ := h
    exact ⟨(i, o), h⟩
  · calc
      _ ≤ ∑ _a : Level k × ScanObservable, 2 * (n : ℝ) * Real.exp (-B.L ^ 2 / 8) :=
        Finset.sum_le_sum fun a _ => scan_fluctuation_tail T order B hp hp' a.1 a.2 hd hscale
      _ = _ := by
        have hc : Fintype.card ScanObservable = 3 := by decide
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hc,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring

end World
end
end GreedyMIS
