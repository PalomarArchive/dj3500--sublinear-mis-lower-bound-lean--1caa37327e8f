module

public import GreedyMIS.OracleDisclosureState

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

open Finset
open scoped Classical
open GreedyMIS.Disclosure

variable {n k : ℕ}

def revealLaw (B : BlockParameters k) (C : Cylinder n k) (x : Vertex n) (extra : Bool)
    (t : ℝ) : FiniteLaw Bool :=
  Script.conditional B.signedWorldLaw C.holds (readOf (.reveal x extra)) t

namespace Represents

variable {B : BlockParameters k} {l : Vertex n → Level k} {A : SignAliases (Vertex n)}
  {F : Disclosure.Forest (Vertex n)} {K : Disclosure.Known (Vertex n)} {C : Cylinder n k}

/-- At a positive-mass history, reading a representative is exactly the
corresponding forest sign marginal, with no mixture or parameter slack. -/
theorem reveal_mass_eq_forest (h : Represents B l A F K C) {x : Vertex n}
    (hr : A.rep x = x) (ho : A.offset x = true) (extra : Bool) (t : ℝ)
    (hE : 0 < (B.signedWorldLaw t).prob C.holds) (y : Bool) :
    (revealLaw B C x extra t).mass y = F.probability K t x y := by
  let val (τ : Vertex n → Kind k) : ℝ := if (τ x).2 = y then 1 else 0
  have hval : (C.observe (.reveal x extra) y).expectation B t (fun _ => 1) =
      C.expectation B t val := by
    rw [Cylinder.observe, C.expectation_conditionType]
    congr 1
    funext τ
    by_cases hτ : (τ x).2 = y <;> simp [val, hτ]
  unfold revealLaw Script.conditional
  rw [h.read_mass (.reveal x extra) y t hE val hval, F.probability_eq_weight_ratio]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  have he : val (typeOfSigns l (A.actual a)) = pin x y a := by
    simp [val, typeOfSigns, SignAliases.actual, hr, ho, pin]
  rw [he, mul_comm]

end Represents

theorem reveal_mass_eq_forest {s : State n} {l : Vertex n → Level k} (hs : s.Valid l)
    {B : BlockParameters k} {C : Cylinder n k}
    (hRep : Represents B l s.aliases (s.forest B hs.parent_rank) (s.pinned l) C)
    {x : Vertex n} (hr : s.aliases.rep x = x) (extra : Bool) (t : ℝ)
    (hE : 0 < (B.signedWorldLaw t).prob C.holds) (y : Bool) :
    (revealLaw B C x extra t).mass y = (s.forest B hs.parent_rank).probability (s.pinned l) t x y :=
  hRep.reveal_mass_eq_forest hr (hs.offset_true _ hr) extra t hE y

theorem forest_probability_eq_of_pinned (F : Forest (Vertex n)) {K : Known (Vertex n)}
    {t : ℝ} (ht : F.ValidAt t) {x : Vertex n} {r : Bool} (hr : K x = some r) (y : Bool) :
    F.probability K t x y = if y = r then 1 else 0 := by
  have hpin (f : Assignment (Vertex n) → ℝ) := F.mass_pin_known_eq (t := t) (root := none)
    (by simp : x ∈ F.nodes none) hr f
  have hm : (fun a => pin x r a * pin x y a) =
      fun a => (if y = r then 1 else 0) * pin x r a := by
    funext a
    rw [mul_comm, pin_mul_same]
  have hnorm : F.mass K none t (pin x r) = F.mass K none t (fun _ => 1) := by
    simpa only [mul_one] using hpin (fun _ => 1)
  unfold Forest.probability
  rw [← hpin (pin x y), hm, F.mass_const_mul, hnorm, mul_div_assoc,
    div_self (F.mass_one_pos none ht).ne', mul_one]

end

end GreedyMIS.Oracle
