module

public import GreedyMIS.ConcentrationGraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Degree concentration from first-stage hits and the resulting size promise. -/

open Classical
open scoped BigOperators

@[expose] public section

namespace GreedyMIS

open Concentration

noncomputable section

private theorem pair_right_eq {n : ℕ} {u v w : Vertex n} {hv : v ≠ u} {hw : w ≠ u}
    (h : pair u v hv.symm = pair u w hw.symm) : v = w := by
  have he : Sym2.mk u v = Sym2.mk u w := congrArg (fun e : Query n => e.val) h
  rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact (hv h).elim

def incidentEmbedding {n : ℕ} (u : Vertex n) :
    {v // v ∈ (Finset.univ : Finset (Vertex n)).erase u} ↪ Query n where
  toFun v := pair u v.val ((Finset.mem_erase.mp v.property).1.symm)
  inj' v w h := by
    exact Subtype.ext (pair_right_eq
      (hv := (Finset.mem_erase.mp v.property).1) (hw := (Finset.mem_erase.mp w.property).1) h)

/-- Candidate queries incident to a vertex, with no duplicate pair. -/
def incidentQueries {n : ℕ} (u : Vertex n) : Finset (Query n) :=
  ((Finset.univ : Finset (Vertex n)).erase u).attach.map (incidentEmbedding u)

theorem card_incidentQueries_le {n : ℕ} (u : Vertex n) : (incidentQueries u).card ≤ n := by
  simpa only [incidentQueries, Finset.card_map, Finset.card_attach, Fintype.card_fin] using
    Finset.card_le_univ ((Finset.univ : Finset (Vertex n)).erase u)

/-- Number of incident pairs whose graph (or hit) bit is true. -/
def incidentEdgeCount {n : ℕ} (G : Graph n) (u : Vertex n) : ℕ :=
  ((incidentQueries u).filter fun e => G e = true).card

private theorem degree_eq_incidentEdgeCount {n : ℕ} (G : Graph n) (u : Vertex n) :
    G.simple.degree u = incidentEdgeCount G u := by
  rw [← G.simple.card_neighborFinset_eq_degree, incidentEdgeCount]
  have hadj (v : Vertex n) (hv : v ∈ G.simple.neighborFinset u) : G.simple.Adj u v :=
    (G.simple.mem_neighborFinset u v).mp hv
  refine Finset.card_bij (fun v hv => pair u v (hadj v hv).ne) ?_ ?_ ?_
  · intro v hv
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hmem : v ∈ (Finset.univ : Finset (Vertex n)).erase u := by
        simp [(hadj v hv).ne.symm]
      exact Finset.mem_map.mpr ⟨⟨v, hmem⟩, by simp, rfl⟩
    · exact (hadj v hv).choose_spec
  · intro v hv w hw he
    exact pair_right_eq (hv := (hadj v hv).ne.symm) (hw := (hadj w hw).ne.symm) he
  · intro e he
    obtain ⟨he, hbit⟩ := Finset.mem_filter.mp he
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp he
    have hv : v.val ∈ G.simple.neighborFinset u :=
      (G.simple.mem_neighborFinset u v.val).mpr
        ⟨(Finset.mem_erase.mp v.property).1.symm, hbit⟩
    exact ⟨v.val, hv, rfl⟩

theorem world_degree_le_incident_hits {n k : ℕ} (w : World n k) (v : Vertex n) :
    w.graph.simple.degree v ≤ incidentEdgeCount w.2.1 v := by
  rw [degree_eq_incidentEdgeCount]
  apply Finset.card_le_card
  intro e he
  obtain ⟨hm, hh⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hm, (Bool.and_eq_true_iff.mp hh).1⟩

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

theorem worldLaw_prob_hits (E : Graph n → Prop) :
    B.worldLaw.prob (fun w : World n k => E w.2.1) = B.hitGraphLaw.prob E := by
  have h (t : Vertex n → Kind k) :
      ((B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw t))).prob
        (fun a => E a.1) = B.hitGraphLaw.prob E := by
    rw [FiniteLaw.prob_joint]
    unfold FiniteLaw.prob
    apply congrArg (B.hitGraphLaw (n := n)).expect
    funext a
    exact (FiniteLaw.pi (B.retentionLaw t)).expect_const (if E a then 1 else 0)
  change ((B.typeAssignmentLaw (n := n)).joint (fun t =>
    (B.hitGraphLaw (n := n)).joint (fun _ => FiniteLaw.pi (B.retentionLaw t)))).prob
      (fun w : World n k => E w.2.1) = _
  rw [FiniteLaw.prob_joint]
  simp [h]

theorem hitGraphLaw_prob_hit (e : Query n) : B.hitGraphLaw.prob (fun H => H e = true) = B.p := by
  rw [hitGraphLaw, FiniteLaw.prob_pi_coord _ e (fun _ b => b = true), FiniteLaw.prob_singleton]
  rfl

/-- Chernoff tail for the number of hits incident to one vertex. -/
theorem hitGraphLaw_prob_incident_ge (v : Vertex n) {d : ℝ} (hd : (n : ℝ) * B.p ≤ d) :
    B.hitGraphLaw.prob (fun H => 2 * d ≤ (incidentEdgeCount H v : ℝ)) ≤
      (Real.exp 1 / 4) ^ d := by
  let P := B.hitGraphLaw (n := n)
  have hInd : IndependentEvents P.mass (fun e H => H e = true) :=
    FiniteLaw.independentEvents_pi_coords (fun _ : Query n =>
      FiniteLaw.bernoulli B.p B.p_nonneg B.p_le_one) (fun _ b => b = true)
  have hmean : ∑ e ∈ incidentQueries v, eventProb P.mass (fun H => H e = true) ≤ d := by
    simp only [← FiniteLaw.prob_eq_eventProb, P, B.hitGraphLaw_prob_hit,
      Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_incidentQueries_le v) B.p_nonneg).trans hd
  have hc (H : Graph n) :
      (incidentEdgeCount H v : ℝ) = ∑ e ∈ incidentQueries v, indicator (fun H => H e = true) H := by
    simp only [incidentEdgeCount, indicator, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun e _ => by by_cases h : H e = true <;> simp [h]
  simpa only [FiniteLaw.prob_eq_eventProb, hc] using
    bernoulli_tail_ge_two_mul_rpow P.nonneg hInd (incidentQueries v) hmean

/-- Union bound for the maximum final graph degree, using only hit bits. -/
theorem worldLaw_prob_large_degree_le {d : ℝ} (hd : (n : ℝ) * B.p ≤ d) :
    B.worldLaw.prob (fun w : World n k => ∃ v, 2 * d < (w.graph.simple.degree v : ℝ)) ≤
      (n : ℝ) * (Real.exp 1 / 4) ^ d := by
  let P := B.worldLaw (n := n)
  refine (P.prob_exists_fintype_le (fun v w => 2 * d < (w.graph.simple.degree v : ℝ))).trans ?_
  calc
    _ ≤ ∑ _v : Vertex n, (Real.exp 1 / 4) ^ d := by
      refine Finset.sum_le_sum fun v _ => (P.prob_mono (F := fun w =>
        2 * d ≤ (incidentEdgeCount w.2.1 v : ℝ)) (fun w h => ?_)).trans ?_
      · exact h.le.trans (by exact_mod_cast world_degree_le_incident_hits w v)
      · change B.worldLaw.prob (fun w : World n k => 2 * d ≤ (incidentEdgeCount w.2.1 v : ℝ)) ≤ _
        rw [B.worldLaw_prob_hits (fun H => 2 * d ≤ (incidentEdgeCount H v : ℝ))]
        exact B.hitGraphLaw_prob_incident_ge v hd
    _ = _ := by simp

private theorem degreeScale_pos_of_pos (hn : 0 < n) : 0 < degreeScale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem vertexCount_mul_hitRate (hn : 0 < n) : (n : ℝ) * hitRate n = degreeScale n := by
  have hd : 0 < degreeScale n := degreeScale_pos_of_pos hn
  have hpow : degreeScale n ^ 3 = (n : ℝ) := by
    rw [degreeScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hitRate, ← hpow]
  field_simp [hd.ne']

private theorem inv_hitRate_eq : (hitRate n)⁻¹ = (n : ℝ) ^ (2 / 3 : ℝ) := by
  rw [hitRate, inv_inv, degreeScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  norm_num

theorem worldLaw_prob_degree_failure_le (hn : 0 < n) (hp : B.p = hitRate n) :
    B.worldLaw.prob (fun w : World n k => ∃ v,
      2 * degreeScale n < (w.graph.simple.degree v : ℝ)) ≤
      (n : ℝ) * (Real.exp 1 / 4) ^ degreeScale n :=
  B.worldLaw_prob_large_degree_le (by rw [hp, vertexCount_mul_hitRate hn])

end BlockParameters

private theorem sum_typeCount {n k : ℕ} (types : Vertex n → Kind k) (I : Finset (Vertex n)) :
    ∑ τ : Kind k, typeCount types I τ = I.card := by
  have hcover : (Finset.univ : Finset (Kind k)).biUnion (typeSlice types I) = I := by
    ext v
    simp
  have hdis : (↑(Finset.univ : Finset (Kind k)) : Set (Kind k)).PairwiseDisjoint
      (typeSlice types I) := by
    intro τ _ ν _ hτν
    refine Finset.disjoint_left.mpr fun v hτ hν => hτν ?_
    exact ((mem_typeSlice types I τ v).mp hτ).2.symm.trans ((mem_typeSlice types I ν v).mp hν).2
  have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Kind k)))
    (t := typeSlice types I) hdis
  rw [hcover] at hcard
  exact hcard.symm

namespace BlockParameters

variable {n k : ℕ} (B : BlockParameters k)

private theorem sum_levelCaps :
    (∑ i : Level k, 12 * B.L / within B.L k i) = 12 * ((k : ℝ) * B.L ^ 3 + B.L ^ 7) := by
  have hi (i : Fin k) : 12 * B.L / within B.L k i.castSucc = 12 * B.L ^ 3 := by
    simp only [within, Fin.val_castSucc, ne_of_lt i.isLt, ite_false, div_inv_eq_mul]
    ring
  have hlast : 12 * B.L / within B.L k (Fin.last k) = 12 * B.L ^ 7 := by
    simp only [within, Fin.val_last, ite_true, div_inv_eq_mul]
    ring
  rw [Fin.sum_univ_castSucc]
  simp only [hi, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Degree and independent-set caps imply the actual deterministic input promise. -/
theorem promised_of_caps_and_degree {types : Vertex n → Kind k} {G : Graph n} (hn : 0 < n)
    (hp : B.p = hitRate n) (hL : B.L = Real.log n) (hk : (k : ℝ) ≤ B.L ^ 4)
    (hc : B.HasIndependentSetCaps types G)
    (hd : ∀ v, (G.simple.degree v : ℝ) ≤ 2 * degreeScale n) :
    Promised G := by
  refine ⟨hd, fun I hI => ⟨?_, ?_⟩⟩
  · have hD : 0 < 2 * degreeScale n + 1 := by
      have h := degreeScale_pos_of_pos hn
      positivity
    exact (div_le_iff₀ hD).mpr (hI.card_mul_degree_bound _ hd)
  · have hp₀ : 0 < B.p := by
      have h := degreeScale_pos_of_pos hn
      rw [hp, hitRate]
      positivity
    have hcounts : (∑ i : Level k,
        ((typeCount types I (i, false) : ℝ) + (typeCount types I (i, true) : ℝ))) = I.card := by
      have h : (∑ i : Level k,
          (typeCount types I (i, false) + typeCount types I (i, true))) = I.card := by
        simpa [Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using sum_typeCount types I
      exact_mod_cast h
    have hupper : B.p * (I.card : ℝ) ≤ 24 * B.L ^ 7 := by
      calc
        _ = ∑ i : Level k, B.p *
            ((typeCount types I (i, false) : ℝ) + (typeCount types I (i, true) : ℝ)) := by
          rw [← Finset.mul_sum, hcounts]
        _ ≤ ∑ i : Level k, 12 * B.L / within B.L k i :=
          Finset.sum_le_sum fun i _ => (hc I hI.1 i).1
        _ = 12 * ((k : ℝ) * B.L ^ 3 + B.L ^ 7) := B.sum_levelCaps
        _ ≤ _ := by
          have hL₀ : 0 ≤ B.L := by linarith [B.log_ge_two]
          nlinarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hL₀ 3)]
    calc
      _ ≤ 24 * B.L ^ 7 / B.p := (le_div_iff₀ hp₀).mpr (by rwa [mul_comm])
      _ = _ := by rw [div_eq_mul_inv, hp, inv_hitRate_eq, hL]; ring

/-- Finite failure probability for the graph promise under the paper's parameters. -/
theorem graphLaw_prob_not_promised_le (hn : 0 < n) (hp : B.p = hitRate n)
    (hL : B.L = Real.log n) (hk : (k : ℝ) ≤ B.L ^ 4) :
    B.graphLaw.prob (fun G : Graph n => ¬ Promised G) ≤
      B.capFailureBound n + (n : ℝ) * (Real.exp 1 / 4) ^ degreeScale n := by
  have hp₀ : 0 < B.p := by
    have h := degreeScale_pos_of_pos hn
    rw [hp, hitRate]
    positivity
  let P := B.worldLaw (n := n)
  let E (w : World n k) := ¬ B.HasIndependentSetCaps w.1 w.graph
  let F (w : World n k) := ∃ v, 2 * degreeScale n < (w.graph.simple.degree v : ℝ)
  have hsub (w : World n k) (hw : ¬ Promised w.graph) : E w ∨ F w := by
    by_cases h : B.HasIndependentSetCaps w.1 w.graph
    · apply Or.inr
      by_contra hf
      exact hw (B.promised_of_caps_and_degree hn hp hL hk h
        (fun v => le_of_not_gt (fun hv => hf ⟨v, hv⟩)))
    · exact Or.inl h
  rw [graphLaw, FiniteLaw.prob_map]
  exact (P.prob_mono hsub).trans ((P.prob_or_le E F).trans
    (add_le_add (B.worldLaw_prob_not_independentSetCaps_le hp₀) (B.worldLaw_prob_degree_failure_le hn hp)))

theorem graphLaw_prob_not_promised_le_of_allowed (hn : 0 < n) (hp : B.p = hitRate n)
    (hL : B.L = Real.log n) (hk : allowedLevelCount n k) :
    B.graphLaw.prob (fun G : Graph n => ¬ Promised G) ≤
      B.capFailureBound n + (n : ℝ) * (Real.exp 1 / 4) ^ degreeScale n := by
  have hL₀ : 0 ≤ B.L := by linarith [B.log_ge_two]
  have hl : (1 / 2 : ℝ) ≤ Real.log B.L := by
    have h₂ := Real.log_two_gt_d9
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) B.log_ge_two
    linarith
  have hdiv : B.L / Real.log B.L ≤ B.L ^ 2 := by
    refine (div_le_iff₀ (by linarith)).mpr ?_
    calc
      B.L ≤ B.L ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_right B.log_ge_two hL₀]
      _ = B.L ^ 2 * (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (sq_nonneg B.L)
  have hs : Real.sqrt (B.L / Real.log B.L) ≤ B.L := by
    simpa only [Real.sqrt_sq hL₀] using Real.sqrt_le_sqrt hdiv
  have hpow : B.L ≤ B.L ^ 4 := le_self_pow₀ (by linarith [B.log_ge_two]) (by decide)
  have hk' : (k : ℝ) ≤ Real.sqrt (B.L / Real.log B.L) := by rw [hL]; exact hk.2
  exact B.graphLaw_prob_not_promised_le hn hp hL (hk'.trans (hs.trans hpow))

end BlockParameters
end
end GreedyMIS
