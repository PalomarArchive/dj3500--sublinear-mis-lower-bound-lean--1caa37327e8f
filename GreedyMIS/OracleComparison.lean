module

public import GreedyMIS.OracleMixing
public import GreedyMIS.OracleScales
public import GreedyMIS.OracleLocalInformation
public import GreedyMIS.Result
import Mathlib.Tactic

/-! Passing from the conditional oracle experiments to tests of the original
adjacency transcript. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

open BlockParameters

variable {n k : ℕ}

def typeLevels (τ : Vertex n → Kind k) : Vertex n → Level k := fun v => (τ v).1

def worldLevels (w : OracleWorld n k) : Vertex n → Level k := typeLevels w.1

def levelLaw (B : BlockParameters k) : FiniteLaw (Vertex n → Level k) :=
  B.typeAssignmentLaw.map typeLevels

theorem signedWorldLaw_map_levels (B : BlockParameters k) (t : ℝ) :
    (B.signedWorldLaw t).map worldLevels = levelLaw (n := n) B := by
  apply FiniteLaw.eq_of_mass_eq
  intro l
  rw [levelLaw, FiniteLaw.mass_map_eq_prob, FiniteLaw.mass_map_eq_prob, signedWorldLaw]
  exact FiniteLaw.prob_joint_left _ _ (fun τ => typeLevels τ = l)

def paperBase (S : ValidScales n k) : BlockParameters k :=
  S.block ⟨le_rfl, S.alternative_nonneg⟩

theorem signedWorldLaw_graph_endpoint (S : OracleScales n k) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (alternative n k)) :
    ((paperBase S.valid).signedWorldLaw t).map (fun w : OracleWorld n k => w.forget.graph) =
      (S.valid.block ht).graphLaw := by
  have hth : t ≤ 1 / 2 := ht.2.trans (S.valid.alternative_le_theta.trans S.theta_lt_half.le)
  rw [signed_worldLaw_at _ S.valid.levels.1 t ht.1 hth]
  rw [show (fun w : OracleWorld n k => w.forget.graph) =
    World.graph ∘ (BlockParameters.OracleWorld.forget (n := n) (k := k)) from rfl,
    ← FiniteLaw.map_comp, oracleWorldLaw_forget]
  rfl

abbrev paperScript (T : Tree n Bool) (l : Vertex n → Level k) : Program n k Bool :=
  enhance l (disclosureRho n k) T State.empty

def paperExperiment (S : ValidScales n k) (T : Tree n Bool) (l : Vertex n → Level k) :
    Experiment Bool :=
  (paperScript T l).experiment (paperBase S).signedWorldLaw (oracleScore (paperBase S))
    (fun w => worldLevels w = l)

theorem average_paperExperiment_test (S : OracleScales n k) (T : Tree n Bool) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (alternative n k)) :
    (levelLaw (paperBase S.valid)).expect (fun l =>
      let E := paperExperiment S.valid T l
      (E.leafLaw t).prob (fun a => E.output a = true)) =
      ((S.valid.block ht).graphLaw).prob (fun G => T.eval G = true) := by
  rw [← signedWorldLaw_map_levels (paperBase S.valid) t]
  have h := Script.averageClass_test (fun l => paperScript T l) (paperBase S.valid).signedWorldLaw
    (oracleScore (paperBase S.valid)) t worldLevels (· = true)
  change _ = _
  rw [show (fun l =>
      let E := paperExperiment S.valid T l
      (E.leafLaw t).prob (fun a => E.output a = true)) = fun l =>
      (let E := (paperScript T l).experiment (paperBase S.valid).signedWorldLaw
        (oracleScore (paperBase S.valid)) (fun w => worldLevels w = l)
       (E.leafLaw t).prob ((· = true) ∘ E.output)) from rfl]
  rw [h]
  rw [← signedWorldLaw_graph_endpoint S t ht, FiniteLaw.prob_map]
  apply FiniteLaw.prob_congr
  intro w
  simp only [Function.comp_apply, paperScript, run_enhance]

theorem graphTest_le_of_average_information (S : OracleScales n k) (hn : 0 < n) (T : Tree n Bool)
    (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Set.Icc 0 (alternative n k), ∀ l, (paperExperiment S.valid T l).Differentiates t)
    (hinfo : ∀ t ∈ Set.Icc 0 (alternative n k),
      (levelLaw (paperBase S.valid)).expect (fun l =>
        let E := paperExperiment S.valid T l
        (E.leafLaw t).information (E.leafScore t)) ≤ C * informationScale n k) :
    |(altGraphLaw S.valid).prob (fun G => T.eval G = true) -
        (nullGraphLaw S.valid).prob (fun G => T.eval G = true)| ≤
      Real.sqrt C / (2 * Real.log n) := by
  let H := alternative n k
  have hH : 0 ≤ H := S.valid.alternative_nonneg
  have hb := FiniteLaw.average_test_sub_le_of_information
    (Y := fun l => (paperExperiment S.valid T l).Leaf)
    (levelLaw (paperBase S.valid))
    (fun l => (paperExperiment S.valid T l).leafLaw)
    (fun l => (paperExperiment S.valid T l).leafScore)
    (fun l a => (paperExperiment S.valid T l).output a = true) hH
    (fun t ht l => (paperExperiment S.valid T l).hasScore t (hd t ht l)) hinfo
  rw [average_paperExperiment_test S T H ⟨hH, le_rfl⟩,
    average_paperExperiment_test S T 0 ⟨le_rfl, hH⟩] at hb
  exact hb.trans (infoScale_to_testRate S.valid hn C hC)

end
end GreedyMIS.Oracle
