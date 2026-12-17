module

public import GreedyMIS.OracleDisclosureState

@[expose] public section

namespace GreedyMIS.Oracle.State

noncomputable section

open GreedyMIS.Disclosure

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

/-- In the actual state, the terminal-link part of a disclosure budget can
be charged to the level of its disclosed vertex. -/
theorem Valid.disclosureJ_le_levelWeight (hs : s.Valid levels) (S : OracleScales n k)
    (B : BlockParameters k) (x : Vertex n) :
    s.disclosureJ B levels x ≤
      2 * Real.log n ^ 2 *
        (disclosureOmega n k ^ (2 * (k - 1)) / disclosureOmega n k ^ (2 * (levels x).val)) := by
  by_cases hx : s.pinned levels x = none
  · let H := s.disclosurePath B levels x hs hx
    have hstep (j : Fin H.length) :
        (levels (H.toLoadPath.ancestor j)).val ≤ (levels (H.toLoadPath.node j.castSucc)).val + 1 :=
      (hs.hiddenPath_level_step (hs.asKnownPath H) j).1
    have hlevel (j : ℕ) (hj : j ≤ H.length) (hterm : s.terminalIncoming k (H.node j) = true) :
        k - 1 ≤ (levels x).val + j := by
      have hnear : k - 1 ≤ (levels (H.node j)).val := by
        cases he : s.incoming (H.node j) with
        | none => simp [terminalIncoming, he] at hterm
        | some l =>
          have hlast : l.level = k := by simpa [terminalIncoming, he] using hterm
          have hinfo := hs.edge he
          have hmax := hinfo.level_eq
          rcases hinfo.adjacent with ha | ha <;> omega
      have hupper : (levels (H.node j)).val ≤ (levels x).val + j := by
        cases j with
        | zero => simp [H.start]
        | succ j =>
          let i : Fin H.length := ⟨j, by omega⟩
          have h := H.toLoadPath.level_le_source_add (fun v => (levels v).val) hstep i
          change (levels (H.node (j + 1))).val ≤ (levels (H.node 0)).val + (j + 1) at h
          simpa only [H.start] using h
      exact hnear.trans hupper
    have hratio : disclosureRho n k / disclosureOmega n k ≤ 1 / 2 := by
      apply (div_le_iff₀ S.omega_pos).mpr
      unfold disclosureOmega
      have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Real.log n by linarith [S.log_large])
        S.rho_pos.le
      linarith
    rw [State.disclosureJ_eq_linkEnergy hs B hx]
    exact linkEnergy_le_of_terminal_levels H.length k (levels x).val (Real.log n)
      (fun j => s.terminalIncoming k (H.node j)) S.rho_pos.le S.omega_pos S.omega_lt_one.le hratio hlevel
  · rw [State.disclosureJ_eq_zero_of_pinned hx]
    have := S.omega_pos
    positivity

end

end GreedyMIS.Oracle.State
