module

public import GreedyMIS.OracleDisclosure
public import GreedyMIS.OracleScore

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

theorem oracleScore_reveal_eq (B : BlockParameters k) (s : State n) (C : Cylinder n k)
    (x : Vertex n) (extra : Bool) (t : ℝ) :
    oracleScore B ⟨s, .reveal x extra⟩ C.holds (readOf (.reveal x extra)) t =
      revealScore B C x extra t := rfl

theorem legal_reveal_oracleScore (S : OracleScales n k) (B : BlockParameters k)
    (hB : B.θ = theta n k) (hs : s.Valid levels) {C : Cylinder n k}
    (hRep : Represents B levels s.aliases (s.forest B hs.parent_rank) (s.pinned levels) C)
    {x : Vertex n} {extra : Bool} (hl : (Operation.reveal x extra).Legal levels s)
    {t : ℝ} (ht : |t| ≤ theta n k) :
    let score := oracleScore B ⟨s, .reveal x extra⟩ C.holds (readOf (.reveal x extra)) t
    FiniteLaw.HasScore (Script.conditional B.signedWorldLaw C.holds (readOf (.reveal x extra))) t score ∧
      ((B.signedWorldLaw t).conditionalRead C.holds (readOf (.reveal x extra))).information score ≤
        64 * (s.disclosureD B levels x t + s.disclosureJ B levels x) := by
  exact legal_reveal_score S B hB hs hRep hl ht

end

end GreedyMIS.Oracle
