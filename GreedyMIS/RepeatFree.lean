module

public import GreedyMIS.Model
import Mathlib.Tactic

@[expose] public section

namespace GreedyMIS.Tree

variable {n : ℕ} {α : Type*}

/-- No query is repeated even on a branch that does not correspond to a graph. -/
def NorepeatFrom : Tree n α → Finset (Query n) → Prop
  | .stop _, _ => True
  | .ask e next, seen => e ∉ seen ∧ ∀ b, (next b).NorepeatFrom (insert e seen)

theorem withoutRepeats_norepeatFrom (T : Tree n α) (cache : List (Query n × Bool)) :
    (T.withoutRepeats cache).NorepeatFrom (cache.map Prod.fst).toFinset := by
  induction T generalizing cache with
  | stop => trivial
  | ask e next ih =>
    rw [withoutRepeats]
    split
    · exact ih _ _
    · rename_i h
      refine ⟨?_, fun b => ?_⟩
      · intro he
        obtain ⟨p, hp, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        have hne := List.lookup_eq_none_iff.mp h p hp
        rw [heq] at hne
        simp at hne
      · simpa only [List.map_cons, List.toFinset_cons] using ih b ((e, b) :: cache)

end GreedyMIS.Tree
