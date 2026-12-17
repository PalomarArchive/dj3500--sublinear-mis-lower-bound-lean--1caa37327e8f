module

public import GreedyMIS.OracleDisclosureState
public import GreedyMIS.OracleInvariantProgram

@[expose] public section

namespace GreedyMIS.Oracle

noncomputable section

open GreedyMIS.Disclosure

variable {n k : ℕ} {levels : Vertex n → Level k} {s : State n}

namespace State

theorem potential_congr_data {u : State n} (hs : s.Valid levels) (hu : u.Valid levels)
    (B : BlockParameters k) (t : ℝ) (hi : u.incoming = s.incoming)
    (hk : u.pinned levels = s.pinned levels) (hl : u.load = s.load) :
    u.potential B levels t = s.potential B levels t := by
  rw [potential_eq hs, potential_eq hu, hk, hl]
  apply Forest.potential_eq_of_graph_eq
  · funext v
    simp [State.forest, parent, hi]
  · funext v z
    simp [State.forest, coeff, hi]

theorem Valid.potential_touch (hs : s.Valid levels) (B : BlockParameters k) (t : ℝ) (v : Vertex n) :
    (s.touch v).potential B levels t = s.potential B levels t :=
  potential_congr_data hs (hs.touch v) B t (touch_incoming _ _)
    (by funext u; simp [pinned]) (touch_load _ _)

theorem Valid.potential_queried (hs : s.Valid levels) (B : BlockParameters k) (t : ℝ)
    (qs : Finset (Query n)) :
    ({s with queried := qs} : State n).potential B levels t = s.potential B levels t :=
  potential_congr_data hs (hs.queried qs) B t rfl rfl rfl

theorem Passive.potential_eq {u : State n} (hp : s.Passive u) (hs : s.Valid levels)
    (hload : u.load = s.load) (B : BlockParameters k) (t : ℝ) :
    u.potential B levels t = s.potential B levels t := by
  have hk : u.pinned levels = s.pinned levels := by funext v; simp [pinned, hp.known]
  exact potential_congr_data hs (hp.valid levels hs) B t hp.incoming hk hload

theorem Valid.potential_merge (hs : s.Valid levels) (B : BlockParameters k) {x y : Vertex n}
    (ha : s.Attachable x y) (hl : levels x = levels y) (b : Bool) (t : ℝ) :
    (s.merge x y b).potential B levels t = s.potential B levels t := by
  have hs' := hs.merge ha hl b
  by_cases hz : (levels x).val = 0
  · apply potential_congr_data hs hs' B t rfl _ rfl
    funext v
    by_cases hv : v = x
    · subst v
      simp [pinned, hz]
    · have he : (s.merge x y b).known v = s.known v := Function.update_of_ne hv ..
      simp [pinned, he]
  · have hx : 0 < (levels x).val := Nat.pos_of_ne_zero hz
    have hk : s.pinned levels x = none := (pinned_of_level_pos hx).trans ha.hidden
    have hpin : (s.merge x y b).pinned levels = Forest.observe (s.pinned levels) x true := by
      funext v
      by_cases hv : v = x
      · subst v
        have he : (s.merge x y b).known x = some true := Function.update_self ..
        simp [pinned, he, Forest.observe, hz]
      · have he : (s.merge x y b).known v = s.known v := Function.update_of_ne hv ..
        simp [pinned, he, Forest.observe, Function.update_of_ne hv]
    rw [potential_eq hs', potential_eq hs, hpin]
    change ((s.merge x y b).forest B hs'.parent_rank).potential
      (Forest.observe (s.pinned levels) x true) t s.load =
        (s.forest B hs.parent_rank).potential (s.pinned levels) t s.load
    rw [Forest.potential_eq_of_graph_eq _ (s.forest B hs.parent_rank) rfl rfl]
    exact (s.forest B hs.parent_rank).potential_observe_fair_root hk ha.isolated.1 ha.isolated.2
      true t s.load

theorem Valid.potential_connect (hs : s.Valid levels) (B : BlockParameters k) {x y : Vertex n}
    (ha : s.Attachable x y) (hl : positiveNeighbor (levels x) (levels y)) (b : Bool) (t : ℝ) :
    (s.connect x y (max (levels x).val (levels y).val) b).potential B levels t = s.potential B levels t := by
  let u := s.connect x y (max (levels x).val (levels y).val) b
  have hu : u.Valid levels := hs.connect ha hl b
  have hk : s.pinned levels x = none := (pinned_of_level_pos hl.1).trans ha.hidden
  have hne : x ≠ s.aliases.rep y := by
    intro he
    have h := ha.rank_lt
    rw [← he] at h
    exact (Nat.lt_irrefl _) h
  let F := s.forest B hs.parent_rank
  let G := u.forest B hu.parent_rank
  let β (z : ℝ) := GreedyMIS.sign (signMul b (s.aliases.offset y)) *
    B.signedCoupling (max (levels x).val (levels y).val) z
  have hp : G.parent = Function.update F.parent x (some (s.aliases.rep y)) := by
    funext v
    change (Function.update s.incoming x (some ⟨s.aliases.rep y, signMul b (s.aliases.offset y),
      max (levels x).val (levels y).val⟩) v).map Link.parent =
      Function.update s.parent x (some (s.aliases.rep y)) v
    by_cases hv : v = x
    · subst v
      simp
    · simp [parent, Function.update_of_ne hv]
  have hβ : G.beta = Function.update F.beta x β := by
    funext v z
    change u.coeff B v z = Function.update (s.coeff B) x β v z
    have he : u.incoming v = Function.update s.incoming x
        (some ⟨s.aliases.rep y, signMul b (s.aliases.offset y), max (levels x).val (levels y).val⟩) v := rfl
    by_cases hv : v = x
    · subst v
      simp [β, coeff, he]
    · simp [coeff, he, Function.update_of_ne hv]
  change u.potential B levels t = s.potential B levels t
  rw [potential_eq hu, potential_eq hs]
  exact F.potential_insert_leaf_eq G hne ha.isolated.2 β hp hβ hk ha.isolated.1 t s.load s.load
    (fun _ _ => rfl)

end State

theorem potential_materialize (hs : s.Valid levels) (B : BlockParameters k) (t : ℝ) (e : Query n) :
    (materialize s e).potential B levels t = s.potential B levels t := by
  cases h : freshChild s e with
  | none => simp [materialize, h]
  | some x =>
    simp only [materialize, h]
    exact ((hs.touch _).potential_touch B t x).trans (hs.potential_touch B t _)

/-- Every non-disclosure operation preserves the actual field potential;
touches inserted before a read are handled by `potential_materialize`. -/
theorem Operation.potential_advance_of_not_reveal (hs : s.Valid levels) (B : BlockParameters k)
    (t ρ : ℝ) {op : Operation n} (h : op.Legal levels s)
    (hn : ∀ x extra, op ≠ .reveal x extra) (b : Bool) :
    (op.advance levels ρ s b).potential B levels t = s.potential B levels t := by
  cases op with
  | done => rfl
  | hit e =>
    cases b
    · exact hs.potential_queried B t _
    · rfl
  | keep e => exact hs.potential_queried B t _
  | reveal x extra => exact (hn x extra rfl).elim
  | product e fresh noisy =>
    cases fresh with
    | none => rfl
    | some x =>
      obtain ⟨_, hi, hnoisy, _, _, hx, ha⟩ := h
      cases noisy with
      | false =>
        have he : levels e.left = levels e.right := by
          by_contra hne
          simp [hne] at hnoisy
        have hl : levels x = levels (other e x) := by
          rcases other_eq hx with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
          · simpa only [hh] using he
          · simpa only [hh] using he.symm
        exact hs.potential_merge B ha hl b t
      | true =>
        have he : levels e.left ≠ levels e.right := of_decide_eq_true hnoisy.symm
        have hp : positiveNeighbor (levels e.left) (levels e.right) :=
          ⟨hi.1, hi.2.1, hi.2.2.resolve_left he⟩
        rcases other_eq hx with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
        · have hp' : positiveNeighbor (levels e.left) (levels (other e e.left)) := by
            simpa only [hh] using hp
          simpa [Operation.advance, hh] using hs.potential_connect B ha hp' b t
        · have hp' : positiveNeighbor (levels e.right) (levels (other e e.right)) := by
            rw [hh]
            exact ⟨hp.2.1, hp.1, hp.2.2.elim Or.inr Or.inl⟩
          simpa [Operation.advance, hh, max_comm] using hs.potential_connect B ha hp' b t

end

end GreedyMIS.Oracle
