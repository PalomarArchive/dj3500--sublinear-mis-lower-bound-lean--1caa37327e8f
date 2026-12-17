module

public import GreedyMIS.StochasticScanHistory
public import GreedyMIS.StochasticScanCylinder
public import GreedyMIS.ScanDynamicsError
public import GreedyMIS.ConcentrationDrift

/-! Actual and ideal acceptance probabilities along the chosen greedy order. -/

@[expose] public section

namespace GreedyMIS

open scoped BigOperators Sym2
open Classical

noncomputable section

variable {n k : ℕ} {α : Type*}

def scanPosition (π : Order n) : Vertex n ↪ ℕ :=
  π.symm.toEmbedding.trans Fin.valEmbedding

@[simp] theorem scanPosition_apply (π : Order n) (v : Vertex n) :
    scanPosition π v = (π.symm v).val := rfl

@[simp] theorem scanPosition_order (π : Order n) (b : Vertex n) :
    scanPosition π (π b) = b.val := by simp

@[simp] theorem scanOrder_at_position (π : Order n) (v : Vertex n)
    (h : scanPosition π v < n) : π ⟨scanPosition π v, h⟩ = v := by
  change π (π.symm v) = v
  simp

theorem scanPosition_lt (π : Order n) (v : Vertex n) : scanPosition π v < n :=
  (π.symm v).isLt

def scanPairAt (π : Order n) {b t : ℕ} (hb : b < t) (ht : t < n) : Query n :=
  pair (π ⟨t, ht⟩) (π ⟨b, hb.trans ht⟩) (fun h => hb.ne (congrArg Fin.val (π.injective h)).symm)

theorem endpoints_scanPairAt (π : Order n) {b t : ℕ} (hb : b < t) (ht : t < n) (u : Vertex n) :
    u ∈ (scanPairAt π hb ht).val ↔ u = π ⟨t, ht⟩ ∨ u = π ⟨b, hb.trans ht⟩ := by
  unfold scanPairAt
  exact endpoints_pair _

def scanPairPositions (π : Order n) (e : Query n) : ℕ × ℕ :=
  Sym2.lift ⟨fun u v => (min (scanPosition π u) (scanPosition π v),
    max (scanPosition π u) (scanPosition π v)), fun _ _ => Prod.ext (min_comm _ _) (max_comm _ _)⟩ e.val

@[simp] theorem scanPairPositions_pairAt (π : Order n) {b t : ℕ} (hb : b < t) (ht : t < n) :
    scanPairPositions π (scanPairAt π hb ht) = (b, t) := by
  unfold scanPairPositions scanPairAt pair
  simp only [Sym2.lift_mk, scanPosition_order, min_eq_right hb.le, max_eq_left hb.le]

private theorem scanPairAt_inj (π : Order n) {t : ℕ} (ht : t < n) {b b' : ℕ}
    (hb : b < t) (hb' : b' < t) (he : scanPairAt π hb ht = scanPairAt π hb' ht) : b = b' := by
  simpa only [scanPairPositions_pairAt] using congrArg (fun e => (scanPairPositions π e).1) he

private theorem not_adj_iff_pair_false (G : Graph n) {a u : Vertex n} (hne : a ≠ u) :
    ¬ G.simple.Adj u a ↔ G (pair a u hne) = false := by
  cases he : G (pair a u hne)
  · exact ⟨fun _ => rfl, fun _ h => by
      obtain ⟨_, hb⟩ := h.symm
      rw [he] at hb
      contradiction⟩
  · simp only [Bool.true_eq_false, iff_false, not_not]
    exact (show G.simple.Adj a u from ⟨hne, he⟩).symm

namespace World

variable (T : Tree n α) (order : α → Order n)

def scanTouchedAt (w : World n k) (t : ℕ) : Bool :=
  if ht : t < n then decide (scanOrder T order w ⟨t, ht⟩ ∈ (w.queryMask T).types) else false

theorem scanTouchedAt_eq_true_iff (w : World n k) {t : ℕ} (ht : t < n) :
    scanTouchedAt T order w t = true ↔ scanOrder T order w ⟨t, ht⟩ ∈ (w.queryMask T).types := by
  simp [scanTouchedAt, ht]

theorem scanTouchedAt_eq_false_iff (w : World n k) {t : ℕ} (ht : t < n) :
    scanTouchedAt T order w t = false ↔ scanOrder T order w ⟨t, ht⟩ ∉ (w.queryMask T).types := by
  rw [← Bool.not_eq_true, scanTouchedAt_eq_true_iff T order w ht]

def scanAcceptedPositions (w : World n k) (t : ℕ) : Finset ℕ :=
  (scanAccepted T order w t).map (scanPosition (scanOrder T order w))

theorem scanAcceptedPositions_lt (w : World n k) {t b : ℕ}
    (hb : b ∈ scanAcceptedPositions T order w t) : b < t := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
  exact mem_scanVertices.mp (greedyPrefix_subset _ _ _ hu)

theorem mem_scanAcceptedPositions (w : World n k) {t b : ℕ} (hb : b < n) :
    b ∈ scanAcceptedPositions T order w t ↔
      scanOrder T order w ⟨b, hb⟩ ∈ scanAccepted T order w t := by
  constructor
  · intro hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hm
    simpa using hu
  · intro hu
    exact Finset.mem_map.mpr ⟨_, hu, scanPosition_order _ _⟩

def scanQueriedPositions (w : World n k) : Finset (ℕ × ℕ) :=
  (w.queried T).image (scanPairPositions (scanOrder T order w))

theorem scanQueriedPositions_card_le (w : World n k) :
    (scanQueriedPositions T order w).card ≤ T.depth := by
  refine Finset.card_image_le.trans ?_
  unfold queried
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, T.transcript_length_eq_cost]
  exact T.cost_le_depth w.graph

def scanPrequeried (w : World n k) (t b : ℕ) : Prop :=
  ∃ (hb : b < t) (ht : t < n), scanPairAt (scanOrder T order w) hb ht ∈ w.queried T

/-- At an untouched arrival, the already queried earlier blockers are misses. -/
def scanOmitted (w : World n k) (t : ℕ) : Finset ℕ :=
  (scanAcceptedPositions T order w t).filter (scanPrequeried T order w t)

def scanAvoid (B : BlockParameters k) (w : World n k) (b : ℕ) (τ : Kind k) : ℝ :=
  1 - B.p * kernel B.L B.θ B.h τ (scanKindAt T order w b)

theorem scanAvoid_nonneg (B : BlockParameters k) (w : World n k) (b : ℕ) (τ : Kind k) :
    0 ≤ scanAvoid T order B w b τ := by
  have h := (kernel_mem_Icc B.log_ge_two B.theta_nonneg B.theta_le_one B.h_nonneg B.h_le_one
    τ (scanKindAt T order w b)).2
  unfold scanAvoid
  calc
    0 ≤ 1 - B.p := sub_nonneg.mpr B.p_le_one
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h B.p_nonneg]

theorem scanAvoid_le_one (B : BlockParameters k) (w : World n k) (b : ℕ) (τ : Kind k) :
    scanAvoid T order B w b τ ≤ 1 := by
  have h := (kernel_mem_Icc B.log_ge_two B.theta_nonneg B.theta_le_one B.h_nonneg B.h_le_one
    τ (scanKindAt T order w b)).1
  exact sub_le_self _ (mul_nonneg B.p_nonneg h)

theorem scanAvoid_cost (B : BlockParameters k) (w : World n k) (b : ℕ) (τ : Kind k) :
    1 - scanAvoid T order B w b τ ≤ B.p := by
  have h := (kernel_mem_Icc B.log_ge_two B.theta_nonneg B.theta_le_one B.h_nonneg B.h_le_one
    τ (scanKindAt T order w b)).2
  unfold scanAvoid
  linarith [mul_le_mul_of_nonneg_left h B.p_nonneg]

def scanIdeal (B : BlockParameters k) (w : World n k) (t : ℕ) (τ : Kind k) : ℝ :=
  kindMass B.s τ * ∏ b ∈ scanAcceptedPositions T order w t, scanAvoid T order B w b τ

/-- The conditional acceptance probability on the actual prefix cylinder. -/
def scanActual (B : BlockParameters k) (w : World n k) (t : ℕ) (τ : Kind k) : ℝ :=
  B.worldLaw.prob (fun x => (scanMask T order w t).Matches w x ∧ scanAcceptEvent T order x t τ) /
    B.worldLaw.prob ((scanMask T order w t).Matches w)

theorem scanActual_eq_conditionalMean (B : BlockParameters k) (w : World n k)
    (t : ℕ) (τ : Kind k) :
    scanActual T order B w t τ =
      Concentration.conditionalMean B.worldLaw.mass (scanHistory T order t)
        (Concentration.indicator fun x => scanAcceptEvent T order x t τ) (scanHistory T order t w) := by
  rw [Concentration.conditionalMean_indicator]
  simp only [← FiniteLaw.prob_eq_eventProb, scanHistory_eq_iff, scanActual]

theorem scanActual_nonneg (B : BlockParameters k) (w : World n k) (t : ℕ) (τ : Kind k) :
    0 ≤ scanActual T order B w t τ :=
  div_nonneg (B.worldLaw.prob_nonneg _) (B.worldLaw.prob_nonneg _)

theorem scanActual_le_one (B : BlockParameters k) (w : World n k) (t : ℕ) (τ : Kind k) :
    scanActual T order B w t τ ≤ 1 := by
  unfold scanActual
  rcases (B.worldLaw.prob_nonneg ((scanMask T order w t).Matches w)).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · rw [div_le_one₀ h]
    exact B.worldLaw.prob_mono fun _ hx => hx.1

theorem scanActual_eq_zero_of_touched (B : BlockParameters k) {w : World n k} {t : ℕ}
    (ht : t < n) (hTouch : scanTouchedAt T order w t = true)
    {τ : Kind k} (hτ : scanKindAt T order w t ≠ τ) : scanActual T order B w t τ = 0 := by
  unfold scanActual
  suffices hh : B.worldLaw.prob
      (fun x => (scanMask T order w t).Matches w x ∧ scanAcceptEvent T order x t τ) = 0 by
    rw [hh, zero_div]
  rw [B.worldLaw.prob_congr (F := fun _ => False), FiniteLaw.prob_false]
  intro x
  refine ⟨fun ⟨hx, hA⟩ => hτ ?_, False.elim⟩
  have hmem := (scanTouchedAt_eq_true_iff T order w ht).mp hTouch
  have hk : scanKindAt T order x t = scanKindAt T order w t := by
    unfold scanKindAt
    rw [dite_eq_left ht, dite_eq_left ht, scanOrder_eq_of_matches T order hx]
    exact hx.1 _ (Finset.mem_union_left _ hmem)
  rw [scanAcceptEvent, dite_eq_left ht, hk] at hA
  exact hA.2

theorem scanActual_touched_bound (B : BlockParameters k) {w : World n k} {t : ℕ}
    (ht : t < n) (hTouch : scanTouchedAt T order w t = true) (i : Level k) :
    (∑ u : Bool, scanActual T order B w t (i, u)) ≤
      if (scanKindAt T order w t).1.val = i.val then 1 else 0 := by
  let τ := scanKindAt T order w t
  have hz (u : Bool) (h : τ ≠ (i, u)) :=
    scanActual_eq_zero_of_touched T order B ht hTouch h
  rw [Fintype.sum_bool]
  change _ ≤ if τ.1.val = i.val then 1 else 0
  by_cases h : τ.1.val = i.val
  · rw [ite_eq_left h]
    cases hu : τ.2
    · rw [hz true (by intro he; simp [he] at hu), zero_add]
      exact scanActual_le_one T order B w t _
    · rw [hz false (by intro he; simp [he] at hu), add_zero]
      exact scanActual_le_one T order B w t _
  · rw [ite_eq_right h, hz false (fun he => h (congrArg (fun x : Kind k => x.1.val) he)),
      hz true (fun he => h (congrArg (fun x : Kind k => x.1.val) he)), add_zero]

theorem scanMask_prob_pos (B : BlockParameters k) {w : World n k}
    (hw : 0 < B.worldLaw.mass w) (t : ℕ) :
    0 < B.worldLaw.prob ((scanMask T order w t).Matches w) := by
  apply hw.trans_le
  rw [← B.worldLaw.prob_singleton w]
  exact B.worldLaw.prob_mono (fun _ hx => hx ▸ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)

private theorem scanPairAt_hits_false {w x : World n k} {b t : ℕ} (hb : b < t) (ht : t < n)
    (hTouch : scanTouchedAt T order w t = false)
    (hx : (scanMask T order w t).Matches w x)
    (he : scanPairAt (scanOrder T order w) hb ht ∈ w.queried T) :
    x.graph (scanPairAt (scanOrder T order w) hb ht) = false := by
  let e := scanPairAt (scanOrder T order w) hb ht
  have h : w.2.1 e = false := by
    rw [← Bool.not_eq_true]
    intro hh
    apply (scanTouchedAt_eq_false_iff T order w ht).mp hTouch
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hh,
      (endpoints_pair _).mpr (Or.inl rfl)⟩
  change (x.2.1 e && x.2.2 e) = false
  simp only [hx.2.1 e (Finset.mem_union_left _ he), h, Bool.false_and]

/-- At an untouched arrival the ideal product is exact after deleting the
queried misses, with all counts and blocker types taken from the actual prefix. -/
theorem scanActual_untouched (B : BlockParameters k) {w : World n k}
    (hw : 0 < B.worldLaw.mass w) {t : ℕ} (ht : t < n)
    (hTouch : scanTouchedAt T order w t = false) (τ : Kind k) :
    scanActual T order B w t τ = kindMass B.s τ *
      ∏ b ∈ scanAcceptedPositions T order w t \ scanOmitted T order w t, scanAvoid T order B w b τ := by
  let π := scanOrder T order w
  let a := π ⟨t, ht⟩
  let M := scanMask T order w t
  let s := scanAcceptedPositions T order w t \ scanOmitted T order w t
  have hlt : ∀ b ∈ s, b < t := fun _ hb => scanAcceptedPositions_lt T order w (Finset.mem_sdiff.mp hb).1
  let emb : {b // b ∈ s} ↪ Query n :=
    ⟨fun b => scanPairAt π (hlt b b.2) ht, fun b b' h => Subtype.ext (scanPairAt_inj π ht _ _ h)⟩
  let S := s.attach.map emb
  have ha : a ∉ scanVertices π t := by simp [a]
  have hv : a ∉ M.types := by
    change a ∉ (w.queryMask T).types ∪ scanVertices π t
    rw [Finset.mem_union, not_or]
    exact ⟨(scanTouchedAt_eq_false_iff T order w ht).mp hTouch, ha⟩
  have hq (b : ℕ) (hb : b < t) :
      b ∈ s ↔ b ∈ scanAcceptedPositions T order w t ∧ scanPairAt π hb ht ∉ w.queried T := by
    simp only [s, Finset.mem_sdiff, scanOmitted, Finset.mem_filter, and_congr_right_iff]
    intro hi
    rw [and_iff_right hi]
    have h : scanPrequeried T order w t b ↔ scanPairAt π hb ht ∈ w.queried T :=
      ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨hb, ht, he⟩⟩
    exact not_congr h
  have hfresh : Disjoint (M.hits ∪ M.kept) S := by
    apply Finset.disjoint_left.mpr
    intro e he heS
    obtain ⟨⟨b, hbs⟩, _, rfl⟩ := Finset.mem_map.mp heS
    have hb := hlt b hbs
    have hQuery := ((hq b hb).mp hbs).2
    have hPair : scanPairAt π hb ht ∉ scanPairs π t :=
      fun h => ha (mem_scanPairs.mp h a ((endpoints_pair _).mpr (Or.inl rfl)))
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · exact hQuery he
      · exact hPair he
    · rcases Finset.mem_union.mp he with he | he
      · exact hQuery (Finset.mem_filter.mp he).1
      · exact hPair he
  have hTypes : ∀ e ∈ S, ∀ u ∈ e.val, u ∈ insert a M.types := by
    intro e he u hu
    obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_map.mp he
    rcases (endpoints_scanPairAt π (hlt b hb) ht u).mp hu with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      change π ⟨b, _⟩ ∈ scanVertices π t
      simpa only [mem_scanVertices, Equiv.symm_apply_apply] using hlt b hb
  have hEvent (x : World n k) (hx : M.Matches w x) :
      scanAcceptEvent T order x t τ ↔ x.1 a = τ ∧ ∀ e ∈ S, x.graph e = false := by
    rw [scanAcceptEvent, dite_eq_left ht, scanKindAt, dite_eq_left ht,
      scanOrder_eq_of_matches T order hx, scanAccepted_eq_of_matches T order hx, and_comm]
    apply and_congr_right
    intro _
    constructor
    · intro h e he
      obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_map.mp he
      have hbt := hlt b hb
      have hmem := (mem_scanAcceptedPositions T order w (hbt.trans ht)).mp ((hq b hbt).mp hb).1
      have hne : a ≠ π ⟨b, hbt.trans ht⟩ :=
        fun he => hbt.ne (congrArg Fin.val (π.injective he)).symm
      exact (not_adj_iff_pair_false x.graph hne).mp (h _ hmem)
    · intro h u hu
      let b := scanPosition π u
      have hb : b < t := mem_scanVertices.mp (greedyPrefix_subset _ _ _ hu)
      have hbu : π ⟨b, hb.trans ht⟩ = u := scanOrder_at_position π u _
      have hs : b ∈ scanAcceptedPositions T order w t := Finset.mem_map.mpr ⟨u, hu, rfl⟩
      have hne : a ≠ u := fun h => hb.ne (by simpa [b, a] using congrArg (scanPosition π) h.symm)
      have he : scanPairAt π hb ht = pair a u hne := by
        apply Subtype.ext
        change Sym2.mk a (π ⟨b, hb.trans ht⟩) = Sym2.mk a u
        rw [hbu]
      apply (not_adj_iff_pair_false x.graph hne).mpr
      rw [← he]
      by_cases hQueried : scanPairAt π hb ht ∈ w.queried T
      · exact scanPairAt_hits_false T order hb ht hTouch hx hQueried
      · have hbS := (hq b hb).mpr ⟨hs, hQueried⟩
        exact h _ (Finset.mem_map.mpr ⟨⟨b, hbS⟩, Finset.mem_attach _ _, rfl⟩)
  have hprod :
      (∏ e ∈ S, (1 - B.p * pairKernel B.L B.θ B.h (Function.update w.1 a τ) e)) =
        ∏ b ∈ s, scanAvoid T order B w b τ := by
    rw [Finset.prod_map, ← Finset.prod_attach s]
    apply Finset.prod_congr rfl
    rintro ⟨b, hbs⟩ _
    have hbt := hlt b hbs
    have hbn := hbt.trans ht
    have hne : π ⟨b, hbn⟩ ≠ a := fun h => hbt.ne (congrArg Fin.val (π.injective h))
    change 1 - B.p * pairKernel B.L B.θ B.h (Function.update w.1 a τ) (scanPairAt π hbt ht) = _
    simp only [scanPairAt, pairKernel_pair, Function.update_self, Function.update_of_ne hne,
      scanAvoid, scanKindAt, dite_eq_left hbn, π, a]
  have heq : B.worldLaw.prob (fun x => M.Matches w x ∧ scanAcceptEvent T order x t τ) =
      B.worldLaw.prob (fun x => (M.Matches w x ∧ x.1 a = τ) ∧ ∀ e ∈ S, x.graph e = false) := by
    apply B.worldLaw.prob_congr
    intro x
    constructor
    · rintro ⟨hx, hacc⟩
      exact ⟨⟨hx, ((hEvent x hx).mp hacc).1⟩, ((hEvent x hx).mp hacc).2⟩
    · rintro ⟨⟨hx, hτ⟩, hF⟩
      exact ⟨hx, (hEvent x hx).mpr ⟨hτ, hF⟩⟩
  unfold scanActual
  rw [heq, B.prob_matches_fresh_type_absences M w a hv τ S hfresh hTypes, hprod]
  exact mul_div_cancel_right₀ _ (scanMask_prob_pos T order B hw t).ne'

/-- The deterministic error interface, with inputs supplied by actual
conditional probabilities and actual earlier greedy acceptances. -/
def scanErrorData (B : BlockParameters k) (w : World n k) (hw : 0 < B.worldLaw.mass w)
    (i : Level k) : ScanErrorData n i.val B.p where
  mu := fun u => kindMass B.s (i, u)
  actual := fun t u => scanActual T order B w t (i, u)
  touched := scanTouchedAt T order w
  level := fun t => (scanKindAt T order w t).1.val
  accepted := scanAcceptedPositions T order w
  absent := scanOmitted T order w
  queried := scanQueriedPositions T order w
  avoid := fun _ b u => scanAvoid T order B w b (i, u)
  p_nonneg := B.p_nonneg
  mu_nonneg := fun u => (kindLaw k B.ratio_nonneg B.ratio_le_half).nonneg (i, u)
  actual_nonneg := fun t _ u => scanActual_nonneg T order B w t (i, u)
  avoid_nonneg := fun _ _ b _ u => scanAvoid_nonneg T order B w b (i, u)
  avoid_le_one := fun _ _ b _ u => scanAvoid_le_one T order B w b (i, u)
  absent_subset := fun _ _ _ => Finset.filter_subset _ _
  absent_cost := fun _ _ _ b _ u => scanAvoid_cost T order B w b (i, u)
  absent_queried := fun _ _ _ b hb => by
    obtain ⟨_, hb, ht, he⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_image.mpr ⟨_, he, scanPairPositions_pairAt _ hb ht⟩
  touched_actual_bound := fun _ ht h => scanActual_touched_bound T order B ht h i
  untouched_actual_eq := fun _ ht h u => scanActual_untouched T order B hw ht h (i, u)

@[simp] theorem scanErrorData_z (B : BlockParameters k) (w : World n k)
    (hw : 0 < B.worldLaw.mass w) (i : Level k) :
    (scanErrorData T order B w hw i).z = levelMass B.s i := by
  rw [ScanErrorData.z, Fintype.sum_bool]
  change kindMass B.s (i, true) + kindMass B.s (i, false) = _
  by_cases hi : i.val = 0 <;> simp [kindMass, hi]

private theorem scanTouched_filter_eq (w : World n k) (P : Kind k → Prop) [DecidablePred P] :
    (Finset.range n).filter (fun t => scanTouchedAt T order w t = true ∧
      P (scanKindAt T order w t)) =
    ((w.queryMask T).types.filter (fun v => P (w.1 v))).map (scanPosition (scanOrder T order w)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
  constructor
  · rintro ⟨ht, htch, hP⟩
    refine ⟨scanOrder T order w ⟨t, ht⟩,
      ⟨(scanTouchedAt_eq_true_iff T order w ht).mp htch, ?_⟩, scanPosition_order _ _⟩
    simpa only [scanKindAt, dite_eq_left ht] using hP
  · rintro ⟨v, ⟨hv, hP⟩, rfl⟩
    have ht := scanPosition_lt (scanOrder T order w) v
    refine ⟨ht, (scanTouchedAt_eq_true_iff T order w ht).mpr (by simpa using hv), ?_⟩
    simpa only [scanKindAt, dite_eq_left ht, scanOrder_at_position] using hP

@[simp] theorem scanErrorData_totalTouched (B : BlockParameters k) (w : World n k)
    (hw : 0 < B.worldLaw.mass w) (i : Level k) :
    (scanErrorData T order B w hw i).totalTouched n = (w.queryMask T).types.card := by
  change ((Finset.range n).filter (fun t => scanTouchedAt T order w t = true)).card = _
  have he : (Finset.range n).filter (fun t => scanTouchedAt T order w t = true) =
      (Finset.range n).filter (fun t => scanTouchedAt T order w t = true ∧ True) := by
    ext t
    simp
  rw [he, scanTouched_filter_eq T order w (fun _ => True), Finset.card_map]
  simp

@[simp] theorem scanErrorData_levelTouched (B : BlockParameters k) (w : World n k)
    (hw : 0 < B.worldLaw.mass w) (i : Level k) :
    (scanErrorData T order B w hw i).levelTouched n =
      ((w.queryMask T).types.filter fun v => (w.1 v).1 = i).card := by
  change ((Finset.range n).filter (fun t => scanTouchedAt T order w t = true ∧
    (scanKindAt T order w t).1.val = i.val)).card = _
  rw [scanTouched_filter_eq T order w (fun τ => τ.1.val = i.val), Finset.card_map]
  congr 1

end World
end
end GreedyMIS
