module

public import GreedyMIS.Script
public import GreedyMIS.SignCompression
import Mathlib.Tactic

/-! The enhanced oracle passively records observations while following an
ordinary adjacency-query tree. The levels can be exposed at the start without
changing the strategy's queries. -/

@[expose] public section

open scoped BigOperators Classical

namespace GreedyMIS.Oracle

noncomputable section

def interaction {k : ℕ} (i j : Level k) : Prop :=
  0 < i.val ∧ 0 < j.val ∧ (i = j ∨ adjacentLevels i j)

structure Link (V : Type*) where
  parent : V
  positive : Bool
  level : ℕ

structure State (n : ℕ) where
  aliases : SignAliases (Vertex n)
  touched : Finset (Vertex n)
  stamp : Vertex n → ℕ
  clock : ℕ
  incoming : Vertex n → Option (Link (Vertex n))
  known : Vertex n → Option Bool
  load : Vertex n → ℝ
  queried : Finset (Query n)

namespace State

variable {n : ℕ}

def empty : State n := ⟨SignAliases.identity, ∅, fun _ => 0, 0,
  fun _ => none, fun _ => none, fun _ => 0, ∅⟩

def touch (s : State n) (v : Vertex n) : State n :=
  if v ∈ s.touched then s else {s with
    touched := insert v s.touched
    stamp := Function.update s.stamp v (s.clock + 1)
    clock := s.clock + 1 }

def parent (s : State n) (v : Vertex n) : Option (Vertex n) :=
  (s.incoming v).map Link.parent

def merge (s : State n) (child other : Vertex n) (y : Bool) : State n :=
  {s with
    aliases := s.aliases.absorb child other y
    known := Function.update s.known child (some true) }

def connect (s : State n) (child other : Vertex n) (level : ℕ) (y : Bool) : State n :=
  {s with
    incoming := Function.update s.incoming child
      (some ⟨s.aliases.rep other, signMul y (s.aliases.offset other), level⟩) }

def ancestors (s : State n) : ℕ → Vertex n → List (Vertex n)
  | 0, _ => []
  | fuel + 1, x =>
    match s.parent x with
    | none => []
    | some v => if (s.known v).isSome then [] else v :: s.ancestors fuel v

def path (s : State n) (x : Vertex n) : List (Vertex n) := x :: s.ancestors n x

def ancestorCharge (s : State n) (x : Vertex n) (ρ : ℝ) (v : Vertex n) : ℝ :=
  ∑ j : Fin (s.ancestors n x).length,
    if (s.ancestors n x).get j = v then ρ ^ (2 * (j.val + 1)) else 0

def disclose (s : State n) (x : Vertex n) (ρ : ℝ) (b : Bool) : State n :=
  {s with known := Function.update s.known x (some b)
          load := fun v => s.load v + s.ancestorCharge x ρ v }

def overloaded (s : State n) : Finset (Vertex n) :=
  s.touched.filter (fun v => s.known v = none ∧ 1 ≤ s.load v)

theorem exists_first_overloaded (s : State n) (h : s.overloaded.Nonempty) :
    ∃ x ∈ s.overloaded, ∀ v ∈ s.overloaded, s.stamp x ≤ s.stamp v :=
  Finset.exists_min_image _ _ h

def firstOverloaded (s : State n) (h : s.overloaded.Nonempty) : Vertex n :=
  (s.exists_first_overloaded h).choose

theorem firstOverloaded_mem (s : State n) (h : s.overloaded.Nonempty) :
    s.firstOverloaded h ∈ s.overloaded := (s.exists_first_overloaded h).choose_spec.1

theorem firstOverloaded_min (s : State n) (h : s.overloaded.Nonempty) (v : Vertex n)
    (hv : v ∈ s.overloaded) : s.stamp (s.firstOverloaded h) ≤ s.stamp v :=
  (s.exists_first_overloaded h).choose_spec.2 v hv

end State

inductive Operation (n : ℕ) where
  | done
  | hit (e : Query n)
  | product (e : Query n) (fresh : Option (Vertex n)) (noisy : Bool)
  | reveal (x : Vertex n) (extra : Bool)
  | keep (e : Query n)

structure Label (n : ℕ) where
  state : State n
  operation : Operation n

abbrev Program (n k : ℕ) (α : Type*) :=
  Script (BlockParameters.OracleWorld n k) (Label n) α

variable {n k : ℕ} {α : Type*}

def readOf (op : Operation n) (w : BlockParameters.OracleWorld n k) : Bool :=
  match op with
  | .done => false
  | .hit e => (w.2 e).1
  | .product e _ _ => (w.2 e).2.1
  | .reveal v _ => (w.1 v).2
  | .keep e => (w.2 e).2.2

def inspect (s : State n) (op : Operation n) (next : Bool → Program n k α) : Program n k α :=
  .inspect ⟨s, op⟩ (readOf op) next

def flush (ρ : ℝ) (κ : State n → Program n k α) : ℕ → State n → Program n k α
  | 0, s => κ s
  | fuel + 1, s =>
    if h : s.overloaded.Nonempty then
      let x := s.firstOverloaded h
      inspect s (.reveal x true) (fun b => flush ρ κ fuel (s.disclose x ρ b))
    else κ s

def reveal (ρ : ℝ) (κ : State n → Program n k α) (s : State n) (v : Vertex n) :
    Program n k α :=
  let x := s.aliases.rep v
  if (s.known x).isSome then κ s
  else inspect s (.reveal x false) (fun b => flush ρ κ n (s.disclose x ρ b))

def freshChild (s : State n) (e : Query n) : Option (Vertex n) :=
  if e.right ∉ s.touched then some e.right
  else if e.left ∉ s.touched then some e.left else none

def other (e : Query n) (child : Vertex n) : Vertex n :=
  if child = e.left then e.right else e.left

def materialize (s : State n) (e : Query n) : State n :=
  if let some child := freshChild s e then (s.touch (other e child)).touch child else s

def observeProduct (levels : Vertex n → Level k) (e : Query n) (fresh : Option (Vertex n))
    (κ : State n → Program n k α) (s : State n) : Program n k α :=
  let i := levels e.left
  let j := levels e.right
  if interaction i j then
    let noisy := decide (i ≠ j)
    inspect s (.product e fresh noisy) fun y =>
      let s' := match fresh with
        | none => s
        | some child =>
          if noisy then s.connect child (other e child) (max i.val j.val) y
          else s.merge child (other e child) y
      κ s'
  else κ s

def afterHit (levels : Vertex n → Level k) (ρ : ℝ) (e : Query n)
    (κ : Bool → State n → Program n k α) (s : State n) : Program n k α :=
  let finish := fun s' => inspect s' (.keep e) fun b =>
    κ b {s' with queried := insert e s'.queried}
  let fresh := freshChild s e
  let beforeKeep := fun s' =>
    let f := fun s'' =>
      if e.right ∉ s.touched ∧ (levels e.right).val = 1 then reveal ρ finish s'' e.right
      else finish s''
    if e.left ∉ s.touched ∧ (levels e.left).val = 1 then reveal ρ f s' e.left
    else f s'
  let product := fun s' => observeProduct levels e fresh beforeKeep (materialize s' e)
  if fresh.isNone ∧ interaction (levels e.left) (levels e.right) then
    reveal ρ (fun s' => reveal ρ product s' e.right) s e.left
  else product s

def enhance (levels : Vertex n → Level k) (ρ : ℝ) : Tree n α → State n → Program n k α
  | .stop out, s => .finish ⟨s, .done⟩ out
  | .ask e next, s =>
    inspect s (.hit e) fun hit =>
      if hit then afterHit levels ρ e (fun b s' => enhance levels ρ (next b) s') s
      else enhance levels ρ (next false) {s with queried := insert e s.queried}

theorem run_flush (ρ : ℝ) (κ : State n → Program n k α) (fuel : ℕ)
    (s : State n) (w : BlockParameters.OracleWorld n k) :
    ∃ s', (flush ρ κ fuel s).run w = (κ s').run w := by
  induction fuel generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ fuel ih =>
    rw [flush]
    split
    · exact ih _
    · exact ⟨s, rfl⟩

theorem run_reveal (ρ : ℝ) (κ : State n → Program n k α) (s : State n) (v : Vertex n)
    (w : BlockParameters.OracleWorld n k) :
    ∃ s', (reveal ρ κ s v).run w = (κ s').run w := by
  dsimp only [reveal]
  split
  · exact ⟨s, rfl⟩
  · exact run_flush _ _ _ _ w

theorem run_product (levels : Vertex n → Level k) (e : Query n) (fresh : Option (Vertex n))
    (κ : State n → Program n k α) (s : State n) (w : BlockParameters.OracleWorld n k) :
    ∃ s', (observeProduct levels e fresh κ s).run w = (κ s').run w := by
  dsimp only [observeProduct]
  split <;> exact ⟨_, rfl⟩

theorem run_afterHit (levels : Vertex n → Level k) (ρ : ℝ) (e : Query n)
    (κ : Bool → State n → Program n k α) (s : State n) (w : BlockParameters.OracleWorld n k) :
    ∃ s', (afterHit levels ρ e κ s).run w = (κ (w.2 e).2.2 s').run w := by
  let Goal := fun P : Program n k α => ∃ s', P.run w = (κ (w.2 e).2.2 s').run w
  have hr (K : State n → Program n k α) (hK : ∀ v, Goal (K v))
      (v : State n) (x : Vertex n) : Goal (reveal ρ K v x) := by
    obtain ⟨v', hv'⟩ := run_reveal ρ K v x w
    exact let ⟨s', hs'⟩ := hK v'; ⟨s', hv'.trans hs'⟩
  have hp (K : State n → Program n k α) (hK : ∀ v, Goal (K v))
      (v : State n) : Goal (observeProduct levels e (freshChild s e) K v) := by
    obtain ⟨v', hv'⟩ := run_product levels e (freshChild s e) K v w
    exact let ⟨s', hs'⟩ := hK v'; ⟨s', hv'.trans hs'⟩
  let finish := fun v => inspect v (.keep e) fun b =>
    κ b {v with queried := insert e v.queried}
  have hf (v : State n) : Goal (finish v) := ⟨_, rfl⟩
  let right := fun v => if e.right ∉ s.touched ∧ (levels e.right).val = 1 then
    reveal ρ finish v e.right else finish v
  have hright (v : State n) : Goal (right v) := by
    unfold right
    split
    · exact hr _ hf _ _
    · exact hf _
  let left := fun v => if e.left ∉ s.touched ∧ (levels e.left).val = 1 then
    reveal ρ right v e.left else right v
  have hleft (v : State n) : Goal (left v) := by
    unfold left
    split
    · exact hr _ hright _ _
    · exact hright _
  let prod := fun v => observeProduct levels e (freshChild s e) left (materialize v e)
  have hprod (v : State n) : Goal (prod v) := hp _ hleft _
  change Goal (if (freshChild s e).isNone ∧ interaction (levels e.left) (levels e.right)
    then reveal ρ (fun v => reveal ρ prod v e.right) s e.left else prod s)
  split
  · exact hr _ (fun v => hr _ hprod v e.right) _ _
  · exact hprod _

theorem run_enhance (levels : Vertex n → Level k) (ρ : ℝ) (T : Tree n α)
    (s : State n) (w : BlockParameters.OracleWorld n k) :
    (enhance levels ρ T s).run w = T.eval w.forget.graph := by
  induction T generalizing s with
  | stop => rfl
  | ask e next ih =>
    rw [enhance, inspect, Script.run, readOf]
    cases h : (w.2 e).1
    · simpa only [h, Bool.false_eq_true, ite_false, Tree.eval, World.graph,
        BlockParameters.OracleWorld.forget, Bool.false_and] using ih false _
    · rw [ite_eq_left (rfl : true = true)]
      obtain ⟨s', h'⟩ := run_afterHit levels ρ e _ s w
      rw [h', ih]
      simp only [Tree.eval, World.graph, BlockParameters.OracleWorld.forget, h, Bool.true_and]

end
end GreedyMIS.Oracle
