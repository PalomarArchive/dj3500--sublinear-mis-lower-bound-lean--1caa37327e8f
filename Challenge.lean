module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-!
# Estimating the size of a greedy maximal independent set: the statements

This file states the main results of the manuscript

> Jakub Tarnawski. *Estimating the Size of a Greedy Maximal Independent Set
> Requires n^{4/3-o(1)} Adjacency Matrix Queries.*

An independent set of a graph is *maximal* (an MIS) if no further vertex can be added to it.
Scanning the vertices in an order `π` and accepting each vertex that has no previously accepted
neighbor produces an MIS, the *greedy set* of `π`, of size `greedyCount G π`. The theorems below
say that a randomized algorithm that asks adjacency queries ("are `u` and `v` adjacent?") and
outputs an order `π` together with an estimate `M` satisfying
`greedyCount G π ≤ M ≤ A * greedyCount G π` with probability at least `1/2 + δ`, for a constant
`A > 1`, must ask `n^{4/3-o(1)}` queries in expectation on some `n`-vertex graph of maximum degree
at most `2 n^{1/3}` (Theorem 1.1 of the manuscript). The algorithm may choose the order after
seeing all of its answers. The same bound holds for estimating the mean of `greedyCount G π` over
a uniformly random order (Corollary 1.2).

The model is as follows. A graph on `Fin n` is a function from unordered pairs of distinct
vertices to `Bool`. A deterministic algorithm is a decision tree (`Tree`) whose internal nodes ask
a pair and branch on the answer, and whose leaves carry the output; its cost on a graph is the
number of queries asked. A randomized algorithm (`RandomStrategy`) is a family of decision trees
indexed by the points of an arbitrary probability space (the private coins), with no bound on the
depth of the trees; its expected cost is the integral of the cost over the coins. Logarithms are
natural, and "for all sufficiently large `n`" is expressed with the filter `Filter.atTop`.

The definitions below are copied verbatim from `GreedyMIS.Statement` in the development, and
Comparator checks that they agree with the definitions used in the proofs.
-/

@[expose] public section

/-! ## Graphs, orders and greedy sets -/

section Model

open scoped Sym2

namespace GreedyMIS

/-- The vertices of an `n`-vertex graph are the elements of `Fin n`. -/
abbrev Vertex (n : ℕ) := Fin n

/-- A query is an unordered pair of distinct vertices. -/
abbrev Query (n : ℕ) := {e : Sym2 (Vertex n) // ¬ e.IsDiag}

/-- A graph on `Fin n`, given by its adjacency function: the pair `e` is an edge exactly when
`G e = true`. -/
abbrev Graph (n : ℕ) := Query n → Bool

/-- An order of the vertices is a permutation `π` of `Fin n`; the greedy scan of `π` visits the
vertices `π 0, π 1, …` in turn. -/
abbrev Order (n : ℕ) := Equiv.Perm (Vertex n)

/-- The query asking whether the distinct vertices `u` and `v` are adjacent. -/
def pair {n : ℕ} (u v : Vertex n) (h : u ≠ v) : Query n :=
  ⟨s(u, v), fun he => h (Sym2.mk_isDiag_iff.mp he)⟩

/-- The query of a pair does not depend on the order of its two vertices. -/
theorem pair_swap {n : ℕ} (u v : Vertex n) (h : u ≠ v) :
    pair u v h = pair v u h.symm :=
  Subtype.ext Sym2.eq_swap

/-- The simple graph whose adjacency relation is given by `G`. -/
def Graph.simple {n : ℕ} (G : Graph n) : SimpleGraph (Vertex n) where
  Adj u v := ∃ h : u ≠ v, G (pair u v h) = true
  symm := ⟨by
    rintro u v ⟨h, ha⟩
    exact ⟨h.symm, by rwa [← pair_swap u v h]⟩⟩
  loopless := ⟨fun _ h => h.elim fun hne _ => hne rfl⟩

/-- Adjacency in `G.simple` is decided by evaluating `G`. -/
instance {n : ℕ} (G : Graph n) : DecidableRel G.simple.Adj := fun u v =>
  if h : u = v then isFalse (h ▸ G.simple.irrefl)
  else decidable_of_iff (G (pair u v h) = true) ⟨fun ht => ⟨h, ht⟩, fun ⟨_, ht⟩ => ht⟩

/-- The greedy scan of a list of vertices, starting from the set `I` of accepted vertices: each
vertex in turn is accepted if it has no neighbor among the vertices accepted so far. -/
def scanFrom {n : ℕ} (G : Graph n) (I : Finset (Vertex n)) :
    List (Vertex n) → Finset (Vertex n)
  | [] => I
  | v :: tail =>
    if ∀ u ∈ I, ¬ G.simple.Adj u v then scanFrom G (insert v I) tail
    else scanFrom G I tail

/-- The greedy set of the order `π`: the vertices accepted by the greedy scan of
`π 0, π 1, …, π (n - 1)`. It is a maximal independent set of `G`. -/
def greedySet {n : ℕ} (G : Graph n) (π : Order n) : Finset (Vertex n) :=
  scanFrom G ∅ (List.ofFn π)

/-- The size `M_G(π)` of the greedy set of the order `π`. -/
def greedyCount {n : ℕ} (G : Graph n) (π : Order n) : ℕ :=
  (greedySet G π).card

/-- `I` is a maximal independent set of `G`: an independent set that is not contained in any
larger independent set. -/
abbrev IsMIS {n : ℕ} (G : Graph n) (I : Finset (Vertex n)) :=
  Maximal G.simple.IsIndepSet (I : Set (Vertex n))

/-- The output of an algorithm: an order of the vertices and a real estimate. -/
structure Output (n : ℕ) where
  order : Order n
  estimate : ℝ

/-- A deterministic algorithm in the adjacency-matrix model: a decision tree that either stops
with an output, or asks a query and continues with the subtree selected by the answer. -/
inductive Tree (n : ℕ) (α : Type*) where
  | stop (out : α)
  | ask (query : Query n) (next : Bool → Tree n α)

namespace Tree

variable {n : ℕ} {α β : Type*}

/-- The output of the decision tree on the graph `G`. -/
def eval (G : Graph n) : Tree n α → α
  | stop out => out
  | ask e next => eval G (next (G e))

/-- The number of queries that the decision tree asks on the graph `G`. -/
def cost (G : Graph n) : Tree n α → ℕ
  | stop _ => 0
  | ask e next => cost G (next (G e)) + 1

end Tree

/-- `estimate` is an `A`-estimate of `count`: `count ≤ estimate ≤ A * count`. -/
def inFactor (A count estimate : ℝ) : Prop :=
  count ≤ estimate ∧ estimate ≤ A * count

/-- The ordered target: the size of the greedy set of the order that the algorithm outputs. -/
def orderedTarget {n : ℕ} (G : Graph n) (out : Output n) : ℝ :=
  greedyCount G out.order

/-- The mean target: the mean size of the greedy set of a uniformly random order. It does not
depend on the output. -/
noncomputable def meanTarget {n : ℕ} (G : Graph n) (_ : Output n) : ℝ :=
  (∑ π : Order n, (greedyCount G π : ℝ)) / Fintype.card (Order n)

/-- The degree scale `n^{1/3}`. -/
noncomputable def degreeScale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

/-- The promise class `𝒢_n` of the manuscript: every vertex has degree at most `2 n^{1/3}`, and
every maximal independent set `I` satisfies `n / (2 n^{1/3} + 1) ≤ |I| ≤ 24 n^{2/3} (log n)^7`.
(The lower bound on `|I|` follows from the degree bound.) -/
def Promised {n : ℕ} (G : Graph n) : Prop :=
  (∀ v, (G.simple.degree v : ℝ) ≤ 2 * degreeScale n) ∧
    ∀ I, IsMIS G I → (n : ℝ) / (2 * degreeScale n + 1) ≤ I.card ∧
      (I.card : ℝ) ≤ 24 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ 7

end GreedyMIS

end Model

/-! ## Randomized algorithms -/

section Randomized

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace GreedyMIS

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- A randomized algorithm with private coins from the measurable space `Ω`: a family of decision
trees indexed by the coins. The number of queries, the estimate and the order of the output are
measurable functions of the coins on every graph; orders carry the discrete σ-algebra. There is
no bound on the depth of the trees. -/
structure RandomStrategy (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  tree : Ω → Tree n (Output n)
  costMeasurable : ∀ G, Measurable (fun ω => (tree ω).cost G)
  estimateMeasurable : ∀ G, Measurable (fun ω => ((tree ω).eval G).estimate)
  orderMeasurable : ∀ G, @Measurable Ω (Order n) _ ⊤ (fun ω => ((tree ω).eval G).order)

/-- The expected number of queries of the randomized algorithm `T` on the graph `G`, when the coins
are drawn from `μ`. -/
def expectedCost (μ : Measure Ω) (T : RandomStrategy Ω n) (G : Graph n) : ℝ≥0∞ :=
  ∫⁻ ω, ((T.tree ω).cost G : ℝ≥0∞) ∂μ

variable (target : Graph n → Output n → ℝ)

/-- The output `out` succeeds on `G` for the given target if its estimate is an `A`-estimate of
the value of the target. -/
def succeeds (A : ℝ) (G : Graph n) (out : Output n) : Prop :=
  inFactor A (target G out) out.estimate

end

end GreedyMIS

end Randomized

/-! ## The query bounds -/

section Bounds

namespace GreedyMIS

noncomputable section

/-- The bound `n^{4/3 - 1/(2k)} / (log n)^{24k}`, for a number `k` of levels. -/
def preciseRate (n k : ℕ) : ℝ :=
  (n : ℝ) ^ (4 / 3 - 1 / (2 * k) : ℝ) / (Real.log n) ^ (24 * k)

/-- The admissible numbers of levels: `2 ≤ k ≤ sqrt (log n / log (log n))`. -/
def allowedLevelCount (n k : ℕ) : Prop :=
  2 ≤ k ∧ (k : ℝ) ≤ Real.sqrt (Real.log n / Real.log (Real.log n))

/-- The bound `n^{4/3} exp(-25 sqrt (log n * log (log n)))`. -/
def nearOptimalRate (n : ℕ) : ℝ :=
  (n : ℝ) ^ (4 / 3 : ℝ) *
    Real.exp (-25 * Real.sqrt (Real.log n * Real.log (Real.log n)))

end

end GreedyMIS

end Bounds

/-! ## The main theorems -/

section Main

open Filter MeasureTheory
open scoped Topology ENNReal

namespace GreedyMIS

universe u

/-- `ExpectedLowerBound n A δ bound target` says: every randomized algorithm, with coins drawn
from any probability space (in the universe `u`), that on every graph satisfying the promise
outputs with probability at least `1/2 + δ` an `A`-estimate of the target, has expected number of
queries greater than `bound` on some graph satisfying the promise. -/
def ExpectedLowerBound (n : ℕ) (A δ bound : ℝ) (target : Graph n → Output n → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : RandomStrategy Ω n),
    (∀ G, Promised G →
      1 / 2 + δ ≤ μ.real {ω | succeeds target A G ((T.tree ω).eval G)}) →
    ∃ G, Promised G ∧ ENNReal.ofReal bound < expectedCost μ T G

/-- Theorem 1.1 of the manuscript, in its explicit form: for every `A > 1` and `0 < δ ≤ 1/2`, for
all sufficiently large `n` and every admissible number `k` of levels, estimating the size of the
greedy set of an order chosen by the algorithm requires more than
`(δ / 4) n^{4/3 - 1/(2k)} / (log n)^{24k}` queries in expectation. -/
theorem ordered_query_lower_bound_explicit {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k →
      ExpectedLowerBound.{u} n A δ (δ / 4 * preciseRate n k) orderedTarget := by
  sorry

/-- Theorem 1.1 of the manuscript: for every `A > 1` and `0 < δ ≤ 1/2` and all sufficiently large
`n`, estimating the size of the greedy set of an order chosen by the algorithm requires more than
`(δ / 4) n^{4/3} exp(-25 sqrt (log n * log (log n)))` queries in expectation. -/
theorem ordered_query_lower_bound {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ExpectedLowerBound.{u} n A δ (δ / 4 * nearOptimalRate n) orderedTarget := by
  sorry

/-- Corollary 1.2 of the manuscript, in its explicit form: the bound of
`ordered_query_lower_bound_explicit` for estimating the mean size of the greedy set of a uniformly
random order. -/
theorem mean_query_lower_bound_explicit {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ k, allowedLevelCount n k →
      ExpectedLowerBound.{u} n A δ (δ / 4 * preciseRate n k) meanTarget := by
  sorry

/-- Corollary 1.2 of the manuscript: the bound of `ordered_query_lower_bound` for estimating the
mean size of the greedy set of a uniformly random order. -/
theorem mean_query_lower_bound {A δ : ℝ} (hA : 1 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ExpectedLowerBound.{u} n A δ (δ / 4 * nearOptimalRate n) meanTarget := by
  sorry

end GreedyMIS

end Main
