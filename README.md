# Greedy MIS query lower bound: Lean formalization

This repository contains a formalization, in Lean 4 with the Mathlib library, of
all results of the manuscript

> Jakub Tarnawski. *Estimating the Size of a Greedy Maximal Independent Set
> Requires $n^{4/3-o(1)}$ Adjacency Matrix Queries.*

The formalization follows the proof in the paper step by step, with the same
construction and the same constants. Appendix A of the paper lists the Lean
declarations corresponding to its results. Theorem and section numbers below
refer to the paper.

## Main results

The main theorems are in [Main.lean](./GreedyMIS/Main.lean). Fix an
approximation factor $A > 1$ and $0 < \delta \le 1/2$. The following hold for
all sufficiently large $n$ (natural logarithms throughout).

- `GreedyMIS.ordered_query_lower_bound` (Theorem 1.1). Every randomized
  algorithm that, on every graph in the class $\mathcal G_n$ defined below,
  outputs with probability at least $1/2 + \delta$ an order $\pi$ of the
  vertices and a number $\widehat M$ with
  $M_G(\pi) \le \widehat M \le A\,M_G(\pi)$, where $M_G(\pi)$ is the size of
  the greedy maximal independent set of $\pi$, has expected query cost greater
  than $(\delta/4)\,n^{4/3}\exp\bigl(-25\sqrt{\ln n\,\ln\ln n}\bigr)$ on some
  graph in $\mathcal G_n$.
- `GreedyMIS.ordered_query_lower_bound_explicit` (Theorem 1.1, explicit form).
  The same, with the bound $(\delta/4)\,n^{4/3-1/(2k)}(\ln n)^{-24k}$, for
  every integer $k$ with $2 \le k \le \sqrt{\ln n/\ln\ln n}$.
- `GreedyMIS.mean_query_lower_bound` and
  `GreedyMIS.mean_query_lower_bound_explicit` (Corollary 1.2). The same bounds
  for estimating the mean size of the greedy set of a uniformly random order.

Here $\mathcal G_n$ (the predicate `GreedyMIS.Promised`) is the class of graphs
on $n$ vertices of maximum degree at most $2n^{1/3}$ in which every maximal
independent set $I$ satisfies $n/(2n^{1/3}+1) \le |I| \le 24\,n^{2/3}(\ln n)^7$.

The order and the estimate may depend on all answers and on the private coins
of the algorithm. The coins select an adaptive decision tree, and there is no
bound on the depth of these trees; the cost is bounded only in expectation.
The algorithm is only required to succeed on graphs in $\mathcal G_n$, and the
graph witnessing the lower bound is in $\mathcal G_n$.

In [CommonEstimate.lean](./GreedyMIS/CommonEstimate.lean),
`GreedyMIS.eventually_commonMIS_failure_le` and
`GreedyMIS.eventually_commonZeroQuery_succeeds` prove Proposition 9.1: under
both hard distributions, with probability tending to one, the graph has a
maximal independent set of size $(1+o(1))\,m_\ast$, where
$m_\ast = n^{2/3}(\ln n)^7/6$, so that $(1+A)\,m_\ast/2$ is a common zero-query
answer for the existential target.

## The model

The model is that of Section 2.2 of the paper. Every definition that occurs in
the statements of the main theorems is in
[Statement.lean](./GreedyMIS/Statement.lean). A graph on `Fin n` is a function from
unordered pairs of distinct vertices to `Bool`. A deterministic algorithm is a
finite binary decision tree whose internal nodes ask a pair and whose leaves
carry an output: an order (a permutation of `Fin n`) and a real estimate. A
randomized algorithm (`GreedyMIS.RandomStrategy`) is a family of such trees
indexed by an arbitrary probability space, with the measurability conditions
of Definition 2.2. Its expected cost on a graph is the Lebesgue integral of the
number of queries over the coins. The statement
`GreedyMIS.ExpectedLowerBound n A δ b target` says that every randomized
algorithm whose success probability is at least $1/2 + \delta$ on every graph
in $\mathcal G_n$ has expected cost greater than `b` on some graph in
$\mathcal G_n$; the targets `GreedyMIS.orderedTarget` and
`GreedyMIS.meanTarget` are the size of the greedy set of the output order and
the mean size of the greedy set of a uniformly random order.

## Correspondence with the paper

| Paper | Content | Lean modules |
|---|---|---|
| §2.2, §2.3 | Query model, decision trees, randomized algorithms, greedy sets, the class $\mathcal G_n$, removing repeated queries (Fact 2.3) | [Statement](./GreedyMIS/Statement.lean), [Model](./GreedyMIS/Model.lean), [RepeatFree](./GreedyMIS/RepeatFree.lean) |
| §2.4 | Chernoff bound and maximal Azuma–Hoeffding inequality (Lemmas 2.5, 2.6) | [FiniteLaw](./GreedyMIS/FiniteLaw.lean), [Concentration](./GreedyMIS/Concentration.lean) |
| §2.5 | Two-point lemma, including private randomness and truncation (Lemma 2.7) | [Testing](./GreedyMIS/Testing.lean) |
| §2.6 | Fisher information and the chain rule (Lemmas 2.8, 2.9) | [Information](./GreedyMIS/Information.lean), [Sequential](./GreedyMIS/Sequential.lean) |
| §3 | Parameters, types, kernel and the two distributions, query budget, proof of Theorem 1.1 | [BlockModel](./GreedyMIS/BlockModel.lean), [Rates](./GreedyMIS/Rates.lean), [Result](./GreedyMIS/Result.lean), [Main](./GreedyMIS/Main.lean) |
| §4 | Caps on independent sets, degrees and the promise (Lemmas 4.1, 4.2, Corollary 4.3) | [ConcentrationCaps](./GreedyMIS/ConcentrationCaps.lean), [ConcentrationGraph](./GreedyMIS/ConcentrationGraph.lean), [ConcentrationGraphScales](./GreedyMIS/ConcentrationGraphScales.lean), [ConcentrationGraphPromise](./GreedyMIS/ConcentrationGraphPromise.lean) |
| §5 | Exposure, deferred decisions, hits and touched vertices (Lemmas 5.2, 5.3, Corollary 5.4) | [Exposure](./GreedyMIS/Exposure.lean), [AdaptiveHits](./GreedyMIS/AdaptiveHits.lean), [AdaptiveHitsConditional](./GreedyMIS/AdaptiveHitsConditional.lean), [AdaptiveHitsBounds](./GreedyMIS/AdaptiveHitsBounds.lean), [AdaptiveHitsSecondMoments](./GreedyMIS/AdaptiveHitsSecondMoments.lean), [AdaptiveHitsOld](./GreedyMIS/AdaptiveHitsOld.lean), [AdaptiveHitsScales](./GreedyMIS/AdaptiveHitsScales.lean) |
| §6 | The greedy scan in the chosen order: histories, acceptance probabilities, the drift lemma, the exact cancellation, the null and alternative distributions (Lemmas 6.2, 6.3 and 6.5–6.9, Proposition 3.4) | [StochasticScanHistory](./GreedyMIS/StochasticScanHistory.lean), [StochasticScanCylinder](./GreedyMIS/StochasticScanCylinder.lean), [StochasticScanProbability](./GreedyMIS/StochasticScanProbability.lean), [StochasticScanDrift](./GreedyMIS/StochasticScanDrift.lean), [StochasticScanLevels](./GreedyMIS/StochasticScanLevels.lean), [StochasticScan](./GreedyMIS/StochasticScan.lean), [StochasticScanPaper](./GreedyMIS/StochasticScanPaper.lean), [ConcentrationDrift](./GreedyMIS/ConcentrationDrift.lean), [ScanDynamics](./GreedyMIS/ScanDynamics.lean), [ScanDynamicsError](./GreedyMIS/ScanDynamicsError.lean), [ScanDynamicsBlockers](./GreedyMIS/ScanDynamicsBlockers.lean), [ScanDynamicsScales](./GreedyMIS/ScanDynamicsScales.lean), [ScanDynamicsScalesBudgets](./GreedyMIS/ScanDynamicsScalesBudgets.lean), [ScanDynamicsScalesTiming](./GreedyMIS/ScanDynamicsScalesTiming.lean), [ScanDynamicsScalesPassage](./GreedyMIS/ScanDynamicsScalesPassage.lean), [Separation](./GreedyMIS/Separation.lean) |
| §7 | The enhanced oracle: conditioning on the levels, the enhanced world, the protocol, the forest and the posterior distribution of the signs (Lemmas 7.1, 7.2, 7.4 and 7.5, Fact 7.3) | [Channel](./GreedyMIS/Channel.lean), [OracleCoins](./GreedyMIS/OracleCoins.lean), [Script](./GreedyMIS/Script.lean), [OracleHistory](./GreedyMIS/OracleHistory.lean), [OracleMachine](./GreedyMIS/OracleMachine.lean), [OracleReads](./GreedyMIS/OracleReads.lean), [OracleScore](./GreedyMIS/OracleScore.lean), [SignCompression](./GreedyMIS/SignCompression.lean), [OraclePosterior](./GreedyMIS/OraclePosterior.lean), [OracleReplay](./GreedyMIS/OracleReplay.lean), [OracleLocalInformation](./GreedyMIS/OracleLocalInformation.lean), [OracleMixing](./GreedyMIS/OracleMixing.lean), [OracleComparison](./GreedyMIS/OracleComparison.lean), [OracleFamily](./GreedyMIS/OracleFamily.lean) |
| §8 | Bounding the information: fields and sensitivities, one disclosure, loads, the potential, counting disclosures (Lemmas 8.1–8.5, Proposition 3.5) | [Disclosure](./GreedyMIS/Disclosure.lean), [DisclosureCalculus](./GreedyMIS/DisclosureCalculus.lean), [DisclosureFields](./GreedyMIS/DisclosureFields.lean), [DisclosurePath](./GreedyMIS/DisclosurePath.lean), [DisclosureLoad](./GreedyMIS/DisclosureLoad.lean), [DisclosurePotential](./GreedyMIS/DisclosurePotential.lean), [DisclosureForest](./GreedyMIS/DisclosureForest.lean), [DisclosureForestCut](./GreedyMIS/DisclosureForestCut.lean), [DisclosureForestDeriv](./GreedyMIS/DisclosureForestDeriv.lean), [DisclosureForestGraft](./GreedyMIS/DisclosureForestGraft.lean), [DisclosureForestPath](./GreedyMIS/DisclosureForestPath.lean), [DisclosureForestPosterior](./GreedyMIS/DisclosureForestPosterior.lean), [DisclosureForestPotential](./GreedyMIS/DisclosureForestPotential.lean), [DisclosureForestUpdate](./GreedyMIS/DisclosureForestUpdate.lean), [OracleDisclosure](./GreedyMIS/OracleDisclosure.lean), [OracleDisclosureCharge](./GreedyMIS/OracleDisclosureCharge.lean), [OracleDisclosureMass](./GreedyMIS/OracleDisclosureMass.lean), [OracleDisclosureScore](./GreedyMIS/OracleDisclosureScore.lean), [OracleDisclosureSilent](./GreedyMIS/OracleDisclosureSilent.lean), [OracleDisclosureState](./GreedyMIS/OracleDisclosureState.lean), [OracleInvariant](./GreedyMIS/OracleInvariant.lean), [OracleInvariantAccounting](./GreedyMIS/OracleInvariantAccounting.lean), [OracleInvariantPath](./GreedyMIS/OracleInvariantPath.lean), [OracleInvariantPotential](./GreedyMIS/OracleInvariantPotential.lean), [OracleInvariantProgram](./GreedyMIS/OracleInvariantProgram.lean), [OracleInvariantState](./GreedyMIS/OracleInvariantState.lean), [OracleAccounting](./GreedyMIS/OracleAccounting.lean), [OracleOrdinaryWeight](./GreedyMIS/OracleOrdinaryWeight.lean), [OracleOrdinaryWeightConditioned](./GreedyMIS/OracleOrdinaryWeightConditioned.lean), [OracleOrdinaryWeightExpectation](./GreedyMIS/OracleOrdinaryWeightExpectation.lean), [OracleOrdinaryWeightLocal](./GreedyMIS/OracleOrdinaryWeightLocal.lean), [OracleOrdinaryWeightScales](./GreedyMIS/OracleOrdinaryWeightScales.lean), [OracleScales](./GreedyMIS/OracleScales.lean), [OracleBudget](./GreedyMIS/OracleBudget.lean), [Indistinguishability](./GreedyMIS/Indistinguishability.lean) |
| §9 | The mean target (proof of Corollary 1.2) and a common answer for the existential target (Proposition 9.1) | [MeanSeparation](./GreedyMIS/MeanSeparation.lean), [CommonEstimate](./GreedyMIS/CommonEstimate.lean), [CommonEstimateCompletion](./GreedyMIS/CommonEstimateCompletion.lean), [CommonEstimateMoments](./GreedyMIS/CommonEstimateMoments.lean), [CommonEstimateScales](./GreedyMIS/CommonEstimateScales.lean), [CommonEstimateScan](./GreedyMIS/CommonEstimateScan.lean) |

As in Section 7 of the paper, the observer of the enhanced experiment knows all
vertex levels from the start, while the algorithm ignores all extra
observations; the replay lemma (Lemma 7.2) shows that its queries and output
are those of the original decision tree run on the graph. A few definitions are
phrased differently from the paper, for convenience (see also Appendix A of the
paper): the enhanced world samples a product bit and a retention bit for every
pair in advance, and the observer reads them as needed; the posterior invariant
(Lemma 7.4) is stated with unnormalized link products, so that it is also
meaningful on records of probability zero; and exact products are handled by a
change of variables on the sign coordinates.

## Building and checking

The project pins Lean and Mathlib to version 4.35.0 (see `lean-toolchain` and
`lakefile.toml`). With [elan](https://github.com/leanprover/elan) installed,
run the following commands in the root directory of the repository:

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import GreedyMIS
#print axioms GreedyMIS.ordered_query_lower_bound_explicit
#print axioms GreedyMIS.ordered_query_lower_bound
#print axioms GreedyMIS.mean_query_lower_bound_explicit
#print axioms GreedyMIS.mean_query_lower_bound
#print axioms GreedyMIS.eventually_commonMIS_failure_le
#print axioms GreedyMIS.eventually_commonZeroQuery_succeeds
LEAN
```

The first command downloads a compiled copy of Mathlib, and the second checks
the whole development (94 modules, about 22,000 lines). The development
contains no `sorry` and no added axioms: the theorems above depend only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`. The second
command also builds `Challenge.lean` (see below), whose four theorems are
deliberately stated without proof, so it reports four `sorry` warnings there.

## Statements for auditing

[Challenge.lean](./Challenge.lean) is a short, self-contained file that imports
only Mathlib. It contains every definition used in the statements of the four
main theorems, copied verbatim from
[Statement.lean](./GreedyMIS/Statement.lean), and states the theorems with
`sorry` in place of the proofs. A reader who wants to check what has been proved
needs to read only this file. [Solution.lean](./Solution.lean) imports the
development, which proves the same theorems under the same names.
[Comparator](https://github.com/leanprover/comparator), available as
`lake comparator` since Lean 4.35.0, checks the following, using the
configuration [comparator.json](./comparator.json):

- the theorems proved in the development have exactly the statements of
  `Challenge.lean`, including all the definitions those statements mention;
- they use only the standard axioms;
- the Lean kernel accepts their proofs.

```sh
lake comparator
```

Proposition 9.1 is proved in the development but is not part of this
comparison, since stating it requires the definitions of the two hard
distributions.

## License

This repository is licensed under the Apache License 2.0; see
[LICENSE](./LICENSE).
