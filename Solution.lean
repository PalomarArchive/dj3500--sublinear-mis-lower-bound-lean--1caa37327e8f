module

public import GreedyMIS

/-!
# Proofs of the theorems stated in `Challenge`

The four theorems stated in `Challenge` are proved, under the same names, in `GreedyMIS.Main`,
which this module imports through the root module `GreedyMIS`:

* `GreedyMIS.ordered_query_lower_bound_explicit` and `GreedyMIS.ordered_query_lower_bound`
  (Theorem 1.1 of the manuscript);
* `GreedyMIS.mean_query_lower_bound_explicit` and `GreedyMIS.mean_query_lower_bound`
  (Corollary 1.2 of the manuscript).

The definitions that `Challenge` repeats are those of `GreedyMIS.Model`, `GreedyMIS.Testing`,
`GreedyMIS.BlockModel`, `GreedyMIS.Rates` and `GreedyMIS.Main`; Comparator checks that the two
versions agree. The proofs combine the separation of the two hard distributions
(`GreedyMIS.Separation`, `GreedyMIS.MeanSeparation`) with their indistinguishability
(`GreedyMIS.Indistinguishability`) through the two-point lemma (`GreedyMIS.Testing`,
`GreedyMIS.Result`); the README lists the modules that formalize each section of the manuscript.
-/
