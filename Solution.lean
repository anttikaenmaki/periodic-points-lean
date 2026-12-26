module

public import PeriodicPoints

/-!
# The solution

`Challenge.lean` states the main results on Mathlib alone. The library `PeriodicPoints`
proves each of them under the same name and in the same words:

* `PeriodicPoints.period3_tfae`, Theorem 2.2 of the paper, is proved in `PeriodicPoints/Main.lean`.
* `PeriodicPoints.abcConjecture_tfae`, Theorem 2.2 of the paper, is proved in
  `PeriodicPoints/Main.lean`.
* `PeriodicPoints.abcConjecture_iff_parameters` is proved in `PeriodicPoints/Main.lean`.

`lake comparator` with `comparator.json` checks that the statements and the definitions of the
two files agree, and that the proofs use no axiom but the three standard ones.
-/
