module

public import Mathlib

/-!
# Results taken from the literature

Two results which the paper cites are not proved here. Each is a proposition of this file, in the
wording of its source, and a theorem which uses one takes it as a hypothesis.

* `EvertseTheorem`: the bound of Evertse for the number of solutions of the `S`-unit equation. Only
  the count of the parameters with a given support, Proposition 2.3, rests on it.
* `StewartYuTheorem`: the unconditional form of the ABC inequality of Stewart and Yu. Only the
  unconditional height bound, Proposition 2.4, rests on it.

The main theorem, Theorem 2.2, uses neither of them. Each proposition is followed by an example
which shows that its premises can hold.
-/

@[expose] public section

open IsDedekindDomain NumberField

namespace PeriodicPoints

/-- **Evertse's bound for the `S`-unit equation**: J.-H. Evertse, *On equations in S-units and the
Thue-Mahler equation*, Invent. Math. 75 (1984), 561-584, Theorem 1.

Let `K` be an algebraic number field of degree `m`, let `l` and `μ` be nonzero elements of `K`, and
let `S` be a finite set of primes of `K` which contains the infinite primes and has `s` elements.
Then the equation `l * x + μ * y = 1` has at most `3 * 7 ^ (m + 2 * s)` solutions in `S`-units `x`
and `y`.

An `S`-unit is an element whose valuation is `1` at every prime outside `S`. The infinite primes
always belong to `S`, so `S` is given by the finite set `T` of its finite primes, which are the
nonzero prime ideals of the ring of integers, and `s` is the number of elements of `T` plus the
number of infinite places of `K`. The number of solutions is counted in the extended natural
numbers, so the bound says also that there are finitely many. -/
def EvertseTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l μ : K) (T : Finset (HeightOneSpectrum (𝓞 K))),
    l ≠ 0 → μ ≠ 0 →
      {p : Kˣ × Kˣ | p.1 ∈ (T : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          p.2 ∈ (T : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ l * p.1 + μ * p.2 = 1}.encard ≤
        3 * 7 ^ (Module.finrank ℚ K + 2 * (T.card + Fintype.card (InfinitePlace K)))

/-- The premises of `EvertseTheorem` can hold, and the equation can have a solution: over the
rational numbers and with no finite prime in `S`, the `S`-units `-1` and `1` solve
`1 * x + 2 * y = 1`. -/
theorem evertseTheorem_premises :
    ((1 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 0) ∧
      ((-1, 1) : ℚˣ × ℚˣ) ∈
        {p : ℚˣ × ℚˣ |
          p.1 ∈ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧
          p.2 ∈ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧
          (1 : ℚ) * p.1 + 2 * p.2 = 1} := by
  refine ⟨⟨one_ne_zero, two_ne_zero⟩, ?_, one_mem _, ?_⟩
  · intro v _
    simp [Valuation.map_neg]
  · norm_num

/-- **The ABC inequality of Stewart and Yu**: C. L. Stewart and K. Yu, *On the abc conjecture, II*,
Duke Math. J. 108 (2001), 169-181, Theorem 1.

There is a positive number `c` such that, for all positive integers `x`, `y`, and `z` with
`x + y = z` and `(x, y, z) = 1`,

`z < exp (c * G ^ (1 / 3) * (log G) ^ 3)`,

where `G` is the product of the primes which divide `x * y * z`. The source says also that `c` is
effectively computable, which is left out here. -/
def StewartYuTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x + y = z → (x.gcd y).gcd z = 1 →
    (z : ℝ) < Real.exp (c * (∏ p ∈ (x * y * z).primeFactors, (p : ℝ)) ^ (1 / 3 : ℝ) *
      Real.log (∏ p ∈ (x * y * z).primeFactors, (p : ℝ)) ^ 3)

/-- The premises of `StewartYuTheorem` can hold, for instance for `1 + 1 = 2`. -/
theorem stewartYuTheorem_premises :
    0 < 1 ∧ 0 < 1 ∧ 0 < 2 ∧ 1 + 1 = 2 ∧ (Nat.gcd 1 1).gcd 2 = 1 := by
  decide

end PeriodicPoints
