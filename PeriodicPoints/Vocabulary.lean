module

public import Mathlib

/-!
# The vocabulary of the main statements

The quadratic family `f_c(x) = x² + c`, the radical of an integer, the ABC inequality with a fixed
exponent, and the two bounds for rational cycles of exact period three with which Theorem 2.2
compares it.

Three notions of the paper are notions of Mathlib.

* A point `x` has *exact period* `n ≥ 1` for a map `f` if `n` is the least positive integer with
  `fⁿ(x) = x`. This is `Function.minimalPeriod f x = n`. Mathlib gives the minimal period `0` to the
  points which are not periodic, so for `n ≥ 1` the equation says exactly this.
* The *denominator* `den(c)` of a rational number `c`, the least positive integer `n` with
  `n c ∈ ℤ`, is `c.den`, and `c = c.num / c.den` is the representation in lowest terms.
* Integers `a` and `b` are *coprime* if `IsCoprime a b`, that is, if `x a + y b = 1` for some
  integers `x` and `y`.
-/

@[expose] public section

namespace PeriodicPoints

/-- The map `f_c(x) = x² + c` of the quadratic family, over a field `K`. -/
def quadMap {K : Type*} [Field K] (c x : K) : K := x ^ 2 + c

/-- The support `supp(d)` of a nonzero integer `d`: the finite set of its prime divisors. -/
def supp (d : ℤ) : Finset ℕ := d.natAbs.primeFactors

/-- The radical `rad(d)` of a nonzero integer `d`: the product of its distinct prime divisors. -/
def rad (d : ℤ) : ℕ := ∏ p ∈ supp d, p

/-- The ABC inequality (2.1) with exponent `κ` and constant `C`: the bound
`max {|a|, |b|, |a + b|} ≤ C rad(ab(a + b))^κ` holds for all coprime integers `a` and `b` with
`ab(a + b) ≠ 0`. -/
def ABCInequalityWith (κ C : ℝ) : Prop :=
  ∀ a b : ℤ, IsCoprime a b → a * b * (a + b) ≠ 0 →
    (max |a| (max |b| |a + b|) : ℝ) ≤ C * (rad (a * b * (a + b)) : ℝ) ^ κ

/-- The ABC inequality with exponent `κ`: the bound (2.1) holds with some constant `C > 0`. -/
def ABCInequality (κ : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ABCInequalityWith κ C

/-- The ABC conjecture in the form of Conjecture 2.1: for every `κ > 1`, the ABC inequality with
exponent `κ` holds. The library proves (`abcConjecture_iff_familiar`) that this is equivalent to the
usual form: for every `ε > 0` there is `C > 0` with `|c| ≤ C rad(abc)^(1 + ε)` for all coprime
integers `a`, `b`, and `c` with `a + b = c` and `abc ≠ 0`. -/
def ABCConjecture : Prop := ∀ κ : ℝ, 1 < κ → ABCInequality κ

/-- Condition (2) of Theorem 2.2 with exponent `κ` and constant `C`. For every `c ∈ ℚ` and every
rational point `x₀` of exact period `3` for `f_c`, the denominator of `c` is a square `d²`, and the
bound (2.2), `max {|a|, |b|, |a + b|} ≤ C rad(d)^κ`, holds when `x₀ + f_c(x₀) = a / b` with coprime
integers `a` and `b`. -/
def CycleBoundWith (κ C : ℝ) : Prop :=
  ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
    ∃ d : ℕ, c.den = d ^ 2 ∧
      ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → x₀ + quadMap c x₀ = a / b →
        (max |a| (max |b| |a + b|) : ℝ) ≤ C * (rad d : ℝ) ^ κ

/-- Condition (2) of Theorem 2.2 with exponent `κ`: the bound (2.2) holds for all rational cycles
of exact period `3`, with one constant `C > 0`. -/
def CycleBound (κ : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ CycleBoundWith κ C

/-- Condition (3) of Theorem 2.2 with exponent `κ` and constant `C`: the bound
`|m| ≤ C rad(n)^(6κ)` holds for every `c = m / n` in lowest terms for which `f_c` has a rational
point of exact period `3`. -/
def ParameterBoundWith (κ C : ℝ) : Prop :=
  ∀ c : ℚ, (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) →
    |(c.num : ℝ)| ≤ C * (rad c.den : ℝ) ^ (6 * κ)

/-- Condition (3) of Theorem 2.2 with exponent `κ`: the bound `|m| ≤ C rad(n)^(6κ)` holds for all
these parameters, with one constant `C > 0`. -/
def ParameterBound (κ : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ParameterBoundWith κ C

end PeriodicPoints
