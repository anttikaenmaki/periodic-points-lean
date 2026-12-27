module

public import Mathlib

/-!
# Rational cycles of exact period three and the ABC conjecture: the main theorem

This file states the main theorem of the paper "Rational period-three cycles in the quadratic family
and the ABC conjecture" by Antti Käenmäki and Pekka Kosunen (arXiv:2610.39820), with every definition
which it needs, on Mathlib alone. The library `PeriodicPoints` proves it under the same names. The
version of the paper is the one which is to appear on arXiv as version 2.

## What the theorems say

For a rational number `c` let `f_c(x) = x² + c`. A rational cycle of exact period three consists of
three different rational numbers which `f_c` permutes cyclically. If `f_c` has such a cycle, then
the denominator of `c` is a square `d²`, and for a point `x₀` of the cycle the sum `x₀ + f_c(x₀)`,
written as `a / b` in lowest terms, determines `c` and `x₀`. The main theorem says that a bound for
`a` and `b` in terms of the primes which divide `d` is the same as an ABC inequality.

* **Theorem 2.2** (`period3_tfae`). Fix an exponent `κ`. The ABC inequality with this exponent asks
  for a constant `C > 0` such that `max {|a|, |b|, |a + b|} ≤ C rad(ab(a + b))^κ` for all coprime
  integers `a` and `b` with `ab(a + b) ≠ 0`. It is equivalent to the bound
  `max {|a|, |b|, |a + b|} ≤ C rad(d)^κ` for all rational cycles of exact period three, with the same
  constant `C`, and also to a bound `|m| ≤ C rad(n)^(6κ)`, with another constant, for every
  `c = m / n` in lowest terms for which `f_c` has such a cycle.
* The last sentence of the theorem (`abcConjecture_tfae`). The ABC conjecture, which is the ABC
  inequality for every exponent `κ > 1`, holds if and only if the second bound holds for every
  `κ > 1`, and if and only if the third one does. The equivalence with the second bound, for all
  these exponents at once, was observed by S. Piipponen and T. Erkama, Rational cycles of quadratic
  polynomials, JP J. Algebra Number Theory Appl. 33 (2014), page 129.
* The form of the abstract (`abcConjecture_iff_parameters`). The ABC conjecture holds if and only if
  for every `ε > 0` there is `C > 0` with `|m| ≤ C rad(n)^(6 + ε)` for every `c = m / n` in lowest
  terms for which `f_c` has a rational point of exact period three.

## What is assumed

No result of the literature is assumed. The ABC conjecture occurs only as a proposition which the
theorems compare with other propositions.

## Conventions

A point `x` has *exact period* `n ≥ 1` for a map `f` if `n` is the least positive integer with
`fⁿ(x) = x`. This is `Function.minimalPeriod f x = n`; Mathlib gives the minimal period `0` to the
points which are not periodic. The numerator and the denominator of a rational number `c` in lowest
terms are `c.num` and `c.den`. For integers, `IsCoprime a b` says that `x a + y b = 1` for some
integers `x` and `y`, so that `a` and `b` have no common prime divisor, and a quotient `a / b` is
written with `b ≠ 0`. Powers with the exponent `κ` are powers of real numbers, and the radical is at
least one. Numbers such as (2.1) and Theorem 2.2 are those of the paper.
-/

@[expose] public noncomputable section

-- The options of the project, for whoever compiles this file by itself.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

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

/-! ## The theorems -/

namespace PeriodicPoints

/-- **Theorem 2.2**. For every real number `κ` the following are equivalent. The paper assumes
`κ > 0`, which is not needed here; for `κ ≤ 1` all three fail, as the library proves
(`conditions_fail`).

1. The ABC inequality with exponent `κ` holds.
2. There is `C > 0` such that `max {|a|, |b|, |a + b|} ≤ C rad(d)^κ` for every `c ∈ ℚ` and every
   rational point `x₀` of exact period `3` for `f_c`, where `den(c) = d²` and
   `x₀ + f_c(x₀) = a / b` with coprime integers `a` and `b`.
3. There is `C > 0` such that `|m| ≤ C rad(n)^(6κ)` for every `c = m / n` in lowest terms for which
   `f_c` has a rational point of exact period `3`.

Moreover, (1) and (2) hold with the same constant `C`. -/
theorem period3_tfae (κ : ℝ) :
    List.TFAE [ABCInequality κ, CycleBound κ, ParameterBound κ] ∧
      ∀ C : ℝ, ABCInequalityWith κ C ↔ CycleBoundWith κ C := by
  sorry

/-- **Theorem 2.2**, the last sentence. The ABC conjecture holds if and only if condition (2) holds
for every `κ > 1`, and if and only if condition (3) holds for every `κ > 1`. -/
theorem abcConjecture_tfae :
    List.TFAE [ABCConjecture, ∀ κ : ℝ, 1 < κ → CycleBound κ,
      ∀ κ : ℝ, 1 < κ → ParameterBound κ] := by
  sorry

/-- The abstract and Section 1: the ABC conjecture holds if and only if for every `ε > 0` there is
`C > 0` such that `|m| ≤ C rad(n)^(6 + ε)` for every `c = m / n` in lowest terms for which `f_c` has
a rational point of exact period `3`. -/
theorem abcConjecture_iff_parameters :
    ABCConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ c : ℚ, (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) →
          |(c.num : ℝ)| ≤ C * (rad c.den : ℝ) ^ (6 + ε) := by
  sorry

end PeriodicPoints
