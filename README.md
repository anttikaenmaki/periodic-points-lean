# Lean formalization of "Rational period-three cycles in the quadratic family and the ABC conjecture"

A formalization in Lean 4 with Mathlib of the paper "Rational period-three cycles in the quadratic
family and the ABC conjecture" by Antti Käenmäki and Pekka Kosunen,
[arXiv:2610.39820](https://arxiv.org/abs/2610.39820). The formalized version is the one of December
26, 2026, and the numbers of the theorems and of the displays are its numbers. Version 1 on arXiv,
of October 29, 2026, has another title, "Rational points of exact period three for the quadratic
family", and several of its statements are other ones; among them is Theorem 2.2, which gives one
direction only. It does not have Proposition 7.3 and Remarks 7.4 and 7.5.

## The main results

The paper compares the ABC conjecture with a question on a very simple dynamical system, the maps
$f_c(x) = x^2 + c$ with $c \in \mathbb Q$. How large can the numerator of $c$ be, compared with the
product of the primes which divide its denominator, when $f_c$ has a rational cycle of exact period
three? Such a cycle consists of three different rational numbers which $f_c$ permutes cyclically,
and each of them is a rational point of exact period three.

Write $\mathrm{rad}(n)$ for the product of the primes which divide $n$. The *ABC inequality with
exponent* $\kappa$ holds if there is a constant $C \gt 0$ with

$$\max \lbrace \vert a\vert, \vert b\vert, \vert a + b\vert \rbrace \le C\thinspace\mathrm{rad}(ab(a + b))^\kappa$$

for all coprime integers $a$ and $b$ with $ab(a + b) \ne 0$. The ABC conjecture says that it holds
for every $\kappa \gt 1$. This is equivalent to the usual form, that for every $\varepsilon \gt 0$
there is $C \gt 0$ with $\vert c\vert \le C\thinspace\mathrm{rad}(abc)^{1 + \varepsilon}$ for all coprime
integers $a$, $b$, and $c$ with $a + b = c$ and $abc \ne 0$ (`abcConjecture_iff_familiar`).

> **Theorem 2.2.** Let $\kappa \gt 0$. The following three conditions are equivalent.
>
> 1. The ABC inequality with exponent $\kappa$ holds.
> 2. There is $C \gt 0$ such that
>    $\max \lbrace \vert a\vert, \vert b\vert, \vert a + b\vert \rbrace \le C\thinspace\mathrm{rad}(d)^\kappa$
>    for every $c \in \mathbb Q$ and every rational point $x_0$ of exact period three for $f_c$, where
>    $d^2$ is the denominator of $c$, and $x_0 + f_c(x_0) = a / b$ with coprime integers $a$ and $b$.
> 3. There is $C \gt 0$ such that $\vert m\vert \le C\thinspace\mathrm{rad}(n)^{6\kappa}$ for every
>    $c = m / n$ in lowest terms for which $f_c$ has a rational point of exact period three.
>
> The first two hold with the same constants $C$. In particular, the ABC conjecture holds if and only
> if the second condition holds for every $\kappa \gt 1$, and if and only if the third one does.
>
> Lean: `period3_tfae` and `abcConjecture_tfae`

So the ABC conjecture is true if and only if for every $\varepsilon \gt 0$ there is $C \gt 0$ with
$\vert m\vert \le C\thinspace\mathrm{rad}(n)^{6 + \varepsilon}$ for every $c = m / n$ in lowest terms
for which $f_c$ has such a cycle: `abcConjecture_iff_parameters`. No result of the literature is
assumed for these theorems.

Two companions replace the ABC conjecture by theorems of the literature.

> **Proposition 2.3.** Let $S$ be a finite set of $s$ primes. There are at most $7^{2s + 3}$ numbers
> $c \in \mathbb Q$ for which $f_c$ has a rational cycle of exact period three and all prime divisors
> of the denominator of $c$ lie in $S$.
>
> Lean: `evertse_count`, from a theorem of Evertse

> **Proposition 2.4.** There is an absolute constant $C_0 \gt 0$ with the following property. Let
> $f_c$ have a rational point $x_0$ of exact period three, let $S$ be the set of the prime divisors of
> the denominator of $c$, and let $x_0 + f_c(x_0) = a / b$ with coprime integers $a$ and $b$. Then
>
> $$\log \max \lbrace \vert a\vert, \vert b\vert \rbrace \lt C_0 \left( \prod_{p \in S} p \right)^{1/3} \left( \sum_{p \in S} \log p \right)^3.$$
>
> Lean: `unconditional_height`, from a theorem of Stewart and Yu

For a rational cycle of any exact period $n \ge 2$, Theorem 3.4 bounds, under the ABC inequality,
every rational number $\tau$ such that the numerators and the denominators of $\tau$ and $\tau + 1$
have only prime divisors of the denominator of $c$. The paper has also a model of the iteration in
the plane (Theorem 4.1), the parametrization of the cycles of period three (Proposition 5.2), and a
description of their locus. It isolates a second curve, the ghost curve, and shows that it is an
elliptic curve without a rational point of exact period three (Lemma 6.1 and Proposition 6.2).

## What is proved, and from what

The library `PeriodicPoints` proves these results and all other results of the paper, Propositions
2.3 and 2.4 from the two results of the literature which are named below.

* Lean checks every proof. No proof is missing, and no axiom is used but the three standard ones.
* A result which the paper takes from the literature, and which is not proved here, is a hypothesis
  of the theorems which use it, never an axiom.
* Whether a Lean statement says what the paper says is not checked by Lean. `Challenge.lean` states
  Theorem 2.2 on Mathlib alone, with every definition which it needs, so that a reader can compare it
  without the rest.

### The results which are assumed

<!-- BEGIN generated: assumptions -->
| Id | Result and source | Lean name | Numbered items which depend on it |
|---|---|---|---|
| H1 | For nonzero $l$ and $\mu$ in a number field of degree $m$, the equation $l x + \mu y = 1$ has at most $3 \cdot 7^{m + 2s}$ solutions in $S$-units, where $S$ is a finite set of $s$ primes which contains the infinite ones. Source: J.-H. Evertse, On equations in S-units and the Thue–Mahler equation, Invent. Math. 75 (1984), 561–584, Theorem 1. | `EvertseTheorem` | 2.3 |
| H2 | There is $c \gt 0$ such that $z \lt \exp(c G^{1/3} (\log G)^3)$ for all positive integers $x$, $y$, and $z$ with $x + y = z$ and $\gcd(x, y, z) = 1$, where $G$ is the product of the primes which divide $xyz$. Source: C. L. Stewart and K. Yu, On the abc conjecture, II, Duke Math. J. 108 (2001), 169–181, Theorem 1. | `StewartYuTheorem` | 2.4 |

Not among them, because it is a notion and states no result of the literature: `ABCConjecture`.
<!-- END generated: assumptions -->

`ABCConjecture` is Conjecture 2.1 of the paper, a proposition with which the theorems compare other
propositions. Only `conditional_count` has it as a hypothesis: it renders a passage of Section 7
which starts from the conjecture. Theorem 3.4 has the ABC inequality with a constant as a
hypothesis, as in the paper.

### What is not formalized as it stands in the paper

No statement is narrower than in the paper. These have another form, or say more.

* **More general.** These are the main cases. Theorem 2.2 is stated for every real $\kappa$; the
  paper has $\kappa \gt 0$.
  Its first two conditions hold with the same constant for every real $C$, not only for $C \gt 0$.
  Lemma 3.1 is stated for $n = 0$ too, where the product is empty (`telescoping`).
  The recursion of Theorem 4.1 is stated for $u_n \ne 0$, without the condition $u_0 \ne 0$ of the
  theorem (`dictionary_recursion`). The converse half of Proposition 5.2 is stated over every field
  of characteristic $0$; the paper states the proposition for rational numbers. Proposition 6.2 is
  stated over every field of characteristic $0$, apart from the real curve; the paper has it over
  $\mathbb Q$. In Remark 7.4 the values of the function $F$ need not be positive. That every pair of
  integers $a$ and $b$ with $ab(a + b) \ne 0$ comes from a rational cycle of exact period three is
  stated without asking that they are coprime (`exists_cycle_of_pair`).
* **Proposition 5.2**, the direct half, is stated for rational $t$, as in the paper. Over a field of
  characteristic $0$ it is stated for $t^2 + t + 1 \ne 0$ (`param_minimalPeriod`), and this
  condition cannot be left out (`paramX₀_fixed`).
* **Proposition 6.2.** That the projective closure of the ghost curve is an elliptic curve with the
  origin $(1, 0)$ is stated through the change of coordinates of the paper: it carries the closure
  onto a Weierstrass curve, which is an elliptic curve in the sense of Mathlib, and $(1, 0)$ to the
  point at infinity. That the real curve in the affine plane consists of three arcs is stated as a
  homeomorphism with three disjoint copies of the line.
* **Decimal values**, such as $u \approx -1.465571232$, are stated with an error of less than half a
  unit of the last digit given.

<details>
<summary>Facts and steps of the paper without a Lean statement of their own</summary>

The following have no Lean statement of their own.

* Facts which the paper recalls from the literature. Among them are the results on cycles of the
  periods 1, 2, 4, 5, and 6, and the conjectures on larger periods; that the dynatomic curve of
  period three has genus 0, and that its polynomial has degree 6, and degree 3 in $c$, which is the
  bound of Proposition 7.1; the minimality property of $c = -29/16$ of Morton and Raianu; the
  theorem of Eliahou and Fares on denominators with at most two prime divisors, and their result
  that every prime divisor of the sum of the numerators of any two distinct periodic points divides
  their denominator, of which the case of consecutive points is proved; the general facts on plane
  cubics before Proposition 6.2, among them their genus and their parametrizations; and what is
  known today: the proofs of the ABC conjecture which have been announced, that no triple of a
  larger quality than the one of Reyssat is known, that apart from the announced proofs no exponent
  is known for which the conditions of Theorem 2.2 hold, and that no stronger height bound than the
  one of Proposition 2.4 is known without the ABC conjecture.
* Steps inside a proof whose result is stated, for instance the products of the sums of consecutive
  numerators in Propositions 3.3 and 7.2, the formula for $4c(t) + 7$ in Proposition 7.3, in
  Proposition 6.2 the cubic in the coordinates which carry the tangent to the line at infinity and
  the completed square, and in Remark 7.4 the heights of the parameters of $x_0$ and $x_1$ and which
  of them is the larger one.
* Comparisons of methods and with the literature, for instance that one direction of Theorem 2.2 is
  the case of period three of Theorem 3.4.

</details>

### The statements of the paper

<details>
<summary>Every numbered statement with its Lean name and what it assumes</summary>

<!-- BEGIN generated: statements -->
| Item | Lean | Assumes | Status |
|---|---|---|---|
| Conjecture 2.1 | `ABCConjecture`, `ABCInequality`, `ABCInequalityWith` |  | definition |
| Theorem 2.2 | `period3_tfae`, `abcConjecture_tfae` | none | proved |
| Proposition 2.3 | `evertse_count` | H1 | proved |
| Proposition 2.4 | `unconditional_height` | H2 | proved |
| Lemma 3.1 | `telescoping`, `telescoping_of_minimalPeriod`, `prod_orbit_add_mul_sub` | none | proved |
| Proposition 3.2 | `denominator_transfer` | none | proved |
| Proposition 3.3 | `periodN_sunit` | none | proved |
| Theorem 3.4 | `abc_template` | none | proved |
| Theorem 4.1 | `dictionary_formulas`, `dictionary_recursion`, `dictionary_iterate`, `dictionary_period`, `dictionary_hasExactPeriodG` | none | proved |
| Lemma 5.1 | `period3_uv` | none | proved |
| Proposition 5.2 | `classification`, `classification_converse`, `classification_parameter` | none | proved |
| Lemma 6.1 | `period3_uv_direct`, `ghost_no_period3`, `ghost_factorization` | none | proved |
| Proposition 6.2 | `ghostLocus_eq`, `infinity_distinct`, `ghostCubic_nonsingular`, `ghost_tangent`, `ghostProj_image`, `ghostProj_origin`, `ghost_affine_change`, `ghostChange_det`, `ghostWeierstrass_isElliptic`, `ghostWeierstrass_nonsingular`, `ghostLocus_isConnected`, `ghost_arcs` | none | proved |
| Proposition 7.1 | `fixed_point_cubic`, `fixed_point_count` | none | proved |
| Proposition 7.2 | `rational_sunit` | none | proved |
| Proposition 7.3 | `paramC_eq`, `paramC_den`, `paramC_num` | none | proved |
| Remark 7.4 | `general_bounds`, `general_height_bounds` | none | claims proved |
| Remark 7.5 | `parameters_of_cycle`, `triples_of_cycle`, `parameters_of_inverse`, `paramC_sub_paramC_inv`, `paramC_swap`, `parameters_of_example`, `paramsOfIdentity_eq`, `paramsOfIdentity_one` | none | claims proved |

The words under Status: *proved*, every clause of the statement has a Lean statement, and all are proved; *claims proved*, a remark or an example whose mathematical claims are stated and proved; *definition*, a definition of the paper, with its Lean counterpart.
<!-- END generated: statements -->

</details>

## Building

```sh
lake exe cache get
lake build
```

`Solution.lean` names the proofs of the statements in `Challenge.lean`, where each theorem has the
placeholder `sorry` on purpose. On Linux, `lake comparator` checks that the two agree.

<!-- BEGIN generated: facts -->
The project is at Lean and Mathlib v4.37.1. The library has 13 files and a root module, with 4,497 lines and 256 theorems and lemmas. None of its 522 constants depends on an axiom other than `propext`, `Classical.choice`, and `Quot.sound`. The formalized version of the paper is the version of December 26, 2026. The statements and their numbers are those of this version.
<!-- END generated: facts -->

## Conventions

<details>
<summary>How the notions of the paper are written in Lean</summary>

**The maps and their cycles.**

* `quadMap c` is the map $f_c(x) = x^2 + c$, over any field. Rational numbers are $\mathbb Q$, and
  results which the paper states over a field have a variable field $K$.
* A point $x$ has exact period $n \ge 1$ for a map $f$ if $n$ is the least positive integer with
  $f^n(x) = x$. This is `Function.minimalPeriod f x = n`. Mathlib gives the minimal period $0$ to
  points which are not periodic, so the equation means nothing else for $n \ge 1$.
* A cycle is given by its starting point $x_0$, and `orbit c x₀ j` is $x_j = f_c^j(x_0)$. The sums
  of (4.1) are `uSeq c x₀ n = x_n + x_{n+1}` and `vSeq c x₀ n = x_n + x_{n+2}`.

**Rational numbers.**

* $\mathrm{den}(c)$, the least positive integer $n$ with $n c \in \mathbb Z$, is `c.den`; the
  theorem `isLeast_den` says that this is the same number. `c = c.num / c.den` is the representation
  in lowest terms.
* "Write $\mathrm{den}(c) = d^2$ with $d \in \mathbb N$" is rendered by
  `∃ d : ℕ, c.den = d ^ 2 ∧ …`. So the statement contains the claim that the denominator is a
  square, and $d$ is unique.
* The words "with $t = a / b$ for coprime integers $a$ and $b$" are rendered by
  `∀ a b : ℤ, b ≠ 0 → IsCoprime a b → t = a / b → …`, so a statement holds for both signs of the
  pair.
* $h(t)$ is Mathlib's logarithmic height `Height.logHeight₁ t`. By `logHeight_div` it is
  $\log \max \lbrace \vert a\vert, \vert b\vert \rbrace$ for $t = a / b$ with coprime integers $a$
  and $b$, which is the definition of the paper.

**Primes, radicals, and $S$-units.**

* $\mathrm{supp}\thinspace d$ is the finite set of the prime divisors of the integer $d$, and
  $\mathrm{rad}\thinspace d$ is their product, a natural number. By `rad_eq_radical` it is Mathlib's
  radical. Both are used for $d \ne 0$.
* `IsSUnit S r` says that the rational number $r$ is an $S$-unit: it is not zero, and all prime
  divisors of its numerator and of its denominator lie in the finite set $S$. The set is not asked
  to consist of primes, because its other elements play no role.
* `ABCInequalityWith κ C` is the inequality (2.1) with the constant $C$, and `ABCInequality κ` says
  that it holds with some $C \gt 0$. `ABCConjecture` is Conjecture 2.1. It is a proposition with a
  name, and no theorem assumes it without saying so in its statement.
* In Propositions 2.3 and 7.1 the number of elements of a set is `Set.encard`, which is infinite for an
  infinite set. So "at most" includes there that there are finitely many.

**The $(u, v)$-model.**

* $G$ is the rational map (4.2) of the plane $K \times K$. It is defined for $u \ne 0$. A quotient
  by $0$ is $0$ in Lean, so $G (0, v)$ has the value $(0, 0)$, which means nothing.
  `HasExactPeriodG n p` says that $p$ has exact period $n$ for $G$ and that the iterates which this
  needs are defined.

**The ghost curve.**

* `ghostPoly u v` is the polynomial of the curve in the affine plane, and `ghostCubic K` is its
  homogenization in three variables over the field $K$. The projective closure of the curve,
  `ghostLocus K`, is the set of the points of the projective plane `ℙ K (Fin 3 → K)` at which the
  homogenization vanishes. The real projective plane has the quotient topology of Mathlib.
* What holds over an algebraic closure in the paper, such as nonsingularity and irreducibility, is
  stated over every field of characteristic $0$.
* That the curve is an elliptic curve is stated by the change of coordinates of the paper. It
  carries the curve onto a Weierstrass curve which is elliptic in the sense of Mathlib, and it
  carries the point $(1, 0)$ to the point at infinity.

</details>

## Cited results which are proved here or in Mathlib

<details>
<summary>Results of the literature which the paper cites and this project does not assume</summary>

| Cited result | Where the paper cites it | Here |
|---|---|---|
| Walde and Russo; Eliahou and Fares: the denominator of a periodic point | Proposition 3.2 | proved: `denominator_transfer` |
| Eliahou and Fares: the prime divisors of the sum of two consecutive points | Propositions 3.3 and 7.2 | proved: `periodN_sunit`, `rational_sunit` |
| Erkama: the product of the consecutive sums is $1$ | Lemma 3.1 | proved: `telescoping` |
| Erkama; Kosunen: the $(u, v)$-model and the relation $v = -1/(1 + u)$ | Theorem 4.1, Lemma 5.1 | proved: `dictionary_formulas`, `dictionary_recursion`, `period3_uv` |
| Piipponen and Erkama: the ABC conjecture as a bound for rational cycles of period three | Sections 1 and 2 | proved: `abcConjecture_tfae` |
| Reyssat, after Browkin and Brzeziński: $2 + 3^{10} \cdot 109 = 23^5$ and its quality | Section 1 | proved: `reyssat_example` |
| Poonen; Fu and Stoll; Erkama: the parametrization of the cycles of period three | Proposition 5.2 | proved: `classification`, `classification_converse` |
| Morton and Raianu: the numerator and the denominator of $c(t)$, and $c(a/b)$ against $c(b/a)$ | Proposition 7.3, Remark 7.5 | proved: `paramC_eq`, `paramC_den`, `paramC_swap` |
| Silverman: at most three parameters $c$ for a given point | Proposition 7.1 | proved: `fixed_point_count` |
| Silverman: the discriminant, and that a Weierstrass curve is nonsingular when it is not zero | Proposition 6.2 | in Mathlib |
| Silverman: a Weierstrass curve has one point at infinity | Proposition 6.2 | in Mathlib |
| Silverman: what an elliptic curve is | Proposition 6.2 | in Mathlib, as a definition |

</details>

## Layout

<details>
<summary>The files</summary>

| File | Content |
|---|---|
| `Vocabulary.lean` | The definitions of the main theorem, on Mathlib alone |
| `Basic.lean` | These definitions in the words of the paper, the $S$-units, and exact period three |
| `Literature.lean` | The two results which are assumed |
| `PeriodN.lean` | Section 3: cycles of any exact period |
| `UVModel.lean` | Section 4: the map $G$ and the dictionary |
| `PeriodThree.lean` | Section 5: the relation $v = -1/(1 + u)$ and the parametrization |
| `GhostCurve.lean`, `GhostElliptic.lean`, `GhostReal.lean` | Section 6: the locus of exact period three, and the ghost curve as an elliptic curve and as a real curve |
| `Arithmetic.lean` | Section 7: Propositions 7.1 to 7.3 and Remark 7.5 |
| `Main.lean` | Theorem 2.2, Remark 7.4, and the text on the ABC inequality |
| `Companions.lean` | Propositions 2.3 and 2.4 with the steps of their proofs; only theorems of this file assume a cited result |
| `Counting.lean` | The counts and the heights in the text of Sections 1 and 7 |

</details>

## License

The license is in `LICENSE`, and `formalization.yaml` has the authors, the sources, and how the
formalization was made and reviewed.
