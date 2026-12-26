module

public import PeriodicPoints.Basic

/-!
# Section 3: telescoping and the `S`-unit structure

The general results on rational cycles of any exact period `n ≥ 2`: the product of the sums of
consecutive points is `1` (Lemma 3.1, which holds over every field and needs only `x_n = x₀` and
`x₀ ≠ x₁`), the denominator of `c` is a square which determines the denominator of every rational
periodic point (Proposition 3.2), the sums of consecutive points are `S`-units (Proposition 3.3),
and the ABC inequality bounds every `τ` for which `τ` and `τ + 1` are `S`-units (Theorem 3.4).

The cycle `(x₀, …, x_{n-1})` is given by its starting point, `x_j` is `orbit c x₀ j`, and `x_n = x₀`
is part of the exact period `n`. Where the paper writes `den(c) = d²` with `d ∈ ℕ`, the statement
says that there is such a `d`; it is unique.
-/

@[expose] public section

namespace PeriodicPoints

section Field

variable {K : Type*} [Field K]

/-- The orbit `x_n = f_cⁿ(x₀)` of a point `x₀`, so that `x_{n+1} = x_n² + c`. -/
def orbit (c x₀ : K) (n : ℕ) : K := (quadMap c)^[n] x₀

theorem orbit_zero (c x₀ : K) : orbit c x₀ 0 = x₀ := rfl

theorem orbit_one (c x₀ : K) : orbit c x₀ 1 = quadMap c x₀ := rfl

theorem orbit_two (c x₀ : K) : orbit c x₀ 2 = quadMap c (quadMap c x₀) := rfl

theorem orbit_succ (c x₀ : K) (n : ℕ) : orbit c x₀ (n + 1) = orbit c x₀ n ^ 2 + c :=
  Function.iterate_succ_apply' (quadMap c) n x₀

/-- A point of exact period `n` returns after `n` steps: `x_{j+n} = x_j`. -/
theorem orbit_add_period {c x₀ : K} {n : ℕ} (h : Function.minimalPeriod (quadMap c) x₀ = n)
    (j : ℕ) : orbit c x₀ (j + n) = orbit c x₀ j := by
  subst h
  exact Function.iterate_add_minimalPeriod_eq

/-- Every point of the orbit of a periodic point is periodic. -/
theorem orbit_mem_periodicPts {c x₀ : K} (h : x₀ ∈ Function.periodicPts (quadMap c)) (j : ℕ) :
    orbit c x₀ j ∈ Function.periodicPts (quadMap c) := by
  obtain ⟨n, hn, hper⟩ := h
  exact ⟨n, hn, hper.apply_iterate j⟩

/-- The identity (3.1) in the proof of Lemma 3.1: the product of the sums `x_j + x_{j+1}` over
`j ∈ {0, …, m - 1}`, multiplied by `x₀ - x₁`, is `x_m - x_{m+1}`. The paper states it for `m ≥ 1`;
for `m = 0` both sides are `x₀ - x₁`. -/
theorem prod_orbit_add_mul_sub (c x₀ : K) (m : ℕ) :
    (∏ j ∈ Finset.range m, (orbit c x₀ j + orbit c x₀ (j + 1))) *
      (orbit c x₀ 0 - orbit c x₀ 1) = orbit c x₀ m - orbit c x₀ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, orbit_succ c x₀ (m + 1), orbit_succ c x₀ m]
    ring

/-- **Lemma 3.1**. Let `K` be a field. If `x_n = x₀` and `x₀ ≠ x₁`, then the product of the sums
`x_j + x_{j+1}` over `j ∈ {0, …, n - 1}` is `1`. The paper has `n ≥ 1`; for `n = 0` the product is
empty. -/
theorem telescoping {c x₀ : K} {n : ℕ} (hn : orbit c x₀ n = x₀) (h01 : x₀ ≠ orbit c x₀ 1) :
    ∏ j ∈ Finset.range n, (orbit c x₀ j + orbit c x₀ (j + 1)) = 1 := by
  have hprod := prod_orbit_add_mul_sub c x₀ n
  -- `x_{n+1} = x₁`, because `x_n = x₀`
  have h1 : orbit c x₀ (n + 1) = orbit c x₀ 1 := by
    rw [orbit_succ c x₀ n, hn, orbit_one, quadMap]
  rw [orbit_zero, hn, h1] at hprod
  exact mul_right_cancel₀ (sub_ne_zero.2 h01) (hprod.trans (one_mul _).symm)

/-- Lemma 3.1 for a point of exact period `n ≥ 2`, which satisfies its hypotheses: the case in which
the paper applies the lemma. -/
theorem telescoping_of_minimalPeriod {c x₀ : K} {n : ℕ} (hn : 2 ≤ n)
    (h : Function.minimalPeriod (quadMap c) x₀ = n) :
    ∏ j ∈ Finset.range n, (orbit c x₀ j + orbit c x₀ (j + 1)) = 1 := by
  refine telescoping ?_ fun h0 => ?_
  · have h1 := orbit_add_period h 0
    rwa [zero_add, orbit_zero] at h1
  · have h1 : Function.minimalPeriod (quadMap c) x₀ = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 h0.symm
    omega

end Field

/-! ### The denominators along an orbit

The exponent of a prime `p` in the denominator of a rational number `x` is
`x.den.factorization p`. This is `max {0, -v_p(x)}` for the `p`-adic valuation `v_p` of the paper,
and `x = 0` is no exception. -/

namespace PeriodNAux

/-- The exponent of `p` in the denominator of `a + b` is at most the larger one of the exponents in
the denominators of `a` and `b`. -/
theorem factorization_den_add_le (p : ℕ) (a b : ℚ) :
    (a + b).den.factorization p ≤ max (a.den.factorization p) (b.den.factorization p) := by
  have h := (Nat.factorization_le_iff_dvd (a + b).den_nz (Nat.lcm_ne_zero a.den_nz b.den_nz)).2
    (Rat.add_den_dvd_lcm a b) p
  rwa [Nat.factorization_lcm a.den_nz b.den_nz, Finsupp.sup_apply] at h

/-- If the exponent of `p` in the denominator of `a` is less than the one in the denominator of `b`,
then the exponents in the denominators of `a + b` and `b` are equal. -/
theorem factorization_den_add_eq {p : ℕ} {a b : ℚ}
    (h : a.den.factorization p < b.den.factorization p) :
    (a + b).den.factorization p = b.den.factorization p := by
  have h1 := factorization_den_add_le p a b
  have h2 := factorization_den_add_le p (a + b) (-a)
  rw [add_neg_cancel_comm, Rat.neg_den] at h2
  omega

/-- The exponent of `p` in the denominator of `x²` is twice the exponent in the denominator of
`x`. -/
theorem factorization_den_sq (p : ℕ) (x : ℚ) :
    (x ^ 2).den.factorization p = 2 * x.den.factorization p := by
  rw [Rat.den_pow, Nat.factorization_pow, smul_apply, smul_eq_mul]

/-- One step of the orbit when the denominator of `x²` has the larger exponent of `p`. -/
theorem factorization_den_quadMap_of_lt {p : ℕ} {c x : ℚ}
    (h : c.den.factorization p < 2 * x.den.factorization p) :
    (quadMap c x).den.factorization p = 2 * x.den.factorization p := by
  rw [← factorization_den_sq] at h ⊢
  rw [quadMap, add_comm, factorization_den_add_eq h]

/-- One step of the orbit when the denominator of `c` has the larger exponent of `p`. -/
theorem factorization_den_quadMap_of_gt {p : ℕ} {c x : ℚ}
    (h : 2 * x.den.factorization p < c.den.factorization p) :
    (quadMap c x).den.factorization p = c.den.factorization p := by
  rw [← factorization_den_sq] at h
  rw [quadMap, factorization_den_add_eq h]

/-- For a rational periodic point `x` of `f_c`, twice the exponent of `p` in the denominator of `x`
is at most the exponent of `p` in the denominator of `c`. -/
theorem two_mul_factorization_den_le (p : ℕ) {c x : ℚ}
    (hx : x ∈ Function.periodicPts (quadMap c)) :
    2 * x.den.factorization p ≤ c.den.factorization p := by
  by_contra! h
  obtain ⟨n, hn, hper⟩ := hx
  -- otherwise the exponents of `p` in the denominators grow along the orbit
  have key : ∀ m : ℕ, x.den.factorization p + m ≤ ((quadMap c)^[m] x).den.factorization p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', factorization_den_quadMap_of_lt (by omega)]
      omega
  have h1 := key n
  rw [hper.eq] at h1
  omega

end PeriodNAux

/-- If `x` is a rational periodic point of `f_c`, then the denominator of `c` is the square of the
denominator of `x`. -/
theorem den_eq_den_sq_of_mem_periodicPts {c x : ℚ}
    (hx : x ∈ Function.periodicPts (quadMap c)) : c.den = x.den ^ 2 := by
  refine Nat.eq_of_factorization_eq c.den_nz (pow_ne_zero 2 x.den_nz) fun p => ?_
  rw [← Rat.den_pow, PeriodNAux.factorization_den_sq]
  refine le_antisymm ?_ (PeriodNAux.two_mul_factorization_den_le p hx)
  by_contra! h
  -- otherwise the exponent for the periodic point `f_c(x)` is too large
  have h1 := PeriodNAux.two_mul_factorization_den_le p (orbit_mem_periodicPts hx 1)
  rw [orbit_one, PeriodNAux.factorization_den_quadMap_of_gt h] at h1
  omega

/-- **Proposition 3.2**. If `f_c`, with `c ∈ ℚ`, has a rational periodic point, then the denominator
of `c` is a square `d²`, and every rational periodic point of `f_c` has the denominator `d`. -/
theorem denominator_transfer {c : ℚ} (h : (Function.periodicPts (quadMap c)).Nonempty) :
    ∃ d : ℕ, c.den = d ^ 2 ∧ ∀ x ∈ Function.periodicPts (quadMap c), x.den = d := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x.den, den_eq_den_sq_of_mem_periodicPts hx, fun y hy => ?_⟩
  exact Nat.pow_left_injective two_ne_zero
    ((den_eq_den_sq_of_mem_periodicPts hy).symm.trans (den_eq_den_sq_of_mem_periodicPts hx))

/-- **Proposition 3.3**. Let `x₀` be a rational point of exact period `n ≥ 2` for `f_c`. Then the
product of the sums `x_j + x_{j+1}` over the cycle is `1`, as (3.2) says, and the denominator of `c`
is a square `d²` such that, by (3.3), every sum `x_j + x_{j+1}` is an `S`-unit for `S = supp(d)`. -/
theorem periodN_sunit {n : ℕ} (hn : 2 ≤ n) {c x₀ : ℚ}
    (h : Function.minimalPeriod (quadMap c) x₀ = n) :
    ∏ j ∈ Finset.range n, (orbit c x₀ j + orbit c x₀ (j + 1)) = 1 ∧
      ∃ d : ℕ, c.den = d ^ 2 ∧
        ∀ j < n, IsSUnit (supp d) (orbit c x₀ j + orbit c x₀ (j + 1)) := by
  have hprod := telescoping_of_minimalPeriod hn h
  have hx₀ : x₀ ∈ Function.periodicPts (quadMap c) :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
  obtain ⟨d, hd, hden⟩ := denominator_transfer ⟨x₀, hx₀⟩
  refine ⟨hprod, d, hd, fun j hj => ?_⟩
  have hd0 : (d : ℤ) ≠ 0 := by
    have := hden x₀ hx₀ ▸ x₀.den_nz
    exact_mod_cast this
  have hdn : (d : ℤ) ^ n ≠ 0 := pow_ne_zero n hd0
  -- `x_i = X_i / d`, where `X_i` is the numerator of `x_i`
  let X : ℕ → ℤ := fun i => (orbit c x₀ i).num
  have hX : ∀ i, orbit c x₀ i = (X i : ℚ) / ((d : ℤ) : ℚ) := fun i => by
    rw [← hden _ (orbit_mem_periodicPts hx₀ i)]
    exact (Rat.num_div_den _).symm
  have hsum : ∀ i, orbit c x₀ i + orbit c x₀ (i + 1) =
      ((X i + X (i + 1) : ℤ) : ℚ) / ((d : ℤ) : ℚ) := fun i => by
    rw [hX i, hX (i + 1), Int.cast_add, add_div]
  -- the product of the integers `X_i + X_{i+1}` is `d ^ n`
  have hprodX : ∏ i ∈ Finset.range n, (X i + X (i + 1)) = (d : ℤ) ^ n := by
    rw [Finset.prod_congr rfl fun i _ => hsum i, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_range, div_eq_one_iff_eq (by exact_mod_cast hdn)] at hprod
    exact_mod_cast hprod
  have hdvd : X j + X (j + 1) ∣ (d : ℤ) ^ n :=
    hprodX ▸ Finset.dvd_prod_of_mem (fun i => X i + X (i + 1)) (Finset.mem_range.2 hj)
  rw [hsum j]
  refine isSUnit_div (ne_zero_of_dvd_ne_zero hdn hdvd) hd0 ?_ subset_rfl
  rw [← supp_pow (d : ℤ) (show n ≠ 0 by omega)]
  exact supp_subset_of_dvd hdn hdvd

/-- **Theorem 3.4**. Let `κ > 0`, assume that the ABC inequality with exponent `κ` holds with the
constant `C > 0`, and let `f_c`, with `c ∈ ℚ`, have a rational cycle of exact period `n ≥ 2`. Then
the denominator of `c` is a square `d²`, and the following holds for every rational number `τ` for
which `τ` and `τ + 1` are `S`-units, as in (3.4), where `S = supp(d)`. If `τ = a / b` with coprime
integers `a` and `b`, then `max {|a|, |b|, |a + b|} ≤ C rad(d)^κ`, which is (3.5), and
`h(τ) ≤ κ ∑_{p ∈ S} log p + log C`, which is (3.6). -/
theorem abc_template {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) (habc : ABCInequalityWith κ C) {n : ℕ}
    (hn : 2 ≤ n) {c : ℚ} (hc : ∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = n) :
    ∃ d : ℕ, c.den = d ^ 2 ∧
      ∀ τ : ℚ, IsSUnit (supp d) τ → IsSUnit (supp d) (τ + 1) →
        (∀ a b : ℤ, b ≠ 0 → IsCoprime a b → τ = a / b →
          (max |a| (max |b| |a + b|) : ℝ) ≤ C * (rad d : ℝ) ^ κ) ∧
        Height.logHeight₁ τ ≤ κ * ∑ p ∈ supp d, Real.log p + Real.log C := by
  obtain ⟨x₀, hx₀⟩ := hc
  have hmem : x₀ ∈ Function.periodicPts (quadMap c) :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
  obtain ⟨d, hd, -⟩ := denominator_transfer ⟨x₀, hmem⟩
  refine ⟨d, hd, fun τ hτ hτ1 => ?_⟩
  -- the bound (3.5)
  have hbound : ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → τ = a / b →
      (max |a| (max |b| |a + b|) : ℝ) ≤ C * (rad d : ℝ) ^ κ := by
    intro a b hb hab h
    have hab' : IsCoprime (a + b) b := by simpa using hab.add_mul_right_left 1
    have h1 : τ + 1 = ((a + b : ℤ) : ℚ) / b := by
      rw [h, Int.cast_add, add_div, div_self (by exact_mod_cast hb)]
    rw [h] at hτ
    rw [h1] at hτ1
    obtain ⟨ha, haS, hbS⟩ := (isSUnit_div_iff hb hab).1 hτ
    obtain ⟨habne, habS, -⟩ := (isSUnit_div_iff hb hab').1 hτ1
    have hsupp : supp (a * b * (a + b)) ⊆ supp d := by
      rw [supp_mul (mul_ne_zero ha hb) habne, supp_mul ha hb]
      exact Finset.union_subset (Finset.union_subset haS hbS) habS
    have hrad : (rad (a * b * (a + b)) : ℝ) ≤ rad d := by exact_mod_cast rad_le_rad hsupp
    refine (habc a b hab (mul_ne_zero (mul_ne_zero ha hb) habne)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad hκ.le) hC.le
  refine ⟨hbound, ?_⟩
  -- the bound (3.6), from (3.5) for the representation of `τ` in lowest terms
  have hb : (τ.den : ℤ) ≠ 0 := by exact_mod_cast τ.den_nz
  have hab : IsCoprime τ.num (τ.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 τ.reduced
  have h : τ = (τ.num : ℚ) / ((τ.den : ℤ) : ℚ) := (Rat.num_div_den τ).symm
  have hrad : (0 : ℝ) < rad d := by exact_mod_cast rad_pos d
  calc Height.logHeight₁ τ
      = Real.log (max |(τ.num : ℝ)| |((τ.den : ℤ) : ℝ)|) := by
        rw [← logHeight_div hb hab, ← h]
    _ ≤ Real.log (C * (rad d : ℝ) ^ κ) := by
        refine Real.log_le_log (lt_max_of_lt_right (abs_pos.2 (by exact_mod_cast hb))) ?_
        exact (max_abs_le _ _).1.trans (hbound _ _ hb hab h)
    _ = κ * ∑ p ∈ supp d, Real.log p + Real.log C := by
        rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hrad κ).ne', Real.log_rpow hrad, log_rad,
          add_comm]

end PeriodicPoints
