module

public import PeriodicPoints.PeriodThree

/-!
# Section 7: the arithmetic of rational cycles of exact period three

For a fixed point `z` at most three parameters `c` give `z` the exact period three
(Proposition 7.1). For a rational cycle of exact period three with the parameter `t = x₀ + x₁`, both
`t` and `t + 1` are `S`-units (Proposition 7.2), and for `t = a / b` in lowest terms the numerator
and the denominator of `c` are explicit forms in `a` and `b` (Proposition 7.3). The last part has
the claims of Remark 7.5 on the three starting points of a cycle and on the exchange of `t` and
`1/t`. -/

@[expose] public section

namespace PeriodicPoints

/-! ## Proposition 7.1 -/

namespace ArithmeticAux

/-- The cubic (7.1) says that `x₀(u) = z`, for `u` other than `0` and `-1`. -/
theorem paramX₀_eq_iff {u z : ℚ} (h0 : u ≠ 0) (h1 : u ≠ -1) : paramX₀ u = z ↔
    u ^ 3 + 2 * (1 - z) * u ^ 2 + (1 - 2 * z) * u + 1 = 0 := by
  have h1' : u + 1 ≠ 0 := fun h => h1 (by linarith)
  rw [paramX₀, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1')]
  constructor <;> intro h <;> linarith

/-- The parameter `c(t)` in terms of `x₀(t)`: `c(t) = t - x₀(t) - x₀(t)²`. -/
theorem paramC_eq_sub {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    paramC t = t - paramX₀ t - paramX₀ t ^ 2 := by
  have h2 := (param_cycle h0 h1).1
  have h3 := paramX₀_add_paramX₁ h0 h1
  rw [quadMap] at h2
  linarith

end ArithmeticAux

/-- The text before Proposition 7.1. For a fixed starting point `x₀ = z` and varying `c ∈ ℚ` the
points `(u, v) = (x₀ + x₁, x₀ + x₂)` form the parabola `v = u² + u - 2zu`. For `u ≠ -1` this
parabola meets the curve `v = -1/(1 + u)` where the cubic (7.1) vanishes, and for `u` other than `0`
and `-1` the cubic is equivalent to `x₀(u) = z` in the parametrization of Proposition 5.2. -/
theorem parabola_of_fixed_point (z : ℚ) :
    Set.range (fun c : ℚ => (uSeq c z 0, vSeq c z 0)) =
        {p : ℚ × ℚ | p.2 = p.1 ^ 2 + p.1 - 2 * z * p.1} ∧
      (∀ u : ℚ, u ≠ -1 → (u ^ 2 + u - 2 * z * u = -(1 / (1 + u)) ↔
        u ^ 3 + 2 * (1 - z) * u ^ 2 + (1 - 2 * z) * u + 1 = 0)) ∧
      ∀ u : ℚ, u ≠ 0 → u ≠ -1 → (paramX₀ u = z ↔
        u ^ 3 + 2 * (1 - z) * u ^ 2 + (1 - 2 * z) * u + 1 = 0) := by
  refine ⟨?_, fun u hu => ?_, fun u h0 h1 => ArithmeticAux.paramX₀_eq_iff h0 h1⟩
  · ext ⟨u, v⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, uSeq_zero, vSeq_zero, quadMap]
    constructor
    · rintro ⟨c, rfl, rfl⟩
      ring
    · intro h
      exact ⟨u - z - z ^ 2, by ring, by rw [h]; ring⟩
  · have hu' : 1 + u ≠ 0 := fun h => hu (by linarith)
    rw [← neg_div, eq_div_iff hu']
    constructor <;> intro h <;> linarith

/-- **Proposition 7.1**. For rational numbers `z` and `c`, the point `z` has exact period `3` for
`f_c` if and only if `u = z² + z + c` satisfies the cubic equation (7.1). -/
theorem fixed_point_cubic {z c u : ℚ} (hu : u = z ^ 2 + z + c) :
    Function.minimalPeriod (quadMap c) z = 3 ↔
      u ^ 3 + 2 * (1 - z) * u ^ 2 + (1 - 2 * z) * u + 1 = 0 := by
  constructor
  · intro h
    obtain ⟨h0, h1, -, hx, -⟩ := classification_parameter h (t := u) (by rw [hu, quadMap]; ring)
    exact (ArithmeticAux.paramX₀_eq_iff h0 h1).1 hx.symm
  · intro h
    -- neither `0` nor `-1` is a zero of the cubic
    have h0 : u ≠ 0 := by
      rintro rfl
      norm_num at h
    have h1 : u ≠ -1 := by
      rintro rfl
      ring_nf at h
      norm_num at h
    have hx := (ArithmeticAux.paramX₀_eq_iff h0 h1).2 h
    have hc : c = paramC u := by
      rw [ArithmeticAux.paramC_eq_sub h0 h1, hx, hu]
      ring
    have := (classification h0 h1).2.2
    rwa [← hc, hx] at this

/-- **Proposition 7.1**, the count: for a fixed rational number `z` there are at most three
parameters `c ∈ ℚ` for which `z` has exact period `3` for `f_c`. -/
theorem fixed_point_count (z : ℚ) :
    {c : ℚ | Function.minimalPeriod (quadMap c) z = 3}.encard ≤ 3 := by
  -- the parameters are among the numbers `u - z - z²` for the zeros `u` of the cubic (7.1)
  let P : Polynomial ℚ := Polynomial.C 1 * Polynomial.X ^ 3 +
    Polynomial.C (2 * (1 - z)) * Polynomial.X ^ 2 + Polynomial.C (1 - 2 * z) * Polynomial.X +
      Polynomial.C 1
  have hdeg : P.natDegree = 3 := Polynomial.natDegree_cubic one_ne_zero
  have hP : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hsub : {c : ℚ | Function.minimalPeriod (quadMap c) z = 3} ⊆
      (fun u => u - z - z ^ 2) '' (P.roots.toFinset : Set ℚ) := by
    intro c hc
    refine ⟨z ^ 2 + z + c, ?_, by ring⟩
    have h := (fixed_point_cubic rfl).1 hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linarith
  calc {c : ℚ | Function.minimalPeriod (quadMap c) z = 3}.encard
      ≤ ((fun u => u - z - z ^ 2) '' (P.roots.toFinset : Set ℚ)).encard := Set.encard_le_encard hsub
    _ ≤ (P.roots.toFinset : Set ℚ).encard := Set.encard_image_le _ _
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (3 : ℕ) := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg.le)
    _ = 3 := by norm_num

/-! ## Proposition 7.2 -/

/-- **Proposition 7.2**. Let `x₀` be a rational point of exact period `3` for `f_c`, and let
`t = x₀ + x₁` be its parameter. Then the denominator of `c` is a square `d²`, both `t` and `t + 1`
are `S`-units for `S = supp(d)`, which is (7.2), and `t/(t + 1) + 1/(t + 1) = 1` is an equation in
`S`-units, which is (7.3). -/
theorem rational_sunit {c x₀ t : ℚ} (h : Function.minimalPeriod (quadMap c) x₀ = 3)
    (ht : t = x₀ + quadMap c x₀) :
    ∃ d : ℕ, c.den = d ^ 2 ∧ (IsSUnit (supp d) t ∧ IsSUnit (supp d) (t + 1)) ∧
      t / (t + 1) + 1 / (t + 1) = 1 ∧
      IsSUnit (supp d) (t / (t + 1)) ∧ IsSUnit (supp d) (1 / (t + 1)) := by
  obtain ⟨-, d, hd, hS⟩ := periodN_sunit (by norm_num) h
  -- `t = x₀ + x₁` and `v = x₂ + x₀ = -1/(1 + t)` are `S`-units
  have h0 : IsSUnit (supp d) t := by
    rw [ht]
    exact hS 0 (by norm_num)
  have h2 : IsSUnit (supp d) (x₀ + quadMap c (quadMap c x₀)) := by
    have h3 := hS 2 (by norm_num)
    rwa [show (2 : ℕ) + 1 = 0 + 3 from rfl, orbit_add_period h, orbit_zero, orbit_two, add_comm]
      at h3
  obtain ⟨-, h1, hv⟩ := period3_uv h ht rfl
  have h1' : t + 1 ≠ 0 := fun h' => h1 (by linarith)
  have h1S : IsSUnit (supp d) (t + 1) := by
    have h4 := h2.inv.neg
    rwa [hv, add_comm 1 t, inv_neg, neg_neg, one_div, inv_inv] at h4
  exact ⟨d, hd, ⟨h0, h1S⟩, by rw [← add_div, div_self h1'], h0.div h1S, (isSUnit_one _).div h1S⟩

/-! ## Proposition 7.3 -/

/-- The form `M(a, b) = a³ + a²b - 2ab² - b³` of Proposition 7.3, over any commutative ring. -/
def formM {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 3 + a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3

/-- The form `N(a, b) = 7(ab(a + b))² + M(a, b)²` of Proposition 7.3, over any commutative ring. -/
def formN {R : Type*} [CommRing R] (a b : R) : R :=
  7 * (a * b * (a + b)) ^ 2 + formM a b ^ 2

/-- The expanded form of `N(a, b)`: its coefficients `1, 2, 4, 8, 9, 4, 1` are positive, and their
sum is `29`. -/
theorem formN_eq {R : Type*} [CommRing R] (a b : R) :
    formN a b = a ^ 6 + 2 * a ^ 5 * b + 4 * a ^ 4 * b ^ 2 + 8 * a ^ 3 * b ^ 3 +
      9 * a ^ 2 * b ^ 4 + 4 * a * b ^ 5 + b ^ 6 := by
  simp only [formN, formM]
  ring

namespace ArithmeticAux

/-- One of the integers `a`, `b`, and `a + b` is even, so `ab(a + b)` is even. -/
theorem two_dvd_mul_mul_add (a b : ℤ) : 2 ∣ a * b * (a + b) := by
  rcases Int.even_or_odd a with ha | ha
  · exact (ha.two_dvd.mul_right b).mul_right _
  · rcases Int.even_or_odd b with hb | hb
    · exact (hb.two_dvd.mul_left a).mul_right _
    · exact (ha.add_odd hb).two_dvd.mul_left _

/-- For coprime integers `a` and `b` the integer `M(a, b)` is odd. In particular, it is not zero. -/
theorem odd_formM {a b : ℤ} (hab : IsCoprime a b) : Odd (formM a b) := by
  have h : ¬(Even a ∧ Even b) := by
    rintro ⟨ha, hb⟩
    exact Int.prime_two.not_isUnit (hab.isUnit_of_dvd' ha.two_dvd hb.two_dvd)
  rw [formM]
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · exact absurd ⟨ha, hb⟩ h
  all_goals
    simp [Int.odd_add, Int.odd_sub, Int.even_mul, Int.even_pow, parity_simps, ha, hb,
      Int.not_even_iff_odd.2, Int.not_odd_iff_even.2]

/-- For coprime integers `a` and `b` the integers `N(a, b)` and `2ab(a + b)` are coprime. -/
theorem isCoprime_formN {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (formN a b) (2 * a * b * (a + b)) := by
  -- `N(a, b)` is odd, because `ab(a + b)` is even and `M(a, b)` is odd
  have h2 : IsCoprime (formN a b) 2 := by
    refine Odd.isCoprime_two ?_
    rw [formN, sq (a * b * (a + b)), ← mul_assoc]
    exact ((even_iff_two_dvd.2 (two_dvd_mul_mul_add a b)).mul_left _).add_odd (odd_formM hab).pow
  -- `N(a, b)` is `b⁶` modulo `a`, `a⁶` modulo `b`, and `a²b⁴` modulo `a + b`
  have ha : IsCoprime (formN a b) a := by
    have h : formN a b = b ^ 6 + a * (a ^ 5 + 2 * a ^ 4 * b + 4 * a ^ 3 * b ^ 2 +
        8 * a ^ 2 * b ^ 3 + 9 * a * b ^ 4 + 4 * b ^ 5) := by
      rw [formN_eq]; ring
    rw [h]
    exact hab.symm.pow_left.add_mul_left_left _
  have hb : IsCoprime (formN a b) b := by
    have h : formN a b = a ^ 6 + b * (2 * a ^ 5 + 4 * a ^ 4 * b + 8 * a ^ 3 * b ^ 2 +
        9 * a ^ 2 * b ^ 3 + 4 * a * b ^ 4 + b ^ 5) := by
      rw [formN_eq]; ring
    rw [h]
    exact hab.pow_left.add_mul_left_left _
  have hc : IsCoprime (formN a b) (a + b) := by
    have h : formN a b = a ^ 2 * b ^ 4 + (a + b) * (a ^ 5 + a ^ 4 * b + 3 * a ^ 3 * b ^ 2 +
        5 * a ^ 2 * b ^ 3 + 3 * a * b ^ 4 + b ^ 5) := by
      rw [formN_eq]; ring
    have h1 : IsCoprime a (a + b) := by simpa [add_comm] using hab.add_mul_left_right 1
    have h2 : IsCoprime b (a + b) := by simpa using hab.symm.add_mul_left_right 1
    rw [h]
    exact (h1.pow_left.mul_left h2.pow_left).add_mul_left_left _
  exact ((h2.mul_right ha).mul_right hb).mul_right hc

/-- For `t = a / b` other than `0` and `-1`, the integers `a` and `a + b` are not zero. -/
theorem ne_zero_of_eq_div {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) {a b : ℤ} (hb : b ≠ 0)
    (ht : t = a / b) : a ≠ 0 ∧ a + b ≠ 0 := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  constructor
  · rintro rfl
    exact h0 (by rw [ht]; simp)
  · intro h
    refine h1 ?_
    rw [ht, div_eq_iff hbQ, neg_one_mul]
    exact_mod_cast eq_neg_of_add_eq_zero_left h

/-- For integers `a` and `b` with `ab(a + b) ≠ 0`, the integer `b` is not zero, and `a / b` is
neither `0` nor `-1`. -/
theorem div_ne_zero_of_mul_ne_zero {a b : ℤ} (h : a * b * (a + b) ≠ 0) :
    b ≠ 0 ∧ (a / b : ℚ) ≠ 0 ∧ (a / b : ℚ) ≠ -1 := by
  have hab := left_ne_zero_of_mul h
  have hb := right_ne_zero_of_mul hab
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  refine ⟨hb, div_ne_zero (by exact_mod_cast left_ne_zero_of_mul hab) hbQ, fun h1 => ?_⟩
  rw [div_eq_iff hbQ, neg_one_mul] at h1
  have h2 : a = -b := by exact_mod_cast h1
  exact right_ne_zero_of_mul h (by rw [h2, neg_add_cancel])

end ArithmeticAux

/-- **Proposition 7.3**. Let `t = a / b` be a rational number other than `0` and `-1`, with coprime
integers `a` and `b`. Then `c(t) = -N(a, b) / (2ab(a + b))²`, which is (7.4), and the numerator and
the denominator of this fraction are coprime. -/
theorem paramC_eq {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) {a b : ℤ} (hb : b ≠ 0)
    (hab : IsCoprime a b) (ht : t = a / b) :
    paramC t = -((formN a b : ℤ) / ((2 * a * b * (a + b)) ^ 2 : ℤ) : ℚ) ∧
      IsCoprime (formN a b) ((2 * a * b * (a + b)) ^ 2) := by
  obtain ⟨ha, hs⟩ := ArithmeticAux.ne_zero_of_eq_div h0 h1 hb ht
  refine ⟨?_, (ArithmeticAux.isCoprime_formN hab).pow_right⟩
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hsQ : (a : ℚ) + b ≠ 0 := by exact_mod_cast hs
  rw [paramC, ht, formN_eq]
  push_cast
  field_simp
  ring

/-- **Proposition 7.3**, the consequences: `den(c(t)) = d²` with `d = 2|ab(a + b)|`, the radicals of
`d` and of `ab(a + b)` agree, and `c(t) < -7/4`. -/
theorem paramC_den {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) {a b : ℤ} (hb : b ≠ 0)
    (hab : IsCoprime a b) (ht : t = a / b) {d : ℕ} (hd : d = 2 * (a * b * (a + b)).natAbs) :
    (paramC t).den = d ^ 2 ∧ rad d = rad (a * b * (a + b)) ∧ paramC t < -7 / 4 := by
  obtain ⟨ha, hs⟩ := ArithmeticAux.ne_zero_of_eq_div h0 h1 hb ht
  obtain ⟨h2, h3⟩ := paramC_eq h0 h1 hb hab ht
  have hk : a * b * (a + b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hs
  have hD : 2 * a * b * (a + b) = 2 * (a * b * (a + b)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hD0 : (2 * a * b * (a + b)) ^ 2 ≠ 0 := by
      rw [hD]
      exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hk)
    rw [h2, Rat.neg_den, (natAbs_num_den_div hD0 h3).2, hd, Int.natAbs_pow, hD, Int.natAbs_mul]
    rfl
  · -- `ab(a + b)` is even, so the factor `2` adds no prime
    have h4 : supp (d : ℤ) = supp (a * b * (a + b)) := by
      have h5 : (2 : ℕ) ∈ supp (a * b * (a + b)) :=
        (mem_supp hk).2 ⟨Nat.prime_two, ArithmeticAux.two_dvd_mul_mul_add a b⟩
      rw [supp_natCast, hd, Nat.primeFactors_mul two_ne_zero (Int.natAbs_ne_zero.2 hk),
        Nat.prime_two.primeFactors]
      exact Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 h5)
    rw [rad, rad, h4]
  · -- `4 c(t) + 7 = -(M(a, b) / (ab(a + b)))²`, and `M(a, b)` is not zero
    have hkQ : ((a * b * (a + b) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk
    have hM : ((formM a b : ℤ) : ℚ) ≠ 0 := by
      have h5 : formM a b ≠ 0 := by
        intro h
        have h6 := ArithmeticAux.odd_formM hab
        rw [h] at h6
        exact absurd h6 (by decide)
      exact_mod_cast h5
    have key : ∀ k M : ℚ, k ≠ 0 →
        -((7 * k ^ 2 + M ^ 2) / (2 * k) ^ 2) = -7 / 4 - (M / (2 * k)) ^ 2 := by
      intro k M hk
      field_simp
      ring
    have h4 : paramC t = -7 / 4 - ((formM a b : ℤ) / (2 * (a * b * (a + b) : ℤ)) : ℚ) ^ 2 := by
      have h5 := key _ (formM a b : ℤ) hkQ
      rw [h2, hD, formN]
      push_cast at h5 ⊢
      exact h5
    rw [h4]
    exact sub_lt_self _ (sq_pos_of_ne_zero (div_ne_zero hM (mul_ne_zero two_ne_zero hkQ)))

/-- The numerator of `c(t)` in lowest terms is `-N(a, b)`. -/
theorem paramC_num {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) {a b : ℤ} (hb : b ≠ 0)
    (hab : IsCoprime a b) (ht : t = a / b) : (paramC t).num = -formN a b := by
  obtain ⟨ha, hs⟩ := ArithmeticAux.ne_zero_of_eq_div h0 h1 hb ht
  obtain ⟨h2, h3⟩ := paramC_eq h0 h1 hb hab ht
  have hD : 2 * a * b * (a + b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hs
  rw [h2, Rat.neg_num, Rat.num_div_eq_of_coprime (sq_pos_of_ne_zero hD)
    (Int.isCoprime_iff_gcd_eq_one.1 h3)]

/-- Sections 1 and 2: rational cycles of exact period `3` correspond to coprime integers. If
`x₀ + f_c(x₀) = a / b` with coprime integers `a` and `b` for a rational point `x₀` of exact period
`3`, then `ab(a + b) ≠ 0`, and `den(c) = (2ab(a + b))²` and `rad(den(c)) = rad(ab(a + b))`. -/
theorem coprime_pair_of_cycle {c x₀ : ℚ} (h : Function.minimalPeriod (quadMap c) x₀ = 3)
    {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) (ht : x₀ + quadMap c x₀ = a / b) :
    a * b * (a + b) ≠ 0 ∧ (c.den : ℤ) = (2 * a * b * (a + b)) ^ 2 ∧
      rad c.den = rad (a * b * (a + b)) := by
  obtain ⟨h0, h1, hc, -⟩ := classification_parameter h ht.symm
  obtain ⟨ha, hs⟩ := ArithmeticAux.ne_zero_of_eq_div h0 h1 hb rfl
  obtain ⟨h2, h3, -⟩ := paramC_den h0 h1 hb hab rfl rfl
  rw [← hc] at h2
  refine ⟨mul_ne_zero (mul_ne_zero ha hb) hs, ?_, ?_⟩
  · rw [h2, Nat.cast_pow, Nat.cast_mul, Int.natCast_natAbs, mul_pow, sq_abs, ← mul_pow]
    congr 1
    push_cast
    ring
  · rw [h2, Nat.cast_pow, rad_pow _ two_ne_zero, h3]

/-- Sections 1 and 2: every pair of integers `a` and `b` with `ab(a + b) ≠ 0` arises from a rational
cycle of exact period `3`, whose parameter is `a / b`. The paper says this for coprime integers. -/
theorem exists_cycle_of_pair {a b : ℤ} (h : a * b * (a + b) ≠ 0) :
    ∃ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 ∧ x₀ + quadMap c x₀ = a / b := by
  obtain ⟨-, h0, h1⟩ := ArithmeticAux.div_ne_zero_of_mul_ne_zero h
  refine ⟨paramC (a / b), paramX₀ (a / b), (classification h0 h1).2.2, ?_⟩
  rw [(param_cycle h0 h1).1, paramX₀_add_paramX₁ h0 h1]

/-! ## Remark 7.5 -/

/-- **Remark 7.5**, the starting points: if the starting point `x₀` of a rational cycle of exact
period `3` has the parameter `t`, then `x₁` and `x₂` have the parameters `-(t + 1)/t` and
`-1/(t + 1)`. -/
theorem parameters_of_cycle {c x₀ t : ℚ} (h : Function.minimalPeriod (quadMap c) x₀ = 3)
    (ht : t = x₀ + quadMap c x₀) :
    quadMap c x₀ + quadMap c (quadMap c x₀) = -((t + 1) / t) ∧
      quadMap c (quadMap c x₀) + x₀ = -(1 / (t + 1)) := by
  obtain ⟨h0, h1, -, hx₀, hx₁, hx₂⟩ := classification_parameter h ht
  have h1' : t + 1 ≠ 0 := fun h' => h1 (by linarith)
  rw [hx₂, hx₁]
  constructor
  · rw [paramX₁, paramX₂]
    field_simp
    ring
  · rw [hx₀, paramX₂, paramX₀]
    field_simp
    ring

/-- The proof of Proposition 2.3: for a rational number `t` other than `0` and `-1`, the parameters
`t`, `-(t + 1)/t`, and `-1/(t + 1)` of the three starting points are distinct. So every `c` for
which `f_c` has a rational cycle of exact period `3` has at least three parameters. -/
theorem parameters_distinct {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    t ≠ -((t + 1) / t) ∧ -((t + 1) / t) ≠ -(1 / (t + 1)) ∧ t ≠ -(1 / (t + 1)) := by
  have h1' : t + 1 ≠ 0 := fun h' => h1 (by linarith)
  have h2 := sq_add_add_one_ne_zero t
  refine ⟨fun h => h2 ?_, fun h => h2 ?_, fun h => h2 ?_⟩
  · rw [← neg_div, eq_div_iff h0] at h
    linarith
  · rw [neg_inj, div_eq_div_iff h0 h1'] at h
    linarith
  · rw [← neg_div, eq_div_iff h1'] at h
    linarith

/-- **Remark 7.5**, the triples: for `t = a / b` with coprime integers `a` and `b`, the parameters
`-(t + 1)/t` and `-1/(t + 1)` are the quotients of the first two entries of the triples
`(-(a + b), a, -b)` and `(-b, a + b, a)`. In both triples the first two entries are coprime and the
third is their sum. -/
theorem triples_of_cycle {t : ℚ} {a b : ℤ} (hab : IsCoprime a b) (h : a * b * (a + b) ≠ 0)
    (ht : t = a / b) :
    (-((t + 1) / t) = ((-(a + b) : ℤ) : ℚ) / a ∧ IsCoprime (-(a + b)) a ∧ -(a + b) + a = -b) ∧
      (-(1 / (t + 1)) = ((-b : ℤ) : ℚ) / ((a + b : ℤ) : ℚ) ∧ IsCoprime (-b) (a + b) ∧
        -b + (a + b) = a) := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h1 : IsCoprime (a + b) a := by simpa [add_comm] using hab.symm.add_mul_left_left 1
  have h2 : IsCoprime b (a + b) := by simpa using hab.symm.add_mul_left_right 1
  have h3 : t + 1 = (a + b) / b := by rw [ht, add_div, div_self hbQ]
  refine ⟨⟨?_, h1.neg_left, by ring⟩, ?_, h2.neg_left, by ring⟩
  · rw [h3, ht, div_div_div_cancel_right₀ hbQ, Int.cast_neg, Int.cast_add, neg_div]
  · rw [h3, one_div_div, Int.cast_neg, Int.cast_add, neg_div]

/-- **Remark 7.5**, the orientation: the substitution `t ↦ 1/t` reverses the cyclic order of the
three parameters `t`, `-(t + 1)/t`, and `-1/(t + 1)`. For `1/t` in place of `t` they are `1/t`, the
inverse of the third, and the inverse of the second. -/
theorem parameters_of_inverse {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    -((1 / t + 1) / (1 / t)) = 1 / -(1 / (t + 1)) ∧
      -(1 / (1 / t + 1)) = 1 / -((t + 1) / t) := by
  have h1' : t + 1 ≠ 0 := fun h' => h1 (by linarith)
  have h2 : 1 / t + 1 = (t + 1) / t := by rw [add_div, div_self h0, add_comm]
  constructor
  · rw [h2]
    field_simp
  · rw [h2]
    field_simp

/-- **Remark 7.5**, the difference of the parameters for `t` and `1/t`. -/
theorem paramC_sub_paramC_inv {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    paramC t - paramC (1 / t) = (t - 1) * (t + 2) * (2 * t + 1) / (4 * t * (t + 1)) := by
  have h1' : t + 1 ≠ 0 := fun h' => h1 (by linarith)
  have h2 : 1 / t + 1 = (t + 1) / t := by rw [add_div, div_self h0, add_comm]
  rw [paramC, paramC, h2]
  field_simp
  ring

namespace ArithmeticAux

/-- The parameters of the other two starting points of a cycle give the same `c`. -/
theorem paramC_rotate {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    paramC (-((t + 1) / t)) = paramC t ∧ paramC (-(1 / (t + 1))) = paramC t := by
  have h1' : t + 1 ≠ 0 := fun h' => h1 (by linarith)
  have h2 : -((t + 1) / t) + 1 = -(1 / t) := by
    field_simp
    ring
  have h3 : -(1 / (t + 1)) + 1 = t / (t + 1) := by
    field_simp
    ring
  constructor
  · rw [paramC, h2, paramC]
    field_simp
    ring
  · rw [paramC, h3, paramC]
    field_simp
    ring

/-- The parameters `1`, `-2`, and `-1/2` give `c = -29/16`. -/
theorem paramC_example {t : ℚ} (ht : t = 1 ∨ t = -2 ∨ t = -1 / 2) : paramC t = -29 / 16 := by
  rcases ht with rfl | rfl | rfl <;> norm_num [paramC]

/-- If `|a|`, `|b|`, and `|a + b|` are `1` or `2`, then `a / b` is `1`, `-2`, or `-1/2`. -/
theorem div_of_abs {a b : ℤ} (ha : |a| = 1 ∨ |a| = 2) (hb : |b| = 1 ∨ |b| = 2)
    (hab : |a + b| = 1 ∨ |a + b| = 2) :
    (a / b : ℚ) = 1 ∨ (a / b : ℚ) = -2 ∨ (a / b : ℚ) = -1 / 2 := by
  have h : a = b ∨ a = -2 * b ∨ b = -2 * a := by
    rcases abs_cases a with h1 | h1 <;> rcases abs_cases b with h2 | h2 <;>
      rcases abs_cases (a + b) with h3 | h3 <;> omega
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := by
      rintro rfl
      simp at hb
    exact_mod_cast this
  rcases h with h | h | h
  · exact Or.inl (by rw [h, div_self hb0])
  · refine Or.inr (Or.inl ?_)
    rw [h, div_eq_iff hb0]
    push_cast
    ring
  · refine Or.inr (Or.inr ?_)
    rw [div_eq_iff hb0, h]
    push_cast
    ring

/-- If `(2ab(a + b))² = 16`, then `|a|`, `|b|`, and `|a + b|` are `1` or `2`, because `ab(a + b)` is
`2` or `-2`. -/
theorem abs_of_sq_eq {a b : ℤ} (h : (2 * a * b * (a + b)) ^ 2 = 16) :
    (|a| = 1 ∨ |a| = 2) ∧ (|b| = 1 ∨ |b| = 2) ∧ (|a + b| = 1 ∨ |a + b| = 2) := by
  have h2 : a * b * (a + b) ∣ 2 := by
    have h1 : (a * b * (a + b)) ^ 2 = 2 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h3 | h3 <;> rw [h3]
    exact neg_dvd.2 dvd_rfl
  have key : ∀ m : ℤ, m ∣ 2 → |m| = 1 ∨ |m| = 2 := by
    intro m hm
    have h3 : |m| ∣ 2 := (abs_dvd _ _).2 hm
    have h4 := Int.le_of_dvd two_pos h3
    have h5 := abs_nonneg m
    have h6 : |m| ≠ 0 := by
      intro h0
      rw [h0] at h3
      norm_num at h3
    omega
  exact ⟨key a ((Dvd.intro _ (mul_assoc a b _).symm).trans h2),
    key b (((Dvd.intro_left a rfl).mul_right _).trans h2), key _ ((Dvd.intro_left _ rfl).trans h2)⟩

end ArithmeticAux

/-- **Remark 7.5**: for coprime integers `a` and `b` with `ab(a + b) ≠ 0`, the parameters `c(a/b)`
and `c(b/a)` have the same denominator, and they coincide only for `a / b ∈ {1, -2, -1/2}`. -/
theorem paramC_swap {a b : ℤ} (hab : IsCoprime a b) (h : a * b * (a + b) ≠ 0) :
    (paramC (a / b : ℚ)).den = (paramC (b / a : ℚ)).den ∧
      (paramC (a / b : ℚ) = paramC (b / a : ℚ) ↔
        (a / b : ℚ) = 1 ∨ (a / b : ℚ) = -2 ∨ (a / b : ℚ) = -1 / 2) := by
  have h' : b * a * (b + a) ≠ 0 := by rwa [mul_comm b a, add_comm b a]
  obtain ⟨hb, h0, h1⟩ := ArithmeticAux.div_ne_zero_of_mul_ne_zero h
  obtain ⟨ha, h0', h1'⟩ := ArithmeticAux.div_ne_zero_of_mul_ne_zero h'
  constructor
  · rw [(paramC_den h0 h1 hb hab rfl rfl).1, (paramC_den h0' h1' ha hab.symm rfl rfl).1,
      mul_comm b a, add_comm b a]
  · have h2 := paramC_sub_paramC_inv h0 h1
    rw [one_div_div] at h2
    have h3 : (a / b : ℚ) + 1 ≠ 0 := fun h3 => h1 (by linarith)
    rw [← sub_eq_zero, h2, div_eq_zero_iff, mul_eq_zero, mul_eq_zero,
      or_iff_left (mul_ne_zero (mul_ne_zero four_ne_zero h0) h3), or_assoc]
    refine or_congr sub_eq_zero (or_congr ?_ ?_)
    · rw [eq_neg_iff_add_eq_zero]
    · constructor <;> intro h4 <;> linarith

/-- **Remark 7.5**: the values `1`, `-2`, and `-1/2` are the parameters of the points of exact
period `3` for `f_{-29/16}`, that is, of its one rational cycle of exact period `3`. -/
theorem parameters_of_example :
    {t : ℚ | ∃ x₀ : ℚ, Function.minimalPeriod (quadMap (-29 / 16 : ℚ)) x₀ = 3 ∧
      t = x₀ + quadMap (-29 / 16 : ℚ) x₀} = {1, -2, -1 / 2} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x₀, h, ht⟩
    -- for `t = a / b` in lowest terms the denominator `16` of `c` is `(2ab(a + b))²`
    have hb : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
    have hab : IsCoprime t.num (t.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 t.reduced
    have ht' : t = (t.num : ℚ) / ((t.den : ℤ) : ℚ) := (Rat.num_div_den t).symm
    have h1 := (coprime_pair_of_cycle h hb hab (ht ▸ ht')).2.1
    have h2 : (-29 / 16 : ℚ).den = 16 := by norm_num
    rw [h2] at h1
    obtain ⟨h3, h4, h5⟩ := ArithmeticAux.abs_of_sq_eq h1.symm
    rw [ht']
    exact ArithmeticAux.div_of_abs h3 h4 h5
  · intro ht
    have h0 : t ≠ 0 := by rcases ht with rfl | rfl | rfl <;> norm_num
    have h1 : t ≠ -1 := by rcases ht with rfl | rfl | rfl <;> norm_num
    rw [← ArithmeticAux.paramC_example ht]
    refine ⟨paramX₀ t, (classification h0 h1).2.2, ?_⟩
    rw [(param_cycle h0 h1).1, paramX₀_add_paramX₁ h0 h1]

/-- The parameters `c` for which `f_c` has a rational cycle of exact period `3` that belongs to the
identity `x + y = z`: for some starting point the triple `(a, b, a + b)` consists of `x`, `y`, and
`z` up to the order and the signs. -/
def paramsOfIdentity (x y z : ℤ) : Set ℚ :=
  {c | ∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 ∧
    ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime a b ∧ x₀ + quadMap c x₀ = a / b ∧
      ({|a|, |b|, |a + b|} : Multiset ℤ) = {x, y, z}}

namespace ArithmeticAux

/-- For coprime integers `a` and `b` with `ab(a + b) ≠ 0`, the parameters `a / b`, `-(a + b) / a`,
and `-b / (a + b)` give the same `c`. -/
theorem paramC_triples {a b : ℤ} (hab : IsCoprime a b) (h : a * b * (a + b) ≠ 0) :
    paramC (((-(a + b) : ℤ) : ℚ) / a) = paramC (a / b : ℚ) ∧
      paramC (((-b : ℤ) : ℚ) / ((a + b : ℤ) : ℚ)) = paramC (a / b : ℚ) := by
  obtain ⟨-, h0, h1⟩ := div_ne_zero_of_mul_ne_zero h
  obtain ⟨h2, h3⟩ := triples_of_cycle hab h rfl
  rw [← h2.1, ← h3.1]
  exact paramC_rotate h0 h1

/-- If two triples are equal as multisets, then every entry of the second one is an entry of the
first one. -/
theorem mem_of_triple_eq {p q r x y z : ℤ} (h : ({p, q, r} : Multiset ℤ) = {x, y, z}) :
    (x = p ∨ x = q ∨ x = r) ∧ (y = p ∨ y = q ∨ y = r) ∧ (z = p ∨ z = q ∨ z = r) := by
  have key : ∀ w ∈ ({x, y, z} : Multiset ℤ), w = p ∨ w = q ∨ w = r := by
    intro w hw
    rw [← h] at hw
    simpa using hw
  exact ⟨key x (by simp), key y (by simp), key z (by simp)⟩

/-- For coprime integers `a` and `b` with `ab(a + b) ≠ 0`, the parameter `c(a/b)` belongs to the
identity `x + y = z` when `|a|`, `|b|`, and `|a + b|` are `x`, `y`, and `z` in some order. -/
theorem paramC_mem_paramsOfIdentity {a b : ℤ} (hab : IsCoprime a b) (h : a * b * (a + b) ≠ 0)
    {x y z : ℤ} (hm : ({|a|, |b|, |a + b|} : Multiset ℤ) = {x, y, z}) :
    paramC (a / b : ℚ) ∈ paramsOfIdentity x y z := by
  obtain ⟨hb, h0, h1⟩ := div_ne_zero_of_mul_ne_zero h
  refine ⟨paramX₀ (a / b), (classification h0 h1).2.2, a, b, hb, hab, ?_, hm⟩
  rw [(param_cycle h0 h1).1, paramX₀_add_paramX₁ h0 h1]

/-- Let `0 < x < y`, and let `x`, `y`, and `x + y` be `|a|`, `|b|`, and `|a + b|` in some order. Up
to a common sign, `(a, b)` is then one of the pairs `(x, y)`, `(-(x + y), x)`, and `(-y, x + y)`, or
one of the pairs which result from them when `x` and `y` are exchanged. -/
theorem cases_of_abs {a b x y : ℤ} (hx : 0 < x) (hxy : x < y)
    (h1 : x = |a| ∨ x = |b| ∨ x = |a + b|) (h2 : y = |a| ∨ y = |b| ∨ y = |a + b|)
    (h3 : x + y = |a| ∨ x + y = |b| ∨ x + y = |a + b|) :
    ∃ p q : ℤ, (a = p ∧ b = q ∨ a = -p ∧ b = -q) ∧
      (p = x ∧ q = y ∨ p = -(x + y) ∧ q = x ∨ p = -y ∧ q = x + y ∨
        p = y ∧ q = x ∨ p = -(y + x) ∧ q = y ∨ p = -x ∧ q = y + x) := by
  -- when `|a + b| = |a| + |b|`, the signs of `a` and `b` agree, and otherwise they are opposite
  obtain ⟨p, q, hpq, hp⟩ : ∃ p q : ℤ, (a = p ∧ b = q ∨ a = -p ∧ b = -q) ∧
      (|a + b| = |a| + |b| ∧ p = |a| ∧ q = |b| ∨ |a + b| ≠ |a| + |b| ∧ p = -|a| ∧ q = |b|) := by
    by_cases h : |a + b| = |a| + |b|
    · refine ⟨|a|, |b|, ?_, Or.inl ⟨h, rfl, rfl⟩⟩
      rcases abs_cases a with h4 | h4 <;> rcases abs_cases b with h5 | h5 <;>
        rcases abs_cases (a + b) with h6 | h6 <;> omega
    · refine ⟨-|a|, |b|, ?_, Or.inr ⟨h, rfl, rfl⟩⟩
      rcases abs_cases a with h4 | h4 <;> rcases abs_cases b with h5 | h5 <;>
        rcases abs_cases (a + b) with h6 | h6 <;> omega
  refine ⟨p, q, hpq, ?_⟩
  clear hpq
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals first
    | exfalso; omega
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))

end ArithmeticAux

/-- **Remark 7.5**, the conclusion: an identity `x + y = z` between coprime positive integers with
`x < y` gives exactly two parameters `c` for which `f_c` has a rational cycle of exact period `3`,
namely `c(x/y)` and `c(y/x)`. -/
theorem paramsOfIdentity_eq {x y : ℤ} (hx : 0 < x) (hxy : x < y) (h : IsCoprime x y) :
    paramsOfIdentity x y (x + y) = {paramC (x / y : ℚ), paramC (y / x : ℚ)} ∧
      paramC (x / y : ℚ) ≠ paramC (y / x : ℚ) := by
  have hy : 0 < y := hx.trans hxy
  have hxy0 : x * y * (x + y) ≠ 0 := by positivity
  have hyx0 : y * x * (y + x) ≠ 0 := by positivity
  constructor
  · ext c
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x₀, h3, a, b, hb, hab, ht, hm⟩
      obtain ⟨-, -, hc, -⟩ := classification_parameter h3 ht.symm
      obtain ⟨h4, h5, h6⟩ := ArithmeticAux.mem_of_triple_eq hm
      obtain ⟨p, q, hpq, h7⟩ := ArithmeticAux.cases_of_abs hx hxy h4 h5 h6
      have hc' : c = paramC (p / q : ℚ) := by
        rw [hc]
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
      rw [hc']
      obtain ⟨r1, r2⟩ := ArithmeticAux.paramC_triples h hxy0
      obtain ⟨r3, r4⟩ := ArithmeticAux.paramC_triples h.symm hyx0
      rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl rfl, Or.inl r1, Or.inl r2, Or.inr rfl, Or.inr r3, Or.inr r4]
    · rintro (rfl | rfl)
      · refine ArithmeticAux.paramC_mem_paramsOfIdentity h hxy0 ?_
        rw [abs_of_pos hx, abs_of_pos hy, abs_of_pos (add_pos hx hy)]
      · refine ArithmeticAux.paramC_mem_paramsOfIdentity h.symm hyx0 ?_
        rw [abs_of_pos hx, abs_of_pos hy, abs_of_pos (add_pos hy hx), add_comm y x]
        exact Multiset.cons_swap _ _ _
  · have hyQ : (0 : ℚ) < y := by exact_mod_cast hy
    have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
    have hpos : (0 : ℚ) < x / y := div_pos hxQ hyQ
    rw [Ne, (paramC_swap h hxy0).2]
    rintro (h1 | h1 | h1)
    · rw [div_eq_one_iff_eq hyQ.ne'] at h1
      exact hxy.ne (by exact_mod_cast h1)
    · linarith
    · linarith

/-- **Remark 7.5**, the conclusion for `1 + 1 = 2`, which gives only `c = -29/16`. -/
theorem paramsOfIdentity_one : paramsOfIdentity 1 1 2 = {(-29 / 16 : ℚ)} := by
  ext c
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨x₀, h3, a, b, hb, hab, ht, hm⟩
    obtain ⟨-, -, hc, -⟩ := classification_parameter h3 ht.symm
    obtain ⟨h4, h5, h6⟩ := ArithmeticAux.mem_of_triple_eq hm.symm
    rw [hc]
    exact ArithmeticAux.paramC_example (ArithmeticAux.div_of_abs (by omega) (by omega) (by omega))
  · rintro rfl
    have h1 := ArithmeticAux.paramC_mem_paramsOfIdentity (a := 1) (b := 1) isCoprime_one_left
      (by norm_num) (x := 1) (y := 1) (z := 2) (by norm_num)
    rwa [Int.cast_one, div_one, ArithmeticAux.paramC_example (Or.inl rfl)] at h1

end PeriodicPoints
