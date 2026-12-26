module

public import PeriodicPoints.Arithmetic

/-!
# Theorem 2.2: rational cycles of exact period three and the ABC inequality

For every exponent `κ`, the ABC inequality with exponent `κ`, the bound (2.2) for all rational
cycles of exact period three, and the bound `|m| ≤ C rad(n)^(6κ)` for every `c = m / n` in lowest
terms for which `f_c` has such a cycle are equivalent. No result of the literature is assumed.

The file has also the version for bounds of any shape (Remark 7.4), the bounds for the form `N` with
which the proof passes from the cycles to the parameters `c`, and what the text of Section 2 says on
the ABC inequality: its familiar form, and that it fails for every exponent `κ ≤ 1`.
-/

@[expose] public section

namespace PeriodicPoints

/-! ## Bounds of any shape -/

namespace MainAux

/-- The denominator of a parameter `c` with a rational point of exact period `3` is a square. -/
theorem exists_den_eq_sq {c x₀ : ℚ} (h : Function.minimalPeriod (quadMap c) x₀ = 3) :
    ∃ d : ℕ, c.den = d ^ 2 := by
  obtain ⟨d, hd, -⟩ := rational_sunit h rfl
  exact ⟨d, hd⟩

/-- When `den(c) = d²`, the radicals of `den(c)` and of `d` are the same. -/
theorem rad_den {c : ℚ} {d : ℕ} (hd : c.den = d ^ 2) : rad c.den = rad d := by
  rw [hd, Nat.cast_pow, rad_pow _ two_ne_zero]

/-- A rational number in lowest terms, as a quotient of coprime integers. -/
theorem lowest_terms (t : ℚ) :
    (t.den : ℤ) ≠ 0 ∧ IsCoprime t.num (t.den : ℤ) ∧ t = (t.num : ℚ) / ((t.den : ℤ) : ℚ) :=
  ⟨by exact_mod_cast t.den_nz, Int.isCoprime_iff_gcd_eq_one.2 t.reduced, (Rat.num_div_den t).symm⟩

end MainAux

/-- **Remark 7.4**. For any function `F`, the bound `max {|a|, |b|, |a + b|} ≤ F(rad(ab(a + b)))`
holds for all coprime integers `a` and `b` with `ab(a + b) ≠ 0` if and only if the bound
`max {|a|, |b|, |a + b|} ≤ F(rad(d))` holds for every rational point `x₀` of exact period `3` for
every `f_c`, where `den(c) = d²` and `x₀ + f_c(x₀) = a / b` with coprime integers `a` and `b`. The
paper takes a function from `[1, ∞)` to `(0, ∞)`; only the values of `F` at positive integers
matter, and they may be arbitrary. -/
theorem general_bounds (F : ℝ → ℝ) :
    (∀ a b : ℤ, IsCoprime a b → a * b * (a + b) ≠ 0 →
        (max |a| (max |b| |a + b|) : ℝ) ≤ F (rad (a * b * (a + b)))) ↔
      ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
        ∃ d : ℕ, c.den = d ^ 2 ∧
          ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → x₀ + quadMap c x₀ = a / b →
            (max |a| (max |b| |a + b|) : ℝ) ≤ F (rad d) := by
  constructor
  · intro h c x₀ hx
    obtain ⟨d, hd⟩ := MainAux.exists_den_eq_sq hx
    refine ⟨d, hd, fun a b hb hab ht => ?_⟩
    obtain ⟨h1, -, h2⟩ := coprime_pair_of_cycle hx hb hab ht
    rw [← MainAux.rad_den hd, h2]
    exact h a b hab h1
  · intro h a b hab h1
    -- the pair `(a, b)` belongs to a cycle
    obtain ⟨c, x₀, hx, ht⟩ := exists_cycle_of_pair h1
    obtain ⟨d, hd, h2⟩ := h c x₀ hx
    have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    rw [← (coprime_pair_of_cycle hx hb hab ht).2.2, MainAux.rad_den hd]
    exact h2 a b hb hab ht

namespace MainAux

/-- `general_height_bounds` for any relation between the bounded quantity and the radical which is
preserved when the bounded quantity decreases. -/
theorem height_transfer {P : ℝ → ℕ → Prop} (hP : ∀ {x y : ℝ} {n : ℕ}, x ≤ y → P y n → P x n) :
    (∀ a b : ℤ, IsCoprime a b → a * b * (a + b) ≠ 0 →
        P (Real.log (max |(a : ℝ)| (max |(b : ℝ)| |(a + b : ℝ)|))) (rad (a * b * (a + b)))) ↔
      ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
        ∃ d : ℕ, c.den = d ^ 2 ∧ P (Height.logHeight₁ (x₀ + quadMap c x₀)) (rad d) := by
  constructor
  · intro h c x₀ hx
    obtain ⟨d, hd⟩ := exists_den_eq_sq hx
    obtain ⟨hb, hab, ht⟩ := lowest_terms (x₀ + quadMap c x₀)
    obtain ⟨h1, -, h2⟩ := coprime_pair_of_cycle hx hb hab ht
    refine ⟨d, hd, ?_⟩
    rw [ht, logHeight_div hb hab, ← rad_den hd, h2]
    refine hP (Real.log_le_log ?_ (max_abs_le _ _).1) (h _ _ hab h1)
    exact lt_max_of_lt_right (abs_pos.2 (by exact_mod_cast hb))
  · intro h a b hab h1
    obtain ⟨c, x₀, hx, ht⟩ := exists_cycle_of_pair h1
    have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have hrad := (coprime_pair_of_cycle hx hb hab ht).2.2
    -- the starting points `x₀` and `x₁` have the parameters `a / b` and `-(a + b) / a`
    rcases le_total |(a + b : ℝ)| (max |(a : ℝ)| |(b : ℝ)|) with h2 | h2
    · obtain ⟨d, hd, h3⟩ := h c x₀ hx
      rw [ht, logHeight_div hb hab, ← rad_den hd, hrad] at h3
      rwa [← max_assoc, max_eq_left h2]
    · obtain ⟨d, hd, h3⟩ := h c _ (minimalPeriod_apply_eq_three hx).1
      obtain ⟨⟨h4, h5, -⟩, -⟩ := triples_of_cycle hab h1 rfl
      rw [(parameters_of_cycle hx ht.symm).1, h4, logHeight_div ha h5, ← rad_den hd, hrad] at h3
      rw [← max_assoc, max_eq_right h2]
      rwa [Int.cast_neg, abs_neg, Int.cast_add, max_eq_left ((le_max_left _ _).trans h2)] at h3

end MainAux

/-- **Remark 7.4**, the sentences on the height. For any function `F`, the bound
`log max {|a|, |b|, |a + b|} ≤ F(rad(ab(a + b)))` holds for all coprime integers `a` and `b` with
`ab(a + b) ≠ 0` if and only if `h(t) ≤ F(rad(d))` holds for every rational point `x₀` of exact
period `3` for every `f_c`, where `t = x₀ + f_c(x₀)` and `den(c) = d²`, and the same is true with
strict inequalities. So an estimate such as the one of Stewart and Yu gives the bound of Proposition
2.4, and an improvement of that bound gives the same improvement for all coprime integers. Nothing
is lost between the two maxima, because the bound for the height holds for the starting points `x₀`
and `x₁` of a cycle: their parameters are `a / b` and `-(a + b) / a`, and the larger one of the two
heights is `log max {|a|, |b|, |a + b|}`. -/
theorem general_height_bounds (F : ℝ → ℝ) :
    ((∀ a b : ℤ, IsCoprime a b → a * b * (a + b) ≠ 0 →
        Real.log (max |(a : ℝ)| (max |(b : ℝ)| |(a + b : ℝ)|)) ≤ F (rad (a * b * (a + b)))) ↔
      ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
        ∃ d : ℕ, c.den = d ^ 2 ∧ Height.logHeight₁ (x₀ + quadMap c x₀) ≤ F (rad d)) ∧
    ((∀ a b : ℤ, IsCoprime a b → a * b * (a + b) ≠ 0 →
        Real.log (max |(a : ℝ)| (max |(b : ℝ)| |(a + b : ℝ)|)) < F (rad (a * b * (a + b)))) ↔
      ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
        ∃ d : ℕ, c.den = d ^ 2 ∧ Height.logHeight₁ (x₀ + quadMap c x₀) < F (rad d)) := by
  exact ⟨MainAux.height_transfer (P := fun x n => x ≤ F n) fun h1 h2 => h1.trans h2,
    MainAux.height_transfer (P := fun x n => x < F n) fun h1 h2 => h1.trans_lt h2⟩

/-! ## The form `N` over the real numbers -/

/-- The proof of Theorem 2.2: the form `N` vanishes at no real point other than `(0, 0)`. -/
theorem formN_pos {x y : ℝ} (h : (x, y) ≠ (0, 0)) : 0 < formN x y := by
  -- `N` is a sum of two squares
  refine lt_of_le_of_ne (by rw [formN]; positivity) fun h0 => h ?_
  rw [formN] at h0
  have h1 : 0 ≤ 7 * (x * y * (x + y)) ^ 2 := by positivity
  have h2 : 0 ≤ formM x y ^ 2 := sq_nonneg _
  have h3 : x * y * (x + y) = 0 := by
    have h4 : (x * y * (x + y)) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  have hM : formM x y = 0 := by
    have h4 : formM x y ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  rw [formM] at hM
  -- on the three lines where `xy(x + y) = 0`, the form `M` is `-y³`, `x³`, or `-x³`
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rcases mul_eq_zero.1 h4 with rfl | rfl
    · have h5 : y ^ 3 = 0 := by linarith
      rw [pow_eq_zero_iff three_ne_zero |>.1 h5]
    · have h5 : x ^ 3 = 0 := by linarith
      rw [pow_eq_zero_iff three_ne_zero |>.1 h5]
  · obtain rfl : y = -x := by linarith
    have h5 : x ^ 3 = 0 := by linarith
    rw [pow_eq_zero_iff three_ne_zero |>.1 h5, neg_zero]

/-- The proof of Theorem 2.2: there is `k > 0` such that
`k max {|x|, |y|}⁶ ≤ N(x, y) ≤ 29 max {|x|, |y|}⁶` for all real `x` and `y`. -/
theorem formN_bounds :
    ∃ k : ℝ, 0 < k ∧ ∀ x y : ℝ,
      k * max |x| |y| ^ 6 ≤ formN x y ∧ formN x y ≤ 29 * max |x| |y| ^ 6 := by
  -- `k` is the least value of `N` on the boundary of the square `max {|x|, |y|} ≤ 1`
  have hcont : Continuous fun p : ℝ × ℝ => formN p.1 p.2 := by
    simp only [formN, formM]
    fun_prop
  obtain ⟨p, hp, hmin⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hp0 : (p.1, p.2) ≠ ((0, 0) : ℝ × ℝ) := by
    intro h0
    rw [mem_sphere_zero_iff_norm, show p = 0 from h0, norm_zero] at hp
    exact zero_ne_one hp
  refine ⟨formN p.1 p.2, formN_pos hp0, fun x y => ⟨?_, ?_⟩⟩
  · rcases eq_or_ne (x, y) ((0, 0) : ℝ × ℝ) with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [formN, formM]
    · -- `N` is homogeneous of degree `6`
      have hm : 0 < max |x| |y| := by
        have := norm_pos_iff.2 h
        rwa [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs] at this
      set m := max |x| |y| with hm_def
      have h1 : (x / m, y / m) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_div, norm_div, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm, max_div_div_right hm.le, ← hm_def,
          div_self hm.ne']
      have h2 : formN x y = formN (x / m) (y / m) * m ^ 6 := by
        rw [formN_eq, formN_eq]
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right (hmin h1) (by positivity)
  · -- the coefficients of `N` are positive, and their sum is `29`
    have key : ∀ i j : ℕ, i + j = 6 → x ^ i * y ^ j ≤ max |x| |y| ^ 6 := by
      intro i j hij
      calc x ^ i * y ^ j ≤ |x ^ i * y ^ j| := le_abs_self _
        _ = |x| ^ i * |y| ^ j := by rw [abs_mul, abs_pow, abs_pow]
        _ ≤ max |x| |y| ^ i * max |x| |y| ^ j := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = max |x| |y| ^ 6 := by rw [← pow_add, hij]
    have h0 := key 6 0 rfl
    have h1 := key 5 1 rfl
    have h2 := key 4 2 rfl
    have h3 := key 3 3 rfl
    have h4 := key 2 4 rfl
    have h5 := key 1 5 rfl
    have h6 := key 0 6 rfl
    rw [pow_zero, mul_one] at h0
    rw [pow_one] at h1 h5
    rw [pow_zero, one_mul] at h6
    rw [formN_eq]
    linarith

/-! ## Theorem 2.2 -/

namespace MainAux

/-- The step in the proof of Theorem 2.2 from the pair `(a, b)` to the numerator: for a rational
point `x₀` of exact period `3` with `x₀ + f_c(x₀) = a / b` and coprime integers `a` and `b`, the
numerator of `c` has the absolute value `N(a, b)`. -/
theorem abs_num_eq {c x₀ : ℚ} (h : Function.minimalPeriod (quadMap c) x₀ = 3)
    {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) (ht : x₀ + quadMap c x₀ = a / b) :
    |(c.num : ℝ)| = formN (a : ℝ) b := by
  obtain ⟨h0, h1, hc, -⟩ := classification_parameter h ht.symm
  have h2 : ((formN a b : ℤ) : ℝ) = formN (a : ℝ) b := by
    simp only [formN, formM]
    push_cast
    ring
  have h3 : 0 ≤ formN (a : ℝ) b := by
    rw [formN]
    positivity
  rw [hc, paramC_num h0 h1 hb hab rfl, Int.cast_neg, abs_neg, h2, abs_of_nonneg h3]

end MainAux

/-- The proof of Theorem 2.2: condition (2) with the constant `C` gives condition (3) with the
constant `29 C⁶`. -/
theorem parameterBoundWith_of_cycleBoundWith {κ C : ℝ} (h : CycleBoundWith κ C) :
    ParameterBoundWith κ (29 * C ^ 6) := by
  rintro c ⟨x₀, hx⟩
  obtain ⟨k, -, hN⟩ := formN_bounds
  obtain ⟨d, hd, h1⟩ := h c x₀ hx
  obtain ⟨hb, hab, ht⟩ := MainAux.lowest_terms (x₀ + quadMap c x₀)
  have hr : (0 : ℝ) ≤ rad d := Nat.cast_nonneg _
  rw [MainAux.abs_num_eq hx hb hab ht, MainAux.rad_den hd]
  refine (hN _ _).2.trans ?_
  have h2 := (max_abs_le _ _).1.trans (h1 _ _ hb hab ht)
  calc 29 * max |((x₀ + quadMap c x₀).num : ℝ)| |(((x₀ + quadMap c x₀).den : ℤ) : ℝ)| ^ 6
      ≤ 29 * (C * (rad d : ℝ) ^ κ) ^ 6 := by gcongr
    _ = 29 * C ^ 6 * (rad d : ℝ) ^ (6 * κ) := by
      rw [mul_pow, mul_assoc, mul_comm 6 κ, Real.rpow_mul hr]
      norm_cast

/-- The proof of Theorem 2.2: condition (3) with the constant `C > 0` gives condition (2) with the
constant `2 (C / k)^(1/6)`, for every `k > 0` with `k max {|x|, |y|}⁶ ≤ N(x, y)` for all real `x`
and `y`, such as the one of `formN_bounds`. -/
theorem cycleBoundWith_of_parameterBoundWith {κ C k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hN : ∀ x y : ℝ, k * max |x| |y| ^ 6 ≤ formN x y) (h : ParameterBoundWith κ C) :
    CycleBoundWith κ (2 * (C / k) ^ (1 / 6 : ℝ)) := by
  intro c x₀ hx
  obtain ⟨d, hd⟩ := MainAux.exists_den_eq_sq hx
  refine ⟨d, hd, fun a b hb hab ht => ?_⟩
  have hr : (0 : ℝ) ≤ rad d := Nat.cast_nonneg _
  have hCk : 0 < C / k := div_pos hC hk
  have h1 := h c ⟨x₀, hx⟩
  rw [MainAux.abs_num_eq hx hb hab ht, MainAux.rad_den hd] at h1
  have h2 : max |(a : ℝ)| |(b : ℝ)| ^ 6 ≤ ((C / k) ^ (1 / 6 : ℝ) * (rad d : ℝ) ^ κ) ^ 6 := by
    have h3 : ((C / k) ^ (1 / 6 : ℝ) * (rad d : ℝ) ^ κ) ^ 6 = C / k * (rad d : ℝ) ^ (6 * κ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hCk.le, mul_comm 6 κ, Real.rpow_mul hr]
      norm_num
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
    exact (hN _ _).trans h1
  have h4 : max |(a : ℝ)| |(b : ℝ)| ≤ (C / k) ^ (1 / 6 : ℝ) * (rad d : ℝ) ^ κ :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
  calc max |(a : ℝ)| (max |(b : ℝ)| |(a + b : ℝ)|) ≤ 2 * max |(a : ℝ)| |(b : ℝ)| :=
        (max_abs_le _ _).2
    _ ≤ 2 * ((C / k) ^ (1 / 6 : ℝ) * (rad d : ℝ) ^ κ) := by gcongr
    _ = 2 * (C / k) ^ (1 / 6 : ℝ) * (rad d : ℝ) ^ κ := (mul_assoc _ _ _).symm

/-- **Theorem 2.2**. For every real number `κ` the following are equivalent. The paper assumes
`κ > 0`, which is not needed here; for `κ ≤ 1` all three fail, by `conditions_fail`.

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
  -- the equivalence of (1) and (2) holds for bounds of any shape
  have h12 : ∀ C : ℝ, ABCInequalityWith κ C ↔ CycleBoundWith κ C := fun C =>
    general_bounds fun r => C * r ^ κ
  refine ⟨?_, h12⟩
  tfae_have 1 ↔ 2 := exists_congr fun C => and_congr_right fun _ => h12 C
  tfae_have 2 → 3 := by
    rintro ⟨C, hC, h⟩
    exact ⟨29 * C ^ 6, by positivity, parameterBoundWith_of_cycleBoundWith h⟩
  tfae_have 3 → 2 := by
    rintro ⟨C, hC, h⟩
    obtain ⟨k, hk, hN⟩ := formN_bounds
    exact ⟨2 * (C / k) ^ (1 / 6 : ℝ), by positivity,
      cycleBoundWith_of_parameterBoundWith hC hk (fun x y => (hN x y).1) h⟩
  tfae_finish

/-- **Theorem 2.2**, the last sentence. The ABC conjecture holds if and only if condition (2) holds
for every `κ > 1`, and if and only if condition (3) holds for every `κ > 1`. -/
theorem abcConjecture_tfae :
    List.TFAE [ABCConjecture, ∀ κ : ℝ, 1 < κ → CycleBound κ,
      ∀ κ : ℝ, 1 < κ → ParameterBound κ] := by
  tfae_have 1 ↔ 2 := forall₂_congr fun κ _ => (period3_tfae κ).1.out 1 2
  tfae_have 1 ↔ 3 := forall₂_congr fun κ _ => (period3_tfae κ).1.out 1 3
  tfae_finish

/-- The abstract and Section 1: the ABC conjecture holds if and only if for every `ε > 0` there is
`C > 0` such that `|m| ≤ C rad(n)^(6 + ε)` for every `c = m / n` in lowest terms for which `f_c` has
a rational point of exact period `3`. -/
theorem abcConjecture_iff_parameters :
    ABCConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ c : ℚ, (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) →
          |(c.num : ℝ)| ≤ C * (rad c.den : ℝ) ^ (6 + ε) := by
  refine (abcConjecture_tfae.out 1 3).trans ⟨?_, ?_⟩
  · intro h ε hε
    obtain ⟨C, hC, h1⟩ := h (1 + ε / 6) (by linarith)
    refine ⟨C, hC, fun c hc => ?_⟩
    have h2 := h1 c hc
    rwa [show 6 * (1 + ε / 6) = 6 + ε by ring] at h2
  · intro h κ hκ
    obtain ⟨C, hC, h1⟩ := h (6 * (κ - 1)) (by linarith)
    refine ⟨C, hC, fun c hc => ?_⟩
    have h2 := h1 c hc
    rwa [show 6 + 6 * (κ - 1) = 6 * κ by ring] at h2

/-- The form of condition (2) in the abstract, with `rad(den(c))` in place of `rad(d)`: the two
radicals are the same, because `den(c) = d²`. -/
theorem cycleBoundWith_iff_rad_den (κ C : ℝ) :
    CycleBoundWith κ C ↔ ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
      ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → x₀ + quadMap c x₀ = a / b →
        (max |a| (max |b| |a + b|) : ℝ) ≤ C * (rad c.den : ℝ) ^ κ := by
  constructor
  · intro h c x₀ hx
    obtain ⟨d, hd, h1⟩ := h c x₀ hx
    rwa [MainAux.rad_den hd]
  · intro h c x₀ hx
    obtain ⟨d, hd⟩ := MainAux.exists_den_eq_sq hx
    have h1 := h c x₀ hx
    rw [MainAux.rad_den hd] at h1
    exact ⟨d, hd, h1⟩

/-- The form (2.3) of condition (2): there is a constant `B` such that
`h(t) ≤ κ ∑_{p ∈ S} log p + B` for every rational point `x₀` of exact period `3` for every `f_c`,
where `t = x₀ + f_c(x₀)`, `den(c) = d²`, and `S = supp(d)`. -/
theorem cycleBound_iff_height (κ : ℝ) :
    CycleBound κ ↔ ∃ B : ℝ, ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
      ∃ d : ℕ, c.den = d ^ 2 ∧
        Height.logHeight₁ (x₀ + quadMap c x₀) ≤ κ * ∑ p ∈ supp d, Real.log p + B := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨Real.log C, fun c x₀ hx => ?_⟩
    obtain ⟨d, hd, h1⟩ := h c x₀ hx
    obtain ⟨hb, hab, ht⟩ := MainAux.lowest_terms (x₀ + quadMap c x₀)
    have hr : (0 : ℝ) < rad d := by exact_mod_cast rad_pos d
    refine ⟨d, hd, ?_⟩
    rw [ht, logHeight_div hb hab, ← log_rad, ← Real.log_rpow hr, add_comm _ (Real.log C),
      ← Real.log_mul hC.ne' (Real.rpow_pos_of_pos hr κ).ne']
    refine Real.log_le_log (lt_max_of_lt_right (abs_pos.2 (by exact_mod_cast hb))) ?_
    exact (max_abs_le _ _).1.trans (h1 _ _ hb hab ht)
  · rintro ⟨B, h⟩
    refine ⟨2 * Real.exp B, by positivity, fun c x₀ hx => ?_⟩
    obtain ⟨d, hd, h1⟩ := h c x₀ hx
    refine ⟨d, hd, fun a b hb hab ht => ?_⟩
    have hr : (0 : ℝ) < rad d := by exact_mod_cast rad_pos d
    have hm : 0 < max |(a : ℝ)| |(b : ℝ)| :=
      lt_max_of_lt_right (abs_pos.2 (by exact_mod_cast hb))
    rw [ht, logHeight_div hb hab, ← log_rad, Real.log_le_iff_le_exp hm, Real.exp_add, mul_comm κ,
      Real.exp_mul, Real.exp_log hr] at h1
    calc max |(a : ℝ)| (max |(b : ℝ)| |(a + b : ℝ)|) ≤ 2 * max |(a : ℝ)| |(b : ℝ)| :=
          (max_abs_le _ _).2
      _ ≤ 2 * ((rad d : ℝ) ^ κ * Real.exp B) := by gcongr
      _ = 2 * Real.exp B * (rad d : ℝ) ^ κ := by ring

/-! ## The ABC inequality -/

/-- Section 2: Conjecture 2.1 is equivalent to the familiar form of the ABC conjecture, that for
every `ε > 0` there is `C > 0` with `|c| ≤ C rad(abc)^(1 + ε)` for all coprime integers `a`, `b`,
and `c` with `a + b = c` and `abc ≠ 0`. When `a + b = c`, the three integers are coprime if and only
if `a` and `b` are. -/
theorem abcConjecture_iff_familiar :
    ABCConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ a b c : ℤ, IsCoprime a b → a + b = c → a * b * c ≠ 0 →
          |(c : ℝ)| ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, h1⟩ := h (1 + ε) (by linarith)
    refine ⟨C, hC, ?_⟩
    rintro a b c hab rfl h0
    refine le_trans ?_ (h1 a b hab h0)
    rw [Int.cast_add]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · intro h κ hκ
    obtain ⟨C, hC, h1⟩ := h (κ - 1) (by linarith)
    refine ⟨C, hC, fun a b hab h0 => ?_⟩
    -- the identities `-a + (a + b) = b`, `-b + (a + b) = a`, and `a + b = a + b`
    have ha : IsCoprime (-a) (a + b) := by
      simpa [add_comm] using (hab.add_mul_left_right 1).neg_left
    have hb : IsCoprime (-b) (a + b) := by
      simpa using (hab.symm.add_mul_left_right 1).neg_left
    have e1 : -a * (a + b) * b = -(a * b * (a + b)) := by ring
    have e2 : -b * (a + b) * a = -(a * b * (a + b)) := by ring
    have h2 := h1 (-a) (a + b) b ha (by ring) (by rwa [e1, neg_ne_zero])
    have h3 := h1 (-b) (a + b) a hb (by ring) (by rwa [e2, neg_ne_zero])
    have h4 := h1 a b (a + b) hab rfl h0
    rw [e1, rad_neg, add_sub_cancel] at h2
    rw [e2, rad_neg, add_sub_cancel] at h3
    rw [add_sub_cancel, Int.cast_add] at h4
    exact max_le h3 (max_le h2 h4)

namespace MainAux

/-- The factorization `3^(2^k) - 1 = 2 ∏_{j < k} (3^(2^j) + 1)`. -/
theorem three_pow_sub_one (k : ℕ) :
    (3 : ℤ) ^ 2 ^ k - 1 = 2 * ∏ j ∈ Finset.range k, (3 ^ 2 ^ j + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, pow_succ, pow_mul]
    ring

/-- For `k ≥ 1`, the integer `3^(2^k) - 1` is divisible by `2^(k + 2)`. -/
theorem two_pow_dvd {k : ℕ} (hk : 1 ≤ k) : (2 : ℤ) ^ (k + 2) ∣ 3 ^ 2 ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h1 : (3 : ℤ) ^ 2 ^ (k + 1) - 1 = (3 ^ 2 ^ k - 1) * (3 ^ 2 ^ k + 1) := by
      rw [pow_succ, pow_mul]
      ring
    have h2 : (2 : ℤ) ∣ 3 ^ 2 ^ k + 1 :=
      ((Odd.pow (by decide : Odd (3 : ℤ))).add_odd odd_one).two_dvd
    rw [h1, show k + 1 + 2 = k + 2 + 1 by ring, pow_succ]
    exact mul_dvd_mul ih h2

end MainAux

/-- Section 2: the example `a = 1` and `b = 3^(2^k) - 1` for `k ≥ 1`. The factorization
`b = 2 ∏_{j < k} (3^(2^j) + 1)` shows that `2^(k+2)` divides `b`, so
`rad(ab(a + b)) ≤ 3b / 2^(k+1)`, and `max {|a|, |b|, |a + b|} > 2^(k+1) rad(ab(a + b)) / 3`. -/
theorem abc_example {k : ℕ} (hk : 1 ≤ k) {a b : ℤ} (ha : a = 1) (hb : b = 3 ^ 2 ^ k - 1) :
    b = 2 * ∏ j ∈ Finset.range k, (3 ^ 2 ^ j + 1) ∧ 2 ^ (k + 2) ∣ b ∧
      (rad (a * b * (a + b)) : ℝ) ≤ 3 * b / 2 ^ (k + 1) ∧
      2 ^ (k + 1) * (rad (a * b * (a + b)) : ℝ) / 3 <
        max |(a : ℝ)| (max |(b : ℝ)| |(a + b : ℝ)|) := by
  have hdvd : 2 ^ (k + 2) ∣ b := hb ▸ MainAux.two_pow_dvd hk
  have hbpos : 0 < b := by
    rw [hb, sub_pos]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  have hrad : (rad (a * b * (a + b)) : ℝ) ≤ 3 * b / 2 ^ (k + 1) := by
    -- `b = 2^(k + 2) m` and `a + b` is a power of `3`, so the radical is at most `6m`
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : 0 < m := by
      rw [hm] at hbpos
      exact (mul_pos_iff_of_pos_left (by positivity)).1 hbpos
    have h0 : a * b * (a + b) = 2 ^ (k + 2) * m * 3 ^ 2 ^ k := by
      rw [ha, ← hm, hb]
      ring
    have hsupp : supp (a * b * (a + b)) ⊆ supp (6 * m) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := (mem_supp (by rw [h0]; positivity)).1 hp
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp1
      refine (mem_supp (by positivity)).2 ⟨hp1, ?_⟩
      rw [h0] at hp2
      rcases hp'.dvd_or_dvd hp2 with h1 | h1
      · rcases hp'.dvd_or_dvd h1 with h2 | h2
        · exact (hp'.dvd_of_dvd_pow h2).trans ⟨3 * m, by ring⟩
        · exact h2.mul_left _
      · exact (hp'.dvd_of_dvd_pow h1).trans ⟨2 * m, by ring⟩
    have h1 : rad (a * b * (a + b)) ≤ (6 * m).natAbs :=
      (rad_le_rad hsupp).trans (rad_le_natAbs (by positivity))
    have h2 : ((rad (a * b * (a + b)) : ℤ)) ≤ 6 * m := by omega
    have h3 : (rad (a * b * (a + b)) : ℝ) ≤ 6 * m := by exact_mod_cast h2
    refine h3.trans (le_of_eq ?_)
    rw [hm, eq_div_iff (by positivity)]
    push_cast
    ring
  refine ⟨hb ▸ MainAux.three_pow_sub_one k, hdvd, hrad, ?_⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hbpos
  calc 2 ^ (k + 1) * (rad (a * b * (a + b)) : ℝ) / 3
      ≤ 2 ^ (k + 1) * (3 * b / 2 ^ (k + 1)) / 3 := by gcongr
    _ = b := by field_simp
    _ < a + b := by rw [ha]; push_cast; linarith
    _ ≤ |(a + b : ℝ)| := le_abs_self _
    _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

/-- Section 2: the ABC inequality fails for every exponent `κ ≤ 1`. -/
theorem not_abcInequality {κ : ℝ} (hκ : κ ≤ 1) : ¬ ABCInequality κ := by
  rintro ⟨C, hC, h⟩
  -- the example for `k + 1`, where `2^k > 3C`
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3 * C) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨-, -, -, h1⟩ := abc_example (k := k + 1) (by omega) rfl rfl
  have hb : (0 : ℤ) < 3 ^ 2 ^ (k + 1) - 1 := by
    rw [sub_pos]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  have h2 := h 1 (3 ^ 2 ^ (k + 1) - 1) isCoprime_one_left (by positivity)
  have hr := one_le_rad (1 * (3 ^ 2 ^ (k + 1) - 1) * (1 + (3 ^ 2 ^ (k + 1) - 1)))
  -- write `r` for the radical, so that `2^(k + 2) r / 3 < C r^κ ≤ C r`
  generalize (rad (1 * (3 ^ 2 ^ (k + 1) - 1) * (1 + (3 ^ 2 ^ (k + 1) - 1))) : ℝ) = r at h1 h2 hr
  have h3 : r ^ κ ≤ r := by simpa using Real.rpow_le_rpow_of_exponent_le hr hκ
  have h4 : 2 ^ (k + 1 + 1) * r / 3 < C * r := (h1.trans_le h2).trans_le (by gcongr)
  have h5 : 3 * C * r < 2 ^ k * r := by gcongr
  have h6 : 0 < 2 ^ k * r := by positivity
  rw [pow_succ, pow_succ] at h4
  linarith

/-- Section 1: the conditions of Theorem 2.2 fail for every `κ ≤ 1`. -/
theorem conditions_fail {κ : ℝ} (hκ : κ ≤ 1) :
    ¬ ABCInequality κ ∧ ¬ CycleBound κ ∧ ¬ ParameterBound κ := by
  have h := not_abcInequality hκ
  exact ⟨h, fun h1 => h (((period3_tfae κ).1.out 1 2).2 h1),
    fun h1 => h (((period3_tfae κ).1.out 1 3).2 h1)⟩

end PeriodicPoints
