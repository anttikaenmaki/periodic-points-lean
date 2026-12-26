module

public import PeriodicPoints.Main

/-!
# The counts and the heights in the text of Sections 1 and 7

The number of `S`-units of bounded height; under the ABC conjecture, the bound for the height of the
parameter of a rational cycle of exact period three and the number of parameters `c` with a given
support; the comparison of the heights of `c(t)` and of `t`; and the example of Reyssat.
-/

@[expose] public section

namespace PeriodicPoints

/-! ## The number of `S`-units of bounded height -/

namespace CountingAux

/-- A power of an `S`-unit is an `S`-unit. -/
theorem isSUnit_zpow {S : Finset ℕ} {r : ℚ} (hr : IsSUnit S r) (n : ℤ) : IsSUnit S (r ^ n) := by
  rw [isSUnit_iff_padicValRat] at hr ⊢
  refine ⟨zpow_ne_zero n hr.1, fun p hp hpS => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.zpow, hr.2 p hp hpS, mul_zero]

/-- A prime which lies in `S` is an `S`-unit. -/
theorem isSUnit_prime {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) :
    IsSUnit S (p : ℚ) := by
  rw [← Int.cast_natCast, isSUnit_intCast_iff, supp_natCast, hp.primeFactors]
  exact ⟨by exact_mod_cast hp.ne_zero, by simpa using hpS⟩

/-- A nonzero natural number whose prime divisors lie in `S` is the product of the powers of the
elements of `S` with the exponents of its factorization. -/
theorem prod_pow_factorization {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hnS : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ n.factorization p = n := by
  rw [← Finsupp.prod_of_support_subset n.factorization (by simpa using hnS) (fun p k => p ^ k)
    (by simp)]
  exact Nat.prod_factorization_pow_eq_self hn

/-- For a finite set `S` of primes, an `S`-unit is, up to the sign, the product of the powers of the
primes in `S` with its `p`-adic valuations as exponents. -/
theorem eq_mul_prod_zpow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {r : ℚ} (h : IsSUnit S r) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ r = s * ∏ p ∈ S, (p : ℚ) ^ padicValRat p r := by
  obtain ⟨hr, hn, hd⟩ := h
  have h1 := prod_pow_factorization (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) hn
  have h2 := prod_pow_factorization (S := S) r.den_nz (by rwa [supp_natCast] at hd)
  have key : (r.num.natAbs : ℚ) / r.den = ∏ p ∈ S, (p : ℚ) ^ padicValRat p r := by
    conv_lhs => rw [← h1, ← h2]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [padicValRat_def, padicValInt, zpow_sub₀ (by exact_mod_cast (hS p hp).ne_zero),
      zpow_natCast, zpow_natCast, Nat.cast_pow, Nat.cast_pow, Nat.factorization_def _ (hS p hp),
      Nat.factorization_def _ (hS p hp)]
  rcases Int.natAbs_eq r.num with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [← key, one_mul]
    conv_lhs => rw [← Rat.num_div_den r, h]
    simp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [← key]
    conv_lhs => rw [← Rat.num_div_den r, h]
    simp [neg_div]

end CountingAux

/-- Section 7: for a finite set `S` of primes, the `S`-units are the numbers `± ∏_{p ∈ S} p^(e_p)`
with integer exponents. -/
theorem isSUnit_iff_exists_zpow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {r : ℚ} :
    IsSUnit S r ↔
      ∃ (s : ℚ) (e : ℕ → ℤ), (s = 1 ∨ s = -1) ∧ r = s * ∏ p ∈ S, (p : ℚ) ^ e p := by
  constructor
  · intro h
    obtain ⟨s, hs, hr⟩ := CountingAux.eq_mul_prod_zpow hS h
    exact ⟨s, fun p => padicValRat p r, hs, hr⟩
  · rintro ⟨s, e, hs, rfl⟩
    have h : IsSUnit S (∏ p ∈ S, (p : ℚ) ^ e p) :=
      Finset.prod_induction _ (IsSUnit S) (fun _ _ => IsSUnit.mul) (isSUnit_one S) fun p hp =>
        CountingAux.isSUnit_zpow (CountingAux.isSUnit_prime (hS p hp) hp) _
    rcases hs with rfl | rfl
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact h.neg

/-- Section 7: the exponent `e` of a prime `p` in a nonzero rational number `r` satisfies
`|e| log p ≤ h(r)`. -/
theorem abs_padicValRat_mul_log_le {r : ℚ} (hr : r ≠ 0) {p : ℕ} (hp : p.Prime) :
    |(padicValRat p r : ℝ)| * Real.log p ≤ Height.logHeight₁ r := by
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have key : ∀ n : ℕ, n ≠ 0 → n ≤ max r.num.natAbs r.den →
      (multiplicity p n : ℝ) * Real.log p ≤ Height.logHeight₁ r := by
    intro n hn hle
    rw [Rat.logHeight₁_eq_log_max, ← Real.log_pow]
    refine Real.log_le_log (by have := hp.pos; positivity) ?_
    exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd p n)).trans hle
  have h1 := key _ (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) (le_max_left _ _)
  have h2 := key _ r.den_nz (le_max_right _ _)
  have h3 : (padicValRat p r : ℝ) * Real.log p =
      multiplicity p r.num.natAbs * Real.log p - multiplicity p r.den * Real.log p := by
    rw [padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
  have h4 : 0 ≤ (multiplicity p r.num.natAbs : ℝ) * Real.log p := by positivity
  have h5 : 0 ≤ (multiplicity p r.den : ℝ) * Real.log p := by positivity
  calc |(padicValRat p r : ℝ)| * Real.log p
      = |(padicValRat p r : ℝ) * Real.log p| := by rw [abs_mul, abs_of_nonneg hlog]
    _ ≤ Height.logHeight₁ r := by
      rw [h3, abs_le]
      constructor <;> linarith

/-- Section 7: `2⌊H / log p⌋ + 1 ≤ (1 + 2 / log p)(1 + H) ≤ 4(1 + H)` for every prime `p` and every
`H ≥ 0`. -/
theorem two_mul_floor_add_one_le {p : ℕ} (hp : p.Prime) {H : ℝ} (hH : 0 ≤ H) :
    2 * (⌊H / Real.log p⌋₊ : ℝ) + 1 ≤ (1 + 2 / Real.log p) * (1 + H) ∧
      (1 + 2 / Real.log p) * (1 + H) ≤ 4 * (1 + H) := by
  have h2 : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos (by exact_mod_cast hp.two_le)
  have h3 : 2 / 3 < Real.log p := by linarith [Real.log_two_gt_d9]
  have h4 : 0 < Real.log p := by linarith
  constructor
  · have h5 := Nat.floor_le (div_nonneg hH h4.le)
    have h6 : 0 ≤ 2 / Real.log p := by positivity
    have h7 : (1 + 2 / Real.log p) * (1 + H) =
        1 + H + 2 / Real.log p + 2 * (H / Real.log p) := by ring
    linarith
  · have h5 : 2 / Real.log p ≤ 3 := by
      rw [div_le_iff₀ h4]
      linarith
    gcongr
    linarith

/-- Section 7, the count: for a finite set `S` of primes and `H ≥ 0`, the number of the `S`-units of
height at most `H` is at most `2 ∏_{p ∈ S} (2⌊H / log p⌋ + 1)`, which is at most
`2 · 4^(#S) (1 + H)^(#S)`. -/
theorem sUnit_count {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {H : ℝ} (hH : 0 ≤ H) :
    {r : ℚ | Height.logHeight₁ r ≤ H ∧ IsSUnit S r}.encard ≤
        ((2 * ∏ p ∈ S, (2 * ⌊H / Real.log p⌋₊ + 1) : ℕ) : ℕ∞) ∧
      ((2 * ∏ p ∈ S, (2 * ⌊H / Real.log p⌋₊ + 1) : ℕ) : ℝ) ≤
        2 * 4 ^ S.card * (1 + H) ^ S.card := by
  constructor
  · -- the pairs of a sign and of a family of exponents `e_p` with `|e_p| ≤ ⌊H / log p⌋`
    let T : Finset (ℚ × ((p : ℕ) → p ∈ S → ℤ)) := {1, -1} ×ˢ
      S.pi fun p => Finset.Icc (-(⌊H / Real.log p⌋₊ : ℤ)) ⌊H / Real.log p⌋₊
    have hcard : T.card = 2 * ∏ p ∈ S, (2 * ⌊H / Real.log p⌋₊ + 1) := by
      rw [Finset.card_product, Finset.card_pi, Finset.card_pair (by norm_num)]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Int.card_Icc]
      omega
    rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le
      (fun q : ℚ × ((p : ℕ) → p ∈ S → ℤ) => q.1 * ∏ p ∈ S.attach, (p.1 : ℚ) ^ q.2 p.1 p.2) _)
    rintro r ⟨hr, hrS⟩
    obtain ⟨s, hs, hrs⟩ := CountingAux.eq_mul_prod_zpow hS hrS
    refine ⟨(s, fun p _ => padicValRat p r), ?_, ?_⟩
    · simp only [T, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_pi, Finset.mem_Icc]
      refine ⟨hs, fun p hp => ?_⟩
      have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hS p hp).one_lt)
      have h1 : ((padicValRat p r).natAbs : ℝ) ≤ H / Real.log p := by
        rw [le_div_iff₀ hlog, Nat.cast_natAbs, Int.cast_abs]
        exact (abs_padicValRat_mul_log_le hrS.ne_zero (hS p hp)).trans hr
      have h2 := Nat.le_floor h1
      omega
    · simp only
      rw [Finset.prod_attach S fun p => (p : ℚ) ^ padicValRat p r]
      exact hrs.symm
  · push_cast
    rw [mul_assoc, ← mul_pow, ← Finset.prod_const]
    gcongr with p hp
    exact (two_mul_floor_add_one_le (hS p hp) hH).1.trans (two_mul_floor_add_one_le (hS p hp) hH).2

/-! ## What the ABC conjecture gives -/

/-- Section 7, and the text after Proposition 2.4. Assume the ABC conjecture. For every `ε > 0`
there is `C ≥ 1` with two properties. The parameter `t` of every rational cycle of exact period `3`
satisfies `h(t) ≤ log C + (1 + ε) log rad(d)`, where `den(c) = d²`. And for every finite set `S`
there are at most `2 · 4^(#S) (1 + log C + (1 + ε) log ∏_{p ∈ S} p)^(#S)` parameters `c` for which
`f_c` has a rational cycle of exact period `3` and `supp(d) = S`. -/
theorem conditional_count (habc : ABCConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
        ∃ d : ℕ, c.den = d ^ 2 ∧
          Height.logHeight₁ (x₀ + quadMap c x₀) ≤
            Real.log C + (1 + ε) * Real.log (rad d)) ∧
      ∀ S : Finset ℕ,
        {c : ℚ | (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) ∧
          ∃ d : ℕ, c.den = d ^ 2 ∧ supp d = S}.Finite ∧
        ({c : ℚ | (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) ∧
          ∃ d : ℕ, c.den = d ^ 2 ∧ supp d = S}.ncard : ℝ) ≤
          2 * 4 ^ S.card *
            (1 + Real.log C + (1 + ε) * Real.log (∏ p ∈ S, (p : ℝ))) ^ S.card := by
  have hκ : ∀ κ : ℝ, 1 < κ → CycleBound κ := (abcConjecture_tfae.out 1 2).1 habc
  obtain ⟨B, hB⟩ := (cycleBound_iff_height (1 + ε)).1 (hκ (1 + ε) (by linarith))
  have hlogC : Real.log (Real.exp (max B 0)) = max B 0 := Real.log_exp _
  have hheight : ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
      ∃ d : ℕ, c.den = d ^ 2 ∧ Height.logHeight₁ (x₀ + quadMap c x₀) ≤
        Real.log (Real.exp (max B 0)) + (1 + ε) * Real.log (rad d) := by
    intro c x₀ hx
    obtain ⟨d, hd, h⟩ := hB c x₀ hx
    refine ⟨d, hd, ?_⟩
    rw [log_rad, hlogC]
    linarith [le_max_left B 0]
  refine ⟨Real.exp (max B 0), Real.one_le_exp (le_max_right _ _), hheight, fun S => ?_⟩
  generalize Real.exp (max B 0) = C at *
  set A := {c : ℚ | (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) ∧
    ∃ d : ℕ, c.den = d ^ 2 ∧ supp d = S}
  have hlogS : 0 ≤ Real.log (∏ p ∈ S, (p : ℝ)) := by
    rw [← Nat.cast_prod]
    exact Real.log_natCast_nonneg _
  have hH : 0 ≤ Real.log C + (1 + ε) * Real.log (∏ p ∈ S, (p : ℝ)) := by
    rw [hlogC]
    have := le_max_right B 0
    positivity
  by_cases hS : ∀ p ∈ S, p.Prime
  · obtain ⟨h1, h2⟩ := sUnit_count hS hH
    have hsub : A ⊆ paramC '' {r : ℚ | Height.logHeight₁ r ≤
        Real.log C + (1 + ε) * Real.log (∏ p ∈ S, (p : ℝ)) ∧ IsSUnit S r} := by
      rintro c ⟨⟨x₀, hx⟩, d, hd, rfl⟩
      refine ⟨x₀ + quadMap c x₀, ⟨?_, ?_⟩, (classification_parameter hx rfl).2.2.1.symm⟩
      · obtain ⟨d', hd', h⟩ := hheight c x₀ hx
        obtain rfl : d' = d := Nat.pow_left_injective two_pos.ne' (hd'.symm.trans hd)
        rwa [← Nat.cast_prod]
      · obtain ⟨d', hd', h, -⟩ := rational_sunit hx rfl
        obtain rfl : d' = d := Nat.pow_left_injective two_pos.ne' (hd'.symm.trans hd)
        exact h.1
    have h3 := Set.encard_le_coe_iff_finite_ncard_le.1 <|
      ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)).trans h1
    rw [add_assoc]
    exact ⟨h3.1, (Nat.cast_le.2 h3.2).trans h2⟩
  · have h : A = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro c ⟨-, d, -, rfl⟩
      exact hS fun p hp => prime_of_mem_supp hp
    rw [h, Set.ncard_empty, Nat.cast_zero]
    refine ⟨Set.finite_empty, ?_⟩
    rw [add_assoc]
    positivity

/-! ## The heights of `c(t)` and of `t` -/

/-- Section 7: for `t = a / b` with coprime integers `a` and `b`, the height of `c(t)` is
`log N(a, b)`. -/
theorem height_paramC {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) {a b : ℤ} (hb : b ≠ 0)
    (hab : IsCoprime a b) (ht : t = a / b) :
    Height.logHeight₁ (paramC t) = Real.log ((formN a b : ℤ) : ℝ) := by
  obtain ⟨h, hco⟩ := paramC_eq h0 h1 hb hab ht
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have ha : a ≠ 0 := by
    rintro rfl
    exact h0 (by rw [ht, Int.cast_zero, zero_div])
  have hs : a + b ≠ 0 := by
    intro hs
    refine h1 ?_
    rw [ht, div_eq_iff hb', neg_one_mul]
    exact_mod_cast eq_neg_of_add_eq_zero_left hs
  have hD : (2 * a * b * (a + b)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hs)
  have hle : (2 * a * b * (a + b)) ^ 2 ≤ formN a b := by
    have h2 : formN a b - (2 * a * b * (a + b)) ^ 2 =
        3 * (a * b * (a + b)) ^ 2 + formM a b ^ 2 := by
      rw [formN]
      ring
    have h3 : 0 ≤ 3 * (a * b * (a + b)) ^ 2 + formM a b ^ 2 := by positivity
    linarith
  have hle' : ((((2 * a * b * (a + b)) ^ 2 : ℤ) : ℝ)) ≤ (formN a b : ℤ) := by exact_mod_cast hle
  have h4 : (0 : ℝ) ≤ (((2 * a * b * (a + b)) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast sq_nonneg (2 * a * b * (a + b))
  rw [h, Height.logHeight₁_neg, logHeight_div hD hco, abs_of_nonneg h4,
    abs_of_nonneg (h4.trans hle'), max_eq_left hle']

/-- Section 7: `h(c(t)) = 6 h(t) + O(1)`, with a constant which does not depend on `t`. -/
theorem height_paramC_sub :
    ∃ B : ℝ, ∀ t : ℚ, t ≠ 0 → t ≠ -1 →
      |Height.logHeight₁ (paramC t) - 6 * Height.logHeight₁ t| ≤ B := by
  obtain ⟨k, hk, h⟩ := formN_bounds
  refine ⟨|Real.log k| + Real.log 29, fun t h0 h1 => ?_⟩
  obtain ⟨a, b, hb, hab, ht⟩ : ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime a b ∧ t = a / b :=
    ⟨t.num, t.den, by exact_mod_cast t.den_nz, Rat.isCoprime_num_den t, (Rat.num_div_den t).symm⟩
  have hN : ((formN a b : ℤ) : ℝ) = formN (a : ℝ) b := by
    simp only [formN, formM]
    push_cast
    ring
  have hm : 0 < max |(a : ℝ)| |(b : ℝ)| :=
    lt_max_of_lt_right (abs_pos.2 (by exact_mod_cast hb))
  obtain ⟨h2, h3⟩ := h a b
  have h4 : 0 < k * max |(a : ℝ)| |(b : ℝ)| ^ 6 := by positivity
  have h5 := Real.log_le_log h4 h2
  have h6 := Real.log_le_log (h4.trans_le h2) h3
  rw [Real.log_mul hk.ne' (by positivity), Real.log_pow] at h5
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h6
  push_cast at h5 h6
  rw [height_paramC h0 h1 hb hab ht, hN]
  conv_lhs => rw [ht]
  rw [logHeight_div hb hab, abs_le]
  have h7 : 0 ≤ Real.log 29 := Real.log_nonneg (by norm_num)
  constructor
  · linarith [neg_abs_le (Real.log k)]
  · linarith [abs_nonneg (Real.log k)]

/-! ## The example of Reyssat -/

namespace CountingAux

/-- The support of a prime number `p` is `{p}`. -/
theorem supp_prime {p : ℕ} (hp : p.Prime) : supp (p : ℤ) = {p} := by
  rw [supp_natCast, hp.primeFactors]

/-- The radical in the quality of the example of Reyssat is `2 · 3 · 109 · 23 = 15042`. -/
theorem rad_reyssat : rad (2 * 3 ^ 10 * 109 * 23 ^ 5) = 15042 := by
  have h2 : supp (2 : ℤ) = {2} := supp_prime Nat.prime_two
  have h3 : supp (3 : ℤ) = {3} := supp_prime Nat.prime_three
  have h109 : supp (109 : ℤ) = {109} := supp_prime (p := 109) (by norm_num)
  have h23 : supp (23 : ℤ) = {23} := supp_prime (p := 23) (by norm_num)
  rw [rad, supp_mul (by norm_num) (by norm_num), supp_mul (by norm_num) (by norm_num),
    supp_mul (by norm_num) (by norm_num), supp_pow _ (by norm_num), supp_pow _ (by norm_num),
    h2, h3, h109, h23]
  decide

/-- An inequality between powers of positive numbers as one between multiples of logarithms. -/
theorem mul_log_lt_mul_log {x y : ℝ} (hx : 0 < x) {m n : ℕ} (h : x ^ m < y ^ n) :
    m * Real.log x < n * Real.log y := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_lt_log (pow_pos hx m) h

/-- The quality `q` of the example of Reyssat is `1.6299` to the last digit given: the inequalities
`15042²⁵¹ < 23⁷⁷⁰` and `23⁶³⁵ < 15042²⁰⁷` say that `251/154 < q < 207/127`. -/
theorem quality_reyssat :
    |Real.log (23 ^ 5) / Real.log 15042 - 1.6299| < 5 / 10 ^ 5 := by
  have key : ∀ x y : ℝ, 0 < y → ((251 : ℕ) : ℝ) * y < ((154 : ℕ) : ℝ) * x →
      ((127 : ℕ) : ℝ) * x < ((207 : ℕ) : ℝ) * y → |x / y - 1.6299| < 5 / 10 ^ 5 := by
    intro x y hy h1 h2
    push_cast at h1 h2
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hy, div_lt_iff₀ hy]
    constructor <;> linarith
  exact key _ _ (Real.log_pos (by norm_num))
    (mul_log_lt_mul_log (by norm_num) (by norm_num))
    (mul_log_lt_mul_log (by norm_num) (by norm_num))

/-- Two representations of a rational number as a quotient of coprime integers have the same
`max {|a|, |b|, |a + b|}`. -/
theorem max_abs_eq_of_div_eq {a b a' b' : ℤ} (hb : b ≠ 0) (hb' : b' ≠ 0) (hab : IsCoprime a b)
    (hab' : IsCoprime a' b') (h : (a : ℚ) / b = a' / b') :
    max |a| (max |b| |a + b|) = max |a'| (max |b'| |a' + b'|) := by
  obtain ⟨h1, h2⟩ := natAbs_num_den_div hb hab
  obtain ⟨h3, h4⟩ := natAbs_num_den_div hb' hab'
  have ha : |a| = |a'| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ← h1, ← h3, h]
  have hbb : |b| = |b'| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ← h2, ← h4, h]
  have h5 : a * b' = a' * b := by
    rw [div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hb')] at h
    exact_mod_cast h
  have h6 : a ^ 2 = a' ^ 2 := (sq_eq_sq_iff_abs_eq_abs a a').2 ha
  have h7 : b ^ 2 = b' ^ 2 := (sq_eq_sq_iff_abs_eq_abs b b').2 hbb
  have h8 : a * b = a' * b' := mul_right_cancel₀ hb' (by linear_combination b * h5 + a' * h7)
  have h9 : |a + b| = |a' + b'| :=
    (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linear_combination h6 + h7 + 2 * h8)
  rw [ha, hbb, h9]

/-- For a rational cycle of exact period `3` with the parameter `a / b`, where `a` and `b` are
coprime integers, the denominator of `c` is a square `d²` with `rad(d) = rad(ab(a + b))`. -/
theorem exists_den_eq_sq {c x₀ : ℚ} (h : Function.minimalPeriod (quadMap c) x₀ = 3) {a b : ℤ}
    (hb : b ≠ 0) (hab : IsCoprime a b) (ht : x₀ + quadMap c x₀ = a / b) :
    ∃ d : ℕ, c.den = d ^ 2 ∧ rad d = rad (a * b * (a + b)) := by
  obtain ⟨-, h1, h2⟩ := coprime_pair_of_cycle h hb hab ht
  have hd : c.den = (2 * a * b * (a + b)).natAbs ^ 2 := by
    zify
    rw [h1, sq_abs]
  exact ⟨_, hd, by rw [← h2, hd, Nat.cast_pow, rad_pow _ two_ne_zero]⟩

end CountingAux

/-- Section 1, the example of Reyssat. The identity `2 + 3¹⁰ · 109 = 23⁵` has the quality
`log 23⁵ / log rad(2 · 3¹⁰ · 109 · 23⁵) ≈ 1.6299`, to the last digit given. It gives two rational
cycles of exact period `3`, with the parameters `t = 2 / (3¹⁰ · 109)` and `1 / t`, and they belong to
different maps `f_c`. For both, `rad(d)`, where `den(c) = d²`, is the radical in the quality, and
`max {|a|, |b|, |a + b|} = 23⁵` for coprime integers `a` and `b` whose quotient is the parameter. So
`log max {|a|, |b|, |a + b|} / log rad(d)` is the quality for both. -/
theorem reyssat_example :
    (2 : ℤ) + 3 ^ 10 * 109 = 23 ^ 5 ∧
      |Real.log (23 ^ 5) / Real.log (rad (2 * 3 ^ 10 * 109 * 23 ^ 5)) - 1.6299| < 5 / 10 ^ 5 ∧
      ∃ c x₀ c' x₀' : ℚ, c ≠ c' ∧
        (Function.minimalPeriod (quadMap c) x₀ = 3 ∧
          x₀ + quadMap c x₀ = 2 / (3 ^ 10 * 109) ∧
          (∃ d : ℕ, c.den = d ^ 2 ∧ rad d = rad (2 * 3 ^ 10 * 109 * 23 ^ 5)) ∧
          ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → x₀ + quadMap c x₀ = a / b →
            max |a| (max |b| |a + b|) = 23 ^ 5) ∧
        (Function.minimalPeriod (quadMap c') x₀' = 3 ∧
          x₀' + quadMap c' x₀' = 3 ^ 10 * 109 / 2 ∧
          (∃ d : ℕ, c'.den = d ^ 2 ∧ rad d = rad (2 * 3 ^ 10 * 109 * 23 ^ 5)) ∧
          ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → x₀' + quadMap c' x₀' = a / b →
            max |a| (max |b| |a + b|) = 23 ^ 5) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [CountingAux.rad_reyssat, Nat.cast_ofNat]
    exact CountingAux.quality_reyssat
  have hab : IsCoprime (2 : ℤ) (3 ^ 10 * 109) := ⟨-3218170, 1, by norm_num⟩
  have hb : (3 ^ 10 * 109 : ℤ) ≠ 0 := by norm_num
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have hne : (2 : ℤ) * (3 ^ 10 * 109) * (2 + 3 ^ 10 * 109) ≠ 0 := by norm_num
  have hne' : (3 ^ 10 * 109 : ℤ) * 2 * (3 ^ 10 * 109 + 2) ≠ 0 := by norm_num
  obtain ⟨c, x₀, hx, ht⟩ := exists_cycle_of_pair hne
  obtain ⟨c', x₀', hx', ht'⟩ := exists_cycle_of_pair hne'
  refine ⟨c, x₀, c', x₀', ?_, ⟨hx, by rw [ht]; norm_num, ?_, fun a b hb' hab' h => ?_⟩,
    hx', by rw [ht']; norm_num, ?_, fun a b hb' hab' h => ?_⟩
  · -- the parameters `c(t)` and `c(1/t)` differ, because `t` is none of `1`, `-2`, and `-1/2`
    rw [(classification_parameter hx ht.symm).2.2.1, (classification_parameter hx' ht'.symm).2.2.1]
    intro h
    rcases (paramC_swap hab hne).2.1 h with h1 | h1 | h1 <;> norm_num at h1
  · obtain ⟨d, hd, h⟩ := CountingAux.exists_den_eq_sq hx hb hab ht
    exact ⟨d, hd, h.trans (congrArg rad (by norm_num))⟩
  · rw [CountingAux.max_abs_eq_of_div_eq hb' hb hab' hab (h.symm.trans ht)]
    norm_num
  · obtain ⟨d, hd, h⟩ := CountingAux.exists_den_eq_sq hx' h2 hab.symm ht'
    exact ⟨d, hd, h.trans (congrArg rad (by norm_num))⟩
  · rw [CountingAux.max_abs_eq_of_div_eq hb' h2 hab' hab.symm (h.symm.trans ht')]
    norm_num

end PeriodicPoints
