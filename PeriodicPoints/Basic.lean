module

public import PeriodicPoints.Vocabulary

/-!
# First properties of the vocabulary

The definitions of `Vocabulary.lean` in the words in which the paper introduces them, and the
`S`-units of Section 2.

* `isLeast_den`, `mem_supp`, `rad_eq_radical`, and `logHeight_div` say that the denominator, the
  support, the radical, and the logarithmic height of this project are those of the paper and of
  Mathlib.
* `IsSUnit S r` says that the rational number `r` is an `S`-unit. The `S`-units form a group:
  `isSUnit_one`, `IsSUnit.mul`, `IsSUnit.inv`.
-/

@[expose] public section

namespace PeriodicPoints

/-! ## The denominator, the support, and the radical -/

/-- The denominator `c.den` of a rational number `c` is the least positive integer `n` with
`n c ∈ ℤ`, which is how Section 2 defines `den(c)`. -/
theorem isLeast_den (c : ℚ) : IsLeast {n : ℕ | 0 < n ∧ ∃ m : ℤ, (n : ℚ) * c = m} c.den := by
  refine ⟨⟨c.den_pos, c.num, by rw [mul_comm]; exact Rat.mul_den_eq_num c⟩, ?_⟩
  rintro n ⟨hn, m, hm⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : c = (m : ℚ) / ((n : ℤ) : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast hn.ne'), mul_comm]
    exact_mod_cast hm
  have h : (c.den : ℤ) ∣ (n : ℤ) := by
    conv_lhs => rw [hc, ← Rat.divInt_eq_div]
    exact Rat.den_dvd m n
  exact Nat.le_of_dvd hn (by exact_mod_cast h)

/-- The support of a nonzero integer `d` consists of the primes which divide `d`. -/
theorem mem_supp {d : ℤ} (hd : d ≠ 0) {p : ℕ} : p ∈ supp d ↔ p.Prime ∧ (p : ℤ) ∣ d := by
  simp [supp, Nat.mem_primeFactors, hd, Int.natCast_dvd]

theorem prime_of_mem_supp {d : ℤ} {p : ℕ} (hp : p ∈ supp d) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem supp_natCast (d : ℕ) : supp (d : ℤ) = d.primeFactors := by
  simp [supp]

theorem supp_neg (d : ℤ) : supp (-d) = supp d := by
  simp [supp]

theorem supp_mul {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0) : supp (d * e) = supp d ∪ supp e := by
  simp only [supp, Int.natAbs_mul]
  exact Nat.primeFactors_mul (by simpa using hd) (by simpa using he)

theorem supp_pow (d : ℤ) {n : ℕ} (hn : n ≠ 0) : supp (d ^ n) = supp d := by
  simp only [supp, Int.natAbs_pow]
  exact Nat.primeFactors_pow _ hn

theorem supp_subset_of_dvd {d e : ℤ} (he : e ≠ 0) (h : d ∣ e) : supp d ⊆ supp e :=
  Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.2 h) (by simpa using he)

/-- The radical `rad d` is Mathlib's `radical d`, as an integer. -/
theorem rad_eq_radical (d : ℤ) : (rad d : ℤ) = UniqueFactorizationMonoid.radical d := by
  rw [Int.radical_eq_prod_primeFactors]
  rfl

theorem rad_pos (d : ℤ) : 0 < rad d :=
  Finset.prod_pos fun _ hp => (prime_of_mem_supp hp).pos

theorem one_le_rad (d : ℤ) : (1 : ℝ) ≤ rad d := by
  exact_mod_cast rad_pos d

theorem rad_neg (d : ℤ) : rad (-d) = rad d := by
  simp only [rad, supp_neg]

theorem rad_pow (d : ℤ) {n : ℕ} (hn : n ≠ 0) : rad (d ^ n) = rad d := by
  simp only [rad, supp_pow d hn]

theorem rad_le_rad {d e : ℤ} (h : supp d ⊆ supp e) : rad d ≤ rad e :=
  Finset.prod_le_prod_of_subset_of_one_le h fun _ hp _ => (prime_of_mem_supp hp).one_le

theorem rad_le_natAbs {d : ℤ} (hd : d ≠ 0) : rad d ≤ d.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Nat.prod_primeFactors_dvd _)

/-- `log rad(d) = ∑_{p ∈ supp(d)} log p`. -/
theorem log_rad (d : ℤ) : Real.log (rad d) = ∑ p ∈ supp d, Real.log p := by
  rw [rad, Nat.cast_prod, Real.log_prod]
  exact fun p hp => by exact_mod_cast (prime_of_mem_supp hp).ne_zero

/-! ## The logarithmic height -/

/-- The numerator and the denominator of `a / b`, for coprime integers `a` and `b ≠ 0`, are `a` and
`b` up to the sign. -/
theorem natAbs_num_den_div {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    ((a : ℚ) / b).num.natAbs = a.natAbs ∧ ((a : ℚ) / b).den = b.natAbs := by
  have key : ∀ {a b : ℤ}, 0 < b → IsCoprime a b →
      ((a : ℚ) / b).num.natAbs = a.natAbs ∧ ((a : ℚ) / b).den = b.natAbs := by
    intro a b hb hab
    have h : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hab
    refine ⟨by rw [Rat.num_div_eq_of_coprime hb h], ?_⟩
    have := Rat.den_div_eq_of_coprime hb h
    omega
  rcases lt_or_gt_of_ne hb with hb | hb
  · simpa using key (neg_pos.2 hb) hab.neg_neg
  · exact key hb hab

/-- The logarithmic height of `a / b`, for coprime integers `a` and `b ≠ 0`, is
`log max {|a|, |b|}`. This is the definition of `h(t)` in Section 2; `Height.logHeight₁` is
Mathlib's logarithmic height. -/
theorem logHeight_div {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    Height.logHeight₁ ((a : ℚ) / b) = Real.log (max |(a : ℝ)| |(b : ℝ)|) := by
  obtain ⟨h1, h2⟩ := natAbs_num_den_div hb hab
  rw [Rat.logHeight₁_eq_log_max, h1, h2, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs,
    Int.cast_abs, Int.cast_abs]

/-- The two maxima of the paper differ by a factor `2` at most:
`max {|a|, |b|} ≤ max {|a|, |b|, |a + b|} ≤ 2 max {|a|, |b|}`. -/
theorem max_abs_le (a b : ℝ) :
    max |a| |b| ≤ max |a| (max |b| |a + b|) ∧
      max |a| (max |b| |a + b|) ≤ 2 * max |a| |b| := by
  have h1 := abs_add_le a b
  have h2 := le_max_left |a| |b|
  have h3 := le_max_right |a| |b|
  have h4 := abs_nonneg a
  have h5 := abs_nonneg b
  exact ⟨max_le_max_left _ (le_max_left _ _),
    max_le (by linarith) (max_le (by linarith) (by linarith))⟩

/-! ## The `S`-units -/

/-- `IsSUnit S r` says that the rational number `r` is an `S`-unit, an element of `ℤ[S⁻¹]ˣ`: it is
not zero, and its numerator and its denominator are divisible only by primes which lie in `S`. The
finite set `S` consists of primes in the paper; other elements of `S` play no role. -/
def IsSUnit (S : Finset ℕ) (r : ℚ) : Prop := r ≠ 0 ∧ supp r.num ⊆ S ∧ supp r.den ⊆ S

/-- A nonzero rational number is an `S`-unit if and only if its `p`-adic valuation is `0` for every
prime `p` outside `S`. -/
theorem isSUnit_iff_padicValRat {S : Finset ℕ} {r : ℚ} :
    IsSUnit S r ↔ r ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p r = 0 := by
  refine and_congr_right fun hr => ?_
  have hn : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  constructor
  · rintro ⟨hnS, hdS⟩ p hp hpS
    have h1 : ¬(p : ℤ) ∣ r.num := fun h => hpS (hnS ((mem_supp hn).2 ⟨hp, h⟩))
    have h2 : ¬p ∣ r.den := fun h => hpS (hdS ((mem_supp hd).2 ⟨hp, by exact_mod_cast h⟩))
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd h1, multiplicity_eq_zero_of_not_dvd h2]
    simp
  · intro h
    have key : ∀ p : ℕ, p.Prime → p ∉ S → ¬(p : ℤ) ∣ r.num ∧ ¬p ∣ r.den := by
      intro p hp hpS
      have h0 := h p hp hpS
      rw [padicValRat_def] at h0
      have h1 : padicValInt p r.num = 0 ∧ multiplicity p r.den = 0 := by
        rcases Rat.num_or_den_zero_padicVal r hp with h1 | h1 <;> omega
      have : Fact p.Prime := ⟨hp⟩
      refine ⟨fun hdvd => ?_, fun hdvd => (dvd_iff_multiplicity_ne_zero r.den_nz).1 hdvd h1.2⟩
      rcases padicValInt.eq_zero_iff.1 h1.1 with h2 | h2 | h2
      exacts [hp.ne_one h2, hn h2, h2 hdvd]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨hp1, hp2⟩ := (mem_supp hn).1 hp
      exact by_contra fun hpS => (key p hp1 hpS).1 hp2
    · obtain ⟨hp1, hp2⟩ := (mem_supp hd).1 hp
      exact by_contra fun hpS => (key p hp1 hpS).2 (by exact_mod_cast hp2)

theorem isSUnit_one (S : Finset ℕ) : IsSUnit S 1 := by
  simp [IsSUnit, supp]

theorem IsSUnit.ne_zero {S : Finset ℕ} {r : ℚ} (hr : IsSUnit S r) : r ≠ 0 := hr.1

theorem IsSUnit.mul {S : Finset ℕ} {r s : ℚ} (hr : IsSUnit S r) (hs : IsSUnit S s) :
    IsSUnit S (r * s) := by
  rw [isSUnit_iff_padicValRat] at hr hs ⊢
  refine ⟨mul_ne_zero hr.1 hs.1, fun p hp hpS => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.mul hr.1 hs.1, hr.2 p hp hpS, hs.2 p hp hpS, add_zero]

theorem IsSUnit.inv {S : Finset ℕ} {r : ℚ} (hr : IsSUnit S r) : IsSUnit S r⁻¹ := by
  rw [isSUnit_iff_padicValRat] at hr ⊢
  refine ⟨inv_ne_zero hr.1, fun p hp hpS => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.inv, hr.2 p hp hpS, neg_zero]

theorem IsSUnit.neg {S : Finset ℕ} {r : ℚ} (hr : IsSUnit S r) : IsSUnit S (-r) := by
  refine ⟨neg_ne_zero.2 hr.1, ?_, ?_⟩
  · rw [Rat.neg_num, supp_neg]
    exact hr.2.1
  · rw [Rat.neg_den]
    exact hr.2.2

theorem IsSUnit.div {S : Finset ℕ} {r s : ℚ} (hr : IsSUnit S r) (hs : IsSUnit S s) :
    IsSUnit S (r / s) := by
  rw [div_eq_mul_inv]
  exact hr.mul hs.inv

theorem IsSUnit.mono {S T : Finset ℕ} (h : S ⊆ T) {r : ℚ} (hr : IsSUnit S r) : IsSUnit T r :=
  ⟨hr.1, hr.2.1.trans h, hr.2.2.trans h⟩

/-- An integer `a` is an `S`-unit if and only if it is not zero and all its prime divisors lie in
`S`. -/
theorem isSUnit_intCast_iff {S : Finset ℕ} {a : ℤ} :
    IsSUnit S (a : ℚ) ↔ a ≠ 0 ∧ supp a ⊆ S := by
  simp [IsSUnit, supp]

/-- A quotient of two nonzero integers whose prime divisors lie in `S` is an `S`-unit. -/
theorem isSUnit_div {S : Finset ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (haS : supp a ⊆ S)
    (hbS : supp b ⊆ S) : IsSUnit S ((a : ℚ) / b) :=
  (isSUnit_intCast_iff.2 ⟨ha, haS⟩).div (isSUnit_intCast_iff.2 ⟨hb, hbS⟩)

/-- For coprime integers `a` and `b ≠ 0`, the quotient `a / b` is an `S`-unit if and only if `a` is
not zero and all prime divisors of `a` and of `b` lie in `S`. -/
theorem isSUnit_div_iff {S : Finset ℕ} {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    IsSUnit S ((a : ℚ) / b) ↔ a ≠ 0 ∧ supp a ⊆ S ∧ supp b ⊆ S := by
  obtain ⟨h1, h2⟩ := natAbs_num_den_div hb hab
  have h3 : supp ((a : ℚ) / b).num = supp a := congrArg Nat.primeFactors h1
  have h4 : supp (((a : ℚ) / b).den : ℤ) = supp b := by rw [supp_natCast, h2, supp]
  have h5 : (a : ℚ) / b ≠ 0 ↔ a ≠ 0 := by simp [hb]
  rw [IsSUnit, h3, h4, h5]

/-! ## Exact period three -/

/-- A point `x` has exact period `3` for `f` if and only if `f³(x) = x` and `f(x) ≠ x`, because `3`
is a prime. -/
theorem minimalPeriod_eq_three_iff {α : Type*} {f : α → α} {x : α} :
    Function.minimalPeriod f x = 3 ↔ f (f (f x)) = x ∧ f x ≠ x :=
  Function.minimalPeriod_eq_prime_iff

/-- The three points of a cycle of exact period `3` are distinct. -/
theorem ne_of_minimalPeriod_eq_three {α : Type*} {f : α → α} {x : α}
    (h : Function.minimalPeriod f x = 3) : x ≠ f x ∧ f x ≠ f (f x) ∧ x ≠ f (f x) := by
  obtain ⟨h1, h2⟩ := minimalPeriod_eq_three_iff.1 h
  exact ⟨h2.symm, fun h3 => h2 (h3.trans ((congrArg f h3).trans h1)),
    fun h3 => h2 ((congrArg f h3).trans h1)⟩

/-- The other two points of a cycle of exact period `3` have exact period `3` as well. -/
theorem minimalPeriod_apply_eq_three {α : Type*} {f : α → α} {x : α}
    (h : Function.minimalPeriod f x = 3) :
    Function.minimalPeriod f (f x) = 3 ∧ Function.minimalPeriod f (f (f x)) = 3 := by
  have hx : x ∈ Function.periodicPts f :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
  exact ⟨(Function.minimalPeriod_apply hx).trans h,
    (Function.minimalPeriod_apply_iterate hx 2).trans h⟩

end PeriodicPoints
