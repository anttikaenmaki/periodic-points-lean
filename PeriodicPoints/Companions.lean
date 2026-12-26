module

public import PeriodicPoints.Arithmetic
public import PeriodicPoints.Literature

/-!
# Propositions 2.3 and 2.4: the two unconditional companions of Theorem 2.2

What two results of the literature give for rational cycles of exact period three in place of the
ABC conjecture: a count of the parameters `c` whose denominator has a given support, by Evertse's
bound for the `S`-unit equation, and a bound for the height, by the inequality of Stewart and Yu.
The two results are hypotheses, `EvertseTheorem` and `StewartYuTheorem` of `Literature.lean`. No
other theorem of the project uses them.
-/

@[expose] public section

namespace PeriodicPoints

namespace CompanionsAux

section PrimeIdeals

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- A nonzero rational number has the value `1` at a nonzero prime ideal of the ring of integers of
`ℚ` if and only if its `p`-adic valuation is `0` for the corresponding prime number `p`. -/
theorem valuation_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) {r : ℚ} (hr : r ≠ 0) :
    v.valuation ℚ r = 1 ↔ padicValRat (primesEquiv v).1 r = 0 := by
  have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  rw [(valuation_equiv_padicValuation v).eq_one_iff_eq_one]
  simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hr,
    ite_false, ← WithZero.exp_zero, WithZero.exp_injective.eq_iff, neg_eq_zero]

/-- For a finite set `S` of primes there is a set `T` of at most `#S` nonzero prime ideals of the
ring of integers of `ℚ` such that the `T`-units of Mathlib are the `S`-units of this project. -/
theorem exists_primeIdeals {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 ℚ)), T.card ≤ S.card ∧
      ∀ u : ℚˣ, u ∈ (T : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↔ IsSUnit S u := by
  classical
  have e : ∀ (p : ℕ) (hp : p.Prime),
      (primesEquiv ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩)).1 = p := fun p hp =>
    congrArg Subtype.val (Equiv.apply_symm_apply (primesEquiv (R := 𝓞 ℚ)) ⟨p, hp⟩)
  refine ⟨S.attach.image fun p : S => primesEquiv.symm ⟨p, hS p p.2⟩,
    Finset.card_image_le.trans_eq S.card_attach, fun u => ?_⟩
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      v ∈ (S.attach.image fun p : S => primesEquiv.symm ⟨p, hS p p.2⟩) ↔
        (primesEquiv v).1 ∈ S := by
    intro v
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [e]
    · intro hv
      exact ⟨_, hv, primesEquiv.symm_apply_apply v⟩
  rw [isSUnit_iff_padicValRat]
  constructor
  · intro hu
    refine ⟨u.ne_zero, fun p hp hpS => ?_⟩
    have h := hu ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩) fun h => hpS (by
      have := (key _).1 (Finset.mem_coe.1 h)
      rwa [e] at this)
    rwa [valuation_eq_one_iff _ u.ne_zero, e] at h
  · rintro ⟨-, hu⟩ v hv
    rw [valuation_eq_one_iff _ u.ne_zero]
    exact hu _ (primesEquiv v).2 fun h => hv (Finset.mem_coe.2 ((key v).2 h))

end PrimeIdeals

end CompanionsAux

/-- The step in the proof of Proposition 2.3 from Evertse's theorem to the rational numbers, where
the degree is `1` and `S` with the infinite prime has `#S + 1` elements: for a finite set `S` of
primes, the equation `x + y = 1` has at most `3 · 7^(2 #S + 3)` solutions in `S`-units. -/
theorem sUnit_equation_count (hE : EvertseTheorem) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    {q : ℚ × ℚ | IsSUnit S q.1 ∧ IsSUnit S q.2 ∧ q.1 + q.2 = 1}.encard ≤
      3 * 7 ^ (2 * S.card + 3) := by
  obtain ⟨T, hT, hTS⟩ := CompanionsAux.exists_primeIdeals hS
  have h := hE ℚ 1 1 T one_ne_zero one_ne_zero
  rw [Module.finrank_self, Fintype.card_unique] at h
  calc {q : ℚ × ℚ | IsSUnit S q.1 ∧ IsSUnit S q.2 ∧ q.1 + q.2 = 1}.encard
      ≤ ((fun p : ℚˣ × ℚˣ => ((p.1 : ℚ), (p.2 : ℚ))) '' _).encard := Set.encard_le_encard ?_
    _ ≤ _ := Set.encard_image_le _ _
    _ ≤ 3 * 7 ^ (1 + 2 * (T.card + 1)) := h
    _ ≤ 3 * 7 ^ (2 * S.card + 3) := by
      gcongr 3 * 7 ^ ?_
      · norm_num
      · omega
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  refine ⟨(Units.mk0 x hx.ne_zero, Units.mk0 y hy.ne_zero), ⟨(hTS _).2 hx, (hTS _).2 hy, ?_⟩, rfl⟩
  simpa using hxy

namespace CompanionsAux

/-- The solution `(1/(t + 1), t/(t + 1))` of the equation `x + y = 1` which belongs to the
parameter `t`. -/
def solution (t : ℚ) : ℚ × ℚ := (1 / (t + 1), t / (t + 1))

/-- The solution `(x, y)` which belongs to a parameter `t ≠ -1` determines it: `t = y / x`. -/
theorem solution_snd_div_fst {t : ℚ} (ht : t ≠ -1) : (solution t).2 / (solution t).1 = t := by
  have : t + 1 ≠ 0 := fun h => ht (by linarith)
  simp only [solution]
  field_simp

/-- The parameter of a rational cycle of exact period `3` with `supp(d) ⊆ S`, where `den(c) = d²`,
gives a solution of `x + y = 1` in `S`-units. -/
theorem solution_mem {S : Finset ℕ} {c x : ℚ} (h : Function.minimalPeriod (quadMap c) x = 3)
    {d : ℕ} (hd : c.den = d ^ 2) (hdS : supp d ⊆ S) :
    solution (x + quadMap c x) ∈
      {q : ℚ × ℚ | IsSUnit S q.1 ∧ IsSUnit S q.2 ∧ q.1 + q.2 = 1} := by
  obtain ⟨d', hd', -, h1, h2, h3⟩ := rational_sunit h rfl
  obtain rfl : d' = d := Nat.pow_left_injective two_pos.ne' (hd'.symm.trans hd)
  exact ⟨h3.mono hdS, h2.mono hdS, by rw [← h1, solution, add_comm]⟩

/-- Each of the three numbers `t`, `-(t + 1)/t`, and `-1/(t + 1)` is the parameter of a rational
point of exact period `3` for `f_c`, when `t` is the parameter of such a point. -/
theorem exists_startingPoint {c x t : ℚ} (h : Function.minimalPeriod (quadMap c) x = 3)
    (ht : t = x + quadMap c x) (i : Fin 3) :
    ∃ y : ℚ, Function.minimalPeriod (quadMap c) y = 3 ∧
      ![t, -((t + 1) / t), -(1 / (t + 1))] i = y + quadMap c y := by
  obtain ⟨h1, h2⟩ := minimalPeriod_apply_eq_three h
  obtain ⟨h3, h4⟩ := parameters_of_cycle h ht
  fin_cases i
  · exact ⟨x, h, ht⟩
  · exact ⟨quadMap c x, h1, h3.symm⟩
  · refine ⟨quadMap c (quadMap c x), h2, ?_⟩
    rw [(minimalPeriod_eq_three_iff.1 h).1]
    exact h4.symm

/-- A family of three distinct elements is injective. -/
theorem injective_of_ne {α : Type*} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

end CompanionsAux

/-- **Proposition 2.3**. Let `S` be a finite set of primes. There are at most `7^(2 #S + 3)`
parameters `c ∈ ℚ` for which `f_c` has a rational cycle of exact period `3` and `supp(d) ⊆ S`, where
`den(c) = d²`. The hypothesis `hE` is Evertse's theorem. -/
theorem evertse_count (hE : EvertseTheorem) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    {c : ℚ | (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) ∧
      ∃ d : ℕ, c.den = d ^ 2 ∧ supp d ⊆ S}.encard ≤ 7 ^ (2 * S.card + 3) := by
  set A := {c : ℚ | (∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3) ∧
    ∃ d : ℕ, c.den = d ^ 2 ∧ supp d ⊆ S}
  have hx : ∀ c ∈ A, ∃ x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 := fun c hc => hc.1
  choose! x hx using hx
  -- `τ c` is the parameter of one starting point of a cycle for `c`, and the numbers `P (c, i)`
  -- for `i < 3` are the parameters of its three starting points
  let τ : ℚ → ℚ := fun c => x c + quadMap c (x c)
  let P : ℚ × Fin 3 → ℚ := fun q =>
    ![τ q.1, -((τ q.1 + 1) / τ q.1), -(1 / (τ q.1 + 1))] q.2
  have hP : ∀ q ∈ A ×ˢ (Set.univ : Set (Fin 3)), ∃ y : ℚ,
      Function.minimalPeriod (quadMap q.1) y = 3 ∧ P q = y + quadMap q.1 y := fun q hq =>
    CompanionsAux.exists_startingPoint (hx q.1 hq.1) rfl q.2
  have hmaps : Set.MapsTo (fun q => CompanionsAux.solution (P q)) (A ×ˢ (Set.univ : Set (Fin 3)))
      {q : ℚ × ℚ | IsSUnit S q.1 ∧ IsSUnit S q.2 ∧ q.1 + q.2 = 1} := by
    intro q hq
    obtain ⟨y, hy, hPy⟩ := hP q hq
    obtain ⟨-, d, hd, hdS⟩ := hq.1
    simp only [hPy]
    exact CompanionsAux.solution_mem hy hd hdS
  have hinj : Set.InjOn (fun q => CompanionsAux.solution (P q))
      (A ×ˢ (Set.univ : Set (Fin 3))) := by
    rintro ⟨c, i⟩ hq ⟨c', j⟩ hq' h
    obtain ⟨y, hy, hPy⟩ := hP _ hq
    obtain ⟨y', hy', hPy'⟩ := hP _ hq'
    obtain ⟨-, h1, hc, -⟩ := classification_parameter hy hPy
    obtain ⟨-, h1', hc', -⟩ := classification_parameter hy' hPy'
    have hPP : P (c, i) = P (c', j) := by
      rw [← CompanionsAux.solution_snd_div_fst h1, ← CompanionsAux.solution_snd_div_fst h1']
      exact congrArg (fun q : ℚ × ℚ => q.2 / q.1) h
    obtain rfl : c = c' := by
      have : c = paramC (P (c, i)) := hc
      rw [this, hPP]
      exact hc'.symm
    obtain ⟨h0, h1, -⟩ := classification_parameter (hx c hq.1) (rfl : τ c = _)
    obtain ⟨h2, h3, h4⟩ := parameters_distinct h0 h1
    exact congrArg (Prod.mk c) (CompanionsAux.injective_of_ne h2 h3 h4 hPP)
  have h := (Set.encard_le_encard_of_injOn hmaps hinj).trans (sUnit_equation_count hE S hS)
  rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    mul_comm] at h
  exact (ENat.mul_le_mul_left_iff (by norm_num) (by exact ENat.natCast_ne_top 3)).1 h

/-- The step in the proof of Proposition 2.4 from positive integers to integers of any sign: the
inequality of Stewart and Yu gives a constant `C₀ > 0` such that
`max {|a|, |b|, |a + b|} < exp(C₀ rad(ab(a + b))^(1/3) (log rad(ab(a + b)))³)` for all coprime
integers `a` and `b` with `ab(a + b) ≠ 0`. -/
theorem stewartYu_integers (hSY : StewartYuTheorem) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℤ, IsCoprime a b → a * b * (a + b) ≠ 0 →
      (max |a| (max |b| |a + b|) : ℝ) <
        Real.exp (C₀ * (rad (a * b * (a + b)) : ℝ) ^ (1 / 3 : ℝ) *
          Real.log (rad (a * b * (a + b))) ^ 3) := by
  obtain ⟨C, hC, h⟩ := hSY
  refine ⟨C, hC, fun a b hab h0 => ?_⟩
  have key : ∀ x y z : ℕ, x + y = z → x.Coprime y → x * y * z = (a * b * (a + b)).natAbs →
      (max |a| (max |b| |a + b|) : ℝ) ≤ z →
      (max |a| (max |b| |a + b|) : ℝ) <
        Real.exp (C * (rad (a * b * (a + b)) : ℝ) ^ (1 / 3 : ℝ) *
          Real.log (rad (a * b * (a + b))) ^ 3) := by
    intro x y z hxy hc hprod hz
    have h1 : x * y * z ≠ 0 := by rwa [hprod, Int.natAbs_ne_zero]
    have h2 : x * y ≠ 0 := left_ne_zero_of_mul h1
    have h3 := h x y z (Nat.pos_of_ne_zero (left_ne_zero_of_mul h2))
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul h2))
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul h1)) hxy (by rw [hc, Nat.gcd_one_left])
    rw [hprod, ← Nat.cast_prod] at h3
    exact hz.trans_lt h3
  have hc : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hab
  have hmax : ∀ z : ℕ, a.natAbs ≤ z → b.natAbs ≤ z → (a + b).natAbs ≤ z →
      (max |a| (max |b| |a + b|) : ℝ) ≤ z := by
    intro z h1 h2 h3
    refine max_le ?_ (max_le ?_ ?_)
    · rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h1
    · rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h2
    · rw [← Int.cast_add, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h3
  have hprod : (a * b * (a + b)).natAbs = a.natAbs * b.natAbs * (a + b).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
  have hcases : a.natAbs + b.natAbs = (a + b).natAbs ∨ a.natAbs + (a + b).natAbs = b.natAbs ∨
      b.natAbs + (a + b).natAbs = a.natAbs := by omega
  rcases hcases with h1 | h1 | h1
  · exact key _ _ _ h1 hc hprod.symm (hmax _ (by omega) (by omega) le_rfl)
  · refine key _ _ _ h1 ?_ (by rw [hprod]; ring) (hmax _ (by omega) le_rfl (by omega))
    rwa [← h1, Nat.coprime_self_add_right] at hc
  · refine key _ _ _ h1 ?_ (by rw [hprod]; ring) (hmax _ le_rfl (by omega) (by omega))
    rwa [← h1, Nat.coprime_comm, Nat.coprime_self_add_right] at hc

/-- **Proposition 2.4**. There is an absolute constant `C₀ > 0` such that the following holds for
every `c ∈ ℚ` and every rational point `x₀` of exact period `3` for `f_c`. Let `t = x₀ + f_c(x₀)`,
let `den(c) = d²`, and let `S = supp(d)`. Then
`h(t) < C₀ (∏_{p ∈ S} p)^(1/3) (∑_{p ∈ S} log p)³`, which is (2.4). The hypothesis `hSY` is the
theorem of Stewart and Yu. -/
theorem unconditional_height (hSY : StewartYuTheorem) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ c x₀ : ℚ, Function.minimalPeriod (quadMap c) x₀ = 3 →
      ∃ d : ℕ, c.den = d ^ 2 ∧
        Height.logHeight₁ (x₀ + quadMap c x₀) <
          C₀ * (∏ p ∈ supp d, (p : ℝ)) ^ (1 / 3 : ℝ) * (∑ p ∈ supp d, Real.log p) ^ 3 := by
  obtain ⟨C₀, hC, h⟩ := stewartYu_integers hSY
  refine ⟨C₀, hC, fun c x₀ hx => ?_⟩
  obtain ⟨a, b, hb, hab, ht⟩ : ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime a b ∧ x₀ + quadMap c x₀ = a / b :=
    ⟨(x₀ + quadMap c x₀).num, (x₀ + quadMap c x₀).den, by exact_mod_cast Rat.den_nz _,
      Rat.isCoprime_num_den _, (Rat.num_div_den _).symm⟩
  obtain ⟨h0, h1, h2⟩ := coprime_pair_of_cycle hx hb hab ht
  have hd : c.den = (2 * a * b * (a + b)).natAbs ^ 2 := by
    zify
    rw [h1, sq_abs]
  refine ⟨_, hd, ?_⟩
  have h3 : rad (2 * a * b * (a + b)).natAbs = rad (a * b * (a + b)) := by
    rw [← h2, hd, Nat.cast_pow, rad_pow _ two_ne_zero]
  rw [← log_rad, ← Nat.cast_prod]
  change _ < C₀ * (rad (2 * a * b * (a + b)).natAbs : ℝ) ^ (1 / 3 : ℝ) * _
  rw [h3, ht, logHeight_div hb hab, Real.log_lt_iff_lt_exp]
  · exact (max_abs_le _ _).1.trans_lt (h a b hab h0)
  · exact lt_max_of_lt_right (abs_pos.2 (by exact_mod_cast hb))

end PeriodicPoints
