module

public import PeriodicPoints.PeriodThree

/-!
# Section 6: the locus of exact period three and the ghost curve

Lemma 6.1 describes the rational points of exact period three for the map `G` without a reference to
`f_c`: they are the points of the curve `v = -1/(1 + u)` with `u ≠ 0`. Where `u ≠ 0`, the equation
`u₀ u₁ u₂ = 1`, which every such point satisfies, defines this curve together with a second one, the
*ghost curve* `ghostPoly u v = 0`. The ghost curve carries no rational point of exact period three
(`ghost_no_period3`), and the two curves have no rational point in common (`ghost_disjoint`).
-/

@[expose] public section

namespace PeriodicPoints

section Field

variable {K : Type*} [Field K]

/-- The polynomial `u²v - u² - uv² + uv + u - v²`, whose zeros are the ghost curve (6.5). -/
def ghostPoly (u v : K) : K := u ^ 2 * v - u ^ 2 - u * v ^ 2 + u * v + u - v ^ 2

/-- The recursion (6.2): `v_{n+1} - u_{n+1} = u_{n+1} (v_n - u_n)` along the orbits of `G`. -/
theorem G_snd_sub_fst (p : K × K) : (G p).2 - (G p).1 = (G p).1 * (p.2 - p.1) := by
  rw [G_snd]
  ring

/-- The product formula (6.3): `v_n - u_n = (u₁ ⋯ u_n) (v - u)` along the orbit of `(u, v)`. -/
theorem G_iterate_snd_sub_fst (p : K × K) (n : ℕ) :
    (G^[n] p).2 - (G^[n] p).1 =
      (∏ j ∈ Finset.range n, (G^[j + 1] p).1) * (p.2 - p.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Function.iterate_succ_apply', G_snd_sub_fst, ih]
    ring

/-- The line `v = u` is fixed by `G`. -/
theorem G_diag (u : K) : G (u, u) = (u, u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [G]
  · refine Prod.ext ?_ ?_ <;> simp only [G] <;> field_simp <;> ring

/-- Away from the fixed line `v = u`, the equation `u₀ u₁ u₂ = 1` is necessary for
`G³(u, v) = (u, v)`. -/
theorem prod_eq_one_of_iterate {u v : K} (h : G^[3] (u, v) = (u, v)) (hne : v ≠ u) :
    u * (G (u, v)).1 * (G^[2] (u, v)).1 = 1 := by
  have h1 := G_iterate_snd_sub_fst (u, v) 3
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, h] at h1
  simp only [zero_add, Function.iterate_one, Nat.reduceAdd] at h1
  have h2 : (u * (G (u, v)).1 * (G^[2] (u, v)).1 - 1) * (v - u) = 0 := by
    linear_combination -h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne))

/-- The factorization (6.4): `u₀ u₁ u₂ - 1 = -(uv + v + 1)(u²v - u² - uv² + uv + u - v²)/u`. -/
theorem ghost_factorization {u : K} (hu : u ≠ 0) (v : K) :
    u * (G (u, v)).1 * (G^[2] (u, v)).1 - 1 = -((u * v + v + 1) * ghostPoly u v / u) := by
  have h1 : (G (u, v)).1 = (-u + v + u * v) / u := rfl
  have h2 : (G (u, v)).2 = (G (u, v)).1 * (1 + v - u) := G_snd (u, v)
  -- `u₁ u₂ = u₁ (v - u + v₁)` also holds when `u₁ = 0`, where both sides are `0`
  have h3 : (G (u, v)).1 * (G^[2] (u, v)).1 =
      (G (u, v)).1 * (v - u + (G (u, v)).1 * (1 + v - u)) := by
    rcases eq_or_ne (G (u, v)).1 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · have h4 : (G^[2] (u, v)).1 =
        (-(G (u, v)).1 + (G (u, v)).2 + (G (u, v)).1 * (G (u, v)).2) / (G (u, v)).1 := rfl
      rw [h4, h2]
      field_simp
      ring
  rw [mul_assoc, h3, h1, ghostPoly]
  field_simp
  ring

/-- The equation `uv + v + 1 = 0` is `v = -1/(1 + u)`, where `u ≠ -1`. -/
theorem curve_iff (u v : K) : u * v + v + 1 = 0 ↔ u ≠ -1 ∧ v = -(1 / (1 + u)) := by
  constructor
  · intro h
    have hu : u ≠ -1 := by
      rintro rfl
      simp at h
    have hu' : 1 + u ≠ 0 := fun h' => hu (by linear_combination h')
    refine ⟨hu, ?_⟩
    field_simp
    linear_combination h
  · rintro ⟨hu, rfl⟩
    have hu' : 1 + u ≠ 0 := fun h' => hu (by linear_combination h')
    field_simp
    ring

/-- Where `u ≠ 0`, the locus `u₀ u₁ u₂ = 1` is the union of the curve `v = -1/(1 + u)` and the ghost
curve. -/
theorem prod_eq_one_iff {u : K} (hu : u ≠ 0) (v : K) :
    u * (G (u, v)).1 * (G^[2] (u, v)).1 = 1 ↔ u * v + v + 1 = 0 ∨ ghostPoly u v = 0 := by
  rw [← sub_eq_zero, ghost_factorization hu, neg_eq_zero, div_eq_zero_iff, or_iff_left hu,
    mul_eq_zero]

/-- On the curve `v = -1/(1 + u)` the ghost polynomial is `-(u + 1)(u³ + u² + 1)` after the
denominators are cleared. -/
theorem ghostPoly_on_curve {u : K} (hu : u ≠ -1) :
    (1 + u) ^ 2 * ghostPoly u (-(1 / (1 + u))) = -((u + 1) * (u ^ 3 + u ^ 2 + 1)) := by
  have hu' : 1 + u ≠ 0 := fun h' => hu (by linear_combination h')
  rw [ghostPoly]
  field_simp
  ring

end Field

/-- **Lemma 6.1**. A rational point `(u, v)` has exact period `3` for `G` if and only if `u` is
neither `0` nor `-1` and `v = -1/(1 + u)`. -/
theorem period3_uv_direct (u v : ℚ) :
    HasExactPeriodG 3 (u, v) ↔ (u ≠ 0 ∧ u ≠ -1) ∧ v = -(1 / (1 + u)) := by
  constructor
  · -- the orbit of `(u, v)` comes from a point of exact period `3` for a map `f_c`
    intro h
    have hu : u ≠ 0 := h.1 0 (by norm_num)
    obtain ⟨h1, h2, -⟩ := dictionary_inverse hu (rfl : _ = (u ^ 2 + u - v) / (2 * u))
      (rfl : _ = (-u ^ 4 + u ^ 2 * (2 * v - 3) - v ^ 2 + 4 * u * v) / (4 * u ^ 2))
    have h3 := (dictionary_hasExactPeriodG (by rwa [h1]) (by norm_num : 1 ≤ 3)).2
      (by rwa [h1, h2])
    obtain ⟨h4, h5, h6⟩ := period3_uv h3 (h1.symm.trans (uSeq_zero _ _))
      (h2.symm.trans (vSeq_zero _ _))
    exact ⟨⟨h4, h5⟩, h6⟩
  · -- the third iterate is `(u, v)`, and `G (u, v) = (u, v)` would imply `u² + u + 1 = 0`
    rintro ⟨⟨h0, h1⟩, rfl⟩
    exact G_curve_hasExactPeriodG h0 h1 (sq_add_add_one_ne_zero u)

namespace GhostCurveAux

/-- The cubic `u³ + u² + 1` has no rational zero. -/
theorem cube_ne_zero (u : ℚ) : u ^ 3 + u ^ 2 + 1 ≠ 0 := by
  intro h
  -- for `u = a / b` in lowest terms, `a³ + a²b + b³ = 0` is possible only if `a` and `b` are even
  have h1 : u.num ^ 3 + u.num ^ 2 * u.den + (u.den : ℤ) ^ 3 = 0 := by
    have h2 : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
    have h3 : (u.num : ℚ) ^ 3 + u.num ^ 2 * u.den + (u.den : ℚ) ^ 3 = 0 := by
      rw [h2]
      linear_combination (u.den : ℚ) ^ 3 * h
    exact_mod_cast h3
  have h2 : ∀ a b : ZMod 2, a ^ 3 + a ^ 2 * b + b ^ 3 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨h3, h4⟩ := h2 u.num u.den (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) h1)
  have h5 := Nat.dvd_gcd (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h3))
    ((ZMod.natCast_eq_zero_iff _ 2).1 h4)
  rw [u.reduced] at h5
  omega

/-- No rational point satisfies both `uv + v + 1 = 0` and the equation of the ghost curve. -/
theorem ghostPoly_ne_zero {u v : ℚ} (h : u * v + v + 1 = 0) : ghostPoly u v ≠ 0 := by
  intro h1
  obtain ⟨hu, rfl⟩ := (curve_iff u v).1 h
  have h2 := ghostPoly_on_curve hu
  rw [h1, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero] at h2
  exact h2.elim (fun h => hu (by linear_combination h)) (cube_ne_zero u)

end GhostCurveAux

/-- The ghost curve carries no rational point of exact period `3`. -/
theorem ghost_no_period3 {u v : ℚ} (h : ghostPoly u v = 0) : ¬ HasExactPeriodG 3 (u, v) := by
  intro h1
  obtain ⟨⟨-, h2⟩, h3⟩ := (period3_uv_direct u v).1 h1
  exact GhostCurveAux.ghostPoly_ne_zero ((curve_iff u v).2 ⟨h2, h3⟩) h

/-- The cubic `u³ + u² + 1` has no rational zero. -/
theorem cube_add_sq_add_one_ne_zero (u : ℚ) : u ^ 3 + u ^ 2 + 1 ≠ 0 := by
  exact GhostCurveAux.cube_ne_zero u

/-- The curve `v = -1/(1 + u)` and the ghost curve have no rational point in common. -/
theorem ghost_disjoint (u v : ℚ) : ¬ (u * v + v + 1 = 0 ∧ ghostPoly u v = 0) := by
  exact fun h => GhostCurveAux.ghostPoly_ne_zero h.1 h.2

/-! ## The numbers after Lemma 6.1 -/

namespace GhostCurveAux

/-- The cubic `u³ + u² + 1` has a real zero between `-1.465571231877` and `-1.465571231876`. -/
theorem exists_real_zero : ∃ r : ℝ, r ^ 3 + r ^ 2 + 1 = 0 ∧
    -1.465571231877 < r ∧ r < -1.465571231876 := by
  have h1 : ContinuousOn (fun x : ℝ => x ^ 3 + x ^ 2 + 1)
      (Set.Icc (-1.465571231877) (-1.465571231876)) := by fun_prop
  obtain ⟨r, ⟨h2, h3⟩, h4⟩ := intermediate_value_Ioo (by norm_num) h1
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  exact ⟨r, h4, h2, h3⟩

/-- A real zero `r < -1` of the cubic `u³ + u² + 1` is its only real zero. -/
theorem eq_of_real_zero {r x : ℝ} (hr : r ^ 3 + r ^ 2 + 1 = 0) (hr1 : r < -1)
    (hx : x ^ 3 + x ^ 2 + 1 = 0) : x = r := by
  have h1 : (x - r) * (x ^ 2 + (1 + r) * x + r * (1 + r)) = 0 := by linear_combination hx - hr
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (ne_of_gt ?_))
  nlinarith [sq_nonneg (2 * x + (1 + r)), mul_pos (show 0 < -1 - r by linarith)
    (show 0 < 1 - 3 * r by linarith)]

end GhostCurveAux

/-- The text after Lemma 6.1: on the real plane the curve `v = -1/(1 + u)` and the ghost curve meet
in exactly one point, and its coordinates are `u ≈ -1.465571232` and `v ≈ 2.147899036`, both to the
last digit given. -/
theorem ghost_intersection_real :
    ∃ u v : ℝ, {p : ℝ × ℝ | p.1 * p.2 + p.2 + 1 = 0 ∧ ghostPoly p.1 p.2 = 0} = {(u, v)} ∧
      |u + 1.465571232| < 5 / 10 ^ 10 ∧ |v - 2.147899036| < 5 / 10 ^ 10 := by
  obtain ⟨r, hr, h1, h2⟩ := GhostCurveAux.exists_real_zero
  refine ⟨r, r ^ 2, ?_, ?_, ?_⟩
  · ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨hu, hv⟩ := (curve_iff u v).1 h3
      have h5 := ghostPoly_on_curve hu
      rw [← hv, h4, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero] at h5
      have h6 := GhostCurveAux.eq_of_real_zero hr (by linarith)
        (h5.resolve_left fun h => hu (by linear_combination h))
      subst h6
      refine ⟨rfl, ?_⟩
      have h7 : (v - u ^ 2) * (u + 1) = 0 := by linear_combination h3 - hr
      exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right (by linarith))
    · rintro ⟨rfl, rfl⟩
      refine ⟨by linear_combination hr, ?_⟩
      rw [ghostPoly]
      linear_combination (u - u ^ 2) * hr
  · rw [abs_lt]
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · rw [abs_lt]
    constructor <;> norm_num at h1 h2 ⊢ <;> nlinarith

/-- The text after Lemma 6.1: the cubic `u³ + u² + 1` has one real zero `r ≈ -1.465571232`, and its
other two zeros are the complex conjugate pair `z ≈ 0.2327856159 ± 0.7925519925 i`, all to the last
digit given. -/
theorem cube_zeros :
    ∃ (r : ℝ) (z : ℂ),
      (∀ w : ℂ, w ^ 3 + w ^ 2 + 1 = 0 ↔ w = r ∨ w = z ∨ w = (starRingEnd ℂ) z) ∧
      |r + 1.465571232| < 5 / 10 ^ 10 ∧
      |z.re - 0.2327856159| < 5 / 10 ^ 11 ∧ |z.im - 0.7925519925| < 5 / 10 ^ 11 := by
  obtain ⟨r, hr, h1, h2⟩ := GhostCurveAux.exists_real_zero
  norm_num at h1 h2
  have hD : 0 ≤ 3 * r ^ 2 + 2 * r - 1 := by nlinarith
  refine ⟨r, ⟨(-1 - r) / 2, √(3 * r ^ 2 + 2 * r - 1) / 2⟩, fun w => ?_, ?_, ?_, ?_⟩
  · -- the cubic is `(w - r) (w² + (1 + r) w + r (1 + r))`, and `z` is a zero of the second factor
    set z : ℂ := ⟨(-1 - r) / 2, √(3 * r ^ 2 + 2 * r - 1) / 2⟩ with hz
    have h3 : z + (starRingEnd ℂ) z = -(1 + r) := by
      rw [Complex.add_conj, hz]
      push_cast
      ring
    have h4 : z * (starRingEnd ℂ) z = r * (1 + r) := by
      have h5 : z.re * z.re + z.im * z.im = r * (1 + r) := by
        simp only [hz]
        linear_combination Real.mul_self_sqrt hD / 4
      rw [Complex.mul_conj, Complex.normSq_apply, h5]
      push_cast
      ring
    have h5 : (r : ℂ) ^ 3 + (r : ℂ) ^ 2 + 1 = 0 := by exact_mod_cast hr
    have h6 : w ^ 3 + w ^ 2 + 1 = (w - r) * ((w - z) * (w - (starRingEnd ℂ) z)) := by
      linear_combination h5 + (w - r) * w * h3 - (w - r) * h4
    rw [h6, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [abs_lt]
    constructor <;> norm_num <;> linarith
  · rw [abs_lt]
    constructor <;> norm_num <;> linarith
  · have h3 : (1.58510398492 : ℝ) < √(3 * r ^ 2 + 2 * r - 1) :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num; nlinarith)
    have h4 : √(3 * r ^ 2 + 2 * r - 1) < (1.58510398508 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num; nlinarith)
    norm_num at h3 h4
    rw [abs_lt]
    constructor <;> norm_num <;> linarith

end PeriodicPoints
