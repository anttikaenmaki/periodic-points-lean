module

public import PeriodicPoints.UVModel

/-!
# Section 5: exact period three

The relation `v = -1/(1 + u)` for a point of exact period three (Lemma 5.1), and the parametrization
of all rational cycles of exact period three by `t = x₀ + x₁` (Proposition 5.2).

Lemma 5.1 is stated over every field, as in the paper. Proposition 5.2 is a statement on rational
numbers in the paper, and its converse half is stated here over every field of characteristic `0`.
In the direct half such a field may contain a zero of `t² + t + 1`, and for this `t` the point
`x₀(t)` is fixed (`paramX₀_fixed`). Over the rational numbers there is no such `t`.
-/

@[expose] public section

namespace PeriodicPoints

section Field

variable {K : Type*} [Field K]

/-- **Lemma 5.1**. Let `K` be a field, and let `x₀ ∈ K` have exact period `3` for `f_c`. Then
`u = x₀ + x₁` and `v = x₀ + x₂` satisfy `u ≠ 0`, `u ≠ -1`, and `v = -1/(1 + u)`, which is (5.1). -/
theorem period3_uv {c x₀ u v : K} (h : Function.minimalPeriod (quadMap c) x₀ = 3)
    (hu : u = x₀ + quadMap c x₀) (hv : v = x₀ + quadMap c (quadMap c x₀)) :
    u ≠ 0 ∧ u ≠ -1 ∧ v = -(1 / (1 + u)) := by
  obtain ⟨-, h12, h02⟩ := ne_of_minimalPeriod_eq_three h
  have h3 := (minimalPeriod_eq_three_iff.1 h).1
  subst hu hv
  -- the points `x₁` and `x₂` of the cycle are `y` and `z`
  generalize hy : quadMap c x₀ = y at *
  generalize hz : quadMap c y = z at *
  rw [quadMap] at hy hz h3
  have hu : x₀ + y ≠ 0 := fun h0 => h12 (by linear_combination (x₀ - y) * h0 - hy + hz)
  -- `(x₂ - x₀) (v (1 + u) + 1) = (x₀ - x₁) + (x₁ - x₂) + (x₂ - x₀) = 0`
  have key : (x₀ + z) * (1 + (x₀ + y)) = -1 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 h02.symm) ?_
    linear_combination (1 + x₀ + y) * (h3 - hy) + hy - hz
  have hu1 : 1 + (x₀ + y) ≠ 0 := by
    intro h0
    simp [h0] at key
  refine ⟨hu, fun h0 => hu1 (by rw [h0, add_neg_cancel]), ?_⟩
  rw [← neg_div, eq_div_iff hu1, key]

/-! ## The parametrization -/

/-- The parameter `c(t)` of (5.2). -/
def paramC (t : K) : K :=
  -((t ^ 6 + 2 * t ^ 5 + 4 * t ^ 4 + 8 * t ^ 3 + 9 * t ^ 2 + 4 * t + 1) /
    (4 * t ^ 2 * (t + 1) ^ 2))

/-- The point `x₀(t)` of (5.3). -/
def paramX₀ (t : K) : K := (t ^ 3 + 2 * t ^ 2 + t + 1) / (2 * t * (t + 1))

/-- The point `x₁(t)` of (5.4). -/
def paramX₁ (t : K) : K := (t ^ 3 - t - 1) / (2 * t * (t + 1))

/-- The point `x₂(t)` of (5.5). -/
def paramX₂ (t : K) : K := -((t ^ 3 + 2 * t ^ 2 + 3 * t + 1) / (2 * t * (t + 1)))

/-- The map `f_{c(t)}` permutes the points `x₀(t)`, `x₁(t)`, and `x₂(t)` cyclically. -/
theorem param_cycle [CharZero K] {t : K} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    quadMap (paramC t) (paramX₀ t) = paramX₁ t ∧ quadMap (paramC t) (paramX₁ t) = paramX₂ t ∧
      quadMap (paramC t) (paramX₂ t) = paramX₀ t := by
  have h2 : t + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [quadMap, paramC, paramX₀, paramX₁, paramX₂] <;> field_simp <;>
    ring

/-- The parameter is the sum of the first two points: `x₀(t) + x₁(t) = t`. -/
theorem paramX₀_add_paramX₁ [CharZero K] {t : K} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    paramX₀ t + paramX₁ t = t := by
  have h2 : t + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  rw [paramX₀, paramX₁]
  field_simp
  ring

/-- The first step in the proof of Proposition 5.2: the pair `(u₀, v₀)` which (4.1) attaches to
`c(t)` and `x₀(t)` is `(t, -1/(1 + t))`. -/
theorem param_uv [CharZero K] {t : K} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    uSeq (paramC t) (paramX₀ t) 0 = t ∧ vSeq (paramC t) (paramX₀ t) 0 = -(1 / (1 + t)) := by
  obtain ⟨h01, h12, -⟩ := param_cycle h0 h1
  have h2 : t + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  constructor
  · rw [uSeq_zero, h01, paramX₀_add_paramX₁ h0 h1]
  · rw [vSeq_zero, h01, h12, paramX₀, paramX₂, add_comm 1 t]
    field_simp
    ring

/-- Over a field of characteristic `0`, the point `x₀(t)` has exact period `3` for `f_{c(t)}` unless
`t² + t + 1 = 0`. This proof does not pass through `G`, as the one of Proposition 5.2 in the paper
does: the map permutes the three points, `3` is a prime, and `x₀(t) ≠ x₁(t)`. -/
theorem param_minimalPeriod [CharZero K] {t : K} (h0 : t ≠ 0) (h1 : t ≠ -1)
    (ht : t ^ 2 + t + 1 ≠ 0) : Function.minimalPeriod (quadMap (paramC t)) (paramX₀ t) = 3 := by
  obtain ⟨h01, h12, h20⟩ := param_cycle h0 h1
  have h2 : 2 * t * (t + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h0) fun h => h1 (eq_neg_of_add_eq_zero_left h)
  refine minimalPeriod_eq_three_iff.2 ⟨by rw [h01, h12, h20], fun h => ht ?_⟩
  -- the numerators of `x₀(t)` and `x₁(t)` differ by `2 (t² + t + 1)`
  rw [h01, paramX₁, paramX₀, div_left_inj₀ h2] at h
  refine (mul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := K))
  linear_combination -h

/-- When `t² + t + 1 = 0`, the point `x₀(t)` is a fixed point of `f_{c(t)}`, so the condition of
`param_minimalPeriod` cannot be left out. -/
theorem paramX₀_fixed [CharZero K] {t : K} (ht : t ^ 2 + t + 1 = 0) :
    quadMap (paramC t) (paramX₀ t) = paramX₀ t := by
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have h1 : t ≠ -1 := by
    rintro rfl
    simp at ht
  rw [(param_cycle h0 h1).1, paramX₁, paramX₀]
  congr 1
  linear_combination -2 * ht

/-- The polynomial `t² + t + 1` has no rational zero. -/
theorem sq_add_add_one_ne_zero (t : ℚ) : t ^ 2 + t + 1 ≠ 0 := by
  nlinarith [sq_nonneg (2 * t + 1)]

/-- **Proposition 5.2**, the converse half, with the parameter written out. If `x₀` has exact period
`3` for `f_c`, then `t = x₀ + f_c(x₀)` is neither `0` nor `-1`, and `c`, `x₀`, `x₁`, and `x₂` are
given by (5.2), (5.3), (5.4), and (5.5). -/
theorem classification_parameter [CharZero K] {c x₀ t : K}
    (h : Function.minimalPeriod (quadMap c) x₀ = 3) (ht : t = x₀ + quadMap c x₀) :
    t ≠ 0 ∧ t ≠ -1 ∧ c = paramC t ∧ x₀ = paramX₀ t ∧ quadMap c x₀ = paramX₁ t ∧
      quadMap c (quadMap c x₀) = paramX₂ t := by
  obtain ⟨h0, h1, hv⟩ := period3_uv h ht rfl
  obtain ⟨hx, -, hc⟩ := dictionary_formulas (ht.trans (uSeq_zero c x₀).symm)
    (hv.symm.trans (vSeq_zero c x₀).symm) h0
  have h2 : t + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  have hx' : x₀ = paramX₀ t := by
    rw [hx, paramX₀, add_comm 1 t]
    field_simp
    ring
  have hc' : c = paramC t := by
    rw [hc, paramC, add_comm 1 t]
    field_simp
    ring
  obtain ⟨h01, h12, -⟩ := param_cycle h0 h1
  rw [← hc', ← hx'] at h01
  rw [← hc', ← h01] at h12
  exact ⟨h0, h1, hc', hx', h01, h12⟩

/-- **Proposition 5.2**, the converse half. If `x₀` has exact period `3` for `f_c`, then
`(c, x₀) = (c(t), x₀(t))` for a unique `t` other than `0` and `-1`. -/
theorem classification_converse [CharZero K] {c x₀ : K}
    (h : Function.minimalPeriod (quadMap c) x₀ = 3) :
    ∃! t : K, (t ≠ 0 ∧ t ≠ -1) ∧ c = paramC t ∧ x₀ = paramX₀ t := by
  obtain ⟨h0, h1, hc, hx, -⟩ := classification_parameter h rfl
  refine ⟨x₀ + quadMap c x₀, ⟨⟨h0, h1⟩, hc, hx⟩, ?_⟩
  rintro t ⟨⟨ht0, ht1⟩, hct, hxt⟩
  rw [hct, hxt, (param_cycle ht0 ht1).1, paramX₀_add_paramX₁ ht0 ht1]

/-! ## The iteration of `G` on the curve `v = -1/(1 + u)` -/

/-- The polynomial identity (6.1), which the proof of Proposition 5.2 expands before (5.6). -/
theorem G_numerators (u v : K) :
    (-u + v + u * v) * (1 + v - u) =
      u ^ 2 - u + v - u ^ 2 * v - u * v + u * v ^ 2 + v ^ 2 := by
  ring

/-- The factorization (5.6): the coordinates `(U', V') = G(U, V)` satisfy `V' = U' (1 + V - U)`. It
follows from the identity (6.1). -/
theorem G_snd (p : K × K) : (G p).2 = (G p).1 * (1 + p.2 - p.1) := by
  simp only [G, div_mul_eq_mul_div, G_numerators]

namespace PeriodThreeAux

/-- One step of `G` on the curve `v = -1/(1 + u)`: for `u` other than `0` and `-1`, the image of
`(u, -1/(1 + u))` is `(-(u + 1)/u, u)`. -/
theorem G_curve {u : K} (h0 : u ≠ 0) (h1 : u ≠ -1) :
    G (u, -(1 / (1 + u))) = (-((u + 1) / u), u) := by
  have h2 : 1 + u ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_right h)
  have hfst : (G (u, -(1 / (1 + u)))).1 = -((u + 1) / u) := by
    simp only [G]
    field_simp
    ring
  refine Prod.ext hfst ?_
  rw [G_snd, hfst]
  field_simp
  ring

end PeriodThreeAux

/-- The iterates (5.7) and (5.8): for `u` other than `0` and `-1`, the map `G` sends
`(u, -1/(1 + u))` to `(-(u + 1)/u, u)`, then to `(-1/(u + 1), -(u + 1)/u)`, and then back to
`(u, -1/(1 + u))`. The three first coordinates are not zero, and the first two images lie on the
curve `v = -1/(1 + u)` again. -/
theorem G_iterates {u : K} (h0 : u ≠ 0) (h1 : u ≠ -1) :
    G (u, -(1 / (1 + u))) = (-((u + 1) / u), u) ∧
      G^[2] (u, -(1 / (1 + u))) = (-(1 / (u + 1)), -((u + 1) / u)) ∧
      G^[3] (u, -(1 / (1 + u))) = (u, -(1 / (1 + u))) ∧
      (-((u + 1) / u) ≠ 0 ∧ -(1 / (u + 1)) ≠ 0) ∧
      u = -(1 / (1 + -((u + 1) / u))) ∧ -((u + 1) / u) = -(1 / (1 + -(1 / (u + 1)))) := by
  have h2 : u + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  -- the first coordinates `u₁ = -(u + 1)/u` and `u₂ = -1/(u + 1)`
  have hu1 : -((u + 1) / u) ≠ 0 := neg_ne_zero.2 (div_ne_zero h2 h0)
  have hu2 : -(1 / (u + 1)) ≠ 0 := neg_ne_zero.2 (one_div_ne_zero h2)
  have e1 : 1 + -((u + 1) / u) = -(1 / u) := by
    field_simp
    ring
  have e2 : 1 + -(1 / (u + 1)) = u / (u + 1) := by
    field_simp
    ring
  -- the first two images lie on the curve again
  have hv1 : u = -(1 / (1 + -((u + 1) / u))) := by
    rw [e1, one_div_neg_eq_neg_one_div, neg_neg, one_div_one_div]
  have hv2 : -((u + 1) / u) = -(1 / (1 + -(1 / (u + 1)))) := by
    rw [e2, one_div_div]
  have hu1' : -((u + 1) / u) ≠ -1 := fun h => by
    rw [h, add_neg_cancel] at e1
    exact neg_ne_zero.2 (one_div_ne_zero h0) e1.symm
  have hu2' : -(1 / (u + 1)) ≠ -1 := fun h => by
    rw [h, add_neg_cancel] at e2
    exact div_ne_zero h0 h2 e2.symm
  have g1 := PeriodThreeAux.G_curve h0 h1
  have g2 : G (-((u + 1) / u), u) = (-(1 / (u + 1)), -((u + 1) / u)) := by
    have h := PeriodThreeAux.G_curve hu1 hu1'
    rw [← hv1] at h
    rw [h, add_comm _ (1 : K), e1]
    congr 1
    field_simp
  have g3 : G (-(1 / (u + 1)), -((u + 1) / u)) = (u, -(1 / (1 + u))) := by
    have h := PeriodThreeAux.G_curve hu2 hu2'
    rw [← hv2] at h
    rw [h, add_comm _ (1 : K), e2, add_comm 1 u]
    congr 1
    field_simp
  refine ⟨g1, ?_, ?_, ⟨hu1, hu2⟩, hv1, hv2⟩
  · rw [Function.iterate_succ_apply', Function.iterate_one, g1, g2]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, g1, g2,
      g3]

/-- The exact period in the proofs of Proposition 5.2 and of Lemma 6.1: a point `(u, -1/(1 + u))`
with `u` other than `0` and `-1` has exact period `3` for `G` unless `u² + u + 1 = 0`. Its third
iterate is the point itself by (5.7) and (5.8), `3` is a prime, and `G(u, v) = (u, v)` would give
`u₁ = u`, that is, `u² + u + 1 = 0`. -/
theorem G_curve_hasExactPeriodG {u : K} (h0 : u ≠ 0) (h1 : u ≠ -1) (hu : u ^ 2 + u + 1 ≠ 0) :
    HasExactPeriodG 3 (u, -(1 / (1 + u))) := by
  obtain ⟨h2, -, h4, -, -⟩ := G_iterates h0 h1
  rw [hasExactPeriodG_iff (by norm_num), minimalPeriod_eq_three_iff]
  refine ⟨h4, fun h => hu ?_⟩
  rw [h2] at h
  have h5 := congrArg Prod.fst h
  simp only at h5
  field_simp at h5
  linear_combination -h5

end Field

/-- **Proposition 5.2**, the direct half. For every rational `t` other than `0` and `-1`, the points
`x₀(t)`, `x₁(t)`, and `x₂(t)` are distinct, and they form a rational cycle of exact period `3` for
`f_{c(t)}`. -/
theorem classification {t : ℚ} (h0 : t ≠ 0) (h1 : t ≠ -1) :
    (paramX₀ t ≠ paramX₁ t ∧ paramX₁ t ≠ paramX₂ t ∧ paramX₀ t ≠ paramX₂ t) ∧
      (quadMap (paramC t) (paramX₀ t) = paramX₁ t ∧
        quadMap (paramC t) (paramX₁ t) = paramX₂ t ∧
        quadMap (paramC t) (paramX₂ t) = paramX₀ t) ∧
      Function.minimalPeriod (quadMap (paramC t)) (paramX₀ t) = 3 := by
  have hcycle := param_cycle h0 h1
  -- the pair `(u₀, v₀)` of `x₀(t)` and `c(t)` is `(t, -1/(1 + t))`, which has exact period `3` for
  -- `G`, and Theorem 4.1 carries the exact period over to `x₀(t)`
  obtain ⟨hu, hv⟩ := param_uv h0 h1
  have hper : Function.minimalPeriod (quadMap (paramC t)) (paramX₀ t) = 3 :=
    (dictionary_hasExactPeriodG (by rwa [hu]) (by norm_num : 1 ≤ 3)).2
      (by rw [hu, hv]; exact G_curve_hasExactPeriodG h0 h1 (sq_add_add_one_ne_zero t))
  have hne := ne_of_minimalPeriod_eq_three hper
  rw [hcycle.1, hcycle.2.1] at hne
  exact ⟨hne, hcycle, hper⟩

end PeriodicPoints
