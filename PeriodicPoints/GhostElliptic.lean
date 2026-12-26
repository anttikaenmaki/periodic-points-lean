module

public import PeriodicPoints.GhostCurve

/-!
# Proposition 6.2: the projective closure of the ghost curve is an elliptic curve

The homogenization of the ghost polynomial, the projective closure of the ghost curve with its three
points at infinity, its nonsingularity and irreducibility, the tangent at `(1, 0)`, and the
projective linear change of coordinates which carries the closure onto the Weierstrass curve
`Y² = X³ + 13X² + 48X + 64`. The statements on the real locus are in `GhostReal.lean`.

The paper states the proposition over the rational numbers and proves over an algebraic closure
that the curve is nonsingular and irreducible. Here `K` is any field, of characteristic `0` where
this is needed, so both cases are covered. A point of the projective plane is written `[u : v : w]` in the comments.
-/

@[expose] public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PeriodicPoints

variable (K : Type*) [Field K]

/-! ## The projective closure -/

/-- The homogenization `F(u, v, w) = u²v - u²w - uv² + uvw + uw² - v²w` of the ghost polynomial. -/
noncomputable def ghostCubic : MvPolynomial (Fin 3) K :=
  X 0 ^ 2 * X 1 - X 0 ^ 2 * X 2 - X 0 * X 1 ^ 2 + X 0 * X 1 * X 2 + X 0 * X 2 ^ 2 -
    X 1 ^ 2 * X 2

theorem eval_ghostCubic (P : Fin 3 → K) :
    eval P (ghostCubic K) = P 0 ^ 2 * P 1 - P 0 ^ 2 * P 2 - P 0 * P 1 ^ 2 + P 0 * P 1 * P 2 +
      P 0 * P 2 ^ 2 - P 1 ^ 2 * P 2 := by
  simp [ghostCubic]

/-- The homogenization takes the values of the ghost polynomial on the plane `w = 1`. -/
theorem eval_ghostCubic_one (u v : K) : eval ![u, v, 1] (ghostCubic K) = ghostPoly u v := by
  simp [eval_ghostCubic, ghostPoly]

theorem ghostCubic_isHomogeneous : (ghostCubic K).IsHomogeneous 3 := by
  have h : ∀ i j k : Fin 3, (X i * X j * X k : MvPolynomial (Fin 3) K).IsHomogeneous 3 :=
    fun i j k => ((isHomogeneous_X K i).mul (isHomogeneous_X K j)).mul (isHomogeneous_X K k)
  have h1 : ghostCubic K = X 0 * X 0 * X 1 - X 0 * X 0 * X 2 - X 0 * X 1 * X 1 +
      X 0 * X 1 * X 2 + X 0 * X 2 * X 2 - X 1 * X 1 * X 2 := by
    rw [ghostCubic]
    ring
  rw [h1]
  exact (((((h 0 0 1).sub (h 0 0 2)).sub (h 0 1 1)).add (h 0 1 2)).add (h 0 2 2)).sub (h 1 1 2)

/-- The projective closure of the ghost curve over the field `K`: the points of the projective plane
at which the homogenization vanishes. By `mk_mem_ghostLocus` the representative of the point does
not matter. -/
def ghostLocus : Set (ℙ K (Fin 3 → K)) := {P | eval P.rep (ghostCubic K) = 0}

theorem mk_mem_ghostLocus {P : Fin 3 → K} (hP : P ≠ 0) :
    Projectivization.mk K P hP ∈ ghostLocus K ↔ eval P (ghostCubic K) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K P hP
  rw [ghostLocus, Set.mem_ofPred_eq, ← ha, Units.smul_def, (ghostCubic_isHomogeneous K).eval_smul,
    mul_eq_zero, or_iff_right (pow_ne_zero 3 a.ne_zero)]

/-- The point `[u : v : 1]` of the projective plane, for a point `(u, v)` of the affine plane. -/
def affinePoint (p : K × K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![p.1, p.2, 1] fun h => one_ne_zero (congrFun h 2)

/-- The point `[1 : 0 : 0]` at infinity. -/
def infinityU : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 0, 0] fun h => one_ne_zero (congrFun h 0)

/-- The point `[0 : 1 : 0]` at infinity. -/
def infinityV : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, 0] fun h => one_ne_zero (congrFun h 1)

/-- The point `[1 : 1 : 0]` at infinity. -/
def infinityUV : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 1, 0] fun h => one_ne_zero (congrFun h 0)

/-- **Proposition 6.2**, the points at infinity: the projective closure consists of the points of
the affine ghost curve and the three points `[1 : 0 : 0]`, `[0 : 1 : 0]`, and `[1 : 1 : 0]`. -/
theorem ghostLocus_eq :
    ghostLocus K = affinePoint K '' {p | ghostPoly p.1 p.2 = 0} ∪
      {infinityU K, infinityV K, infinityUV K} := by
  ext p
  constructor
  · induction p with
    | h P hP =>
      intro h
      by_cases h2 : P 2 = 0
      · -- a point at infinity
        right
        rw [mk_mem_ghostLocus, eval_ghostCubic, h2] at h
        have h3 : P 0 * P 1 * (P 0 - P 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 h3 with h4 | h4
        · rcases mul_eq_zero.1 h4 with h5 | h5
          · right; left
            refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨P 1, ?_⟩
            ext i
            fin_cases i <;> simp [h2, h5]
          · left
            refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨P 0, ?_⟩
            ext i
            fin_cases i <;> simp [h2, h5]
        · right; right
          refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨P 0, ?_⟩
          ext i
          fin_cases i <;> simp [h2, sub_eq_zero.1 h4]
      · -- the point `[P₀ : P₁ : P₂]` is `[P₀ / P₂ : P₁ / P₂ : 1]`
        left
        have h3 : affinePoint K (P 0 / P 2, P 1 / P 2) = Projectivization.mk K P hP := by
          refine ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨P 2, ?_⟩).symm
          ext i
          fin_cases i <;> simp <;> field_simp
        refine ⟨(P 0 / P 2, P 1 / P 2), ?_, h3⟩
        rwa [← h3, affinePoint, mk_mem_ghostLocus, eval_ghostCubic_one] at h
  · rintro (⟨⟨u, v⟩, h, rfl⟩ | rfl | rfl | rfl)
    · rw [affinePoint, mk_mem_ghostLocus, eval_ghostCubic_one]
      exact h
    · simp [infinityU, mk_mem_ghostLocus, eval_ghostCubic]
    · simp [infinityV, mk_mem_ghostLocus, eval_ghostCubic]
    · simp [infinityUV, mk_mem_ghostLocus, eval_ghostCubic]

theorem affinePoint_injective : Function.Injective (affinePoint K) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  simp at h0 h1 h2
  subst h2
  simp [← h0, ← h1]

/-- The three points at infinity are distinct, and they are no points of the affine plane. -/
theorem infinity_distinct :
    (infinityU K ≠ infinityV K ∧ infinityU K ≠ infinityUV K ∧ infinityV K ≠ infinityUV K) ∧
      ∀ p, affinePoint K p ≠ infinityU K ∧ affinePoint K p ≠ infinityV K ∧
        affinePoint K p ≠ infinityUV K := by
  have key : ∀ {P Q : Fin 3 → K} (hP : P ≠ 0) (hQ : Q ≠ 0) (i j : Fin 3),
      P i * Q j ≠ P j * Q i → Projectivization.mk K P hP ≠ Projectivization.mk K Q hQ := by
    intro P Q hP hQ i j h h1
    obtain ⟨a, rfl⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h1
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact h (by ring)
  exact ⟨⟨key _ _ 0 1 (by simp), key _ _ 0 1 (by simp), key _ _ 0 1 (by simp)⟩,
    fun p => ⟨key _ _ 0 2 (by simp), key _ _ 1 2 (by simp), key _ _ 0 2 (by simp)⟩⟩

/-- On the line at infinity the homogenization is `uv(u - v)`, which has three simple zeros. -/
theorem eval_ghostCubic_zero (u v : K) : eval ![u, v, 0] (ghostCubic K) = u * v * (u - v) := by
  simp [eval_ghostCubic]
  ring

/-! ## Nonsingular and irreducible -/

/-- The partial derivatives (6.8) of the homogenization. -/
theorem eval_pderiv_ghostCubic (P : Fin 3 → K) :
    eval P (pderiv 0 (ghostCubic K)) =
        2 * P 0 * P 1 - 2 * P 0 * P 2 - P 1 ^ 2 + P 1 * P 2 + P 2 ^ 2 ∧
      eval P (pderiv 1 (ghostCubic K)) =
        P 0 ^ 2 - 2 * P 0 * P 1 + P 0 * P 2 - 2 * P 1 * P 2 ∧
      eval P (pderiv 2 (ghostCubic K)) =
        -P 0 ^ 2 + P 0 * P 1 + 2 * P 0 * P 2 - P 1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ghostCubic, pderiv_X] <;> ring

/-- **Proposition 6.2**, nonsingularity: at no point of the projective closure do the three partial
derivatives of the homogenization vanish together. This holds over every field of characteristic
`0`, so over an algebraic closure of the rational numbers. -/
theorem ghostCubic_nonsingular [CharZero K] {P : Fin 3 → K} (hP : P ≠ 0)
    (h : eval P (ghostCubic K) = 0) : ∃ i, eval P (pderiv i (ghostCubic K)) ≠ 0 := by
  by_contra! h1
  obtain ⟨e0, e1, e2⟩ := eval_pderiv_ghostCubic K P
  rw [h1] at e0 e1 e2
  rw [eval_ghostCubic] at h
  -- the partial derivative by `v` is `(u + w) (u - 2v)`
  have h2 : (P 0 + P 2) * (P 0 - 2 * P 1) = 0 := by linear_combination -e1
  have key : P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · -- on the line `u = -w` the cubic is `-2w³`
      have h4 : P 0 = -P 2 := eq_neg_of_add_eq_zero_left h3
      rw [h4] at h e2
      have h5 : 2 * P 2 ^ 3 = 0 := by linear_combination -h
      have h6 : P 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h5).resolve_left two_ne_zero)
      rw [h6] at h4 e2
      exact ⟨by simpa using h4, eq_zero_of_pow_eq_zero (n := 2) (by linear_combination e2), h6⟩
    · -- on the line `u = 2v` the other two derivatives are `3v² - 3vw + w²` and `v (4w - 3v)`
      have h4 : P 0 = 2 * P 1 := sub_eq_zero.1 h3
      rw [h4] at e0 e2
      have h5 : P 1 = 0 := by
        have h6 : P 1 * (4 * P 2 - 3 * P 1) = 0 := by linear_combination -e2
        rcases mul_eq_zero.1 h6 with h7 | h7
        · exact h7
        · have h8 : 21 * P 1 ^ 2 = 0 := by
            linear_combination -16 * e0 - (4 * P 2 - 9 * P 1) * h7
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h8).resolve_left (by norm_num))
      rw [h5] at h4 e0
      exact ⟨by simpa using h4, h5, eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -e0)⟩
  exact hP (funext fun i => by fin_cases i <;> simp [key])

namespace GhostEllipticAux

/-- A polynomial of total degree `1` takes the values of an affine function which is not
constant. -/
theorem exists_eval_eq_of_totalDegree_eq_one {σ R : Type*} [Fintype σ] [CommRing R]
    {a : MvPolynomial σ R} (h : a.totalDegree = 1) :
    ∃ (d : R) (c : σ → R), c ≠ 0 ∧ ∀ P, eval P a = d + ∑ i, c i * P i := by
  have h1 := sum_homogeneousComponent a
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, homogeneousComponent_zero] at h1
  have h2 : homogeneousComponent 1 a ∈ homogeneousSubmodule σ R 1 := homogeneousComponent_mem 1 a
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨a.coeff 0, c, ?_, fun P => ?_⟩
  · rintro rfl
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hc
    rw [← hc, add_zero] at h1
    rw [← h1, totalDegree_C] at h
    exact zero_ne_one h
  · conv_lhs => rw [← h1, ← hc]
    simp [smul_eval]

/-- The homogenization of the ghost polynomial has no factor of total degree `1`. -/
theorem totalDegree_ne_one [CharZero K] {a b : MvPolynomial (Fin 3) K}
    (hab : ghostCubic K = a * b) : a.totalDegree ≠ 1 := by
  intro h
  obtain ⟨d, c, hc, hP⟩ := exists_eval_eq_of_totalDegree_eq_one h
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hc' : c 0 = 0 → c 1 = 0 → c 2 = 0 → False := fun h0 h1 h2 =>
    hc (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
  -- the cubic vanishes where the factor does
  have hF : ∀ P : Fin 3 → K, d + ∑ i, c i * P i = 0 → eval P (ghostCubic K) = 0 := by
    intro P h1
    rw [hab, eval_mul, hP, h1, zero_mul]
  -- the factor has no constant term, because the cubic is homogeneous
  have hd : d = 0 := by
    by_contra hd
    have h1 : ∀ P : Fin 3 → K, eval P (ghostCubic K) ≠ 0 → ∑ i, c i * P i = 0 := by
      intro P h3
      by_contra h4
      have h5 := hF ((-d / ∑ i, c i * P i) • P) (by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (c _), ← Finset.mul_sum]
        rw [div_mul_cancel₀ _ h4, add_neg_cancel])
      rw [(ghostCubic_isHomogeneous K).eval_smul] at h5
      exact h3 ((mul_eq_zero.1 h5).resolve_left
        (pow_ne_zero 3 (div_ne_zero (neg_ne_zero.2 hd) h4)))
    have e1 := h1 ![0, 1, 1] (by simp [eval_ghostCubic])
    have e2 := h1 ![0, 1, -1] (by simp [eval_ghostCubic])
    have e3 := h1 ![1, -1, 0] (by simp [eval_ghostCubic]; norm_num)
    simp only [Fin.sum_univ_three, Matrix.cons_val] at e1 e2 e3
    have h3 : c 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e2 : 2 * c 1 = 0)).resolve_left h2
    exact hc' (by linear_combination e3 + h3) h3 (by linear_combination e1 - h3)
  subst hd
  replace hF : ∀ u v w : K, c 0 * u + c 1 * v + c 2 * w = 0 →
      u ^ 2 * v - u ^ 2 * w - u * v ^ 2 + u * v * w + u * w ^ 2 - v ^ 2 * w = 0 := by
    intro u v w h1
    have h3 := hF ![u, v, w] (by simpa [Fin.sum_univ_three] using h1)
    simpa only [eval_ghostCubic, Matrix.cons_val] using h3
  by_cases h3 : c 2 = 0
  · -- the points `(β, -α, w)` lie on the line `αu + βv = 0`
    have e0 := hF (c 1) (-c 0) 0 (by rw [h3]; ring)
    have e1 := hF (c 1) (-c 0) 1 (by rw [h3]; ring)
    have e2 := hF (c 1) (-c 0) (-1) (by rw [h3]; ring)
    have h4 : c 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e2 - 2 * e0 : 2 * c 1 = 0)).resolve_left h2
    rw [h4] at e1
    exact hc' (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -e1)) h4 h3
  · -- the points `(γu, γv, -(αu + βv))` lie on the line `αu + βv + γw = 0`
    have e0 := hF 0 (c 2) (-c 1) (by ring)
    have e1 := hF (c 2) 0 (-c 0) (by ring)
    have e2 := hF (c 2) (-c 2) (c 1 - c 0) (by ring)
    have h4 : c 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination e0 : c 2 ^ 2 * c 1 = 0)).resolve_left
        (pow_ne_zero 2 h3)
    rw [h4] at e2
    have h5 : c 2 * c 0 * (c 0 + c 2) = 0 := by linear_combination e1
    refine h3 (eq_zero_of_pow_eq_zero (n := 3) ?_)
    rcases mul_eq_zero.1 h5 with h6 | h6
    · rw [(mul_eq_zero.1 h6).resolve_left h3] at e2
      exact (mul_eq_zero.1 (by linear_combination -e2 : 2 * c 2 ^ 3 = 0)).resolve_left h2
    · rw [eq_neg_of_add_eq_zero_left h6] at e2
      have h7 : 2 * (2 * c 2 ^ 3) = 0 := by linear_combination -e2
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left h2)).resolve_left h2

end GhostEllipticAux

/-- The text before Proposition 6.2: the projective closure of the ghost curve is geometrically
irreducible. The homogenization is an irreducible polynomial over every field of characteristic `0`,
so over an algebraic closure of the rational numbers. As in the paper, a factor of degree `1` would
vanish on a line, and the cubic vanishes on no line. -/
theorem ghostCubic_irreducible [CharZero K] : Irreducible (ghostCubic K) := by
  have h0 : ghostCubic K ≠ 0 := by
    intro h
    have h1 := eval_ghostCubic K ![0, 1, 1]
    rw [h] at h1
    simp at h1
  have h3 : (ghostCubic K).totalDegree = 3 := (ghostCubic_isHomogeneous K).totalDegree h0
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have h1 := (isUnit_iff_totalDegree_of_isReduced.1 h).2
    omega
  · have ha : a ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hab, zero_mul])
    have hb : b ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hab, mul_zero])
    have hd : a.totalDegree + b.totalDegree = 3 := by
      rw [← totalDegree_mul_of_isDomain ha hb, ← hab, h3]
    have h1 := GhostEllipticAux.totalDegree_ne_one K hab
    have h2 := GhostEllipticAux.totalDegree_ne_one K (hab.trans (mul_comm a b))
    have key : ∀ p : MvPolynomial (Fin 3) K, p ≠ 0 → p.totalDegree = 0 → IsUnit p :=
      fun p hp h => isUnit_iff_totalDegree_of_isReduced.2 ⟨isUnit_iff_ne_zero.2 fun h4 =>
        hp (by rw [totalDegree_eq_zero_iff_eq_C.1 h, h4, C_0]), h⟩
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with h | h
    · exact Or.inl (key a ha h)
    · exact Or.inr (key b hb h)

/-- **Proposition 6.2**, the tangent at `(1, 0)`. The point lies on the curve, the partial
derivatives there are `-1` and `2`, so the tangent is the line `u = 2v + 1`, and on this line the
ghost polynomial is `2v³`. So the contact has order three when `2 ≠ 0` in `K`. -/
theorem ghost_tangent :
    ghostPoly (1 : K) 0 = 0 ∧ eval ![1, 0, 1] (pderiv 0 (ghostCubic K)) = -1 ∧
      eval ![1, 0, 1] (pderiv 1 (ghostCubic K)) = 2 ∧
      ∀ v : K, ghostPoly (2 * v + 1) v = 2 * v ^ 3 := by
  obtain ⟨e0, e1, -⟩ := eval_pderiv_ghostCubic K ![1, 0, 1]
  refine ⟨by simp [ghostPoly], ?_, ?_, fun v => by rw [ghostPoly]; ring⟩
  · rw [e0]
    simp
    ring
  · rw [e1]
    simp
    ring

/-! ## The Weierstrass equation -/

/-- The Weierstrass curve (6.7), `Y² = X³ + 13X² + 48X + 64`. -/
def ghostWeierstrass : WeierstrassCurve K := ⟨0, 13, 0, 48, 64⟩

theorem ghostWeierstrass_equation_iff (x y : K) :
    (ghostWeierstrass K).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 13 * x ^ 2 + 48 * x + 64 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [ghostWeierstrass]

/-- The discriminant of (6.7) is `-114688`. -/
theorem ghostWeierstrass_Δ : (ghostWeierstrass K).Δ = -114688 := by
  simp only [ghostWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- **Proposition 6.2**: the Weierstrass curve (6.7) is an elliptic curve. -/
theorem ghostWeierstrass_isElliptic [CharZero K] : (ghostWeierstrass K).IsElliptic := by
  refine ⟨?_⟩
  rw [ghostWeierstrass_Δ, isUnit_iff_ne_zero]
  norm_num

/-- **Proposition 6.2**: the projective closure of (6.7) is nonsingular. -/
theorem ghostWeierstrass_nonsingular [CharZero K] {P : Fin 3 → K} (hP : P ≠ 0)
    (h : (ghostWeierstrass K).toProjective.Equation P) :
    (ghostWeierstrass K).toProjective.Nonsingular P := by
  by_cases hz : P 2 = 0
  · -- the point at infinity
    have hx : P 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero h hz
    have hy : P 1 ≠ 0 := fun hy => hP (funext fun i => by fin_cases i <;> simp [hx, hy, hz])
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    exact ⟨h, Or.inr (by simpa [hx] using hy)⟩
  · have := ghostWeierstrass_isElliptic K
    rwa [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Projective.equation_of_Z_ne_zero hz]

/-- The projective closure of (6.7), as a set of points of the projective plane. -/
def weierstrassLocus : Set (ℙ K (Fin 3 → K)) :=
  {P | (ghostWeierstrass K).toProjective.Equation P.rep}

theorem mk_mem_weierstrassLocus {P : Fin 3 → K} (hP : P ≠ 0) :
    Projectivization.mk K P hP ∈ weierstrassLocus K ↔
      (ghostWeierstrass K).toProjective.Equation P := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K P hP
  rw [weierstrassLocus, Set.mem_ofPred_eq, ← ha]
  exact WeierstrassCurve.Projective.equation_smul P a.isUnit

/-! ## The change of coordinates -/

/-- The matrix of the change of coordinates `[u : v : w] ↦ [8v : 8(u - v + w) : u - 2v - w]`. -/
def ghostChange : Matrix (Fin 3) (Fin 3) K := !![0, 8, 0; 8, -8, 8; 1, -2, -1]

theorem ghostChange_mulVec (u v w : K) :
    ghostChange K *ᵥ ![u, v, w] = ![8 * v, 8 * (u - v + w), u - 2 * v - w] := by
  ext i
  fin_cases i <;> simp [ghostChange, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The matrix of the change of coordinates has the determinant `128`. -/
theorem ghostChange_det : (ghostChange K).det = 128 := by
  simp [ghostChange, Matrix.det_fin_three]
  norm_num

theorem ghostChange_injective [CharZero K] :
    Function.Injective (Matrix.mulVecLin (ghostChange K)) := by
  refine Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
  rw [ghostChange_det, isUnit_iff_ne_zero]
  norm_num

/-- The change of coordinates turns the homogeneous Weierstrass polynomial into `-256` times the
homogenization of the ghost polynomial. -/
theorem eval_weierstrass_ghostChange (P : Fin 3 → K) :
    eval (ghostChange K *ᵥ P) (ghostWeierstrass K).toProjective.polynomial =
      -256 * eval P (ghostCubic K) := by
  have h : P = ![P 0, P 1, P 2] := by
    ext i
    fin_cases i <;> rfl
  rw [h, ghostChange_mulVec, WeierstrassCurve.Projective.eval_polynomial, eval_ghostCubic]
  simp [ghostWeierstrass]
  ring

/-- The projective linear change of coordinates of Proposition 6.2, a map of the projective plane to
itself. -/
noncomputable def ghostProj [CharZero K] : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K) :=
  Projectivization.map (Matrix.mulVecLin (ghostChange K)) (ghostChange_injective K)

namespace GhostEllipticAux

/-- The image of the point `[P₀ : P₁ : P₂]` under the change of coordinates. -/
theorem ghostProj_mk [CharZero K] {P : Fin 3 → K} (hP : P ≠ 0) :
    ghostProj K (Projectivization.mk K P hP) = Projectivization.mk K (ghostChange K *ᵥ P)
      fun h => hP (ghostChange_injective K (by simpa using h)) := rfl

/-- The image of the point `[u : v : w]` is the point with the representative `Q` if a multiple of
`Q` is `(8v, 8(u - v + w), u - 2v - w)`. -/
theorem ghostProj_mk_eq [CharZero K] {u v w : K} (hP : ![u, v, w] ≠ 0) {Q : Fin 3 → K}
    (hQ : Q ≠ 0) (a : K) (h : a • Q = ![8 * v, 8 * (u - v + w), u - 2 * v - w]) :
    ghostProj K (Projectivization.mk K ![u, v, w] hP) = Projectivization.mk K Q hQ := by
  rw [ghostProj_mk, Projectivization.mk_eq_mk_iff', ghostChange_mulVec]
  exact ⟨a, h⟩

end GhostEllipticAux

theorem ghostProj_bijective [CharZero K] : Function.Bijective (ghostProj K) := by
  refine ⟨Projectivization.map_injective _ (ghostChange_injective K), fun p => ?_⟩
  induction p with
  | h Q hQ =>
    obtain ⟨P, rfl⟩ := (LinearMap.injective_iff_surjective.1 (ghostChange_injective K)) Q
    exact ⟨Projectivization.mk K P fun h => hQ (by rw [h, map_zero]), rfl⟩

namespace GhostEllipticAux

/-- The change of coordinates carries a point to the Weierstrass curve if and only if the point lies
on the projective closure of the ghost curve. -/
theorem ghostProj_mem_weierstrassLocus [CharZero K] {p : ℙ K (Fin 3 → K)} :
    ghostProj K p ∈ weierstrassLocus K ↔ p ∈ ghostLocus K := by
  induction p with
  | h P hP =>
    rw [ghostProj_mk, mk_mem_weierstrassLocus, mk_mem_ghostLocus,
      WeierstrassCurve.Projective.Equation, eval_weierstrass_ghostChange, mul_eq_zero,
      or_iff_right (by norm_num)]

end GhostEllipticAux

/-- **Proposition 6.2**, the change of coordinates: the projective linear map `ghostProj` carries
the projective closure of the ghost curve onto the projective closure of (6.7). -/
theorem ghostProj_image [CharZero K] : ghostProj K '' ghostLocus K = weierstrassLocus K := by
  ext q
  obtain ⟨p, rfl⟩ := (ghostProj_bijective K).2 q
  rw [(ghostProj_bijective K).1.mem_set_image, GhostEllipticAux.ghostProj_mem_weierstrassLocus]

/-- **Proposition 6.2**, the origin: the change of coordinates carries the point `(1, 0)` to the
point at infinity `[0 : 1 : 0]` of the Weierstrass curve, which is the neutral element of its group,
and the tangent `u = 2v + 1` at `(1, 0)` to the line at infinity. -/
theorem ghostProj_origin [CharZero K] :
    ghostProj K (affinePoint K (1, 0)) = infinityV K ∧
      ∀ v : K, (ghostChange K *ᵥ ![2 * v + 1, v, 1]) 2 = 0 := by
  refine ⟨GhostEllipticAux.ghostProj_mk_eq K _ _ 16 ?_, fun v => ?_⟩
  · ext i
    fin_cases i <;> simp
    norm_num
  · rw [ghostChange_mulVec]
    simp

/-- **Proposition 6.2**, the change of coordinates (6.6) in the affine plane: for `u - 2v - 1 ≠ 0`,
the point `(u, v)` lies on the ghost curve if and only if `X = 8v/(u - 2v - 1)` and
`Y = 8(u - v + 1)/(u - 2v - 1)` satisfy (6.7), and `[X : Y : 1]` is the image of `[u : v : 1]`. -/
theorem ghost_affine_change [CharZero K] {u v x y : K} (h : u - 2 * v - 1 ≠ 0)
    (hx : x = 8 * v / (u - 2 * v - 1)) (hy : y = 8 * (u - v + 1) / (u - 2 * v - 1)) :
    (ghostPoly u v = 0 ↔ y ^ 2 = x ^ 3 + 13 * x ^ 2 + 48 * x + 64) ∧
      ghostProj K (affinePoint K (u, v)) = affinePoint K (x, y) := by
  have h1 : ghostProj K (affinePoint K (u, v)) = affinePoint K (x, y) := by
    refine GhostEllipticAux.ghostProj_mk_eq K _ _ (u - 2 * v - 1) ?_
    subst hx hy
    ext i
    fin_cases i <;> simp <;> field_simp
  refine ⟨?_, h1⟩
  have h2 := GhostEllipticAux.ghostProj_mem_weierstrassLocus K (p := affinePoint K (u, v))
  rw [h1, affinePoint, affinePoint, mk_mem_weierstrassLocus, mk_mem_ghostLocus,
    eval_ghostCubic_one, WeierstrassCurve.Projective.equation_some,
    ghostWeierstrass_equation_iff] at h2
  exact h2.symm

/-- The change of coordinates carries the points `[1 : 0 : 0]`, `[0 : 1 : 0]`, and `[1 : 1 : 0]` at
infinity to the points `(0, 8)`, `(-4, 4)`, and `(-8, 0)` of the Weierstrass curve. -/
theorem ghostProj_infinity [CharZero K] :
    ghostProj K (infinityU K) = affinePoint K (0, 8) ∧
      ghostProj K (infinityV K) = affinePoint K (-4, 4) ∧
      ghostProj K (infinityUV K) = affinePoint K (-8, 0) := by
  refine ⟨GhostEllipticAux.ghostProj_mk_eq K _ _ 1 ?_,
    GhostEllipticAux.ghostProj_mk_eq K _ _ (-2) ?_,
    GhostEllipticAux.ghostProj_mk_eq K _ _ (-1) ?_⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp <;> norm_num
  · ext i
    fin_cases i <;> simp
    norm_num

end PeriodicPoints
