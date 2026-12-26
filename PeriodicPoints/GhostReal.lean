module

public import PeriodicPoints.GhostElliptic

/-!
# Proposition 6.2: the real locus of the ghost curve

The real locus of the projective closure of the ghost curve is a topological circle, so it is
connected, and the ghost curve in the real affine plane, which is what remains when the three points
at infinity are removed, consists of three arcs: it is homeomorphic to three disjoint copies of the
line.

The real projective plane `ℙ ℝ (Fin 3 → ℝ)` has the quotient topology, and `affinePoint` is an open
embedding of the affine plane into it.

The proofs parametrize the real points of the Weierstrass curve (6.7) by the real projective line,
`[s : r] ↦ [(s² - 8r²) r : s √(s⁴ - 11 s² r² + 32 r⁴) : r³]`, and the projective line is a circle by
`[s : r] ↦ conj z / z` with `z = s + r i`. The three points at infinity of the ghost curve have the
parameters `[2√2 : 1]`, `[2 : 1]`, and `[0 : 1]`, and the projective line without them consists of
three open intervals.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace PeriodicPoints

/-! ## The topology of the projective space -/

namespace GhostRealAux

open Topology Projectivization

/-- For real `x`, the quadratic factor `x² + 5x + 8` of the right-hand side of (6.7) is
positive. -/
theorem quadratic_pos (x : ℝ) : 0 < x ^ 2 + 5 * x + 8 := by
  nlinarith [sq_nonneg (x + 5 / 2)]

/-- Two nonzero vectors `v` and `w` with the coordinates in a field give the same point of the
projective space if and only if `v i * w j = v j * w i` for all `i` and `j`. -/
theorem mk_eq_mk_iff_mul {K ι : Type*} [Field K] {v w : ι → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk K v hv = mk K w hw ↔ ∀ i j, v i * w j = v j * w i := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    refine ⟨v j / w j, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h i j, mul_div_assoc, div_self hj,
      mul_one]

/-- A coordinate of a nonzero vector depends continuously on the vector. -/
theorem continuous_coord {K ι : Type*} [Zero K] [TopologicalSpace K] (i : ι) :
    Continuous fun v : {v : ι → K // v ≠ 0} => v.1 i :=
  (continuous_apply i).comp continuous_subtypeVal

/-- The projective space over a Hausdorff topological field is a Hausdorff space. -/
theorem t2Space_projectivization (K ι : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] : T2Space (ℙ K (ι → K)) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk' (K := K) (V := ι → K))]
  have h : {q : {v : ι → K // v ≠ 0} × {v : ι → K // v ≠ 0} | mk' K q.1 = mk' K q.2} =
      ⋂ i, ⋂ j, {q | q.1.1 i * q.2.1 j = q.1.1 j * q.2.1 i} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact mk_eq_mk_iff_mul q.1.2 q.2.2
  rw [h]
  have h1 (i : ι) : Continuous fun q : {v : ι → K // v ≠ 0} × {v : ι → K // v ≠ 0} => q.1.1 i :=
    (continuous_coord i).comp continuous_fst
  have h2 (i : ι) : Continuous fun q : {v : ι → K // v ≠ 0} × {v : ι → K // v ≠ 0} => q.2.1 i :=
    (continuous_coord i).comp continuous_snd
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((h1 i).mul (h2 j)) ((h1 j).mul (h2 i))

/-- The projective space of a proper real normed space, so of every finite-dimensional one, is
compact. -/
theorem compactSpace_projectivization (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] : CompactSpace (ℙ ℝ V) := by
  have : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have h0 (v : Metric.sphere (0 : V) 1) : (v : V) ≠ 0 := ne_zero_of_mem_unit_sphere v
  have hs : Function.Surjective fun v : Metric.sphere (0 : V) 1 => mk ℝ (v : V) (h0 v) := by
    intro P
    induction P with
    | h v hv =>
      have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      refine ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hv']⟩, ?_⟩
      exact (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖v‖⁻¹, rfl⟩
  exact hs.compactSpace (continuous_mk continuous_subtypeVal h0)

/-- An affine chart of the projective space is an open embedding. The chart is given by a
parametrization `f` of the vectors whose coordinate with the index `i₀` is `1`, and `g` is its
inverse. -/
theorem isOpenEmbedding_chart {K ι X : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T2Space K] [TopologicalSpace X] {f : X → ι → K}
    {g : (ι → K) → X} (i₀ : ι) (hf : Continuous f) (hg : Continuous g) (h1 : ∀ x, f x i₀ = 1)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ v, v i₀ = 1 → f (g v) = v) (h0 : ∀ x, f x ≠ 0) :
    IsOpenEmbedding fun x => mk K (f x) (h0 x) := by
  refine .of_continuous_injective_isOpenMap (continuous_mk hf h0) (fun x y hxy => ?_)
    fun U hU => ?_
  · have h := (mk_eq_mk_iff_mul _ _).1 hxy
    rw [← hgf x, ← hgf y]
    congr 1
    ext i
    simpa [h1] using h i i₀
  · rw [← isQuotientMap_mk'.isOpen_preimage]
    have h : mk' K ⁻¹' ((fun x => mk K (f x) (h0 x)) '' U) =
        {v | v.1 i₀ ≠ 0} ∩ (fun v => g ((v.1 i₀)⁻¹ • v.1)) ⁻¹' U := by
      ext ⟨v, hv⟩
      simp only [Set.mem_preimage, Set.mem_image, mk'_eq_mk, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, hxv⟩
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 hxv.symm
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact hv (by rw [← ha, zero_smul])
        have hva : v i₀ = a := by rw [← ha, Pi.smul_apply, h1, smul_eq_mul, mul_one]
        refine ⟨hva ▸ ha0, ?_⟩
        rwa [hva, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul, hgf]
      · rintro ⟨hv0, hU'⟩
        refine ⟨_, hU', (mk_eq_mk_iff' K _ _ _ _).2 ⟨(v i₀)⁻¹, ?_⟩⟩
        rw [hfg _ (by simp [hv0])]
    rw [h]
    have hc := continuous_coord (K := K) i₀
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun hc continuous_const) hU
    exact hg.comp_continuousOn
      ((hc.continuousOn.inv₀ fun v hv => hv).smul continuous_subtypeVal.continuousOn)

end GhostRealAux

/-- The right-hand side of (6.7) is `(X + 8)(X² + 5X + 8)`. For real `X` it is nonnegative exactly
when `X ≥ -8`. -/
theorem weierstrass_rhs (x : ℝ) :
    x ^ 3 + 13 * x ^ 2 + 48 * x + 64 = (x + 8) * (x ^ 2 + 5 * x + 8) ∧
      (0 ≤ x ^ 3 + 13 * x ^ 2 + 48 * x + 64 ↔ -8 ≤ x) := by
  have h : x ^ 3 + 13 * x ^ 2 + 48 * x + 64 = (x + 8) * (x ^ 2 + 5 * x + 8) := by ring
  refine ⟨h, ?_⟩
  rw [h, mul_nonneg_iff_of_pos_right (GhostRealAux.quadratic_pos x), neg_le_iff_add_nonneg]

/-- The map `(u, v) ↦ [u : v : 1]` embeds the real plane as an open set into the real projective
plane. -/
theorem affinePoint_isOpenEmbedding : Topology.IsOpenEmbedding (affinePoint ℝ) :=
  GhostRealAux.isOpenEmbedding_chart (f := fun p : ℝ × ℝ => ![p.1, p.2, 1])
    (g := fun v => (v 0, v 1)) 2 (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => rfl)
    (fun v hv => by ext i; fin_cases i <;> simp [hv]) _

/-- The change of coordinates of Proposition 6.2 is a homeomorphism of the real projective plane. -/
theorem ghostProj_isHomeomorph : IsHomeomorph (ghostProj ℝ) := by
  have := GhostRealAux.t2Space_projectivization ℝ (Fin 3)
  have := GhostRealAux.compactSpace_projectivization (Fin 3 → ℝ)
  refine isHomeomorph_iff_continuous_bijective.2 ⟨?_, ghostProj_bijective ℝ⟩
  exact Projectivization.continuous_map _ (LinearMap.continuous_of_finiteDimensional _)

/-! ## The real Weierstrass curve is a circle -/

namespace GhostRealAux

open Topology Projectivization

/-- If the second coordinate of a nonzero vector of the plane is zero, then the first one is not. -/
theorem apply_zero_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) (h1 : x 1 = 0) : x 0 ≠ 0 := fun h0 =>
  hx (by ext i; fin_cases i <;> simp [h0, h1])

/-- The form `s⁴ - 11 s² r² + 32 r⁴ = (s² - 11 r² / 2)² + 7 r⁴ / 4` is positive for
`(s, r) ≠ (0, 0)`. -/
theorem radicand_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 4 - 11 * x 0 ^ 2 * x 1 ^ 2 + 32 * x 1 ^ 4 := by
  rcases eq_or_ne (x 1) 0 with h1 | h1
  · have h0 : x 0 ≠ 0 := apply_zero_ne_zero hx h1
    rw [h1]
    have : 0 < x 0 ^ 4 := by positivity
    linarith
  · have : 0 < x 1 ^ 4 := by positivity
    nlinarith [sq_nonneg (x 0 ^ 2 - 11 / 2 * x 1 ^ 2)]

/-- The parametrization `(s, r) ↦ ((s² - 8r²) r, s √(s⁴ - 11 s² r² + 32 r⁴), r³)` of the real
points of the projective closure of (6.7), in homogeneous coordinates. Where `r ≠ 0`, the
parameter is `s / r = ±√(X + 8)`, with the sign of `Y`. -/
noncomputable def param (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 ^ 2 - 8 * x 1 ^ 2) * x 1, x 0 * √(x 0 ^ 4 - 11 * x 0 ^ 2 * x 1 ^ 2 + 32 * x 1 ^ 4),
    x 1 ^ 3]

theorem param_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : param x ≠ 0 := by
  intro h
  have h1 : x 1 = 0 := by simpa [param] using congrFun h 2
  have h2 := congrFun h 1
  have h3 := (Real.sqrt_pos.2 (radicand_pos hx)).ne'
  exact apply_zero_ne_zero hx h1 ((mul_eq_zero.1 h2).resolve_right h3)

theorem param_smul (t : ℝ) (x : Fin 2 → ℝ) : param (t • x) = t ^ 3 • param x := by
  have h : (t * x 0) ^ 4 - 11 * (t * x 0) ^ 2 * (t * x 1) ^ 2 + 32 * (t * x 1) ^ 4 =
      (t ^ 2) ^ 2 * (x 0 ^ 4 - 11 * x 0 ^ 2 * x 1 ^ 2 + 32 * x 1 ^ 4) := by ring
  ext i
  fin_cases i
  · simp [param]
    ring
  · simp only [param, Pi.smul_apply, smul_eq_mul, h, Real.sqrt_mul (sq_nonneg (t ^ 2)),
      Real.sqrt_sq (sq_nonneg t)]
    simp
    ring
  · simp [param]
    ring

/-- The parametrization `param` as a map from the real projective line to the real projective
plane. -/
noncomputable def paramProj : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.lift (fun x => mk ℝ (param x) (param_ne_zero x.2)) fun a b t h =>
    (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨t ^ 3, by rw [h, param_smul]⟩

theorem paramProj_mk {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    paramProj (mk ℝ x hx) = mk ℝ (param x) (param_ne_zero hx) :=
  rfl

theorem continuous_paramProj : Continuous paramProj := by
  refine continuous_iff.2 (continuous_mk (f := fun x : {x : Fin 2 → ℝ // x ≠ 0} => param x) ?_ _)
  have : Continuous param := by
    unfold param
    fun_prop
  exact this.comp continuous_subtypeVal

theorem paramProj_injective : Function.Injective paramProj := by
  intro P Q
  induction P with
  | h x hx =>
    induction Q with
    | h y hy =>
      rw [paramProj_mk, paramProj_mk, mk_eq_mk_iff_mul, mk_eq_mk_iff_mul]
      intro h
      have hR := Real.sqrt_pos.2 (radicand_pos hx)
      have hR' := Real.sqrt_pos.2 (radicand_pos hy)
      have h02 := h 0 2
      have h12 := h 1 2
      simp only [param] at h02 h12
      generalize √(x 0 ^ 4 - 11 * x 0 ^ 2 * x 1 ^ 2 + 32 * x 1 ^ 4) = R at *
      generalize √(y 0 ^ 4 - 11 * y 0 ^ 2 * y 1 ^ 2 + 32 * y 1 ^ 4) = R' at *
      simp only [Matrix.cons_val] at h02 h12
      suffices x 0 * y 1 = x 1 * y 0 by
        intro i j
        fin_cases i <;> fin_cases j <;> simp <;> linarith
      rcases eq_or_ne (x 1) 0 with hx1 | hx1
      · have hy1 : y 1 = 0 := by
          simpa [hx1, hR.ne', apply_zero_ne_zero hx hx1] using h12
        simp [hx1, hy1]
      rcases eq_or_ne (y 1) 0 with hy1 | hy1
      · simp [hy1, hx1, hR'.ne', apply_zero_ne_zero hy hy1] at h12
      have hsq : (x 0 * y 1) ^ 2 = (x 1 * y 0) ^ 2 := by
        refine mul_left_cancel₀ (mul_ne_zero hx1 hy1) ?_
        linear_combination h02
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
      · exact h'
      · have h0 : x 1 * y 0 * (x 1 ^ 2 * R' + y 1 ^ 2 * R) = 0 := by
          linear_combination y 1 ^ 2 * R * h' - h12
        have h1 : 0 < x 1 ^ 2 * R' + y 1 ^ 2 * R := by positivity
        rw [h', (mul_eq_zero.1 h0).resolve_right h1.ne', neg_zero]

/-- The homogeneous equation of (6.7). -/
theorem equation_iff (P : Fin 3 → ℝ) : (ghostWeierstrass ℝ).toProjective.Equation P ↔
    P 1 ^ 2 * P 2 = P 0 ^ 3 + 13 * P 0 ^ 2 * P 2 + 48 * P 0 * P 2 ^ 2 + 64 * P 2 ^ 3 := by
  rw [WeierstrassCurve.Projective.equation_iff, sub_eq_zero]
  simp [ghostWeierstrass]

/-- The point `(X, Y)` of (6.7) has the parameter `[Y / √(X² + 5X + 8) : 1]`. -/
theorem param_of_equation {X Y : ℝ} (h : Y ^ 2 = X ^ 3 + 13 * X ^ 2 + 48 * X + 64) :
    param ![Y / √(X ^ 2 + 5 * X + 8), 1] = ![X, Y, 1] := by
  have hq := quadratic_pos X
  have hq' := (Real.sqrt_pos.2 hq).ne'
  have h2 : (Y / √(X ^ 2 + 5 * X + 8)) ^ 2 = X + 8 := by
    rw [div_pow, Real.sq_sqrt hq.le, div_eq_iff hq.ne', h]
    ring
  have h4 : (Y / √(X ^ 2 + 5 * X + 8)) ^ 4 = (X + 8) ^ 2 := by
    rw [← h2]
    ring
  have hR : (X + 8) ^ 2 - 11 * (X + 8) * 1 ^ 2 + 32 * 1 ^ 4 = X ^ 2 + 5 * X + 8 := by ring
  simp only [param, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h4, hR, div_mul_cancel₀ _ hq']
  norm_num

/-- The parametrization covers the real locus of the projective closure of (6.7). -/
theorem range_paramProj : Set.range paramProj = weierstrassLocus ℝ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨P, rfl⟩
    induction P with
    | h x hx =>
      rw [paramProj_mk, mk_mem_weierstrassLocus, equation_iff]
      have hR := Real.sq_sqrt (radicand_pos hx).le
      simp only [param, Matrix.cons_val]
      linear_combination x 0 ^ 2 * x 1 ^ 3 * hR
  · intro P
    induction P with
    | h v hv =>
      rw [mk_mem_weierstrassLocus, equation_iff]
      intro h
      rcases eq_or_ne (v 2) 0 with h2 | h2
      · have h0 : v 0 = 0 := by simpa [h2] using h.symm
        have hx : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        refine ⟨mk ℝ ![1, 0] hx, ?_⟩
        rw [paramProj_mk, mk_eq_mk_iff_mul]
        intro i j
        fin_cases i <;> fin_cases j <;> simp [param, h0, h2]
      · have h' : (v 1 / v 2) ^ 2 =
            (v 0 / v 2) ^ 3 + 13 * (v 0 / v 2) ^ 2 + 48 * (v 0 / v 2) + 64 := by
          field_simp
          linear_combination h
        have hx : (![v 1 / v 2 / √((v 0 / v 2) ^ 2 + 5 * (v 0 / v 2) + 8), 1] : Fin 2 → ℝ) ≠ 0 :=
          fun h => one_ne_zero (congrFun h 1)
        refine ⟨mk ℝ _ hx, ?_⟩
        rw [paramProj_mk, mk_eq_mk_iff']
        refine ⟨(v 2)⁻¹, ?_⟩
        rw [param_of_equation h']
        ext i
        fin_cases i <;> simp [h2, div_eq_inv_mul]

/-- The complex number `s + r i` is not zero for `(s, r) ≠ (0, 0)`. -/
theorem toComplex_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  exact hx (by ext i; fin_cases i <;> simpa)

/-- The map `[s : r] ↦ conj z / z`, where `z = s + r i`, from the real projective line to the
circle. -/
noncomputable def toCircle : ℙ ℝ (Fin 2 → ℝ) → Circle :=
  Projectivization.lift (fun x => Circle.ofConjDivSelf ⟨x.1 0, x.1 1⟩ (toComplex_ne_zero x.2))
    fun a b t h => by
      have ht : (t : ℂ) ≠ 0 := by
        rintro ht
        exact a.2 (by rw [h, Complex.ofReal_eq_zero.1 ht, zero_smul])
      have h' : (⟨a.1 0, a.1 1⟩ : ℂ) = t * ⟨b.1 0, b.1 1⟩ := by
        rw [h]
        apply Complex.ext <;> simp
      ext
      simp only [Circle.ofConjDivSelf_coe, h', map_mul, Complex.conj_ofReal]
      exact mul_div_mul_left _ _ ht

theorem toCircle_mk {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    toCircle (mk ℝ x hx) = Circle.ofConjDivSelf ⟨x 0, x 1⟩ (toComplex_ne_zero hx) :=
  rfl

theorem continuous_toCircle : Continuous toCircle := by
  refine continuous_iff.2 (continuous_induced_rng.2 ?_)
  have h : Continuous fun x : {x : Fin 2 → ℝ // x ≠ 0} => (⟨x.1 0, x.1 1⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (continuous_coord 0)).add
      ((Complex.continuous_ofReal.comp (continuous_coord 1)).mul continuous_const)
  exact (Complex.continuous_conj.comp h).div h fun x => toComplex_ne_zero x.2

theorem toCircle_bijective : Function.Bijective toCircle := by
  constructor
  · intro P Q
    induction P with
    | h x hx =>
      induction Q with
      | h y hy =>
        rw [toCircle_mk, toCircle_mk, mk_eq_mk_iff_mul]
        intro h
        have h1 := congrArg ((↑) : Circle → ℂ) h
        simp only [Circle.ofConjDivSelf_coe] at h1
        rw [div_eq_div_iff (toComplex_ne_zero hx) (toComplex_ne_zero hy)] at h1
        have h2 := congrArg Complex.im h1
        simp at h2
        intro i j
        fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hx : (![Real.cos (t / 2), -Real.sin (t / 2)] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      have := Real.sin_sq_add_cos_sq (t / 2)
      simp [h0, h1] at this
    refine ⟨mk ℝ _ hx, ?_⟩
    rw [toCircle_mk]
    ext
    rw [Circle.ofConjDivSelf_coe, div_eq_iff (toComplex_ne_zero hx), Circle.coe_exp]
    have h1 := Real.sin_sq_add_cos_sq (t / 2)
    have hc : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
    have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
      linear_combination (-2 * Real.cos (t / 2)) * h1
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
      ring

end GhostRealAux

/-- The real locus of the projective closure of the Weierstrass curve (6.7) is a topological
circle. -/
theorem weierstrassLocus_circle : Nonempty (weierstrassLocus ℝ ≃ₜ Circle) := by
  have := GhostRealAux.t2Space_projectivization ℝ (Fin 3)
  have := GhostRealAux.compactSpace_projectivization (Fin 2 → ℝ)
  have h := (GhostRealAux.continuous_paramProj.isClosedEmbedding
    GhostRealAux.paramProj_injective).isEmbedding.toHomeomorph
  exact ⟨(Homeomorph.setCongr GhostRealAux.range_paramProj).symm.trans <| h.symm.trans <|
    (isHomeomorph_iff_continuous_bijective.2 ⟨GhostRealAux.continuous_toCircle,
      GhostRealAux.toCircle_bijective⟩).homeomorph⟩

/-! ## The real locus of the projective closure of the ghost curve -/

/-- The real locus of the projective closure of the ghost curve is a topological circle. -/
theorem ghostLocus_circle : Nonempty (ghostLocus ℝ ≃ₜ Circle) := by
  obtain ⟨e⟩ := weierstrassLocus_circle
  exact ⟨(ghostProj_isHomeomorph.isEmbedding.homeomorphImage (ghostLocus ℝ)).trans <|
    (Homeomorph.setCongr (ghostProj_image ℝ)).trans e⟩

/-- **Proposition 6.2**: the real locus of the projective closure of the ghost curve is
connected. -/
theorem ghostLocus_isConnected : IsConnected (ghostLocus ℝ) := by
  obtain ⟨e⟩ := ghostLocus_circle
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The affine ghost curve is what remains of its projective closure when the three points at
infinity are removed. -/
theorem image_affine_ghost (K : Type*) [Field K] :
    affinePoint K '' {p | ghostPoly p.1 p.2 = 0} =
      ghostLocus K \ {infinityU K, infinityV K, infinityUV K} := by
  rw [ghostLocus_eq, Set.union_sdiff_right]
  refine (sdiff_eq_left.2 (Set.disjoint_left.2 ?_)).symm
  rintro _ ⟨p, -, rfl⟩
  have h := (infinity_distinct K).2 p
  simp [h]

/-- The projective closure is the closure of the affine ghost curve in the real projective plane. -/
theorem closure_affine_ghost :
    closure (affinePoint ℝ '' {p | ghostPoly p.1 p.2 = 0}) = ghostLocus ℝ := by
  have := GhostRealAux.t2Space_projectivization ℝ (Fin 3)
  obtain ⟨e⟩ := ghostLocus_circle
  have : CompactSpace (ghostLocus ℝ) := e.symm.compactSpace
  have : ConnectedSpace (ghostLocus ℝ) := isConnected_iff_connectedSpace.1 ghostLocus_isConnected
  have : Nontrivial Circle := ⟨-1, 1, Circle.neg_ne_self 1⟩
  have : Nontrivial (ghostLocus ℝ) := e.symm.injective.nontrivial
  rw [image_affine_ghost]
  refine (closure_minimal Set.sdiff_subset (isCompact_iff_compactSpace.2 ‹_›).isClosed).antisymm ?_
  have hT : (Subtype.val ⁻¹' {infinityU ℝ, infinityV ℝ, infinityUV ℝ} :
      Set (ghostLocus ℝ)).Finite := (Set.toFinite _).preimage Subtype.val_injective.injOn
  intro P hP
  have h := image_closure_subset_closure_image continuous_subtypeVal
    (Set.mem_image_of_mem Subtype.val (dense_univ.sdiff_finite hT ⟨P, hP⟩))
  refine closure_mono ?_ h
  rintro _ ⟨Q, ⟨-, hQ⟩, rfl⟩
  exact ⟨Q.2, hQ⟩

/-! ## The three arcs -/

namespace GhostRealAux

open Topology Projectivization

/-- A strictly increasing function on the line whose range is an open interval is an open
embedding. -/
theorem isOpenEmbedding_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) {s : Set ℝ}
    (hs : Set.range f = s) (ho : IsOpen s) (hc : s.OrdConnected) : IsOpenEmbedding f := by
  subst hs
  exact ⟨hf.isEmbedding_of_ordConnected hc, ho⟩

/-- An open embedding of the line onto the half-line `(-∞, a)`. -/
theorem isOpenEmbedding_Iio (a : ℝ) :
    IsOpenEmbedding (fun t => a - Real.exp (-t)) ∧
      Set.range (fun t => a - Real.exp (-t)) = Set.Iio a := by
  have hr : Set.range (fun t => a - Real.exp (-t)) = Set.Iio a := by
    ext x
    refine ⟨?_, fun hx => ⟨-Real.log (a - x), ?_⟩⟩
    · rintro ⟨t, rfl⟩
      exact sub_lt_self a (Real.exp_pos _)
    · simp only [neg_neg, Real.exp_log (sub_pos.2 (Set.mem_Iio.1 hx)), sub_sub_cancel]
  refine ⟨isOpenEmbedding_of_strictMono (fun s t hst => ?_) hr isOpen_Iio Set.ordConnected_Iio, hr⟩
  exact sub_lt_sub_left (Real.exp_lt_exp.2 (neg_lt_neg hst)) a

/-- An open embedding of the line onto the interval `(a, b)`. -/
theorem isOpenEmbedding_Ioo {a b : ℝ} (hab : a < b) :
    IsOpenEmbedding (fun t => a + (b - a) * Real.sigmoid t) ∧
      Set.range (fun t => a + (b - a) * Real.sigmoid t) = Set.Ioo a b := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hr : Set.range (fun t => a + (b - a) * Real.sigmoid t) = Set.Ioo a b := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      have h1 := mul_pos hba (Real.sigmoid_pos t)
      have h2 := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one t) hba
      exact ⟨by simpa using h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hx : (x - a) / (b - a) ∈ Set.range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨div_pos (sub_pos.2 h1) hba, (div_lt_one hba).2 (sub_lt_sub_right h2 a)⟩
      obtain ⟨t, ht⟩ := hx
      exact ⟨t, by simp only [ht, mul_div_cancel₀ _ hba.ne', add_sub_cancel]⟩
  refine ⟨isOpenEmbedding_of_strictMono (fun s t hst => ?_) hr isOpen_Ioo Set.ordConnected_Ioo, hr⟩
  exact (add_lt_add_iff_left a).2 (mul_lt_mul_of_pos_left (Real.sigmoid_strictMono hst) hba)

/-- An open embedding of the line onto the half-line `(b, ∞)`. -/
theorem isOpenEmbedding_Ioi (b : ℝ) :
    IsOpenEmbedding (fun t => b + Real.exp t) ∧
      Set.range (fun t => b + Real.exp t) = Set.Ioi b := by
  have hr : Set.range (fun t => b + Real.exp t) = Set.Ioi b := by
    ext x
    refine ⟨?_, fun hx => ⟨Real.log (x - b), ?_⟩⟩
    · rintro ⟨t, rfl⟩
      exact lt_add_of_pos_right b (Real.exp_pos _)
    · simp only [Real.exp_log (sub_pos.2 (Set.mem_Ioi.1 hx)), add_sub_cancel]
  refine ⟨isOpenEmbedding_of_strictMono (fun s t hst => ?_) hr isOpen_Ioi Set.ordConnected_Ioi, hr⟩
  exact (add_lt_add_iff_left b).2 (Real.exp_lt_exp.2 hst)

/-- The line without two points consists of three open intervals, so it is the range of an open
embedding of three disjoint copies of the line. -/
theorem exists_isOpenEmbedding_compl_pair {a b : ℝ} (hab : a < b) :
    ∃ g : Fin 3 × ℝ → ℝ, IsOpenEmbedding g ∧ Set.range g = {a, b}ᶜ := by
  let f : Fin 3 → ℝ → ℝ := ![fun t => a - Real.exp (-t), fun t => a + (b - a) * Real.sigmoid t,
    fun t => b + Real.exp t]
  let s : Fin 3 → Set ℝ := ![Set.Iio a, Set.Ioo a b, Set.Ioi b]
  have hf : ∀ i, IsOpenEmbedding (f i) ∧ Set.range (f i) = s i := by
    intro i
    fin_cases i
    · exact isOpenEmbedding_Iio a
    · exact isOpenEmbedding_Ioo hab
    · exact isOpenEmbedding_Ioi b
  have hmem (i : Fin 3) (t : ℝ) : f i t ∈ s i := (hf i).2 ▸ Set.mem_range_self t
  have hs : ∀ i j x, x ∈ s i → x ∈ s j → i = j := by
    intro i j x hi hj
    fin_cases i <;> fin_cases j <;> simp [s] at hi hj ⊢ <;> linarith
  refine ⟨fun p => f p.1 p.2, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_⟩
  · exact continuous_prod_of_discrete_left.2 fun i => (hf i).1.continuous
  · rintro ⟨i, t⟩ ⟨j, u⟩ h
    change f i t = f j u at h
    obtain rfl : i = j := hs i j (f i t) (hmem i t) (h ▸ hmem j u)
    exact congrArg (Prod.mk i) ((hf i).1.injective h)
  · exact isOpenMap_prod_of_discrete_left.2 fun i => (hf i).1.isOpenMap
  · ext x
    constructor
    · rintro ⟨⟨i, t⟩, rfl⟩
      have h := hmem i t
      change f i t ∈ _
      generalize f i t = y at h
      fin_cases i <;> simp [s] at h ⊢ <;> constructor <;> rintro rfl <;> linarith
    · intro hx
      have h : ∃ i, x ∈ s i := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        rcases lt_or_gt_of_ne hx.1 with h | h
        · exact ⟨0, h⟩
        rcases lt_or_gt_of_ne hx.2 with h' | h'
        · exact ⟨1, h, h'⟩
        · exact ⟨2, h'⟩
      obtain ⟨i, hi⟩ := h
      rw [← (hf i).2] at hi
      obtain ⟨t, ht⟩ := hi
      exact ⟨(i, t), ht⟩

theorem one_vec_ne_zero (ρ : ℝ) : (![1, ρ] : Fin 2 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

/-- The chart `ρ ↦ [1 : ρ]` of the real projective line. -/
noncomputable def lineChart (ρ : ℝ) : ℙ ℝ (Fin 2 → ℝ) := mk ℝ ![1, ρ] (one_vec_ne_zero ρ)

theorem lineChart_isOpenEmbedding : IsOpenEmbedding lineChart :=
  isOpenEmbedding_chart (f := fun ρ : ℝ => ![1, ρ]) (g := fun v => v 1) 0 (by fun_prop)
    (by fun_prop) (fun _ => rfl) (fun _ => rfl)
    (fun v hv => by ext i; fin_cases i <;> simp [hv]) _

theorem vec_one_ne_zero : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)

/-- The chart covers the real projective line without the point `[0 : 1]`. -/
theorem range_lineChart : Set.range lineChart = {mk ℝ ![0, 1] vec_one_ne_zero}ᶜ := by
  ext P
  induction P with
  | h x hx =>
    rw [Set.mem_compl_singleton_iff, Ne, mk_eq_mk_iff_mul]
    constructor
    · rintro ⟨ρ, h⟩ h'
      rw [lineChart, mk_eq_mk_iff_mul] at h
      have h0 : x 0 = 0 := by simpa using h' 0 1
      have h1 : x 1 = 0 := by simpa [h0] using h 0 1
      exact apply_zero_ne_zero hx h1 h0
    · intro h
      have h0 : x 0 ≠ 0 := by
        intro h0
        apply h
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h0]
      refine ⟨x 1 / x 0, (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(x 0)⁻¹, ?_⟩⟩
      ext i
      fin_cases i <;> simp [h0, div_eq_inv_mul]

/-- The parameters `[1 : √2/4]`, `[1 : 1/2]`, and `[0 : 1]` belong to the points `(0, 8)`,
`(-4, 4)`, and `(-8, 0)` of (6.7). By `ghostProj_infinity` these are the images of the three points
at infinity of the ghost curve. -/
theorem paramProj_infinity :
    paramProj (lineChart (√2 / 4)) = affinePoint ℝ (0, 8) ∧
      paramProj (lineChart (1 / 2)) = affinePoint ℝ (-4, 4) ∧
      paramProj (mk ℝ ![0, 1] vec_one_ne_zero) = affinePoint ℝ (-8, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : (√2 / 4) ^ 2 = 1 / 8 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have h4 : (√2 / 4) ^ 4 = 1 / 64 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, h2]
      norm_num
    have hR : √(1 ^ 4 - 11 * 1 ^ 2 * (√2 / 4) ^ 2 + 32 * (√2 / 4) ^ 4) = √2 / 4 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by rw [h2, h4]; norm_num) (by positivity), h2, h4]
      linear_combination -h2
    refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨√2 / 32, ?_⟩
    ext i
    fin_cases i
    · simp [param, h2]
    · simp only [param, Matrix.cons_val_zero, Matrix.cons_val_one, hR]
      simp
      ring
    · simp only [param, Matrix.cons_val]
      simp
      linear_combination (-(√2 / 4)) * h2
  · have hR : √(1 ^ 4 - 11 * 1 ^ 2 * (1 / 2) ^ 2 + 32 * (1 / 2) ^ 4) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1 / 8, ?_⟩
    ext i
    fin_cases i
    · simp [param]
      norm_num
    · simp only [param, Matrix.cons_val_zero, Matrix.cons_val_one, hR]
      simp
      norm_num
    · simp [param]
      norm_num
  · refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [param]

end GhostRealAux

/-- **Proposition 6.2**, the three arcs: the ghost curve in the real affine plane is homeomorphic to
three disjoint copies of the line. By `ghostLocus_eq` and `infinity_distinct` it is what remains of
the real locus of the projective closure when the three points at infinity are removed. -/
theorem ghost_arcs : Nonempty ({p : ℝ × ℝ // ghostPoly p.1 p.2 = 0} ≃ₜ Fin 3 × ℝ) := by
  have := GhostRealAux.t2Space_projectivization ℝ (Fin 3)
  have := GhostRealAux.compactSpace_projectivization (Fin 2 → ℝ)
  have hab : √2 / 4 < 1 / 2 := by
    have : √2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    linarith
  obtain ⟨g, hg, hgr⟩ := GhostRealAux.exists_isOpenEmbedding_compl_pair hab
  have h1 := (ghostProj_isHomeomorph.isEmbedding.comp
    affinePoint_isOpenEmbedding.isEmbedding).homeomorphImage {p | ghostPoly p.1 p.2 = 0}
  have h2 := ((GhostRealAux.continuous_paramProj.isClosedEmbedding
    GhostRealAux.paramProj_injective).isEmbedding.comp
      (GhostRealAux.lineChart_isOpenEmbedding.isEmbedding.comp hg.isEmbedding)).toHomeomorph
  refine ⟨h1.trans ((Homeomorph.setCongr ?_).trans h2.symm)⟩
  have h3 : GhostRealAux.lineChart '' {√2 / 4, 1 / 2}ᶜ = {GhostRealAux.lineChart (√2 / 4),
      GhostRealAux.lineChart (1 / 2), .mk ℝ ![0, 1] GhostRealAux.vec_one_ne_zero}ᶜ := by
    rw [Set.image_compl_eq_range_sdiff_image GhostRealAux.lineChart_isOpenEmbedding.injective,
      GhostRealAux.range_lineChart, Set.image_pair]
    ext P
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨hU, hV, hUV⟩ := ghostProj_infinity ℝ
  obtain ⟨hU', hV', hUV'⟩ := GhostRealAux.paramProj_infinity
  rw [Set.image_comp, image_affine_ghost, Set.image_sdiff (ghostProj_bijective ℝ).injective,
    ghostProj_image, Set.range_comp, Set.range_comp, hgr, h3,
    Set.image_compl_eq_range_sdiff_image GhostRealAux.paramProj_injective,
    GhostRealAux.range_paramProj]
  simp only [Set.image_insert_eq, Set.image_singleton, hU, hV, hUV, hU', hV', hUV']

end PeriodicPoints
