module

public import PeriodicPoints.PeriodN

/-!
# Section 4: the `(u, v)`-model and the dictionary

The coordinates `u_n = x_n + x_{n+1}` and `v_n = x_n + x_{n+2}` of an orbit of `f_c`, the rational
map `G` of the `(u, v)`-plane, and Theorem 4.1, the dictionary between the orbits of `f_c` and
those of `G`. The theorem is stated over every field of characteristic `0`, as in the paper.

`G` is defined where `u ≠ 0`. Functions of Lean are total, and `G (0, v)` has the value `(0, 0)`
because a quotient by `0` is `0`. This value means nothing, and `HasExactPeriodG` excludes it.
-/

@[expose] public section

namespace PeriodicPoints

variable {K : Type*} [Field K]

/-- The sums `u_n = x_n + x_{n+1}` of consecutive points of the orbit of `x₀`: the first half of
(4.1). -/
def uSeq (c x₀ : K) (n : ℕ) : K := orbit c x₀ n + orbit c x₀ (n + 1)

/-- The sums `v_n = x_n + x_{n+2}`: the second half of (4.1). -/
def vSeq (c x₀ : K) (n : ℕ) : K := orbit c x₀ n + orbit c x₀ (n + 2)

theorem uSeq_zero (c x₀ : K) : uSeq c x₀ 0 = x₀ + quadMap c x₀ := rfl

theorem vSeq_zero (c x₀ : K) : vSeq c x₀ 0 = x₀ + quadMap c (quadMap c x₀) := rfl

/-- The rational map `G` of (4.2),
`G(u, v) = ((-u + v + uv) / u, (u² - u + v - u²v - uv + uv² + v²) / u)`.
It is defined for `u ≠ 0`; the value `(0, 0)` which Lean gives to `G (0, v)` means nothing. -/
def G (p : K × K) : K × K :=
  ((-p.1 + p.2 + p.1 * p.2) / p.1,
    (p.1 ^ 2 - p.1 + p.2 - p.1 ^ 2 * p.2 - p.1 * p.2 + p.1 * p.2 ^ 2 + p.2 ^ 2) / p.1)

/-- The point `p` has exact period `n ≥ 1` for the rational map `G`: the iterates
`p, G p, …, G^{n-1} p` avoid the line `u = 0`, on which `G` is not defined, and `n` is the least
positive integer with `Gⁿ p = p`. -/
def HasExactPeriodG (n : ℕ) (p : K × K) : Prop :=
  (∀ k < n, (G^[k] p).1 ≠ 0) ∧ Function.minimalPeriod G p = n

/-- For `n ≥ 2` the values which mean nothing do no harm: a point with minimal period `n` for the
total function `G` never meets the line `u = 0`, because `G (0, v) = (0, 0)` is a fixed point. -/
theorem hasExactPeriodG_iff {n : ℕ} (hn : 2 ≤ n) {p : K × K} :
    HasExactPeriodG n p ↔ Function.minimalPeriod G p = n := by
  refine ⟨fun h => h.2, fun h => ⟨fun k _ hk => ?_, h⟩⟩
  -- otherwise the next iterate is the fixed point `(0, 0)`
  have hp : p ∈ Function.periodicPts G :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
  have h0 : ∀ q : K × K, q.1 = 0 → G q = (0, 0) := fun q hq => by simp [G, hq]
  have h1 : Function.minimalPeriod G (G^[k + 1] p) = 1 := by
    rw [Function.iterate_succ_apply', h0 _ hk]
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 (h0 _ rfl)
  rw [Function.minimalPeriod_apply_iterate hp] at h1
  omega

/-! ## Theorem 4.1 -/

/-- The first step in the proof of Theorem 4.1: `v_n = u_n² + u_n - 2 u_n x_n`. -/
theorem vSeq_eq (c x₀ : K) (n : ℕ) :
    vSeq c x₀ n = uSeq c x₀ n ^ 2 + uSeq c x₀ n - 2 * uSeq c x₀ n * orbit c x₀ n := by
  have h : orbit c x₀ (n + 2) = orbit c x₀ (n + 1) ^ 2 + c := orbit_succ c x₀ (n + 1)
  rw [uSeq, vSeq, h, orbit_succ c x₀ n]
  ring

/-- The formulas (4.6) for two consecutive points of the orbit, when `u_n ≠ 0`. -/
theorem orbit_eq_of_uSeq_ne_zero [CharZero K] {c x₀ : K} {n : ℕ} (hu : uSeq c x₀ n ≠ 0) :
    orbit c x₀ n = (uSeq c x₀ n ^ 2 + uSeq c x₀ n - vSeq c x₀ n) / (2 * uSeq c x₀ n) ∧
      orbit c x₀ (n + 1) =
        (uSeq c x₀ n ^ 2 - uSeq c x₀ n + vSeq c x₀ n) / (2 * uSeq c x₀ n) := by
  have h2 : 2 * uSeq c x₀ n ≠ 0 := mul_ne_zero two_ne_zero hu
  have hv := vSeq_eq c x₀ n
  have h1 : orbit c x₀ (n + 1) = uSeq c x₀ n - orbit c x₀ n := (add_sub_cancel_left _ _).symm
  constructor
  · rw [eq_div_iff h2, hv]
    ring
  · rw [eq_div_iff h2, hv, h1]
    ring

/-- **Theorem 4.1**, the formulas (4.3), (4.4), and (4.5): if `u = x₀ + x₁ ≠ 0` and `v = x₀ + x₂`,
then `u` and `v` determine `x₀`, `x₁`, and `c`. -/
theorem dictionary_formulas [CharZero K] {c x₀ u v : K} (hu : u = uSeq c x₀ 0)
    (hv : v = vSeq c x₀ 0) (hu0 : u ≠ 0) :
    x₀ = (u ^ 2 + u - v) / (2 * u) ∧
      orbit c x₀ 1 = (u ^ 2 - u + v) / (2 * u) ∧
      c = (-u ^ 4 + u ^ 2 * (2 * v - 3) - v ^ 2 + 4 * u * v) / (4 * u ^ 2) := by
  subst hu hv
  obtain ⟨h0, h1⟩ := orbit_eq_of_uSeq_ne_zero hu0
  refine ⟨h0, h1, ?_⟩
  have h4 : 4 * uSeq c x₀ 0 ^ 2 ≠ 0 := by simp [hu0]
  have hc : c = uSeq c x₀ 0 - x₀ - x₀ ^ 2 := by
    rw [uSeq_zero, quadMap]
    ring
  rw [eq_div_iff h4, vSeq_eq, orbit_zero]
  linear_combination 4 * uSeq c x₀ 0 ^ 2 * hc

/-- The converse of the formulas (4.3), (4.4), and (4.5): every pair `(u, v)` with `u ≠ 0` belongs
to the point `x₀` and the parameter `c` which the formulas give. The proof of Lemma 6.1 uses
this. -/
theorem dictionary_inverse [CharZero K] {c x₀ u v : K} (hu : u ≠ 0)
    (hx : x₀ = (u ^ 2 + u - v) / (2 * u))
    (hc : c = (-u ^ 4 + u ^ 2 * (2 * v - 3) - v ^ 2 + 4 * u * v) / (4 * u ^ 2)) :
    uSeq c x₀ 0 = u ∧ vSeq c x₀ 0 = v ∧ orbit c x₀ 1 = (u ^ 2 - u + v) / (2 * u) := by
  have h1 : orbit c x₀ 1 = (u ^ 2 - u + v) / (2 * u) := by
    rw [orbit_one, quadMap, hc, hx]
    field_simp
    ring
  have hu0 : uSeq c x₀ 0 = u := by
    rw [uSeq, zero_add, orbit_zero, h1, hx]
    field_simp
    ring
  refine ⟨hu0, ?_, h1⟩
  rw [vSeq_eq, hu0, orbit_zero, hx]
  field_simp
  ring

/-- **Theorem 4.1**, the recursion: `(u_{n+1}, v_{n+1}) = G(u_n, v_n)` for every `n` with
`u_n ≠ 0`. -/
theorem dictionary_recursion [CharZero K] {c x₀ : K} {n : ℕ} (hu : uSeq c x₀ n ≠ 0) :
    (uSeq c x₀ (n + 1), vSeq c x₀ (n + 1)) = G (uSeq c x₀ n, vSeq c x₀ n) := by
  have hv := vSeq_eq c x₀ n
  have h1 : orbit c x₀ (n + 1) = uSeq c x₀ n - orbit c x₀ n := (add_sub_cancel_left _ _).symm
  have h2 : orbit c x₀ (n + 1 + 1) = vSeq c x₀ n - orbit c x₀ n := (add_sub_cancel_left _ _).symm
  have hu1 : uSeq c x₀ (n + 1) = uSeq c x₀ n + vSeq c x₀ n - 2 * orbit c x₀ n := by
    rw [uSeq, h1, h2]
    ring
  -- the factorization (5.6), which is `vSeq_eq` for `n + 1`
  have hv1 : vSeq c x₀ (n + 1) = uSeq c x₀ (n + 1) * (1 + vSeq c x₀ n - uSeq c x₀ n) := by
    rw [vSeq_eq, h1, hu1]
    ring
  refine Prod.ext ?_ ?_
  · refine (eq_div_iff hu).2 ?_
    rw [hu1]
    linear_combination -hv
  · refine (eq_div_iff hu).2 ?_
    rw [hv1, hu1]
    linear_combination -(1 + vSeq c x₀ n - uSeq c x₀ n) * hv

/-- **Theorem 4.1**, the iterates: `(u_n, v_n) = Gⁿ(u, v)` when `u₀, …, u_{n-1}` are not zero,
where `(u, v) = (u₀, v₀)`. -/
theorem dictionary_iterate [CharZero K] {c x₀ : K} {n : ℕ} (hu : ∀ k < n, uSeq c x₀ k ≠ 0) :
    (uSeq c x₀ n, vSeq c x₀ n) = G^[n] (uSeq c x₀ 0, vSeq c x₀ 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih fun k hk => hu k (hk.trans n.lt_succ_self),
      dictionary_recursion (hu n n.lt_succ_self)]

namespace UVModelAux

/-- If `u_k = 0`, then `x_{k+1}` is a fixed point of `f_c`. -/
theorem isFixedPt_orbit_of_uSeq_eq_zero {c x₀ : K} {k : ℕ} (h : uSeq c x₀ k = 0) :
    Function.IsFixedPt (quadMap c) (orbit c x₀ (k + 1)) := by
  -- `f_c` takes the same value at `x_k` and at `x_{k+1} = -x_k`
  have h1 : orbit c x₀ (k + 1) = -orbit c x₀ k := eq_neg_of_add_eq_zero_right h
  calc quadMap c (orbit c x₀ (k + 1)) = orbit c x₀ k ^ 2 + c := by rw [h1, quadMap, neg_sq]
    _ = orbit c x₀ (k + 1) := (orbit_succ c x₀ k).symm

/-- If `x₀` is a periodic point of `f_c` with `u₀ ≠ 0`, then no `u_k` is zero. -/
theorem uSeq_ne_zero_of_mem_periodicPts {c x₀ : K}
    (hx : x₀ ∈ Function.periodicPts (quadMap c)) (hu : uSeq c x₀ 0 ≠ 0) (k : ℕ) :
    uSeq c x₀ k ≠ 0 := by
  intro hk
  -- otherwise the exact period is `1`, and all points of the orbit are `x₀`
  have h1 : Function.minimalPeriod (quadMap c) x₀ = 1 :=
    (Function.minimalPeriod_apply_iterate hx (k + 1)).symm.trans
      (Function.minimalPeriod_eq_one_iff_isFixedPt.2 (isFixedPt_orbit_of_uSeq_eq_zero hk))
  have h2 : ∀ j, orbit c x₀ j = x₀ :=
    (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1).iterate
  rw [uSeq, h2, h2] at hk hu
  exact hu hk

/-- When `u₀ ≠ 0`, the orbit of `x₀` returns to `x₀` after `m` steps if and only if
`(u_m, v_m) = (u₀, v₀)`. -/
theorem uSeq_vSeq_eq_iff [CharZero K] {c x₀ : K} (hu : uSeq c x₀ 0 ≠ 0) (m : ℕ) :
    (uSeq c x₀ m, vSeq c x₀ m) = (uSeq c x₀ 0, vSeq c x₀ 0) ↔ orbit c x₀ m = x₀ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [(orbit_eq_of_uSeq_ne_zero (h1.trans_ne hu)).1, h1, h2,
      ← (orbit_eq_of_uSeq_ne_zero hu).1, orbit_zero]
  · intro h
    have key : ∀ j, orbit c x₀ (m + j) = orbit c x₀ j := fun j => by
      rw [orbit, add_comm, Function.iterate_add_apply]
      exact congrArg _ h
    exact Prod.ext (congrArg₂ (· + ·) (key 0) (key 1)) (congrArg₂ (· + ·) (key 0) (key 2))

/-- If `x₀` is a periodic point of `f_c` with `u₀ ≠ 0`, then the exact period of `(u₀, v₀)` for `G`
is the exact period of `x₀` for `f_c`. -/
theorem minimalPeriod_G [CharZero K] {c x₀ : K} (hx : x₀ ∈ Function.periodicPts (quadMap c))
    (hu : uSeq c x₀ 0 ≠ 0) :
    Function.minimalPeriod G (uSeq c x₀ 0, vSeq c x₀ 0) =
      Function.minimalPeriod (quadMap c) x₀ := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun m => ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt,
    ← dictionary_iterate fun k _ => uSeq_ne_zero_of_mem_periodicPts hx hu k]
  exact uSeq_vSeq_eq_iff hu m

end UVModelAux

/-- **Theorem 4.1**, the exact periods. Let `u₀ ≠ 0` and `n ≥ 1`. Then `x₀` has exact period `n` for
`f_c` if and only if `(u₀, v₀)` has exact period `n` for `G` and the first coordinates
`u₀, …, u_{n-1}` are not zero. -/
theorem dictionary_period [CharZero K] {c x₀ : K} (hu : uSeq c x₀ 0 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Function.minimalPeriod (quadMap c) x₀ = n ↔
      Function.minimalPeriod G (uSeq c x₀ 0, vSeq c x₀ 0) = n ∧ ∀ k < n, uSeq c x₀ k ≠ 0 := by
  constructor
  · intro h
    have hx : x₀ ∈ Function.periodicPts (quadMap c) :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
    exact ⟨(UVModelAux.minimalPeriod_G hx hu).trans h,
      fun k _ => UVModelAux.uSeq_ne_zero_of_mem_periodicPts hx hu k⟩
  · rintro ⟨h, hne⟩
    have h1 : G^[n] (uSeq c x₀ 0, vSeq c x₀ 0) = (uSeq c x₀ 0, vSeq c x₀ 0) := by
      conv_lhs => rw [← h, Function.iterate_minimalPeriod]
    have hx : x₀ ∈ Function.periodicPts (quadMap c) :=
      ⟨n, hn, (UVModelAux.uSeq_vSeq_eq_iff hu n).1 ((dictionary_iterate hne).trans h1)⟩
    exact (UVModelAux.minimalPeriod_G hx hu).symm.trans h

/-- The exact periods of Theorem 4.1 with the notion `HasExactPeriodG`, which asks that the iterates
of `G` are defined. -/
theorem dictionary_hasExactPeriodG [CharZero K] {c x₀ : K} (hu : uSeq c x₀ 0 ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    Function.minimalPeriod (quadMap c) x₀ = n ↔
      HasExactPeriodG n (uSeq c x₀ 0, vSeq c x₀ 0) := by
  rw [dictionary_period hu hn, HasExactPeriodG, and_comm]
  refine and_congr_left fun _ => ⟨fun h k hk => ?_, fun h k => ?_⟩
  · rw [← dictionary_iterate fun j hj => h j (hj.trans hk)]
    exact h k hk
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 := h k hk
      rwa [← dictionary_iterate fun j hj => ih j hj (hj.trans hk)] at h1

end PeriodicPoints
