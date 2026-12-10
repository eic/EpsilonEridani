/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Tikhonov regularisation of a bounded operator between Hilbert spaces

Let `R : E →L[𝕜] F` be a bounded operator between Hilbert spaces. The equation `R x = y` may have
no solution, many solutions, or a solution that depends discontinuously on `y`. Tikhonov
regularisation replaces it, for a parameter `μ > 0`, by the *regularised normal equation*
`(R† R + μ) x = R† y`, whose solution is the *Tikhonov regularised inverse*

  `R_μ⁻¹ y = (R† R + μ)⁻¹ R† y`.

This file constructs `R_μ⁻¹` and proves the facts that make it a regularisation:

* it exists: `R† R + μ` is invertible for every `μ > 0`, because
  `re ⟪(R† R + μ) x, x⟫ = ‖R x‖² + μ ‖x‖² ≥ μ ‖x‖²`;
* it is variationally characterised: `R_μ⁻¹ y` is the unique minimiser of the Tikhonov functional
  `x ↦ ‖R x - y‖² + μ ‖x‖²`;
* it is stable: `‖R_μ⁻¹‖ ≤ (2 √μ)⁻¹`, whatever `R` is;
* it is consistent: for data `y = R x` in the range of `R`, `R_μ⁻¹ y` converges as `μ → 0⁺` to the
  minimum-norm solution of `R x' = y`, the orthogonal projection of `x` onto `(ker R)ᗮ`; for
  injective `R` this is `x` itself.

The bias operator `R_μ⁻¹ R - 1`, the error made on exact data, has norm at most one, and on
`x = R† w` (the source condition of order one half) it is at most `√μ ‖w‖ / 2`. Consistency
follows from these two bounds, since the range of `R†` is dense in `(ker R)ᗮ`.

In deep inelastic scattering, `R` is the radiative-correction operator relating a Born cross
section to an observed one, and `R_μ⁻¹` is the regularised unfolding of a measured cross section.

## Main definitions

* `ContinuousLinearMap.tikhonovInverse R μ`: the operator `(R† R + μ)⁻¹ R† : F →L[𝕜] E`.

## Main statements

* `ContinuousLinearMap.isUnit_adjoint_comp_self_add_smul_one`: `R† R + μ` is invertible for
  `μ > 0`.
* `ContinuousLinearMap.adjoint_tikhonovInverse`: `(R_μ⁻¹)† = R (R† R + μ)⁻¹`.
* `ContinuousLinearMap.tikhonovInverse_apply_eq_iff`: `R_μ⁻¹ y` is the unique solution of the
  regularised normal equation.
* `ContinuousLinearMap.eq_tikhonovInverse_apply_iff_forall_le`: `R_μ⁻¹ y` is the unique minimiser
  of the Tikhonov functional.
* `ContinuousLinearMap.norm_tikhonovInverse_le`: `‖R_μ⁻¹‖ ≤ (2 √μ)⁻¹`.
* `ContinuousLinearMap.tikhonovInverse_comp_sub_one`: the bias `R_μ⁻¹ R - 1 = -μ (R† R + μ)⁻¹`.
* `ContinuousLinearMap.norm_tikhonovInverse_comp_sub_one_le`: `‖R_μ⁻¹ R - 1‖ ≤ 1`.
* `ContinuousLinearMap.tendsto_tikhonovInverse_apply_apply`: `R_μ⁻¹ (R x)` tends to the projection
  of `x` onto `(ker R)ᗮ` as `μ → 0⁺`.

## References

* A. N. Tikhonov and V. Y. Arsenin, *Solutions of Ill-Posed Problems*, Wiley (1977).
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer (1996),
  Chapter 5.
-/

public section

open scoped InnerProductSpace InnerProduct
open RCLike Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (R : E →L[𝕜] F) {μ : ℝ}

/-! ### The operator `R† R + μ` -/

/-- For `μ > 0` the operator `R† R + μ` is invertible. -/
theorem isUnit_adjoint_comp_self_add_smul_one (hμ : 0 < μ) : IsUnit (R† ∘L R + (μ : 𝕜) • 1) :=
  (isPositive_adjoint_comp_self R).isUnit_add_smul_one hμ

/-- For real `μ` the operator `R† R + μ` is self-adjoint. -/
theorem isSelfAdjoint_adjoint_comp_self_add_smul_one (μ : ℝ) :
    IsSelfAdjoint (R† ∘L R + (μ : 𝕜) • 1) :=
  (isPositive_adjoint_comp_self R).isSelfAdjoint.add
    ((isSelfAdjoint_iff.2 (by rw [← starRingEnd_apply, conj_ofReal])).smul (.one _))

/-- The real part of the quadratic form of `R† R + μ`, polarised:
`re ⟪R† (R a) + μ a, z⟫ = re ⟪R a, R z⟫ + μ re ⟪a, z⟫`. -/
theorem re_inner_adjoint_apply_apply_add_smul (μ : ℝ) (a z : E) :
    re ⟪(R†) (R a) + (μ : 𝕜) • a, z⟫_𝕜 = re ⟪R a, R z⟫_𝕜 + μ * re ⟪a, z⟫_𝕜 := by
  rw [inner_add_left, inner_smul_left, adjoint_inner_left, conj_ofReal, map_add, re_ofReal_mul]

/-! ### The regularised inverse -/

/-- The **Tikhonov regularised inverse** `R_μ⁻¹ = (R† R + μ)⁻¹ R†` of a bounded operator `R`
between Hilbert spaces, with regularisation parameter `μ`. It is meaningful for `μ > 0`, where
`R† R + μ` is invertible (`isUnit_adjoint_comp_self_add_smul_one`); for other `μ` the inverse is
`Ring.inverse`, which is zero on non-invertible operators. -/
noncomputable def tikhonovInverse (μ : ℝ) : F →L[𝕜] E :=
  Ring.inverse (R† ∘L R + (μ : 𝕜) • 1) ∘L R†

/-- The defining formula `R_μ⁻¹ = (R† R + μ)⁻¹ R†`, with the inverse taken by `Ring.inverse`. -/
theorem tikhonovInverse_def (μ : ℝ) :
    R.tikhonovInverse μ = Ring.inverse (R† ∘L R + (μ : 𝕜) • 1) ∘L R† := (rfl)

/-- The adjoint of the regularised inverse is `(R_μ⁻¹)† = R (R† R + μ)⁻¹`, since `R† R + μ` is
self-adjoint. -/
theorem adjoint_tikhonovInverse (μ : ℝ) :
    (R.tikhonovInverse μ)† = R ∘L Ring.inverse (R† ∘L R + (μ : 𝕜) • 1) := by
  rw [tikhonovInverse_def, adjoint_comp, adjoint_adjoint, ← ringInverse_adjoint,
    (R.isSelfAdjoint_adjoint_comp_self_add_smul_one μ).adjoint_eq]

/-- `R_μ⁻¹` solves the regularised normal equation: `(R† R + μ) R_μ⁻¹ = R†`. -/
theorem adjoint_comp_self_add_smul_one_comp_tikhonovInverse (hμ : 0 < μ) :
    (R† ∘L R + (μ : 𝕜) • 1) ∘L R.tikhonovInverse μ = R† := by
  rw [tikhonovInverse_def, ← comp_assoc, ← mul_def,
    Ring.mul_inverse_cancel _ (R.isUnit_adjoint_comp_self_add_smul_one hμ), one_def, id_comp]

/-- `R_μ⁻¹ y` is the unique solution `x` of the regularised normal equation
`R† (R x) + μ x = R† y`. -/
theorem tikhonovInverse_apply_eq_iff (hμ : 0 < μ) {y : F} {x : E} :
    R.tikhonovInverse μ y = x ↔ (R†) (R x) + (μ : 𝕜) • x = (R†) y := by
  constructor
  · rintro rfl
    simpa using DFunLike.congr_fun (R.adjoint_comp_self_add_smul_one_comp_tikhonovInverse hμ) y
  · intro h
    have hx : (R† ∘L R + (μ : 𝕜) • 1) x = (R†) y := by simpa using h
    rw [tikhonovInverse_def, comp_apply, ← hx,
      ringInverse_apply_apply (R.isUnit_adjoint_comp_self_add_smul_one hμ)]

/-- The regularised normal equation, pointwise: `R† (R (R_μ⁻¹ y)) + μ R_μ⁻¹ y = R† y`. -/
theorem adjoint_apply_apply_tikhonovInverse_apply_add_smul (hμ : 0 < μ) (y : F) :
    (R†) (R (R.tikhonovInverse μ y)) + (μ : 𝕜) • R.tikhonovInverse μ y = (R†) y :=
  (R.tikhonovInverse_apply_eq_iff hμ).1 rfl

/-! ### The variational characterisation -/

/-- The Tikhonov functional `J(x) = ‖R x - y‖² + μ ‖x‖²` splits, around `R_μ⁻¹ y`, as
`J(x) = J(R_μ⁻¹ y) + ‖R h‖² + μ ‖h‖²` with `h = x - R_μ⁻¹ y`. -/
theorem norm_apply_sub_sq_add_mul_norm_sq_eq_tikhonovInverse_add (hμ : 0 < μ) (y : F) (x : E) :
    ‖R x - y‖ ^ 2 + μ * ‖x‖ ^ 2 =
      ‖R (R.tikhonovInverse μ y) - y‖ ^ 2 + μ * ‖R.tikhonovInverse μ y‖ ^ 2 +
        (‖R (x - R.tikhonovInverse μ y)‖ ^ 2 + μ * ‖x - R.tikhonovInverse μ y‖ ^ 2) := by
  set a := R.tikhonovInverse μ y
  set h := x - a
  have hx : x = a + h := (add_sub_cancel a x).symm
  have hnormal := R.adjoint_apply_apply_tikhonovInverse_apply_add_smul hμ y
  -- the cross term `re ⟪R a - y, R h⟫ + μ re ⟪a, h⟫` is `re ⟪R† (R a - y) + μ a, h⟫ = 0`
  have hcross : re ⟪R a - y, R h⟫_𝕜 + μ * re ⟪a, h⟫_𝕜 = 0 := by
    have h0 := R.re_inner_adjoint_apply_apply_add_smul μ a h
    rw [hnormal, adjoint_inner_left] at h0
    rw [inner_sub_left, map_sub]
    linarith
  have hRx : R x - y = (R a - y) + R h := by rw [hx, map_add]; abel
  rw [hRx, hx, @norm_add_sq 𝕜, @norm_add_sq 𝕜]
  linear_combination 2 * hcross

/-- `R_μ⁻¹ y` minimises the Tikhonov functional `x ↦ ‖R x - y‖² + μ ‖x‖²`. -/
theorem norm_apply_tikhonovInverse_sub_sq_add_mul_norm_sq_le (hμ : 0 < μ) (y : F) (x : E) :
    ‖R (R.tikhonovInverse μ y) - y‖ ^ 2 + μ * ‖R.tikhonovInverse μ y‖ ^ 2 ≤
      ‖R x - y‖ ^ 2 + μ * ‖x‖ ^ 2 := by
  rw [R.norm_apply_sub_sq_add_mul_norm_sq_eq_tikhonovInverse_add hμ y x]
  have := mul_nonneg hμ.le (sq_nonneg ‖x - R.tikhonovInverse μ y‖)
  nlinarith [sq_nonneg ‖R (x - R.tikhonovInverse μ y)‖]

/-- `R_μ⁻¹ y` is the **unique** minimiser of the Tikhonov functional `x ↦ ‖R x - y‖² + μ ‖x‖²`. -/
theorem eq_tikhonovInverse_apply_iff_forall_le (hμ : 0 < μ) {y : F} {x : E} :
    x = R.tikhonovInverse μ y ↔
      ∀ z, ‖R x - y‖ ^ 2 + μ * ‖x‖ ^ 2 ≤ ‖R z - y‖ ^ 2 + μ * ‖z‖ ^ 2 := by
  refine ⟨fun hx z => hx ▸ R.norm_apply_tikhonovInverse_sub_sq_add_mul_norm_sq_le hμ y z,
    fun hmin => ?_⟩
  have hle := hmin (R.tikhonovInverse μ y)
  rw [R.norm_apply_sub_sq_add_mul_norm_sq_eq_tikhonovInverse_add hμ y x] at hle
  have hsq : μ * ‖x - R.tikhonovInverse μ y‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖R (x - R.tikhonovInverse μ y)‖]
  have : ‖x - R.tikhonovInverse μ y‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq hμ) (sq_nonneg _)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this

/-! ### Stability -/

/-- Pointwise stability of the regularised inverse: `‖R_μ⁻¹ y‖ ≤ ‖y‖ / (2 √μ)`. -/
theorem norm_tikhonovInverse_apply_le (hμ : 0 < μ) (y : F) :
    ‖R.tikhonovInverse μ y‖ ≤ ‖y‖ / (2 * √μ) := by
  have hnormal := R.adjoint_apply_apply_tikhonovInverse_apply_add_smul hμ y
  set x := R.tikhonovInverse μ y
  have hform : ‖R x‖ ^ 2 + μ * ‖x‖ ^ 2 ≤ ‖y‖ * ‖R x‖ := by
    have h := R.re_inner_adjoint_apply_apply_add_smul μ x x
    rw [hnormal, adjoint_inner_left, @inner_self_eq_norm_sq 𝕜, @inner_self_eq_norm_sq 𝕜] at h
    rw [← h]
    exact (re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsqrt : 0 < √μ := Real.sqrt_pos.2 hμ
  rw [le_div_iff₀ (by positivity)]
  have h4 : (‖x‖ * (2 * √μ)) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hμ.le]
    nlinarith [sq_nonneg (‖y‖ - 2 * ‖R x‖)]
  exact pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero |>.1 h4

/-- **Stability of Tikhonov regularisation**: `‖R_μ⁻¹‖ ≤ (2 √μ)⁻¹` for every `μ > 0`,
independently of `R`. -/
theorem norm_tikhonovInverse_le (hμ : 0 < μ) : ‖R.tikhonovInverse μ‖ ≤ (2 * √μ)⁻¹ :=
  opNorm_le_bound _ (by positivity) fun y => by
    rw [← div_eq_inv_mul]
    exact R.norm_tikhonovInverse_apply_le hμ y

/-! ### The bias and consistency -/

/-- Scaling by `-μ` with `μ ≥ 0` multiplies norms by `μ`. -/
private lemma norm_neg_ofReal_smul {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (hμ : 0 ≤ μ) (v : G) : ‖-(μ : 𝕜) • v‖ = μ * ‖v‖ := by
  rw [norm_smul, norm_neg, norm_of_nonneg hμ]

/-- The bias operator `R_μ⁻¹ R - 1`, the error of the regularised inverse on exact data, is
`-μ (R† R + μ)⁻¹`. -/
theorem tikhonovInverse_comp_sub_one (hμ : 0 < μ) :
    R.tikhonovInverse μ ∘L R - 1 = -(μ : 𝕜) • Ring.inverse (R† ∘L R + (μ : 𝕜) • 1) := by
  have hA := Ring.inverse_mul_cancel _ (R.isUnit_adjoint_comp_self_add_smul_one hμ)
  rw [tikhonovInverse_def, comp_assoc, ← mul_def]
  set A := R† ∘L R + (μ : 𝕜) • 1
  have hRR : R† ∘L R = A - (μ : 𝕜) • 1 := (add_sub_cancel_right _ _).symm
  rw [hRR, mul_sub, hA, mul_smul_comm, mul_one]
  module

/-- The bias of the regularised inverse on a vector `x`:
`R_μ⁻¹ (R x) - x = -μ (R† R + μ)⁻¹ x`. -/
theorem tikhonovInverse_apply_apply_sub (hμ : 0 < μ) (x : E) :
    R.tikhonovInverse μ (R x) - x = -(μ : 𝕜) • Ring.inverse (R† ∘L R + (μ : 𝕜) • 1) x := by
  have h := DFunLike.congr_fun (R.tikhonovInverse_comp_sub_one hμ) x
  rwa [sub_apply, comp_apply, one_apply_eq_self, smul_apply] at h

/-- The bias operator `R_μ⁻¹ R - 1`, the error of the regularised inverse on exact data, has norm
at most one. -/
theorem norm_tikhonovInverse_comp_sub_one_le (hμ : 0 < μ) :
    ‖R.tikhonovInverse μ ∘L R - 1‖ ≤ 1 := by
  rw [R.tikhonovInverse_comp_sub_one hμ, norm_neg_ofReal_smul (G := E →L[𝕜] E) hμ.le]
  calc μ * ‖Ring.inverse (R† ∘L R + (μ : 𝕜) • 1)‖ ≤ μ * μ⁻¹ :=
        mul_le_mul_of_nonneg_left
          ((isPositive_adjoint_comp_self R).norm_ringInverse_add_smul_one_le hμ) hμ.le
    _ = 1 := mul_inv_cancel₀ hμ.ne'

/-- On `x = R† w`, the range of the adjoint (the source condition of order one half), the bias
of the regularised inverse is `O(√μ)`: `‖R_μ⁻¹ (R (R† w)) - R† w‖ ≤ √μ ‖w‖ / 2`. -/
theorem norm_tikhonovInverse_apply_apply_adjoint_sub_le (hμ : 0 < μ) (w : F) :
    ‖R.tikhonovInverse μ (R ((R†) w)) - (R†) w‖ ≤ √μ * ‖w‖ / 2 := by
  have he : Ring.inverse (R† ∘L R + (μ : 𝕜) • 1) ((R†) w) = R.tikhonovInverse μ w := by
    rw [tikhonovInverse_def, comp_apply]
  have hsqrt : 0 < √μ := Real.sqrt_pos.2 hμ
  rw [R.tikhonovInverse_apply_apply_sub hμ, he, norm_neg_ofReal_smul hμ.le]
  refine (mul_le_mul_of_nonneg_left (R.norm_tikhonovInverse_apply_le hμ w) hμ.le).trans_eq ?_
  have := Real.sq_sqrt hμ.le
  field_simp
  linear_combination (-‖w‖) * this

/-- **Consistency of Tikhonov regularisation.** For exact data `y = R x`, the regularised
solution `R_μ⁻¹ y` converges as `μ → 0⁺` to the orthogonal projection of `x` onto `(ker R)ᗮ`,
which is the minimum-norm solution of `R x' = y`. -/
theorem tendsto_tikhonovInverse_apply_apply (x : E) :
    Tendsto (fun μ => R.tikhonovInverse μ (R x)) (𝓝[>] 0) (𝓝 (R.kerᗮ.starProjection x)) := by
  set p := R.kerᗮ.starProjection x
  -- `x` and its projection have the same image, since `R` ignores its kernel component
  have := R.isClosed_ker.completeSpace_coe
  have hRp : R x = R p := (DFunLike.congr_fun R.comp_starProjection_orthogonal_ker x).symm
  -- `p` lies in `(ker R)ᗮ`, the closure of the range of `R†`
  have hp : p ∈ closure (Set.range (R†)) := by
    have hmem : p ∈ R.kerᗮ := R.kerᗮ.starProjection_apply_mem x
    rw [orthogonal_ker, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
    simpa [LinearMap.coe_range] using hmem
  rw [hRp, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (by positivity)
  have hsmall : ∀ᶠ μ in 𝓝[>] (0 : ℝ), √μ * ‖w‖ / 2 < ε / 2 := by
    have : Tendsto (fun μ : ℝ => √μ * ‖w‖ / 2) (𝓝[>] 0) (𝓝 (√0 * ‖w‖ / 2)) :=
      ((Real.continuous_sqrt.tendsto 0).mul_const _ |>.div_const _).mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero, zero_mul, zero_div] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall, self_mem_nhdsWithin] with μ hμε (hμ : 0 < μ)
  rw [dist_eq_norm]
  -- split the error at `R† w`: the bias operator has norm at most one, and is `O(√μ)` on `R† w`
  have hsplit : R.tikhonovInverse μ (R p) - p =
      (R.tikhonovInverse μ ∘L R - 1) (p - (R†) w) +
        (R.tikhonovInverse μ (R ((R†) w)) - (R†) w) := by
    simp only [sub_apply, comp_apply, map_sub, one_apply_eq_self]
    abel
  have h1 : ‖(R.tikhonovInverse μ ∘L R - 1) (p - (R†) w)‖ ≤ ‖p - (R†) w‖ := by
    simpa using le_of_opNorm_le _ (R.norm_tikhonovInverse_comp_sub_one_le hμ) (p - (R†) w)
  have h2 := R.norm_tikhonovInverse_apply_apply_adjoint_sub_le hμ w
  rw [dist_eq_norm] at hw
  calc ‖R.tikhonovInverse μ (R p) - p‖
      ≤ ‖(R.tikhonovInverse μ ∘L R - 1) (p - (R†) w)‖ +
          ‖R.tikhonovInverse μ (R ((R†) w)) - (R†) w‖ := hsplit ▸ norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- For injective `R`, the regularised solution of `R x' = R x` converges to `x` as `μ → 0⁺`. -/
theorem tendsto_tikhonovInverse_apply_apply_of_injective (hR : Function.Injective R) (x : E) :
    Tendsto (fun μ => R.tikhonovInverse μ (R x)) (𝓝[>] 0) (𝓝 x) := by
  have hker : R.kerᗮ = ⊤ := by
    rw [LinearMap.ker_eq_bot.2 hR, Submodule.bot_orthogonal_eq_top]
  convert R.tendsto_tikhonovInverse_apply_apply x
  exact (Submodule.starProjection_eq_self_iff.2 (hker ▸ Submodule.mem_top)).symm

end ContinuousLinearMap
