/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Laurent.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricCircleIntegralExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.CircleIntegralExtensions
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Circle Laurent coefficients of a continuously differentiable family

Let `F : E → ℂ → G` be a family of functions depending on a parameter in a real normed space. If
`F` is jointly smooth for the parameter in `U` and the variable on the circle of radius `ρ` about
`a`, then its circle Laurent coefficients `TauCeti.circleLaurentCoeff (F p) a ρ n` are smooth in the
parameter, and they are differentiated under the integral sign. Only the values on the circle enter:
the functions need not be holomorphic.

## Main statements

* `ContDiffOn.parametric_circleLaurentCoeff`: the coefficients of a `C^m` family are `C^m`.
* `ContDiffOn.hasFDerivAt_circleLaurentCoeff`: the derivative of a coefficient of a `C¹` family is
  the coefficient of the derivative of the family.
* `ContDiffOn.fderiv_circleLaurentCoeff_apply`: the same for the derivative in one direction.
-/

public section

open Metric Set TauCeti Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {F : E → ℂ → G} {U : Set E} {a : ℂ} {ρ : ℝ} {p : E}

/-- The integrand of a circle Laurent coefficient is as smooth as the family. -/
private theorem contDiffOn_sub_zpow_smul {m : WithTop ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a ρ)) (hρ : 0 < ρ) (j : ℤ) :
    ContDiffOn ℝ m (Function.uncurry fun q z ↦ (z - a) ^ j • F q z) (U ×ˢ sphere a |ρ|) := by
  rw [abs_of_pos hρ]
  have hne : ∀ x ∈ U ×ˢ sphere a ρ, x.2 - a ≠ 0 := fun x hx ↦
    sub_ne_zero.2 (ne_of_mem_sphere hx.2 hρ.ne')
  exact ((contDiffOn_snd.sub contDiffOn_const).zpow (.inl hne)).smul hF

/-- **Smoothness of the Laurent coefficients in a parameter.** If `(q, z) ↦ F q z` is `C^m` on
`U × C(a, ρ)` with `U` open, then every circle Laurent coefficient of `F q` on that circle is a
`C^m` function of `q ∈ U`. -/
theorem ContDiffOn.parametric_circleLaurentCoeff {m : ℕ∞}
    (hF : ContDiffOn ℝ m F.uncurry (U ×ˢ sphere a ρ)) (hU : IsOpen U) (hρ : 0 < ρ) (n : ℤ) :
    ContDiffOn ℝ m (fun q ↦ circleLaurentCoeff (F q) a ρ n) U := by
  simp only [circleLaurentCoeff_def]
  exact ((contDiffOn_sub_zpow_smul hF hρ (-n - 1)).parametric_circleIntegral hU).const_smul
    (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- **Differentiation of a Laurent coefficient in a parameter.** If `(q, z) ↦ F q z` is `C¹` on
`U × C(a, ρ)` for a neighbourhood `U` of `p`, then the derivative at `p` of a circle Laurent
coefficient of `F q` is the circle Laurent coefficient of the derivative of `F` in the parameter. -/
theorem ContDiffOn.hasFDerivAt_circleLaurentCoeff
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a ρ)) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ) (n : ℤ) :
    HasFDerivAt (fun q ↦ circleLaurentCoeff (F q) a ρ n)
      (circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p) a ρ n) p := by
  rw [← abs_of_pos hρ] at hF
  have hker : ContinuousOn (fun z ↦ (z - a) ^ (-n - 1)) (sphere a |ρ|) :=
    (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz ↦
      .inl (sub_ne_zero.2 (ne_of_mem_sphere hz (abs_pos.2 hρ.ne').ne'))
  simp only [circleLaurentCoeff_def]
  exact (hasFDerivAt_circleIntegral_smul_of_contDiffOn hU hker hF).const_smul
    (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- The derivative in the direction `v` of a circle Laurent coefficient of a `C¹` family is the
circle Laurent coefficient of the derivative of the family in the direction `v`. -/
theorem ContDiffOn.fderiv_circleLaurentCoeff_apply
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ sphere a ρ)) (hU : U ∈ 𝓝 p) (hρ : 0 < ρ) (n : ℤ) (v : E) :
    fderiv ℝ (fun q ↦ circleLaurentCoeff (F q) a ρ n) p v =
      circleLaurentCoeff (fun z ↦ fderiv ℝ (fun q ↦ F q z) p v) a ρ n := by
  have ha : a ∉ sphere a |ρ| := by simpa [eq_comm] using hρ.ne'
  have hint := ((hF.continuousOn_fderiv_uncurry_right hU).circleIntegrable
    hρ.le).sub_zpow_smul (-n - 1) ha
  rw [(hF.hasFDerivAt_circleLaurentCoeff hU hρ n).fderiv, circleLaurentCoeff_def,
    circleLaurentCoeff_def, smul_apply, ContinuousLinearMap.circleIntegral_apply hint]
  simp only [smul_apply]
