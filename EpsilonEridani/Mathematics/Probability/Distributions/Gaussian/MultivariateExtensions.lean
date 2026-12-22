/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import EpsilonEridani.Mathematics.Probability.Distributions.Gaussian.BasicExtensions
public import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Moments and the characteristic function of the standard and multivariate Gaussians

Mathlib's standard Gaussian measure `stdGaussian E` on a finite-dimensional real inner product
space has independent standard normal coordinates in any orthonormal basis. This file computes
the second moment `∫ (L x)² ∂(stdGaussian E) = ‖L‖²` of a continuous linear functional `L`
(`ProbabilityTheory.integral_dual_sq_stdGaussian`); its case `L = innerSL ℝ v`, the second moment
`∫ ⟪v, x⟫² ∂(stdGaussian E) = ‖v‖²` of a coordinate, is TauCeti's
`TauCeti.Probability.integral_sq_inner_stdGaussian`. The second moment of the norm,
`∫ ‖x‖² ∂(stdGaussian E) = dim E`, is TauCeti's `TauCeti.Probability.integral_norm_sq_stdGaussian`;
this file gives the same moment for its image under `x ↦ σ • x`, the isotropic Gaussian of width
`σ`,
`∫ ‖x‖² ∂((stdGaussian E).map (σ • ·)) = σ² dim E`
(`ProbabilityTheory.integral_norm_sq_map_smul_stdGaussian`), whose root-mean-square norm is
`|σ| √(dim E)`; this dilated moment is the general dilation of a moment of the norm,
`MeasureTheory.integral_norm_pow_map_smul`, applied to the undilated one.

The characteristic function of the image under `x ↦ σ • x` — in physics the form factor of the
isotropic Gaussian charge distribution of width `σ` — decays as a Gaussian in the momentum:
`charFun ((stdGaussian E).map (σ • ·)) t = exp (-σ² ‖t‖² / 2)`
(`ProbabilityTheory.charFun_map_smul_stdGaussian`), with modulus `exp (-σ² ‖t‖² / 2)`
(`ProbabilityTheory.norm_charFun_map_smul_stdGaussian`), which departs from one by at most
`σ² ‖t‖² / 2` (`ProbabilityTheory.one_sub_norm_charFun_map_smul_stdGaussian_le`), and squared
modulus `exp (-σ² ‖t‖²)` (`ProbabilityTheory.norm_sq_charFun_map_smul_stdGaussian`).

For a multivariate Gaussian `multivariateGaussian m S` with positive-semidefinite covariance
parameter `S`, the fourth moment of the distance from the mean is
`∫ ‖x - m‖⁴ ∂(multivariateGaussian m S) = (tr S)² + 2 tr (S²)`
(`ProbabilityTheory.integral_norm_sub_pow_four_multivariateGaussian`). It is Isserlis' theorem for
the fourth mixed moments of the coordinates,
`TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian`, summed over pairs of
coordinates. For the isotropic law with covariance `c • 1`, `c ≥ 0`, on `EuclideanSpace ℝ ι`, the
second and fourth moments of the distance from the mean are `d c` and `d (d + 2) c²`, with `d` the
cardinality of `ι` (`ProbabilityTheory.integral_norm_sub_sq_multivariateGaussian_smul_one`,
`ProbabilityTheory.integral_norm_sub_pow_four_multivariateGaussian_smul_one`).
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A continuous linear functional `L` of the standard Gaussian has second moment `‖L‖²`:
`∫ (L x)² ∂(stdGaussian E) = ‖L‖²`. -/
@[simp]
theorem integral_dual_sq_stdGaussian (L : StrongDual ℝ E) :
    ∫ x, L x ^ 2 ∂(stdGaussian E) = ‖L‖ ^ 2 := by
  -- `L` is a centred random variable of variance `‖L‖²`
  rw [← variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian L),
    variance_dual_stdGaussian]

/-- The second moment of the standard Gaussian dilated by `σ` is `σ²` times the dimension:
`∫ ‖x‖² ∂((stdGaussian E).map (σ • ·)) = σ² dim E`. -/
@[simp]
theorem integral_norm_sq_map_smul_stdGaussian (σ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂((stdGaussian E).map (σ • ·)) = σ ^ 2 * Module.finrank ℝ E := by
  rw [integral_norm_pow_map_smul, TauCeti.Probability.integral_norm_sq_stdGaussian,
    Real.norm_eq_abs, sq_abs]

/-- The characteristic function of the standard Gaussian dilated by `σ` — in physics the form
factor of the isotropic Gaussian charge distribution of width `σ` — is the exponential of the
real number `-σ² ‖t‖² / 2`. -/
theorem charFun_map_smul_stdGaussian (σ : ℝ) (t : E) :
    charFun ((stdGaussian E).map (σ • ·)) t = Complex.exp (-(σ ^ 2 * ‖t‖ ^ 2) / 2 : ℝ) := by
  rw [charFun_map_smul, charFun_stdGaussian, ← Complex.ofReal_pow, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  congr 1
  push_cast
  ring

/-- The modulus of the characteristic function of the standard Gaussian dilated by `σ` — in
physics the modulus of the form factor of the isotropic Gaussian charge distribution of width
`σ` — is `exp (-σ² ‖t‖² / 2)`. -/
theorem norm_charFun_map_smul_stdGaussian (σ : ℝ) (t : E) :
    ‖charFun ((stdGaussian E).map (σ • ·)) t‖ = Real.exp (-(σ ^ 2 * ‖t‖ ^ 2) / 2) := by
  rw [charFun_map_smul_stdGaussian, Complex.norm_exp_ofReal]

/-- The characteristic function of the standard Gaussian dilated by `σ` departs from one by at most
`σ² ‖t‖² / 2`: `1 - ‖charFun ((stdGaussian E).map (σ • ·)) t‖ ≤ σ² ‖t‖² / 2`. -/
theorem one_sub_norm_charFun_map_smul_stdGaussian_le (σ : ℝ) (t : E) :
    1 - ‖charFun ((stdGaussian E).map (σ • ·)) t‖ ≤ σ ^ 2 * ‖t‖ ^ 2 / 2 := by
  rw [norm_charFun_map_smul_stdGaussian]
  -- `1 - exp (-y) ≤ y` for `y = σ² ‖t‖² / 2`
  linarith [Real.add_one_le_exp (-(σ ^ 2 * ‖t‖ ^ 2) / 2)]

/-- The squared modulus of the characteristic function of the standard Gaussian dilated by `σ`
decays as `exp (-σ² ‖t‖²)`; in physics this is the factor by which the coherent rate of the
isotropic Gaussian charge distribution of width `σ` is suppressed at momentum `t`. -/
theorem norm_sq_charFun_map_smul_stdGaussian (σ : ℝ) (t : E) :
    ‖charFun ((stdGaussian E).map (σ • ·)) t‖ ^ 2 = Real.exp (-(σ ^ 2 * ‖t‖ ^ 2)) := by
  rw [norm_charFun_map_smul_stdGaussian, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The fourth moment of the distance of a multivariate Gaussian law from its mean, for a
positive-semidefinite covariance parameter `S`: `E‖X - m‖⁴ = (tr S)² + 2 tr (S²)`. For the
isotropic law `S = c • 1` this is `d (d + 2) c²`
(`ProbabilityTheory.integral_norm_sub_pow_four_multivariateGaussian_smul_one`). -/
@[simp]
theorem integral_norm_sub_pow_four_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - m‖ ^ 4 ∂multivariateGaussian m S = S.trace ^ 2 + 2 * (S * S).trace := by
  -- `‖x - m‖⁴` is the double sum over coordinates of `(x i - m i)² (x j - m j)²`
  have hpt (x : EuclideanSpace ℝ ι) : ‖x - m‖ ^ 4 =
      ∑ i, ∑ j, (x i - m i) * (x i - m i) * (x j - m j) * (x j - m j) := by
    rw [(by norm_num : (4 : ℕ) = 2 * 2), pow_mul, EuclideanSpace.real_norm_sq_eq, sq,
      Finset.sum_mul_sum]
    simp only [PiLp.sub_apply, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint (i j : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (x i - m i) * (x i - m i) * (x j - m j) * (x j - m j)) (multivariateGaussian m S) := by
    convert IsGaussian.integrable_prod_clm (multivariateGaussian m S)
      (Finset.univ : Finset (Fin 4)) ![EuclideanSpace.proj i, EuclideanSpace.proj i,
        EuclideanSpace.proj j, EuclideanSpace.proj j] ![-m i, -m i, -m j, -m j] using 2 with x
    simp [Fin.prod_univ_four, sub_eq_add_neg, mul_assoc]
  -- Isserlis' theorem evaluates each term, and `S` is symmetric
  have hsymm (i j : ι) : S j i = S i j := by simpa using hS.isHermitian.apply i j
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j,
    TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian m hS]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j]; ring

/-- The mean squared distance of the isotropic multivariate Gaussian law with covariance `c • 1`,
`c ≥ 0`, from its mean is `d c`, with `d` the cardinality of `ι`. -/
theorem integral_norm_sub_sq_multivariateGaussian_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (m : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - m‖ ^ 2 ∂multivariateGaussian m (c • (1 : Matrix ι ι ℝ)) = Fintype.card ι * c := by
  rw [TauCeti.Probability.integral_norm_sub_sq_multivariateGaussian
    (Matrix.PosSemidef.one.smul hc), Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]

/-- The fourth moment of the distance of the isotropic multivariate Gaussian law with covariance
`c • 1`, `c ≥ 0`, from its mean is `d (d + 2) c²`, with `d` the cardinality of `ι`. -/
theorem integral_norm_sub_pow_four_multivariateGaussian_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (m : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - m‖ ^ 4 ∂multivariateGaussian m (c • (1 : Matrix ι ι ℝ)) =
      Fintype.card ι * (Fintype.card ι + 2) * c ^ 2 := by
  rw [integral_norm_sub_pow_four_multivariateGaussian (Matrix.PosSemidef.one.smul hc),
    Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  ring

end ProbabilityTheory
