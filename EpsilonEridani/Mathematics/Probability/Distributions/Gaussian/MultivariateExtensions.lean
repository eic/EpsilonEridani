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
the second moments `∫ ⟪x, v⟫² ∂(stdGaussian E) = ‖v‖²` of the coordinates
(`ProbabilityTheory.integral_inner_sq_stdGaussian`), themselves the case `L = innerSL ℝ v` of the
second moment `∫ (L x)² ∂(stdGaussian E) = ‖L‖²` of a continuous linear functional `L`
(`ProbabilityTheory.integral_dual_sq_stdGaussian`). The second moment of the norm,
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
coordinates.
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

/-- The coordinate `⟪x, v⟫` of the standard Gaussian has second moment `‖v‖²`:
`∫ ⟪x, v⟫² ∂(stdGaussian E) = ‖v‖²`. -/
@[simp]
theorem integral_inner_sq_stdGaussian (v : E) :
    ∫ x, ⟪x, v⟫ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 := by
  -- the coordinate is the continuous linear functional `innerSL ℝ v`, up to symmetry
  simpa [real_inner_comm] using integral_dual_sq_stdGaussian (innerSL ℝ v)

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
isotropic law `S = c • 1` on `EuclideanSpace ℝ ι` this is `d (d + 2) c²`, with `d` the cardinality
of `ι`. -/
theorem integral_norm_sub_pow_four_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - m‖ ^ 4 ∂multivariateGaussian m S = S.trace ^ 2 + 2 * (S * S).trace := by
  -- `‖x - m‖⁴` is the double sum over coordinates of `(x i - m i)² (x j - m j)²`
  have hpt (x : EuclideanSpace ℝ ι) : ‖x - m‖ ^ 4 =
      ∑ i, ∑ j, (x i - m i) * (x i - m i) * (x j - m j) * (x j - m j) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, EuclideanSpace.real_norm_sq_eq, sq,
      Finset.sum_mul_sum]
    simp only [PiLp.sub_apply, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint (i j : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (x i - m i) * (x i - m i) * (x j - m j) * (x j - m j)) (multivariateGaussian m S) := by
    simpa [Fin.prod_univ_four, sub_eq_add_neg, mul_assoc] using
      IsGaussian.integrable_prod_clm (multivariateGaussian m S) (Finset.univ : Finset (Fin 4))
        ![EuclideanSpace.proj i, EuclideanSpace.proj i, EuclideanSpace.proj j,
          EuclideanSpace.proj j] ![-m i, -m i, -m j, -m j]
  -- Isserlis' theorem evaluates each term, and `S` is symmetric
  have hsymm (i j : ι) : S j i = S i j := by simpa using hS.isHermitian.apply i j
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j,
    TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian m hS]
  rw [Matrix.trace, Matrix.trace, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsymm j i]
  ring

end ProbabilityTheory
