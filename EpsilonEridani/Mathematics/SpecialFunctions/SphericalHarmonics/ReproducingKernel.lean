/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The reproducing kernel of spherical harmonics of fixed degree

The sum of products of an orthonormal basis of degree `l` is the kernel for the
orthogonal projection onto that degree. Its integral against a basis harmonic
reproduces that harmonic pointwise. Identifying this kernel with a Legendre
polynomial of the angle between its arguments is the spherical harmonic addition
theorem.

See Stein and Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
Chapter IV, Section 2.
-/

public section

open MeasureTheory

namespace EpsilonEridani

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

/-- The degree-`l` spherical harmonic reproducing kernel, written using any
orthonormal basis of the degree-`l` subspace. -/
noncomputable def sphericalHarmonicKernel (l : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  ∑ m : Fin (2 * l + 1), sphericalHarmonic μ ⟨l, m⟩ x * sphericalHarmonic μ ⟨l, m⟩ y

/-- The kernel as a sum over an orthonormal basis of degree `l`. -/
theorem sphericalHarmonicKernel_def (l : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicKernel μ l x y =
      ∑ m : Fin (2 * l + 1),
        sphericalHarmonic μ ⟨l, m⟩ x * sphericalHarmonic μ ⟨l, m⟩ y := (rfl)

/-- The kernel is symmetric in its two arguments. -/
theorem sphericalHarmonicKernel_comm (l : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicKernel μ l x y = sphericalHarmonicKernel μ l y x := by
  simp only [sphericalHarmonicKernel, mul_comm]

/-- The kernel acts on a spherical harmonic by selecting its degree and basis index. -/
private theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic_eq_sum (l : ℕ)
    (i : Σ k : ℕ, Fin (2 * k + 1))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ i y ∂μ.toSphere =
      ∑ j : Fin (2 * l + 1),
        sphericalHarmonic μ ⟨l, j⟩ x *
          if (⟨l, j⟩ : Σ k : ℕ, Fin (2 * k + 1)) = i then 1 else 0 := by
  simp only [sphericalHarmonicKernel, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [mul_assoc, integral_const_mul,
      integral_sphericalHarmonic_mul_sphericalHarmonic]
  · intro j _
    exact (by simpa only [ContinuousMap.mul_apply, mul_assoc] using
      ((sphericalHarmonic μ ⟨l, j⟩ * sphericalHarmonic μ i).integrable
        μ.toSphere).const_mul (sphericalHarmonic μ ⟨l, j⟩ x))

/-- Integrating the degree-`l` kernel against a basis spherical harmonic
recovers that harmonic. -/
theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic (l : ℕ)
    (m : Fin (2 * l + 1)) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ ⟨l, m⟩ y ∂μ.toSphere =
      sphericalHarmonic μ ⟨l, m⟩ x := by
  rw [integral_sphericalHarmonicKernel_mul_sphericalHarmonic_eq_sum]
  simp

/-- The degree-`l` kernel annihilates a spherical harmonic of any other degree. -/
theorem integral_sphericalHarmonicKernel_mul_sphericalHarmonic_of_ne
    {l k : ℕ} (h : l ≠ k) (m : Fin (2 * k + 1))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ y, sphericalHarmonicKernel μ l x y * sphericalHarmonic μ ⟨k, m⟩ y ∂μ.toSphere =
      0 := by
  rw [integral_sphericalHarmonicKernel_mul_sphericalHarmonic_eq_sum]
  simp [h]

end EpsilonEridani
