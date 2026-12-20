/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Fischer
public import EpsilonEridani.Mathematics.Analysis.MvPolynomial.SphereExtensions

/-!
# The Fischer pairing and the spherical integral

On harmonic homogeneous real polynomials of the same degree, the Fischer pairing is
proportional to the integral of the product of their restrictions to the unit sphere.
The proportionality follows from Pizzetti's formula and the Laplacian product rule.
This relates the algebraic evaluation functional represented by a zonal harmonic to the
analytic reproducing kernel of spherical harmonics.

See Axler, Bourdon and Ramey, *Harmonic Function Theory*, Chapter 5.
-/

public section

open MvPolynomial MeasureTheory Finset

namespace EpsilonEridani

variable {σ : Type*} [Fintype σ]

/-- Iterating the Laplacian on a product of two harmonic homogeneous polynomials of degree `l`
gives a constant whose value is `2^l l!` times their Fischer pairing. -/
theorem constantCoeff_laplacian_pow_mul_eq_fischerRe {l : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : p ∈ harmonicSubmodule σ ℝ l) (hq : q ∈ harmonicSubmodule σ ℝ l) :
    constantCoeff ((laplacian ^ l) (p * q)) = 2 ^ l * l.factorial * fischerRe p q := by
  rw [mem_harmonicSubmodule_iff] at hp hq
  obtain ⟨hp, hpΔ⟩ := hp
  obtain ⟨hq, hqΔ⟩ := hq
  induction l generalizing p q with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp hq
    rw [hp, hq]
    simp [fischerRe_apply]
  | succ l ih =>
    have hderiv (i : σ) : constantCoeff ((laplacian ^ l) (pderiv i p * pderiv i q)) =
        2 ^ l * l.factorial * fischerRe (pderiv i p) (pderiv i q) :=
      ih (by simpa using hp.pderiv) (by rw [laplacian_pderiv, hpΔ, map_zero])
        (by simpa using hq.pderiv) (by rw [laplacian_pderiv, hqΔ, map_zero])
    have heuler : ∑ i, fischerRe (pderiv i p) (pderiv i q) = (l + 1 : ℝ) * fischerRe p q := by
      calc
        _ = fischerRe (∑ i, X i * pderiv i p) q := by
          simp [fischerRe_X_mul_left]
        _ = _ := by
          rw [hp.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
          simp
    rw [pow_succ, mul_apply_eq_comp, laplacian_mul, hpΔ, hqΔ, zero_mul, mul_zero, zero_add,
      add_zero, two_mul, map_add, map_add, map_sum, map_sum]
    simp_rw [hderiv, ← mul_sum, heuler, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

/-- For harmonic homogeneous polynomials of degree `l`, their spherical inner product is
proportional to their Fischer pairing. The multiplier includes the total surface measure of the
unit sphere, allowing arbitrary normalization of the ambient Haar measure. -/
theorem prod_mul_integral_sphereEval_mul_eq_fischerRe
    (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure] {l : ℕ}
    {p q : MvPolynomial σ ℝ} (hp : p ∈ harmonicSubmodule σ ℝ l)
    (hq : q ∈ harmonicSubmodule σ ℝ l) :
    (∏ j ∈ range l, (2 * (j + 1) * (Fintype.card σ + 2 * j) : ℝ)) *
        ∫ x, sphereEval p x * sphereEval q x ∂μ.toSphere =
      μ.toSphere.real Set.univ * (2 ^ l * l.factorial * fischerRe p q) := by
  have hpq := (mem_harmonicSubmodule_iff.mp hp).1.mul (mem_harmonicSubmodule_iff.mp hq).1
  have hdeg : (p * q).IsHomogeneous (2 * l) := by simpa only [two_mul] using hpq
  have h := hdeg.prod_mul_integral_sphereEval μ
  simpa only [map_mul, mul_apply, constantCoeff_laplacian_pow_mul_eq_fischerRe hp hq]
    using h

end EpsilonEridani
