/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.MvPolynomial.Sphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.HarmonicExtensions
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Integrals of polynomials over the unit sphere

Let `S` be the unit sphere of the Euclidean space `ℝⁿ = EuclideanSpace ℝ σ`, `n = card σ`,
carrying the surface measure `μ.toSphere` of an additive Haar measure `μ`, and let
`sphereEval p` be the restriction of a real polynomial `p` to `S`. This file integrates
homogeneous polynomials over `S`, and deduces that the restrictions of harmonic homogeneous
polynomials of different degrees, the spherical harmonics of different degrees, are orthogonal
in `L²(S)`:

`∫_S p q = 0` for `p ∈ H_l`, `q ∈ H_m`, `l ≠ m`.

The argument is algebraic apart from one analytic input, the mean-value property of harmonic
functions: a harmonic homogeneous polynomial of positive degree vanishes at the origin, so its
integral over `S` vanishes. Since `r² = 1` on `S`, the Fischer decomposition
`P_(e+2) = H_(e+2) ⊕ r² P_e` then reduces the integral of a homogeneous polynomial to the
integral of one of lower degree. In odd degree it vanishes. In degree `2 k` this gives
**Pizzetti's formula**

`(∏_{j < k} 2 (j + 1) (n + 2 j)) ∫_S p = |S| Δ ^ k p`,

where `Δ ^ k p` is a constant and `|S|` the total surface measure, because `Δ ^ (k + 1)`
carries `r² q` to `2 (k + 1) (n + 2 k) Δ ^ k q` for `q ∈ P_(2 k)`. For harmonic `p ∈ H_l` and
`q ∈ H_m` with `l ≠ m`, the product `p q` is homogeneous of degree `l + m`. If `l + m = 2 k`,
then `min l m < k`, so `Δ ^ k (p q) = 0` and Pizzetti's formula gives `∫_S p q = 0`.

## Main statements

* `MvPolynomial.integral_sphereEval_of_laplacian_eq_zero`: the mean-value property, the integral
  over `S` of a harmonic polynomial `p` is `|S| p(0)`.
* `MvPolynomial.integral_sphereEval_eq_zero_of_mem_harmonicSubmodule`: the integral over `S` of
  a harmonic homogeneous polynomial of positive degree is zero.
* `MvPolynomial.IsHomogeneous.integral_sphereEval_eq_zero_of_odd`: the integral over `S` of a
  homogeneous polynomial of odd degree is zero.
* `MvPolynomial.IsHomogeneous.prod_mul_integral_sphereEval`: Pizzetti's formula.
* `MvPolynomial.integral_sphereEval_mul_eq_zero_of_ne`: spherical harmonics of different degrees
  are orthogonal.
* `MvPolynomial.sphereEval_card_nsmul_X_mul_X_sub_ite_normSq_apply`: the value of the traceless
  quadratic `n Xᵢ Xⱼ - δᵢⱼ r²` at a point `x` of `S` is `n xᵢ xⱼ - δᵢⱼ x ⬝ x`.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5 (the orthogonality of spherical harmonics of different degrees).
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press (1971), Chapter IV, Section 2.
* P. Pizzetti, *Sulla media dei valori che una funzione dei punti dello spazio assume alla
  superficie di una sfera*, Rendiconti della Reale Accademia dei Lincei 18 (1909) 182–185.
-/

public section

open MeasureTheory Metric Set

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure]

/-- **The mean-value property for harmonic polynomials.** The integral over the unit sphere of a
harmonic polynomial `p` is `|S| p(0)`, where `|S|` is the total surface measure and
`p(0) = constantCoeff p`. -/
theorem integral_sphereEval_of_laplacian_eq_zero {p : MvPolynomial σ ℝ} (hΔ : laplacian p = 0) :
    ∫ x, sphereEval p x ∂μ.toSphere = μ.toSphere.real univ * constantCoeff p := by
  have h := ((harmonicOnNhd_eval_euclidean_iff p).2 hΔ).mono (subset_univ (closedBall 0 1))
  have hmean := InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq (μ := μ) h zero_le_one
  simp only [zero_add, one_smul, WithLp.ofLp_zero, eval_zero, smul_eq_mul] at hmean
  exact (integral_congr_ae (ae_of_all _ fun x ↦ sphereEval_apply p x)).trans hmean

/-- The integral over the unit sphere of a harmonic homogeneous polynomial of positive degree is
zero, its value at the origin. -/
theorem integral_sphereEval_eq_zero_of_mem_harmonicSubmodule {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p ∈ harmonicSubmodule σ ℝ d) (hd : d ≠ 0) :
    ∫ x, sphereEval p x ∂μ.toSphere = 0 := by
  rw [mem_harmonicSubmodule_iff] at hp
  rw [integral_sphereEval_of_laplacian_eq_zero μ hp.2, constantCoeff_eq,
    hp.1.coeff_eq_zero (by simpa using hd.symm), mul_zero]

/-- The integral over the unit sphere of `h + r² q`, for `h` harmonic and homogeneous of positive
degree, is the integral of `q`. -/
private theorem integral_sphereEval_add_normSq_mul {h q : MvPolynomial σ ℝ} {d : ℕ}
    (hh : h ∈ harmonicSubmodule σ ℝ d) (hd : d ≠ 0) :
    ∫ x, sphereEval (h + normSq σ ℝ * q) x ∂μ.toSphere = ∫ x, sphereEval q x ∂μ.toSphere := by
  simp_rw [map_add, add_apply]
  rw [integral_add ((sphereEval _).integrable _) ((sphereEval _).integrable _),
    integral_sphereEval_eq_zero_of_mem_harmonicSubmodule μ hh hd, zero_add, map_mul,
    sphereEval_normSq, one_mul]

/-- The integral over the unit sphere of a homogeneous polynomial of odd degree is zero. -/
theorem IsHomogeneous.integral_sphereEval_eq_zero_of_odd {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (hd : Odd d) : ∫ x, sphereEval p x ∂μ.toSphere = 0 := by
  obtain ⟨k, rfl⟩ := hd
  induction k generalizing p with
  | zero =>
    exact integral_sphereEval_eq_zero_of_mem_harmonicSubmodule μ
      (mem_harmonicSubmodule_iff.2 ⟨hp, hp.laplacian_eq_zero_of_le_one le_rfl⟩) one_ne_zero
  | succ k ih =>
    have hp' : p.IsHomogeneous (2 * k + 1 + 2) := (by omega : 2 * (k + 1) + 1 = 2 * k + 1 + 2) ▸ hp
    obtain ⟨h, q, hh, hq, rfl⟩ := hp'.exists_eq_add_normSq_mul
    rw [integral_sphereEval_add_normSq_mul μ hh (by omega), ih hq]

/-- **Pizzetti's formula.** For a homogeneous polynomial `p` of degree `2 k` in `n` variables,
`Δ ^ k p` is a constant, and the integral of `p` over the unit sphere satisfies
`(∏_{j < k} 2 (j + 1) (n + 2 j)) ∫_S p = |S| Δ ^ k p`, where `|S|` is the total surface
measure. -/
theorem IsHomogeneous.prod_mul_integral_sphereEval {p : MvPolynomial σ ℝ} {k : ℕ}
    (hp : p.IsHomogeneous (2 * k)) :
    (∏ j ∈ Finset.range k, (2 * (j + 1) * (Fintype.card σ + 2 * j) : ℝ)) *
        ∫ x, sphereEval p x ∂μ.toSphere =
      μ.toSphere.real univ * constantCoeff ((laplacian ^ k) p) := by
  induction k generalizing p with
  | zero =>
    rw [mul_zero, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp]
    simp [mul_comm]
  | succ k ih =>
    have hp' : p.IsHomogeneous (2 * k + 2) := (by omega : 2 * (k + 1) = 2 * k + 2) ▸ hp
    obtain ⟨h, q, hh, hq, rfl⟩ := hp'.exists_eq_add_normSq_mul
    have hΔ : (laplacian ^ (k + 1)) (h + normSq σ ℝ * q) =
        (2 * (k + 1) * (Fintype.card σ + 2 * k)) • (laplacian ^ k) q := by
      rw [map_add, hq.laplacian_pow_succ_normSq_mul_eq_nsmul, pow_succ, mul_apply_eq_comp,
        (mem_harmonicSubmodule_iff.1 hh).2, map_zero, zero_add]
    rw [integral_sphereEval_add_normSq_mul μ hh (by omega), hΔ, map_nsmul, nsmul_eq_mul,
      Finset.prod_range_succ, mul_right_comm, ih hq]
    push_cast
    ring

/-- The integral over the unit sphere of a homogeneous polynomial `p` of degree `2 k` with
`Δ ^ k p = 0` vanishes. -/
theorem IsHomogeneous.integral_sphereEval_eq_zero_of_laplacian_pow_eq_zero
    {p : MvPolynomial σ ℝ} {k : ℕ} (hp : p.IsHomogeneous (2 * k)) (hΔ : (laplacian ^ k) p = 0) :
    ∫ x, sphereEval p x ∂μ.toSphere = 0 := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp [μ.toSphere_eq_zero_iff.2 inferInstance]
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h := hp.prod_mul_integral_sphereEval μ
  rw [hΔ, map_zero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ ↦ by positivity)

/-- **Orthogonality of spherical harmonics of different degrees.** If `p` and `q` are harmonic
homogeneous polynomials of degrees `l ≠ m`, their restrictions to the unit sphere are orthogonal:
`∫_S p q = 0`. -/
theorem integral_sphereEval_mul_eq_zero_of_ne {p q : MvPolynomial σ ℝ} {l m : ℕ}
    (hp : p ∈ harmonicSubmodule σ ℝ l) (hq : q ∈ harmonicSubmodule σ ℝ m) (hlm : l ≠ m) :
    ∫ x, sphereEval p x * sphereEval q x ∂μ.toSphere = 0 := by
  rw [mem_harmonicSubmodule_iff] at hp hq
  have hpq := hp.1.mul hq.1
  simp_rw [← mul_apply, ← map_mul]
  rcases Nat.even_or_odd (l + m) with ⟨k, hk⟩ | hodd
  · refine IsHomogeneous.integral_sphereEval_eq_zero_of_laplacian_pow_eq_zero μ (k := k)
      (by rwa [two_mul, ← hk]) ?_
    rcases lt_or_gt_of_ne hlm with h | h
    · exact hp.1.laplacian_pow_mul_eq_zero hp.2 hq.2 (by omega)
    · rw [mul_comm]
      exact hq.1.laplacian_pow_mul_eq_zero hq.2 hp.2 (by omega)
  · exact hpq.integral_sphereEval_eq_zero_of_odd μ hodd

/-- The value of the traceless quadratic `n Xᵢ Xⱼ - δᵢⱼ r²` in `n = card σ` variables at a point
`x` of the unit sphere is `n xᵢ xⱼ - δᵢⱼ x ⬝ x`. -/
theorem sphereEval_card_nsmul_X_mul_X_sub_ite_normSq_apply [DecidableEq σ] (i j : σ)
    (x : sphere (0 : EuclideanSpace ℝ σ) 1) :
    sphereEval (Fintype.card σ • (X i * X j) - (if i = j then normSq σ ℝ else 0)) x =
      Fintype.card σ * (x : EuclideanSpace ℝ σ) i * (x : EuclideanSpace ℝ σ) j -
        if i = j then (x : EuclideanSpace ℝ σ).ofLp ⬝ᵥ (x : EuclideanSpace ℝ σ).ofLp else 0 := by
  rw [sphereEval_apply]
  simpa only [RingHom.id_apply, Algebra.algebraMap_self] using
    eval_ringHom_card_nsmul_X_mul_X_sub_ite_normSq (RingHom.id ℝ) (x : EuclideanSpace ℝ σ).ofLp i j

end MvPolynomial
