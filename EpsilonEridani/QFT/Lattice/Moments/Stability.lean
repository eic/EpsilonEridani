/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Lattice.Moments.MomentMap
public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.ShiftedHilbertBasis
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Moments

/-!
# Truncated moment reconstruction under a smoothness bound

The first `N` Mellin moments give the first `N` coordinates in the normalized shifted
Legendre basis, by a triangular change of coordinates between monomials and Legendre
polynomials. Reconstructing in these coordinates gives an `L²` polynomial approximation.
If the weighted squared Legendre coefficients of the true density, with weights
`(n+1)^(2s)`, sum to at most `R²`, the approximation error is at most `R/(N+1)^s`,
which decreases to zero for a positive integer `s`.
Perturbations in the measured moments add an error bounded by the norm of the finite
reconstruction operator times the measurement error in the supremum norm. The operator norm in turn
has an explicit upper bound in terms of the shifted Legendre polynomial coefficients.

This smoothness condition is an additional hypothesis on the density. The inverse
problem with finitely many exact moments alone has an infinite-dimensional ambiguity.

## References

* J. A. Shohat and J. D. Tamarkin, *The Problem of Moments*, AMS (1943).
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer (1996).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Moments

open Set MeasureTheory _root_.Polynomial EpsilonEridani.Polynomial
open EpsilonEridani.QFT.Scattering.DIS.Inference.Identifiability
open scoped InnerProductSpace BigOperators NNReal ENNReal

/-- The normalized shifted Legendre coordinate of order `n`, computed from a vector of
Mellin moments of orders `1, …, N`. -/
def legendreMomentCoordinate (N : ℕ) (n : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  Real.sqrt (2 * (n : ℝ) + 1) • ∑ j : Fin N,
    ((legendre n).comp (2 * X - 1)).coeff j • ContinuousLinearMap.proj j

/-- The coordinate is the linear combination of moments given by the polynomial coefficients. -/
theorem legendreMomentCoordinate_apply (N : ℕ) (n : Fin N) (y : Fin N → ℝ) :
    legendreMomentCoordinate N n y = Real.sqrt (2 * (n : ℝ) + 1) *
      ∑ j : Fin N, ((legendre n).comp (2 * X - 1)).coeff j * y j := by
  simp [legendreMomentCoordinate]

/-- For exact moments, the triangular change of coordinates yields the true normalized
Legendre coefficient. -/
@[simp] theorem legendreMomentCoordinate_predict (N : ℕ) (n : Fin N) (f : DensityL2) :
    legendreMomentCoordinate N n (predict (truncatedMoments N) f) =
      (shiftedLegendreHilbertBasis ℝ).repr f n := by
  let p : ℝ[X] := (legendre n).comp (2 * X - 1)
  have hp : p.degree < N := by
    simp [p]
  have heval : ∀ x : ℝ, (legendre n).eval (2 * x - 1) =
      ∑ j : Fin N, p.coeff j * x ^ (j : ℕ) := by
    intro x
    calc
      _ = p.eval x := by simp [p]
      _ = _ := by
        rw [Polynomial.eval_eq_sum, ← Polynomial.sum_fin (fun j a => a * x ^ j)
          (fun _ => zero_mul _) hp]
  have hf : IntegrableOn f (Ioc (0 : ℝ) 1) :=
    (Lp.memLp f).integrable (by norm_num)
  have hi (j : Fin N) : Integrable (fun x => p.coeff j * (x ^ (j : ℕ) * f x))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hf.continuousOn_mul_of_subset (continuous_pow _).continuousOn isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self).const_mul _
  rw [legendreMomentCoordinate_apply, shiftedLegendreHilbertBasis_repr_apply]
  simp only [predict, truncatedMoments_apply, smul_eq_mul, heval, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, p]

/-- Reconstruct the degree `< N` Legendre expansion from a vector of `N` Mellin moments. -/
def reconstructMoments (N : ℕ) : (Fin N → ℝ) →L[ℝ] DensityL2 :=
  ∑ n : Fin N, (legendreMomentCoordinate N n).smulRight (shiftedLegendreHilbertBasis ℝ n)

/-- The reconstructed function is the finite sum of normalized shifted Legendre basis vectors. -/
theorem reconstructMoments_apply (N : ℕ) (y : Fin N → ℝ) :
    reconstructMoments N y = ∑ n : Fin N,
      legendreMomentCoordinate N n y • shiftedLegendreHilbertBasis ℝ n := by
  simp [reconstructMoments]

/-- A bound for the amplification of errors in the moment data, given entirely by the
coefficients of the shifted Legendre polynomials of degree less than `N`. -/
theorem norm_reconstructMoments_le (N : ℕ) :
    ‖reconstructMoments N‖ ≤ ∑ n : Fin N, Real.sqrt (2 * (n : ℝ) + 1) *
      ∑ j : Fin N, ‖((legendre n).comp (2 * X - 1)).coeff j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [reconstructMoments_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul, (shiftedLegendreHilbertBasis ℝ).orthonormal.norm_eq_one, mul_one,
    legendreMomentCoordinate_apply, norm_mul, Real.norm_eq_abs (Real.sqrt _),
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg _)

/-- The reconstruction has the inferred coefficients up through degree `N-1`, and no higher
coefficients. -/
@[simp] theorem shiftedLegendreHilbertBasis_repr_reconstructMoments (N : ℕ)
    (y : Fin N → ℝ) (n : ℕ) :
    (shiftedLegendreHilbertBasis ℝ).repr (reconstructMoments N y) n =
      if h : n < N then legendreMomentCoordinate N ⟨n, h⟩ y else 0 := by
  classical
  rw [reconstructMoments_apply, HilbertBasis.repr_apply_apply, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp
    (shiftedLegendreHilbertBasis ℝ).orthonormal, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      simp [show n ≠ (j : ℕ) by exact fun he => hj (Fin.ext he.symm)]
    · simp
  · exact Finset.sum_eq_zero fun j _ => by simp [show n ≠ (j : ℕ) by omega]

/-- Moments below the degree of a normalized shifted Legendre polynomial vanish. -/
theorem truncatedMoments_apply_shiftedLegendreHilbertBasis_of_lt (N : ℕ) (i : Fin N) {n : ℕ}
    (hi : (i : ℕ) < n) : truncatedMoments N i (shiftedLegendreHilbertBasis ℝ n) = 0 := by
  rw [truncatedMoments_apply]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, Real.sqrt (2 * n + 1) *
        (x ^ (i : ℕ) * (legendre n).eval (2 * x - 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_shiftedLegendreHilbertBasis ℝ n] with x hx
      simp only [hx, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    _ = 0 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow_mul_legendre_two_mul_sub_one_of_lt hi, mul_zero]

/-- The reconstruction reproduces every input moment, even for an arbitrary (noisy) data vector.
The high-degree part of a density is invisible to its first `N` Mellin moments. -/
@[simp] theorem predict_truncatedMoments_reconstructMoments (N : ℕ) (y : Fin N → ℝ) :
    predict (truncatedMoments N) (reconstructMoments N y) = y := by
  obtain ⟨f, rfl⟩ := predict_truncatedMoments_surjective N y
  funext i
  apply sub_eq_zero.mp
  rw [predict, predict, ← map_sub]
  let r := reconstructMoments N (predict (truncatedMoments N) f) - f
  have hs := ((shiftedLegendreHilbertBasis ℝ).hasSum_repr r).mapL (truncatedMoments N i)
  have hz (n : ℕ) : truncatedMoments N i
      ((shiftedLegendreHilbertBasis ℝ).repr r n • shiftedLegendreHilbertBasis ℝ n) = 0 := by
    rw [map_smul]
    by_cases hn : n < N
    · have hrepr : (shiftedLegendreHilbertBasis ℝ).repr r n = 0 := by
        simp only [r, map_sub, FunLike.coe_sub, Pi.sub_apply,
          shiftedLegendreHilbertBasis_repr_reconstructMoments, dite_eq_left hn,
          legendreMomentCoordinate_predict, sub_self]
      rw [hrepr, zero_smul]
    · rw [truncatedMoments_apply_shiftedLegendreHilbertBasis_of_lt N i (by omega), smul_zero]
  simpa only [hz, tsum_zero] using hs.tsum_eq.symm

/-- A ball of radius `R` in the shifted Legendre coefficient space with integer smoothness
index `s`.
Bounding all finite weighted squared sums also enforces summability of the weighted series. -/
def legendreCoefficientBall (s : ℕ) (R : ℝ≥0) : Set DensityL2 :=
  {f | ∀ t : Finset ℕ, ∑ n ∈ t, ((n : ℝ) + 1) ^ (2 * s) *
    ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2}

/-- Membership in the coefficient ball is the bound on finite weighted coefficient sums. -/
@[simp] theorem mem_legendreCoefficientBall {s : ℕ} {R : ℝ≥0} {f : DensityL2} :
    f ∈ legendreCoefficientBall s R ↔
      ∀ t : Finset ℕ, ∑ n ∈ t, ((n : ℝ) + 1) ^ (2 * s) *
        ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2 := (Iff.rfl)

/-- The omitted high-degree coefficients have `L²` norm at most `R/(N+1)^s`. -/
theorem norm_sub_reconstructMoments_predict_le (N : ℕ) {s : ℕ} {R : ℝ≥0} {f : DensityL2}
    (hf : f ∈ legendreCoefficientBall s R) :
    ‖f - reconstructMoments N (predict (truncatedMoments N) f)‖ ≤ (R : ℝ) / (N + 1) ^ s := by
  rw [← (shiftedLegendreHilbertBasis ℝ).repr.norm_map]
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (by positivity)
  intro t
  have hweight : 0 < ((N : ℝ) + 1) ^ (2 * s) := by positivity
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  simp only [Real.rpow_two]
  rw [div_pow, ← pow_mul, mul_comm s 2, le_div_iff₀ hweight, Finset.sum_mul]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (mem_legendreCoefficientBall.mp hf t)
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, shiftedLegendreHilbertBasis_repr_reconstructMoments]
  split_ifs with hn
  · rw [legendreMomentCoordinate_predict, sub_self]
    norm_num
    positivity
  · rw [sub_zero]
    have h : ((N : ℝ) + 1) ^ (2 * s) ≤ ((n : ℝ) + 1) ^ (2 * s) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show N + 1 ≤ n + 1 by omega)) _
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖)]

/-- **Stability under a coefficient smoothness bound.** For any measured vector `y` with
supremum-norm error at most `δ`, the reconstructed density differs from the true density by
at most the approximation tail plus the noise amplified by the norm of the reconstruction
operator. The smoothness radius and noise level are independent hypotheses. -/
theorem norm_sub_reconstructMoments_le (N : ℕ) {s : ℕ} {R : ℝ≥0} {f : DensityL2}
    (hf : f ∈ legendreCoefficientBall s R) (y : Fin N → ℝ) {δ : ℝ}
    (hδ : ‖predict (truncatedMoments N) f - y‖ ≤ δ) :
    ‖f - reconstructMoments N y‖ ≤ (R : ℝ) / (N + 1) ^ s + ‖reconstructMoments N‖ * δ := by
  calc
    _ ≤ ‖f - reconstructMoments N (predict (truncatedMoments N) f)‖ +
          ‖reconstructMoments N (predict (truncatedMoments N) f) - reconstructMoments N y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (norm_sub_reconstructMoments_predict_le N hf) (by
      rw [← map_sub]
      exact ((reconstructMoments N).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hδ (norm_nonneg _)))

end EpsilonEridani.QFT.Lattice.Moments
