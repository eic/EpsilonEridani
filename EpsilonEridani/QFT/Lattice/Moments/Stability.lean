/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Lattice.Moments.MomentMap
public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.ShiftedHilbertBasis
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality

/-!
# Truncated moment reconstruction under a smoothness bound

The first `N` Mellin moments give the first `N` coordinates in the normalized shifted
Legendre basis, by a triangular change of coordinates between monomials and Legendre
polynomials. On exact data, reconstruction is the coordinate projection onto polynomials
of degree less than `N`.
If the weighted squared Legendre coefficients of the true density, with weights
`(n+1)^(2s)`, sum to at most `R²`, the approximation error is at most `R/(N+1)^s`,
which decreases to zero for a positive real smoothness index `s`.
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
def shiftedLegendreMomentCoordinate (N : ℕ) (n : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  Real.sqrt (2 * (n : ℝ) + 1) • ∑ j : Fin N,
    ((shiftedLegendre n).map (Int.castRingHom ℝ)).coeff j • ContinuousLinearMap.proj j

/-- The coordinate is the linear combination of moments given by the polynomial coefficients. -/
@[simp] theorem shiftedLegendreMomentCoordinate_apply (N : ℕ) (n : Fin N) (y : Fin N → ℝ) :
    shiftedLegendreMomentCoordinate N n y = Real.sqrt (2 * (n : ℝ) + 1) *
      ∑ j : Fin N, ((shiftedLegendre n).map (Int.castRingHom ℝ)).coeff j * y j := by
  simp [shiftedLegendreMomentCoordinate]

/-- For exact moments, the triangular change of coordinates yields the true normalized
Legendre coefficient. -/
@[simp↓] theorem shiftedLegendreMomentCoordinate_predict (N : ℕ) (n : Fin N) (f : DensityL2) :
    shiftedLegendreMomentCoordinate N n (predict (truncatedMoments N) f) =
      (shiftedLegendreHilbertBasis ℝ).repr f n := by
  let p : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)
  have hp : p.degree < N := by
    simp [p, degree_map_eq_of_injective (Int.castRingHom ℝ).injective_int]
  have heval (x : ℝ) : ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      ∑ j : Fin N, p.coeff j * x ^ (j : ℕ) := calc
    _ = p.eval x := rfl
    _ = _ := by
      rw [Polynomial.eval_eq_sum, ← Polynomial.sum_fin (fun j a => a * x ^ j)
        (fun _ => zero_mul _) hp]
  have hf : IntegrableOn f (Ioc (0 : ℝ) 1) :=
    (Lp.memLp f).integrable (by norm_num)
  have hi (j : Fin N) : Integrable (fun x => p.coeff j * (x ^ (j : ℕ) * f x))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hf.continuousOn_mul_of_subset (continuous_pow _).continuousOn isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self).const_mul _
  rw [shiftedLegendreMomentCoordinate_apply, shiftedLegendreHilbertBasis_repr_apply]
  simp only [predict, truncatedMoments_apply, smul_eq_mul, heval, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, p]

/-- Reconstruct the degree `< N` Legendre expansion from a vector of `N` Mellin moments. -/
def momentReconstruction (N : ℕ) : (Fin N → ℝ) →L[ℝ] DensityL2 :=
  ∑ n : Fin N, (shiftedLegendreMomentCoordinate N n).smulRight (shiftedLegendreHilbertBasis ℝ n)

/-- The reconstructed function is the finite sum of normalized shifted Legendre basis vectors. -/
@[simp] theorem momentReconstruction_apply (N : ℕ) (y : Fin N → ℝ) :
    momentReconstruction N y = ∑ n : Fin N,
      shiftedLegendreMomentCoordinate N n y • shiftedLegendreHilbertBasis ℝ n := by
  simp [momentReconstruction]

/-- Reconstruction from exact moments is the projection onto the first `N` shifted Legendre
basis vectors. The simplifier uses this identity before expanding the finite sum. -/
@[simp↓] theorem momentReconstruction_predict_eq_projection (N : ℕ) (f : DensityL2) :
    momentReconstruction N (predict (truncatedMoments N) f) =
      (shiftedLegendreHilbertBasis ℝ).projection (Finset.range N) f := by
  simp only [momentReconstruction_apply, shiftedLegendreMomentCoordinate_predict,
    HilbertBasis.projection_eq_sum, ← HilbertBasis.repr_apply_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun n => (shiftedLegendreHilbertBasis ℝ).repr f n • shiftedLegendreHilbertBasis ℝ n) N

/-- A bound for the amplification of errors in the moment data, given entirely by the
coefficients of the shifted Legendre polynomials of degree less than `N`. -/
theorem norm_momentReconstruction_le (N : ℕ) :
    ‖momentReconstruction N‖ ≤ ∑ n : Fin N, Real.sqrt (2 * (n : ℝ) + 1) *
      ∑ j : Fin N, ‖((shiftedLegendre n).map (Int.castRingHom ℝ)).coeff j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [momentReconstruction_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  simp only [norm_smul, (shiftedLegendreHilbertBasis ℝ).orthonormal.norm_eq_one, mul_one,
    shiftedLegendreMomentCoordinate_apply, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_assoc]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Finset.sum_mul]
  gcongr with j
  exact norm_le_pi_norm y j

/-- The reconstruction has the inferred coefficients up through degree `N-1`, and no higher
coefficients. -/
@[simp↓] theorem shiftedLegendreHilbertBasis_repr_momentReconstruction (N : ℕ)
    (y : Fin N → ℝ) (n : ℕ) :
    (shiftedLegendreHilbertBasis ℝ).repr (momentReconstruction N y) n =
      if h : n < N then shiftedLegendreMomentCoordinate N ⟨n, h⟩ y else 0 := by
  classical
  rw [momentReconstruction_apply, HilbertBasis.repr_apply_apply, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp
    (shiftedLegendreHilbertBasis ℝ).orthonormal, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun he => hj (Fin.ext he.symm)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]

/-- Moments below the degree of a normalized shifted Legendre polynomial vanish. -/
theorem truncatedMoments_apply_shiftedLegendreHilbertBasis_of_lt (N : ℕ) (i : Fin N) {n : ℕ}
    (hi : (i : ℕ) < n) : truncatedMoments N i (shiftedLegendreHilbertBasis ℝ n) = 0 := by
  let p := (shiftedLegendre n).map (Int.castRingHom ℝ)
  let q : ℝ[X] := (C (1 / 2) + C (-1 / 2) * X) ^ (i : ℕ)
  have hq : q.degree < n := by
    have hlinear : (C (1 / 2) + C (-1 / 2) * X : ℝ[X]).degree = 1 := by
      simpa only [add_comm] using degree_linear (R := ℝ) (a := -1 / 2) (b := 1 / 2) (by norm_num)
    dsimp only [q]
    rw [degree_pow, hlinear]
    simpa using hi
  -- Transfer TauCeti's orthogonality to lower degrees from `[-1, 1]` to `(0, 1]`.
  have hmoment : ∫ x in Ioc (0 : ℝ) 1, x ^ (i : ℕ) * p.eval x = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    let g (x : ℝ) := q.eval x * p.eval ((1 - x) / 2)
    have h := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1) g two_ne_zero 1
    have hx (x : ℝ) : (1 - (1 - 2 * x)) / 2 = x := by ring
    have hqeval (x : ℝ) : q.eval (1 - 2 * x) = x ^ (i : ℕ) := by
      simp only [q, eval_pow, eval_add, eval_C, eval_mul, eval_X]
      congr 1
      ring
    simp only [g, hx, hqeval, mul_one, mul_zero, sub_zero, show (1 : ℝ) - 2 = -1 by norm_num] at h
    rw [h, integral_eval_mul_legP_eq_zero q hq, smul_zero]
  rw [truncatedMoments_apply]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, Real.sqrt (2 * n + 1) *
        (x ^ (i : ℕ) * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_shiftedLegendreHilbertBasis ℝ n] with x hx
      simp only [hx, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    _ = 0 := by
      rw [integral_const_mul, hmoment, mul_zero]

/-- A density with zero shifted Legendre coefficients below degree `N` has zero first
`N` Mellin moments. -/
theorem mem_blindSubspace_truncatedMoments_of_repr_eq_zero (N : ℕ) {f : DensityL2}
    (hf : ∀ n < N, (shiftedLegendreHilbertBasis ℝ).repr f n = 0) :
    f ∈ blindSubspace (truncatedMoments N) := by
  refine (mem_blindSubspace_iff _ f).2 fun i => ?_
  have hs := ((shiftedLegendreHilbertBasis ℝ).hasSum_repr f).mapL (truncatedMoments N i)
  have hz (n : ℕ) : truncatedMoments N i
      ((shiftedLegendreHilbertBasis ℝ).repr f n • shiftedLegendreHilbertBasis ℝ n) = 0 := by
    by_cases hn : n < N
    · rw [hf n hn, zero_smul, map_zero]
    · simp [truncatedMoments_apply_shiftedLegendreHilbertBasis_of_lt N i (by omega : (i : ℕ) < n)]
  simpa only [hz, tsum_zero] using hs.tsum_eq.symm

/-- The reconstruction reproduces every input moment, even for an arbitrary (noisy) data vector. -/
@[simp↓] theorem predict_truncatedMoments_momentReconstruction (N : ℕ) (y : Fin N → ℝ) :
    predict (truncatedMoments N) (momentReconstruction N y) = y := by
  -- Surjectivity lets us represent the input as exact moments of some density.
  obtain ⟨f, rfl⟩ := predict_truncatedMoments_surjective N y
  exact predict_eq_of_sub_mem_blindSubspace _ _ _
    (mem_blindSubspace_truncatedMoments_of_repr_eq_zero N fun n hn => by
      simp [momentReconstruction_predict_eq_projection, hn])

/-- The closed ball of radius `R` in the shifted Legendre coefficient space with nonnegative
real smoothness index `s`.
Bounding all finite weighted squared sums also enforces summability of the weighted series. -/
def shiftedLegendreCoefficientClosedBall (s R : ℝ≥0) : Set DensityL2 :=
  {f | ∀ t : Finset ℕ, ∑ n ∈ t, ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
    ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2}

/-- Membership in the coefficient closed ball is the bound on finite weighted coefficient sums. -/
@[simp] theorem mem_shiftedLegendreCoefficientClosedBall {s R : ℝ≥0} {f : DensityL2} :
    f ∈ shiftedLegendreCoefficientClosedBall s R ↔
      ∀ t : Finset ℕ, ∑ n ∈ t, ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
        ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2 := Iff.rfl

/-- Membership in the coefficient closed ball is equivalent to summability of the weighted
squared coefficients with total sum at most `R²`. -/
theorem mem_shiftedLegendreCoefficientClosedBall_iff_summable_and_tsum_le
    {s R : ℝ≥0} {f : DensityL2} :
    f ∈ shiftedLegendreCoefficientClosedBall s R ↔
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
        ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * (s : ℝ)) *
        ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2 ≤ (R : ℝ) ^ 2 := by
  let a (n : ℕ) :=
    ((n : ℝ) + 1) ^ (2 * (s : ℝ)) * ‖(shiftedLegendreHilbertBasis ℝ).repr f n‖ ^ 2
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  rw [mem_shiftedLegendreCoefficientClosedBall]
  constructor
  · intro h
    have hs := summable_of_sum_le ha h
    exact ⟨hs, hs.tsum_le_of_sum_le h⟩
  · rintro ⟨hs, h⟩ t
    exact (hs.sum_le_tsum t (fun n _ => ha n)).trans h

/-- The omitted high-degree coefficients have `L²` norm at most `R/(N+1)^s`. -/
theorem norm_sub_momentReconstruction_predict_le (N : ℕ) {s R : ℝ≥0} {f : DensityL2}
    (hf : f ∈ shiftedLegendreCoefficientClosedBall s R) :
    ‖f - momentReconstruction N (predict (truncatedMoments N) f)‖ ≤
      (R : ℝ) / ((N : ℝ) + 1) ^ (s : ℝ) := by
  let b := shiftedLegendreHilbertBasis ℝ
  let w (n : ℕ) := ((n : ℝ) + 1) ^ (2 * (s : ℝ))
  have hw₀ (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (by positivity) _
  obtain ⟨hsum, hbound⟩ := mem_shiftedLegendreCoefficientClosedBall_iff_summable_and_tsum_le.mp hf
  have hw (n : ℕ) (hn : n ∈ (↑(Finset.range N) : Set ℕ)ᶜ) : w N ≤ w n := by
    have hNn : N ≤ n := by simpa using hn
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
      (by positivity)
  have htail : w N * ‖b.projection (↑(Finset.range N) : Set ℕ)ᶜ f‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    (b.mul_norm_projection_sq_le _ hw (fun n _ => hw₀ n)
      (by simpa only [← HilbertBasis.repr_apply_apply] using hsum.hasSum)).trans hbound
  have hweight : w N = (((N : ℝ) + 1) ^ (s : ℝ)) ^ (2 : ℕ) := by
    simp only [w, two_mul, Real.rpow_add (by positivity : 0 < (N : ℝ) + 1), pow_two]
  have hprojection : f - (shiftedLegendreHilbertBasis ℝ).projection (Finset.range N) f =
      b.projection (↑(Finset.range N) : Set ℕ)ᶜ f := by
    rw [HilbertBasis.projection_compl]
    simp [b]
  rw [momentReconstruction_predict_eq_projection, hprojection]
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [hweight, mul_pow, mul_comm] using htail

/-- **Stability under a coefficient smoothness bound.** For any measured vector `y` with
supremum-norm error at most `δ`, the reconstructed density differs from the true density by
at most the approximation tail plus the noise amplified by the norm of the reconstruction
operator. The smoothness radius and noise level are independent hypotheses. -/
theorem norm_sub_momentReconstruction_le (N : ℕ) {s R : ℝ≥0} {f : DensityL2}
    (hf : f ∈ shiftedLegendreCoefficientClosedBall s R) (y : Fin N → ℝ) {δ : ℝ}
    (hδ : ‖predict (truncatedMoments N) f - y‖ ≤ δ) :
    ‖f - momentReconstruction N y‖ ≤
      (R : ℝ) / ((N : ℝ) + 1) ^ (s : ℝ) + ‖momentReconstruction N‖ * δ := by
  calc
    _ ≤ ‖f - momentReconstruction N (predict (truncatedMoments N) f)‖ +
          ‖momentReconstruction N (predict (truncatedMoments N) f) - momentReconstruction N y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (norm_sub_momentReconstruction_predict_le N hf) (by
      rw [← map_sub]
      exact ((momentReconstruction N).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hδ (norm_nonneg _)))

end EpsilonEridani.QFT.Lattice.Moments
