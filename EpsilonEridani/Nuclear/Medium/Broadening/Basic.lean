/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import EpsilonEridani.Mathematics.Probability.Distributions.Gaussian.MultivariateExtensions
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# Transverse-momentum broadening as a convolution semigroup in path length

A parton crossing a nuclear medium picks up transverse momentum, relative to its original
direction in the target rest frame, from successive scatterings on the constituents of the medium.
Its transverse-momentum distribution after a path length `ℓ` is a measure `law ℓ` on the transverse
plane. When successive scatterings are independent, the transverse momentum accumulated over
`s + t` is the sum of independent contributions from the first `s` and the last `t`, so that
`law (s + t)` is the convolution `law s ∗ law t`; with `law 0 = δ₀` (no medium traversed, no
transverse momentum) this is the predicate `IsPathLengthSemigroup`. It is a property of a family,
not part of its definition, because it fails for a medium whose correlations extend beyond the
mean free path.

In the multiple-soft-scattering approximation, the *harmonic-oscillator approximation*, the
transverse momentum diffuses with the transport coefficient `qhat`, the mean squared transverse
momentum acquired per unit path length. The broadening kernel `harmonicOscillatorKernel qhat ℓ` is
then the centred isotropic Gaussian on the transverse plane `EuclideanSpace ℝ (Fin 2)` with
covariance `(qhat ℓ / 2) • 1`, that is, with variance `qhat ℓ / 2` in each of the two transverse
directions. For `qhat ℓ ≤ 0`, and in particular in the vacuum `qhat = 0`, it is the point mass
`δ₀`.

## Main definitions

* `IsPathLengthSemigroup law`: the family `law` of measures indexed by path length starts at `δ₀`
  and satisfies `law (s + t) = law s ∗ law t` for nonnegative path lengths.
* `harmonicOscillatorKernel qhat ℓ`: the broadening kernel of the harmonic-oscillator
  approximation at path length `ℓ`.

## Main results

* `isPathLengthSemigroup_harmonicOscillatorKernel`: the harmonic-oscillator kernel is a convolution
  semigroup in path length.
* `measurable_harmonicOscillatorKernel`: it is measurable in the path length.
* `harmonicOscillatorKernel_eq_dirac_iff`: it is the point mass `δ₀`, so there is no broadening,
  exactly when `qhat ℓ ≤ 0`.
* `charFun_harmonicOscillatorKernel`: its dipole S-matrix is `exp (-qhat ℓ ‖r‖² / 4)` for
  `qhat ℓ ≥ 0`.
* `integral_id_harmonicOscillatorKernel`: its mean transverse momentum vanishes.
* `integral_norm_sq_harmonicOscillatorKernel`: its second moment is `⟨p⊥²⟩ = qhat ℓ` for
  `qhat ℓ ≥ 0`, so the approximation reproduces `qhat` by construction.
* `integral_norm_pow_four_harmonicOscillatorKernel`: its fourth moment is
  `⟨p⊥⁴⟩ = 2 (qhat ℓ)²` for `qhat ℓ ≥ 0`, and
  `integral_norm_pow_four_harmonicOscillatorKernel_eq_two_mul_sq_integral_norm_sq` states this
  as twice the square of the second moment, for every `qhat` and `ℓ`.

The semigroup property is TauCeti's
`TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian` for the convolution of
Gaussian laws, and the fourth moment is Isserlis' theorem in the form
`ProbabilityTheory.integral_norm_sub_pow_four_multivariateGaussian`.

## References

* B. G. Zakharov, *Fully quantum treatment of the Landau–Pomeranchuk–Migdal effect in QED and
  QCD*, JETP Lett. 63 (1996) 952.
* R. Baier, Yu. L. Dokshitzer, A. H. Mueller, S. Peigné, D. Schiff, *Radiative energy loss of
  high energy quarks and gluons in a finite volume quark-gluon plasma*, Nucl. Phys. B 483 (1997)
  291.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, chapters 1–2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace EpsilonEridani.Nuclear.Medium

section Semigroup

variable {E : Type*} [AddMonoid E] [MeasurableSpace E]

/-- A family `law` of measures indexed by path length is a *convolution semigroup in path length*
if it starts at the point mass at zero, `law 0 = δ₀`, and the law at path length `s + t` is the
convolution of the laws at `s` and at `t`, for nonnegative `s` and `t`. For a broadening kernel
this expresses the independence of the scatterings along the two segments of the path. -/
def IsPathLengthSemigroup (law : ℝ → Measure E) : Prop :=
  law 0 = Measure.dirac 0 ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → law (s + t) = law s ∗ law t

/-- The defining property of a convolution semigroup in path length. -/
theorem isPathLengthSemigroup_iff {law : ℝ → Measure E} :
    IsPathLengthSemigroup law ↔
      law 0 = Measure.dirac 0 ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → law (s + t) = law s ∗ law t :=
  Iff.rfl

/-- A convolution semigroup in path length is the point mass at zero at zero path length. -/
theorem IsPathLengthSemigroup.apply_zero {law : ℝ → Measure E} (h : IsPathLengthSemigroup law) :
    law 0 = Measure.dirac 0 :=
  h.1

/-- In a convolution semigroup in path length, the law at `s + t` is the convolution of the laws
at `s` and at `t`, for nonnegative `s` and `t`. -/
theorem IsPathLengthSemigroup.apply_add {law : ℝ → Measure E} (h : IsPathLengthSemigroup law)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : law (s + t) = law s ∗ law t :=
  h.2 s t hs ht

end Semigroup

/-! ### The harmonic-oscillator kernel -/

/-- The broadening kernel of the harmonic-oscillator (multiple-soft-scattering) approximation with
transport coefficient `qhat`, at path length `ℓ`: the centred isotropic Gaussian law on the
transverse plane with covariance `(qhat ℓ / 2) • 1`, whose mean squared transverse momentum is
`qhat ℓ`. For `qhat ℓ < 0` the covariance is not positive semidefinite and the kernel is the point
mass `δ₀`, by Mathlib's convention for `multivariateGaussian`. -/
noncomputable def harmonicOscillatorKernel (qhat ℓ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 ((qhat * ℓ / 2) • 1)

theorem harmonicOscillatorKernel_def (qhat ℓ : ℝ) :
    harmonicOscillatorKernel qhat ℓ = multivariateGaussian 0 ((qhat * ℓ / 2) • 1) :=
  (rfl)

/-- The covariance `(qhat ℓ / 2) • 1` of the harmonic-oscillator kernel is positive semidefinite
for `qhat ℓ ≥ 0`. -/
private lemma posSemidef_covariance {qhat ℓ : ℝ} (h : 0 ≤ qhat * ℓ) :
    ((qhat * ℓ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by linarith)

/-- The harmonic-oscillator kernel is a Gaussian measure, in particular a probability measure. -/
instance (qhat ℓ : ℝ) : IsGaussian (harmonicOscillatorKernel qhat ℓ) := by
  rw [harmonicOscillatorKernel_def]
  infer_instance

/-- The harmonic-oscillator kernel is measurable in the path length, so that it can be averaged
against a path-length distribution with `MeasureTheory.Measure.bind`. -/
@[fun_prop]
theorem measurable_harmonicOscillatorKernel (qhat : ℝ) :
    Measurable (harmonicOscillatorKernel qhat) := by
  simp only [funext (harmonicOscillatorKernel_def qhat)]
  exact measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))

/-- The harmonic-oscillator kernel is the point mass `δ₀`, that is, there is no broadening,
exactly when `qhat ℓ ≤ 0`. -/
theorem harmonicOscillatorKernel_eq_dirac_iff {qhat ℓ : ℝ} :
    harmonicOscillatorKernel qhat ℓ = Measure.dirac 0 ↔ qhat * ℓ ≤ 0 := by
  rw [harmonicOscillatorKernel_def]
  rcases le_or_gt (qhat * ℓ) 0 with h | h
  · -- a covariance `c • 1` with `c ≤ 0` is the negative of a positive-semidefinite matrix
    refine iff_of_true ?_ h
    rw [show qhat * ℓ / 2 = -(-qhat * ℓ / 2) by ring, neg_smul]
    exact multivariateGaussian_neg_right 0 (posSemidef_covariance (by linarith))
  · refine iff_of_false ?_ h.not_ge
    rw [multivariateGaussian_eq_dirac_iff 0 (posSemidef_covariance h.le),
      smul_eq_zero, not_or]
    exact ⟨by linarith, one_ne_zero⟩

/-- In the vacuum, `qhat = 0`, the harmonic-oscillator kernel is the point mass `δ₀`. -/
@[simp]
theorem harmonicOscillatorKernel_zero_left (ℓ : ℝ) :
    harmonicOscillatorKernel 0 ℓ = Measure.dirac 0 :=
  harmonicOscillatorKernel_eq_dirac_iff.2 (by simp)

/-- At zero path length the harmonic-oscillator kernel is the point mass `δ₀`. -/
@[simp]
theorem harmonicOscillatorKernel_zero_right (qhat : ℝ) :
    harmonicOscillatorKernel qhat 0 = Measure.dirac 0 :=
  harmonicOscillatorKernel_eq_dirac_iff.2 (by simp)

/-- The dipole S-matrix of the harmonic-oscillator kernel: for `qhat ℓ ≥ 0` its characteristic
function at transverse size `r` is `exp (-qhat ℓ ‖r‖² / 4)`, so the kernel corresponds to the
quadratic dipole cross section `qhat ‖r‖² / 4`. -/
theorem charFun_harmonicOscillatorKernel {qhat ℓ : ℝ} (h : 0 ≤ qhat * ℓ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    charFun (harmonicOscillatorKernel qhat ℓ) r =
      ((Real.exp (-(qhat * ℓ * ‖r‖ ^ 2 / 4)) : ℝ) : ℂ) := by
  rw [harmonicOscillatorKernel_def, charFun_multivariateGaussian_smul_one 0 (by linarith)]
  push_cast
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  ring

/-- The harmonic-oscillator kernel is a convolution semigroup in path length, for every transport
coefficient `qhat`: Gaussian covariances add under convolution. -/
theorem isPathLengthSemigroup_harmonicOscillatorKernel (qhat : ℝ) :
    IsPathLengthSemigroup (harmonicOscillatorKernel qhat) := by
  refine ⟨harmonicOscillatorKernel_zero_right qhat, fun s t hs ht ↦ ?_⟩
  rcases le_or_gt 0 qhat with hq | hq
  · simp only [harmonicOscillatorKernel_def]
    rw [multivariateGaussian_conv_multivariateGaussian 0 0
      (posSemidef_covariance (mul_nonneg hq hs)) (posSemidef_covariance (mul_nonneg hq ht))]
    congr 1
    · simp
    · module
  · -- for `qhat < 0` every kernel along the path is `δ₀`
    have h (u : ℝ) (hu : 0 ≤ u) : harmonicOscillatorKernel qhat u = Measure.dirac 0 :=
      harmonicOscillatorKernel_eq_dirac_iff.2 (by nlinarith)
    rw [h _ (add_nonneg hs ht), h s hs, h t ht, Measure.dirac_conv_dirac, add_zero]

/-- The mean transverse momentum of the harmonic-oscillator kernel vanishes: broadening is
diffusive, with no transverse drag. -/
@[simp]
theorem integral_id_harmonicOscillatorKernel (qhat ℓ : ℝ) :
    ∫ p, p ∂harmonicOscillatorKernel qhat ℓ = 0 := by
  rw [harmonicOscillatorKernel_def, integral_id_multivariateGaussian]

/-- The second moment of the harmonic-oscillator kernel is `⟨p⊥²⟩ = qhat ℓ` for `qhat ℓ ≥ 0`: the
approximation reproduces the transport coefficient `qhat` by construction. -/
theorem integral_norm_sq_harmonicOscillatorKernel {qhat ℓ : ℝ} (h : 0 ≤ qhat * ℓ) :
    ∫ p, ‖p‖ ^ 2 ∂harmonicOscillatorKernel qhat ℓ = qhat * ℓ := by
  have h2 := integral_norm_sub_sq_multivariateGaussian_smul_one (by linarith : 0 ≤ qhat * ℓ / 2)
    (0 : EuclideanSpace ℝ (Fin 2))
  simp only [sub_zero] at h2
  rw [harmonicOscillatorKernel_def, h2, Fintype.card_fin]
  ring

/-- The fourth moment of the harmonic-oscillator kernel is `⟨p⊥⁴⟩ = 2 (qhat ℓ)²` for `qhat ℓ ≥ 0`,
twice the square of its second moment, as for every centred isotropic Gaussian on the plane. -/
theorem integral_norm_pow_four_harmonicOscillatorKernel {qhat ℓ : ℝ} (h : 0 ≤ qhat * ℓ) :
    ∫ p, ‖p‖ ^ 4 ∂harmonicOscillatorKernel qhat ℓ = 2 * (qhat * ℓ) ^ 2 := by
  have h4 := integral_norm_sub_pow_four_multivariateGaussian_smul_one
    (by linarith : 0 ≤ qhat * ℓ / 2) (0 : EuclideanSpace ℝ (Fin 2))
  simp only [sub_zero] at h4
  rw [harmonicOscillatorKernel_def, h4, Fintype.card_fin]
  ring

/-- The fourth moment of the harmonic-oscillator kernel is twice the square of its second moment,
`⟨p⊥⁴⟩ = 2 ⟨p⊥²⟩²`, for every transport coefficient and path length. -/
theorem integral_norm_pow_four_harmonicOscillatorKernel_eq_two_mul_sq_integral_norm_sq
    (qhat ℓ : ℝ) :
    ∫ p, ‖p‖ ^ 4 ∂harmonicOscillatorKernel qhat ℓ =
      2 * (∫ p, ‖p‖ ^ 2 ∂harmonicOscillatorKernel qhat ℓ) ^ 2 := by
  rcases le_or_gt 0 (qhat * ℓ) with h | h
  · rw [integral_norm_pow_four_harmonicOscillatorKernel h,
      integral_norm_sq_harmonicOscillatorKernel h]
  · simp [harmonicOscillatorKernel_eq_dirac_iff.2 h.le]

end EpsilonEridani.Nuclear.Medium
