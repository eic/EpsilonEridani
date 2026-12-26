/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Bochner.BochnerTheorem
public import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous

/-!
# Bochner's theorem for integrable functions

For an integrable function `F` on a finite-dimensional real inner product space, Bochner's theorem
takes an `L¹` form: `F` is continuous and positive definite exactly when its Fourier transform is
non-negative with inverse Fourier transform `F`; the inversion clause forces the Fourier transform
to be integrable, since `𝓕⁻` of a non-integrable function is `0`. The representing measure
`TauCeti.bochnerMeasure F` is then absolutely continuous, with density the reflected Fourier
transform `q ↦ 𝓕 F (-q)`. The reflection arises because `TauCeti.fourierAtom` carries the phase
`exp(-2πi ⟪·, ·⟫)` of `𝓕`, while Fourier inversion recovers `F` as `𝓕⁻ (𝓕 F)`, whose phase is
`exp(+2πi ⟪·, ·⟫)`.

## Main results

* `TauCeti.continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq`:
  the `L¹` Bochner criterion with the inversion clause;
  `TauCeti.continuous_and_posSemidef_iff_fourier_nonneg_and_fourierInv_fourier_eq` is the same
  with positive definiteness stated through the subtraction kernel.
* `EpsilonEridani.isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq` and
  `EpsilonEridani.posSemidef_iff_fourier_nonneg_and_fourierInv_fourier_eq` take continuity only
  at the origin as a hypothesis.
* `TauCeti.bochnerMeasure_eq_withDensity_re_fourier_neg`: the density of the Bochner measure of an
  integrable, continuous, positive-definite function.

## References

* W. Rudin, *Fourier Analysis on Groups* (1962), Theorem 1.4.3.
-/

public section

open MeasureTheory
open scoped ComplexOrder FourierTransform

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : V → ℂ}

/-- **Bochner's theorem, `L¹` form.** An integrable function is continuous and positive definite
if and only if its Fourier transform is non-negative (in particular real), with inverse Fourier
transform equal to the function. The Fourier transform is then integrable: `𝓕⁻` of a
non-integrable function is `0`, so the inversion clause fails for it unless `F = 0`. -/
theorem continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq
    (hint : Integrable F) :
    Continuous F ∧ IsPositiveDefiniteSub F ↔ (∀ ξ, 0 ≤ 𝓕 F ξ) ∧ 𝓕⁻ (𝓕 F) = F := by
  constructor
  · rintro ⟨hcont, hpd⟩
    have hFint := integrable_fourier_of_posSemidef F hpd.posSemidef hint hcont
    exact ⟨fourier_nonneg_of_isPositiveDefiniteSub hcont hpd,
      hcont.fourierInv_fourier_eq hint hFint⟩
  · rintro ⟨hnonneg, hinv⟩
    -- The inversion clause makes `𝓕 F` integrable: otherwise `𝓕⁻ (𝓕 F) = 0`, so `F = 0`, whose
    -- Fourier transform `0` is integrable.
    have hFint : Integrable (𝓕 F) := by
      by_contra h
      rw [Real.fourierInv_eq_zero_of_not_integrable h] at hinv
      have h0 : 𝓕 (0 : V → ℂ) = 0 := funext fun ξ => by simp [Real.fourier_eq]
      exact h (by rw [← hinv, h0]; exact integrable_zero V ℂ volume)
    rw [← hinv]
    exact ⟨hFint.continuous_fourierInv, isPositiveDefiniteSub_fourierInv_of_nonneg hnonneg⟩

/-- **Bochner's theorem, `L¹` kernel form.** The criterion
`continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq` with positive
definiteness stated as positive semidefiniteness of the subtraction kernel `(a, b) ↦ F (a - b)`. -/
theorem continuous_and_posSemidef_iff_fourier_nonneg_and_fourierInv_fourier_eq
    (hint : Integrable F) :
    (Continuous F ∧ Matrix.PosSemidef fun a b : V => F (a - b)) ↔
      (∀ ξ, 0 ≤ 𝓕 F ξ) ∧ 𝓕⁻ (𝓕 F) = F :=
  (and_congr_right fun _ => isPositiveDefiniteSub_iff_posSemidef.symm).trans
    (continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq hint)

/-- **The Bochner measure of an integrable function.** If `F` is integrable, continuous and
positive definite, its Bochner representing measure has density `q ↦ (𝓕 F (-q)).re` with respect
to Lebesgue measure. -/
theorem bochnerMeasure_eq_withDensity_re_fourier_neg (hint : Integrable F)
    (hcont : Continuous F) (hpd : IsPositiveDefiniteSub F) :
    bochnerMeasure F = volume.withDensity fun q => ENNReal.ofReal (𝓕 F (-q)).re := by
  -- The density of `integral_fourierAtom_withDensity_re_fourierInv` is
  -- `(𝓕⁻ F q).re = (𝓕 F (-q)).re`.
  have hdens : (fun q => ENNReal.ofReal (𝓕 F (-q)).re) =
      fun q => ENNReal.ofReal (𝓕⁻ F q).re := by
    simp only [Real.fourierInv_eq_fourier_neg]
  have hρint : Integrable fun q => (𝓕 F (-q)).re :=
    (integrable_fourier_of_posSemidef F hpd.posSemidef hint hcont).re.comp_neg
  have : IsFiniteMeasure (volume.withDensity fun q => ENNReal.ofReal (𝓕 F (-q)).re) :=
    isFiniteMeasure_withDensity_ofReal hρint.hasFiniteIntegral
  refine (eq_bochnerMeasure _ fun v => ?_).symm
  rw [hdens, integral_fourierAtom_withDensity_re_fourierInv _ hpd.posSemidef hint hcont]

end TauCeti

namespace EpsilonEridani

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : V → ℂ}

/-- For an integrable function continuous at the origin, positive definiteness is equivalent to
a non-negative Fourier transform with inverse Fourier transform equal to the function. Positive
definiteness promotes continuity at the origin to continuity everywhere by
`TauCeti.IsPositiveDefiniteSub.continuous_of_continuousAt_zero`. -/
theorem isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq
    (hint : Integrable F) (h0 : ContinuousAt F 0) :
    IsPositiveDefiniteSub F ↔ (∀ ξ, 0 ≤ 𝓕 F ξ) ∧ 𝓕⁻ (𝓕 F) = F := by
  rw [← continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq hint]
  exact ⟨fun hpd => ⟨hpd.continuous_of_continuousAt_zero h0, hpd⟩, And.right⟩

/-- For an integrable function continuous at the origin, positive semidefiniteness of the
subtraction kernel is equivalent to a non-negative Fourier transform with inverse Fourier
transform equal to the function. -/
theorem posSemidef_iff_fourier_nonneg_and_fourierInv_fourier_eq
    (hint : Integrable F) (h0 : ContinuousAt F 0) :
    (Matrix.PosSemidef fun a b : V => F (a - b)) ↔
      (∀ ξ, 0 ≤ 𝓕 F ξ) ∧ 𝓕⁻ (𝓕 F) = F :=
  isPositiveDefiniteSub_iff_posSemidef.symm.trans
    (isPositiveDefiniteSub_iff_fourier_nonneg_and_fourierInv_fourier_eq hint h0)

end EpsilonEridani
