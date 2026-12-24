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
takes an `L¹` form: `F` is continuous and positive definite exactly when its Fourier transform is a
non-negative integrable function whose inverse Fourier transform is `F`. The representing measure
`TauCeti.bochnerMeasure F` is then absolutely continuous, with density the reflected Fourier
transform `q ↦ 𝓕 F (-q)`. The reflection arises because `TauCeti.fourierAtom` carries the phase
`exp(-2πi ⟪·, ·⟫)` of `𝓕`, while Fourier inversion recovers `F` as `𝓕⁻ (𝓕 F)`, whose phase is
`exp(+2πi ⟪·, ·⟫)`.

## Main results

* `TauCeti.continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg`: the `L¹` Bochner criterion
  with the inversion clause; `TauCeti.continuous_and_posSemidef_iff_fourier_nonneg` is the same
  with positive definiteness stated through the subtraction kernel.
* `TauCeti.bochnerMeasure_eq_withDensity_fourier_neg`: the density of the Bochner measure of an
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
if and only if its Fourier transform is non-negative (in particular real) and integrable, with
inverse Fourier transform equal to the function. -/
theorem continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg (hint : Integrable F) :
    Continuous F ∧ IsPositiveDefiniteSub F ↔
      (∀ ξ, 0 ≤ 𝓕 F ξ) ∧ Integrable (𝓕 F) ∧ 𝓕⁻ (𝓕 F) = F := by
  constructor
  · rintro ⟨hcont, hpd⟩
    have hFint := integrable_fourier_of_posSemidef F hpd.posSemidef hint hcont
    exact ⟨fourier_nonneg_of_isPositiveDefiniteSub hcont hpd, hFint,
      hcont.fourierInv_fourier_eq hint hFint⟩
  · rintro ⟨hnonneg, hFint, hinv⟩
    rw [← hinv]
    exact ⟨hFint.continuous_fourierInv, isPositiveDefiniteSub_fourierInv_of_nonneg hnonneg⟩

/-- **Bochner's theorem, `L¹` kernel form.** The criterion
`continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg` with positive definiteness stated as
positive semidefiniteness of the subtraction kernel `(a, b) ↦ F (a - b)`. -/
theorem continuous_and_posSemidef_iff_fourier_nonneg (hint : Integrable F) :
    (Continuous F ∧ Matrix.PosSemidef fun a b : V => F (a - b)) ↔
      (∀ ξ, 0 ≤ 𝓕 F ξ) ∧ Integrable (𝓕 F) ∧ 𝓕⁻ (𝓕 F) = F :=
  (and_congr_right fun _ => isPositiveDefiniteSub_iff_posSemidef.symm).trans
    (continuous_and_isPositiveDefiniteSub_iff_fourier_nonneg hint)

/-- **The Bochner measure of an integrable function.** If `F` is integrable, continuous and
positive definite, its Bochner representing measure has density `q ↦ (𝓕 F (-q)).re` with respect
to Lebesgue measure. -/
theorem bochnerMeasure_eq_withDensity_fourier_neg (hint : Integrable F) (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) :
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
