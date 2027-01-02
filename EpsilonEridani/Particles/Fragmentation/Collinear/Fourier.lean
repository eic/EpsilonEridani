/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Measure.CharacteristicFunction.Inversion
public import EpsilonEridani.Particles.Fragmentation.Collinear.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.Reciprocal

/-!
# Fourier inversion for the collinear fragmentation density

For a finite spectrum with integrable characteristic function, TauCeti's Fourier inversion
theorem gives its frequency density. Multiplying that density at `1 / z` by `z` gives the quark
collinear density Lebesgue-almost everywhere on `(0, 1]`.
-/

public section

noncomputable section

open MeasureTheory Lorentz.Vector Set

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

variable {Hadron Flavor X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (K : FragCorrelator Hadron Flavor) (μ : Measure X) (r : X → Lorentz.Vector)
    (A : FragCorrelator Hadron Flavor → ℝ → X → E)

/-- For a finite spectrum with integrable characteristic function, the collinear density equals
`z` times the inversion density at `1 / z` Lebesgue-almost everywhere on `(0, 1]`. -/
theorem collinearDensity_ae_eq_mul_charFunDensity
    [IsFiniteMeasure (K.spectralMeasure μ r A)]
    (hchar : Integrable (charFun (K.spectralMeasure μ r A))) :
    K.collinearDensity μ r A =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun z => z * (K.spectralMeasure μ r A).charFunDensity z⁻¹ := by
  have hrnInv := quasiMeasurePreserving_inv_volume.ae_eq_comp
    (Measure.rnDeriv_ae_eq_ofReal_charFunDensity hchar)
  have hD := K.collinearDensity_ae_eq_mul μ r A
  filter_upwards [hD, ae_restrict_of_ae hrnInv] with z hDz hrnz
  simp only [Function.comp_apply] at hrnz
  rw [hDz, hrnz, ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg _)]

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
