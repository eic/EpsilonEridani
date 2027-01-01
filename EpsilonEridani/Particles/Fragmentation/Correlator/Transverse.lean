/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Correlator.Basic
public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Basic
public import EpsilonEridani.Mathematics.MeasureTheory.Covering.DensityTheoremExtensions
public import EpsilonEridani.Relativity.TransverseFrame
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Transverse profiles of fragmentation correlators

The light-front bilocal pairs projected field amplitudes at zero and at a longitudinal and
transverse separation. Changing the orthonormal transverse frame reparametrizes the profile
and its light-front Fourier transform.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

open Lorentz.Vector

local notation "Transverse" => EuclideanSpace ℝ (Fin 2)

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : TransverseFrame K.lightConeDirection K.momentum)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- Integrate the field pairing over the supplied states at light-front separation
`s • K.lightConeDirection + e.toLinearEquiv b`. This profile represents the projected,
gauge-dressed bilocal when the application supplies the corresponding fields and states.
The state integral represents the final-state sum at separations where the pairing is integrable. -/
def transverseProfile (p : ℝ × Transverse) : ℂ :=
  ∫ x, ⟪ψ K 0 (u x),
    ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ ∂μ

/-- The state integral defining the transverse bilocal. -/
theorem transverseProfile_apply (s : ℝ) (b : Transverse) :
    K.transverseProfile μ e ψ u (s, b) =
      ∫ x, ⟪ψ K 0 (u x),
        ψ K (s • K.lightConeDirection + e.toLinearEquiv b) (u x)⟫_ℂ ∂μ := (rfl)

/-- The profile in `e'` is the profile in `e` after changing transverse coordinates. -/
theorem transverseProfile_eq_comp_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) :
    K.transverseProfile μ e' ψ u =
      fun p => K.transverseProfile μ e ψ u (p.1, e.changeFrame e' p.2) := by
  funext p
  rcases p with ⟨s, b⟩
  simp only [transverseProfile_apply, TransverseFrame.toLinearEquiv_changeFrame]

/-- The full profile is integrable in either frame under the same hypothesis. -/
theorem integrable_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) :
    Integrable (K.transverseProfile μ e' ψ u) ↔ Integrable (K.transverseProfile μ e ψ u) := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', Measure.volume_eq_prod]
  exact (e.changeFrame e').integrable_comp_prodMap_id_iff volume

/-- The momentum profile in `e'` is the profile in `e` at the corresponding transverse
momentum. -/
theorem lightFrontFourier_transverseProfile_eq_comp_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) (k : Transverse) :
    lightFrontFourier ω k (K.transverseProfile μ e' ψ u) =
      lightFrontFourier ω (e.changeFrame e' k) (K.transverseProfile μ e ψ u) := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontFourier_comp_linearIsometry]

/-- Integrability of a transverse Fourier slice is independent of the frame. -/
theorem integrable_lightFrontFourier_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    (Integrable fun k => lightFrontFourier ω k (K.transverseProfile μ e' ψ u)) ↔
      (Integrable fun k => lightFrontFourier ω k (K.transverseProfile μ e ψ u)) := by
  simp_rw [K.lightFrontFourier_transverseProfile_eq_comp_changeFrame μ e ψ u e' ω]
  exact MeasureTheory.integrable_comp (e.changeFrame e')
    (fun k => lightFrontFourier ω k (K.transverseProfile μ e ψ u))

/-- Continuity of the longitudinal Fourier integral at zero transverse separation is independent
of the frame. -/
theorem continuousAt_lightFrontLongitudinalFourier_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    ContinuousAt (lightFrontLongitudinalFourier ω (K.transverseProfile μ e' ψ u)) 0 ↔
      ContinuousAt (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0 := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontLongitudinalFourier_comp]
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, map_zero] using
    (e.changeFrame e').toHomeomorph.isOpenQuotientMap.continuousAt_comp_iff
      (g := lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u))
      (x := (0 : Transverse))

/-- The Lebesgue-point condition for transverse inversion is independent of the frame. -/
theorem isLebesguePoint_lightFrontLongitudinalFourier_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    IsLebesguePoint volume (lightFrontLongitudinalFourier ω (K.transverseProfile μ e' ψ u)) 0 ↔
      IsLebesguePoint volume (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0 := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontLongitudinalFourier_comp]
  simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, map_zero] using
    isLebesguePoint_comp_isometryEquiv_iff (e.changeFrame e').toIsometryEquiv
      (e.changeFrame e').measurePreserving
      (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0

/-- At zero transverse separation the bilocal is the light-cone state integral of the same
field and final states. -/
@[simp]
theorem transverseProfile_zero (s : ℝ) :
    K.transverseProfile μ e ψ u (s, 0) =
      K.lightConeProfile μ (amplitudeOfField ψ u) s := by
  simp [transverseProfile_apply, lightConeProfile_def]

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
