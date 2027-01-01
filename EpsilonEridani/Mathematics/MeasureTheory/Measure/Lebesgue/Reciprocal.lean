/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.MapExtensions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Reciprocal pushforward of Lebesgue densities

Taking reciprocals carries the density with the inverse-square Jacobian, using TauCeti's
`map_withDensity_abs_deriv_mul`. For a measure with a Lebesgue decomposition, the
singular part is carried by the reciprocal map and any density outside the restriction set
joins the singular part relative to the restricted reference measure.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set
open scoped ENNReal

/-- The reciprocal pushforward of weighted Lebesgue measure has the original weight evaluated
at the reciprocal, multiplied by the inverse-square Jacobian. -/
theorem map_inv_volume_withDensity (f : ℝ → ℝ≥0∞) :
    (volume.withDensity f).map Inv.inv = volume.withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * f z⁻¹) := by
  have himage : (fun z : ℝ => z⁻¹) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
    rw [inv_involutive.image_eq_preimage_symm]
    ext z
    simp
  -- Push the proposed density back to the original measure, then invert again.
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := f) (measurableSet_singleton (0 : ℝ)).compl
    (fun z hz => (hasDerivAt_inv (by simpa using hz : z ≠ 0)).hasDerivWithinAt)
    inv_injective.injOn
  rw [himage, restrict_compl_singleton] at hmap
  simpa only [← Measure.inv_def, Measure.inv_inv, abs_neg, abs_inv, abs_sq] using
    (congrArg (Measure.map (Inv.inv : ℝ → ℝ)) hmap).symm

/-- For an absolutely continuous real measure with a Lebesgue decomposition, the reciprocal
pushforward has density given by evaluating the original density at the reciprocal and weighting
by the inverse square. -/
theorem map_inv_eq_withDensity {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    (hac : ν ≪ volume) :
    ν.map (fun ω : ℝ => ω⁻¹) = volume.withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  convert map_inv_volume_withDensity (ν.rnDeriv volume) using 2
  exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm

/-- The reciprocal pushforward of Lebesgue measure has the inverse-square Jacobian. -/
theorem map_inv_volume_eq_withDensity :
    (volume : Measure ℝ).map Inv.inv =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal (z ^ 2)⁻¹) := by
  simpa only [Pi.one_apply, withDensity_one, mul_one] using
    map_inv_volume_withDensity (1 : ℝ → ℝ≥0∞)

/-- Taking reciprocals is quasi-measure-preserving for Lebesgue measure on `ℝ`. -/
theorem quasiMeasurePreserving_inv_volume :
    QuasiMeasurePreserving (fun ω : ℝ => ω⁻¹) volume volume :=
  Measure.quasiMeasurePreserving_of_map_eq_withDensity measurable_inv.aemeasurable
    map_inv_volume_eq_withDensity

/-- If the original measure decomposes relative to Lebesgue measure, its reciprocal pushforward
has the following decomposition relative to restricted Lebesgue measure. Its singular component
consists of the transported singular part and the transported density outside the restriction
set. The remaining density
is the reciprocal change-of-variables weight on the restriction set. -/
theorem map_inv_decomposition_restrict {ν : Measure ℝ}
    [ν.HaveLebesgueDecomposition volume] {s : Set ℝ} (hs : MeasurableSet s) :
    let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹
    let σ := (ν.singularPart volume).map (Inv.inv : ℝ → ℝ) +
      (volume.withDensity f).restrict sᶜ
    σ ⟂ₘ volume.restrict s ∧ ν.map Inv.inv = σ + (volume.restrict s).withDensity f := by
  intro f σ
  dsimp only [σ]
  let τ := (ν.singularPart volume).map (Inv.inv : ℝ → ℝ)
  have hsing : τ ⟂ₘ (volume : Measure ℝ).map Inv.inv :=
    (MeasurableEquiv.inv ℝ).measurableEmbedding.mutuallySingular_map
      (ν.mutuallySingular_singularPart volume)
  have hmap : ν.map Inv.inv = τ + volume.withDensity f := by
    calc
      ν.map Inv.inv =
          (ν.singularPart volume + volume.withDensity (ν.rnDeriv volume)).map Inv.inv :=
        congrArg (Measure.map Inv.inv) (ν.haveLebesgueDecomposition_add volume)
      _ = τ + volume.withDensity f := by
        rw [Measure.map_add _ _ measurable_inv, map_inv_volume_withDensity]
  have hac : (volume : Measure ℝ) ≪ (volume : Measure ℝ).map Inv.inv := by
    simpa only [← Measure.inv_def, Measure.inv_inv] using
      quasiMeasurePreserving_inv_volume.absolutelyContinuous.map measurable_inv
  have hτ : τ ⟂ₘ volume.restrict s :=
    hsing.mono_ac Measure.AbsolutelyContinuous.rfl
      (Measure.restrict_le_self.absolutelyContinuous.trans hac)
  have hcompl : (volume.withDensity f).restrict sᶜ ⟂ₘ volume.restrict s :=
    ⟨s, hs, by simp [Measure.restrict_apply, hs], by simp [Measure.restrict_apply, hs]⟩
  refine ⟨hτ.add_left hcompl, ?_⟩
  rw [← restrict_withDensity hs, add_assoc, Measure.restrict_compl_add_restrict hs]
  exact hmap

/-- The reciprocal pushforward of a decomposable measure remains decomposable relative to
Lebesgue measure restricted to any measurable set. -/
theorem haveLebesgueDecomposition_map_inv_restrict {ν : Measure ℝ}
    [ν.HaveLebesgueDecomposition volume] {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.map Inv.inv).HaveLebesgueDecomposition (volume.restrict s) := by
  obtain ⟨hσ, hmap⟩ := map_inv_decomposition_restrict (ν := ν) hs
  exact ⟨⟨⟨_, _⟩, by fun_prop, hσ, hmap⟩⟩

/-- Almost everywhere for Lebesgue measure on a measurable set, the derivative of the reciprocal
pushforward is the original derivative evaluated at the reciprocal, weighted by the inverse square.
The original measure must admit a Lebesgue decomposition relative to Lebesgue measure. -/
theorem rnDeriv_map_inv_restrict {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.map Inv.inv).rnDeriv (volume.restrict s) =ᵐ[volume.restrict s]
      fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹ := by
  obtain ⟨hσ, hmap⟩ := map_inv_decomposition_restrict (ν := ν) hs
  exact (Measure.eq_rnDeriv (by fun_prop) hσ hmap).symm

/-- For an absolutely continuous measure with a Lebesgue decomposition concentrated on
`[1, ∞)`, the reciprocal pushforward has the reciprocal change-of-variables density on `(0, 1]`. -/
theorem map_inv_eq_withDensity_of_ae_one_le {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  rw [← restrict_withDensity measurableSet_Ioc, ← map_inv_eq_withDensity hac,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_one_le hν)]

end EpsilonEridani
