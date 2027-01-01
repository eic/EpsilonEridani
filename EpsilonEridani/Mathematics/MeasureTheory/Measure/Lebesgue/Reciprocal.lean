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

TauCeti's `map_withDensity_abs_deriv_mul` gives the inverse-square Jacobian. The transported
singular part and the transported density outside the restriction set are singular relative
to the restricted reference measure.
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

/-- The reciprocal decomposition relative to restricted Lebesgue measure combines the
transported singular part and the density outside the restriction set in its singular part. -/
theorem haveLebesgueDecomposition_map_inv_volume_restrict_spec {ν : Measure ℝ}
    [ν.HaveLebesgueDecomposition volume] {s : Set ℝ} (hs : MeasurableSet s) :
    let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹
    let σ := (ν.singularPart volume).map (Inv.inv : ℝ → ℝ) +
      (volume.withDensity f).restrict sᶜ
    σ ⟂ₘ volume.restrict s ∧ ν.map Inv.inv = σ + (volume.restrict s).withDensity f := by
  intro f σ
  dsimp only [σ]
  let τ := (ν.singularPart volume).map (Inv.inv : ℝ → ℝ)
  obtain ⟨hf, hsing, hmap⟩ := (MeasurableEquiv.inv ℝ).haveLebesgueDecomposition_map_spec ν volume
  have hinv : (⇑(MeasurableEquiv.inv ℝ) : ℝ → ℝ) = Inv.inv :=
    MeasurableEquiv.inv_apply ℝ
  rw [MeasurableEquiv.symm_inv, hinv] at hf hmap
  rw [hinv] at hsing
  rw [map_inv_volume_eq_withDensity, ← withDensity_mul _ (by fun_prop) hf] at hmap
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

/-- The reciprocal singular part relative to restricted Lebesgue measure is the transported
singular part plus the transported density outside the restriction set. -/
theorem singularPart_map_inv_volume_restrict {ν : Measure ℝ}
    [ν.HaveLebesgueDecomposition volume] {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.map Inv.inv).singularPart (volume.restrict s) =
      (ν.singularPart volume).map (Inv.inv : ℝ → ℝ) +
        (volume.withDensity fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹).restrict
          sᶜ := by
  obtain ⟨hσ, hmap⟩ :=
    haveLebesgueDecomposition_map_inv_volume_restrict_spec (ν := ν) hs
  exact (Measure.eq_singularPart (by fun_prop) hσ hmap).symm

/-- On a measurable set, the reciprocal Radon–Nikodym derivative is the original derivative
evaluated at the reciprocal and weighted by the inverse square, almost everywhere. -/
theorem rnDeriv_map_inv_volume_restrict {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.map Inv.inv).rnDeriv (volume.restrict s) =ᵐ[volume.restrict s]
      fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹ := by
  obtain ⟨hσ, hmap⟩ :=
    haveLebesgueDecomposition_map_inv_volume_restrict_spec (ν := ν) hs
  exact (Measure.eq_rnDeriv (by fun_prop) hσ hmap).symm

/-- For an absolutely continuous measure concentrated on `[a, ∞)` with positive `a`, the
reciprocal change-of-variables density is relative to Lebesgue measure on `(0, a⁻¹]`. -/
theorem map_inv_eq_withDensity_of_ae_le {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    (hac : ν ≪ volume) {a : ℝ} (ha : 0 < a) (hν : ∀ᵐ ω ∂ν, a ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) = (volume.restrict (Ioc 0 a⁻¹)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  rw [← restrict_withDensity measurableSet_Ioc, ← map_inv_eq_withDensity hac,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_le ha hν)]

end EpsilonEridani
