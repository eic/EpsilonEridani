/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Group.InvariantRepresentative
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import EpsilonEridani.Mathematics.MeasureTheory.Group.Orthogonal
public import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.SpecialOrthogonal
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Geometry.Sphere.Unitary
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Almost-everywhere radial symmetry

In a finite-dimensional real inner product space of dimension other than one,
an almost-everywhere strongly measurable function invariant almost everywhere under each proper
rotation has a radial representative. This identifies rotation-invariant `L²` classes with
classes represented by functions of the radius, allowing radial integration and partial-wave
decomposition to be applied directly to such states.
-/

public section

open MeasureTheory Filter

namespace EpsilonEridani

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- In dimension different from one, a function is invariant almost everywhere under every
proper rotation precisely when it agrees almost everywhere with a radial function. -/
theorem exists_isRadial_ae_eq_iff_forall_det_eq_one_ae_eq_comp_linearIsometryEquiv
    (hdim : Module.finrank ℝ E ≠ 1) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    (∃ h : E → F, h.IsRadial ∧ f =ᵐ[μ] h) ↔
      ∀ r : E ≃ₗᵢ[ℝ] E, (LinearEquiv.det r.toLinearEquiv : ℝ) = 1 → f ∘ r =ᵐ[μ] f := by
  let G := TauCeti.specialOrthogonalGroup E
  let ν : Measure G := Measure.haarMeasure ⊤
  have : ν.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure ν
  have hInv := ν.exists_smul_invariant_ae_eq_iff hf
    (fun a : G ↦ (measurePreserving_smul a μ).quasiMeasurePreserving)
  constructor
  · rintro ⟨h, hrad, heq⟩ r hr
    filter_upwards [(r.measurePreserving_addHaar μ).quasiMeasurePreserving.ae_eq_comp heq,
      heq] with x hx hx'
    exact hx.trans ((hrad (r.norm_map x)).trans hx'.symm)
  · intro hinv
    obtain ⟨h, hh, heq⟩ := hInv.mpr fun a ↦ hinv (Unitary.linearIsometryEquiv a.val)
      (by simpa only [LinearEquiv.coe_det] using
        det_linearIsometryEquiv_specialOrthogonalGroup_eq_one a)
    refine ⟨h, ?_, heq⟩
    intro x y hxy
    have : Fact (Module.finrank ℝ E ≠ 1) := ⟨hdim⟩
    let x' : Metric.sphere (0 : E) ‖x‖ := ⟨x, mem_sphere_zero_iff_norm.mpr rfl⟩
    let y' : Metric.sphere (0 : E) ‖x‖ := ⟨y, mem_sphere_zero_iff_norm.mpr hxy.symm⟩
    obtain ⟨a, ha'⟩ := MulAction.exists_smul_eq (TauCeti.specialOrthogonalGroup E) x' y'
    have ha : a • x = y := by
      simpa only [Subgroup.smul_def, TauCeti.Sphere.coe_smul_of_isIsometricSMul, x', y'] using
        congrArg Subtype.val ha'
    exact (hh a x).symm.trans (congrArg h ha)

end EpsilonEridani
