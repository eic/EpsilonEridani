/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Group.InvariantRepresentative
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.InnerProductSpace.Reflection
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
theorem exists_isRadial_ae_eq_iff_forall_ae_eq_comp_rotation (hdim : Module.finrank ℝ E ≠ 1)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    (∃ h : E → F, h.IsRadial ∧ f =ᵐ[μ] h) ↔
      ∀ r : E ≃ₗᵢ[ℝ] E, (LinearEquiv.det r.toLinearEquiv : ℝ) = 1 → f ∘ r =ᵐ[μ] f := by
  let G := TauCeti.specialOrthogonalGroup E
  have : CompactSpace G := isCompact_iff_compactSpace.mp
    (TauCeti.isClosed_specialOrthogonalGroup (V := E)).isCompact
  let ν : Measure G := Measure.haarMeasure ⊤
  have : ν.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure ν
  have hpres (a : G) : QuasiMeasurePreserving (a • · : E → E) μ μ :=
    (Unitary.linearIsometryEquiv a.val).measurePreserving_addHaar μ |>.quasiMeasurePreserving
  have hcoe : Continuous (fun a : G ↦ (a.val : E →L[ℝ] E)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have : MeasurableSMul₂ G E :=
    ⟨((hcoe.comp continuous_fst).clm_apply continuous_snd).measurable⟩
  have hInv := exists_smul_invariant_ae_eq_iff ν hf hpres
  constructor
  · rintro ⟨h, hrad, heq⟩ r hr
    filter_upwards [(r.measurePreserving_addHaar μ).quasiMeasurePreserving.ae_eq_comp heq,
      heq] with x hx hx'
    exact hx.trans ((hrad (r.norm_map x)).trans hx'.symm)
  · intro hinv
    have hrot (a : G) :
        (LinearEquiv.det (Unitary.linearIsometryEquiv a.val).toLinearEquiv : ℝ) = 1 := by
      rw [← Unitary.det_coe_symm_linearIsometryEquiv, MulEquiv.symm_apply_apply]
      exact TauCeti.mem_specialOrthogonalGroup_iff.mp a.property
    obtain ⟨h, hh, heq⟩ := hInv.mpr fun a ↦ hinv (Unitary.linearIsometryEquiv a.val) (hrot a)
    refine ⟨h, ?_, heq⟩
    intro x y hxy
    obtain ⟨r, hr, hmap⟩ := TauCeti.exists_det_eq_one_apply_eq hdim hxy
    let a : G := ⟨Unitary.linearIsometryEquiv.symm r, by
      rw [TauCeti.mem_specialOrthogonalGroup_iff, Unitary.det_coe_symm_linearIsometryEquiv, hr]⟩
    have ha : a • x = y := by
      simpa only [a, Subgroup.mk_smul, Submonoid.smul_def,
        Unitary.coe_symm_linearIsometryEquiv_apply, ContinuousLinearMap.smul_def,
        LinearIsometryEquiv.coe_coe''] using hmap
    exact (hh a x).symm.trans (congrArg h ha)

end EpsilonEridani
