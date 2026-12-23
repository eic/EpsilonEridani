/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Invariant representatives by averaging

A function invariant almost everywhere under each element of a measurable group action
has a pointwise invariant representative when the group carries a right-invariant
probability measure and its action preserves null sets. This allows almost-everywhere
invariance with exceptional sets depending on the group element to be replaced by a single
representative constant on every orbit, in particular for compact group actions with
normalized Haar measure.
-/

public section

open Filter

namespace MeasureTheory.Measure

variable {G X F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Almost-everywhere invariance under each group element is equivalent to admitting
an everywhere invariant representative. The averaging measure is a right-invariant
probability measure (for example normalized Haar measure of a compact group). -/
theorem exists_smul_invariant_ae_eq_iff (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulRightInvariant] {μ : Measure X} [SFinite μ]
    {f : X → F} (hf : AEStronglyMeasurable f μ)
    (hpres : ∀ a : G, QuasiMeasurePreserving (a • · : X → X) μ μ) :
    (∃ h : X → F, (∀ (a : G) x, h (a • x) = h x) ∧ f =ᵐ[μ] h) ↔
      ∀ a : G, (fun x ↦ f (a • x)) =ᵐ[μ] f := by
  constructor
  · rintro ⟨h, hinv, heq⟩ a
    filter_upwards [(hpres a).ae_eq_comp heq, heq] with x hx hx'
    exact hx.trans ((hinv a x).trans hx'.symm)
  · intro hinv
    let F₀ := hf.mk f
    have hmeas : StronglyMeasurable F₀ := hf.stronglyMeasurable_mk
    have heq : f =ᵐ[μ] F₀ := hf.ae_eq_mk
    have h₀ (a : G) : (fun x ↦ F₀ (a • x)) =ᵐ[μ] F₀ :=
      ((hpres a).ae_eq_comp heq).symm.trans ((hinv a).trans heq)
    have hprod : MeasurableSet {q : G × X | F₀ (q.1 • q.2) = F₀ q.2} :=
      (hmeas.comp_measurable measurable_smul).measurableSet_eq_fun
        (hmeas.comp_measurable measurable_snd)
    have hae : ∀ᵐ x ∂μ, ∀ᵐ a ∂ν, F₀ (a • x) = F₀ x :=
      (Measure.ae_ae_comm hprod).mp (ae_of_all _ h₀)
    refine ⟨fun x ↦ ∫ a, F₀ (a • x) ∂ν, ?_, ?_⟩
    · intro a x
      simpa only [mul_smul] using integral_mul_right_eq_self (μ := ν)
        (fun b : G ↦ F₀ (b • x)) a
    · refine heq.trans ?_
      filter_upwards [hae] with x hx
      rw [integral_congr_ae hx, integral_const, probReal_univ, one_smul]

end MeasureTheory.Measure
