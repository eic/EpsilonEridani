/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Jets.Observable.Basic

/-!
# Transport of final-state observables

A linear change of momentum coordinates transports an observable by applying the inverse
change to each momentum before evaluating the observable. Collinear safety is invariant
under any linear equivalence. Infrared safety is invariant when the equivalence and its inverse
are continuous at zero, as they are for the real module topologies. Composing transport with
its inverse simplifies to identity transport via the inverse laws for linear equivalences.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Filter Topology

variable {V W U X : Type*}

section Collinear

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Transport an observable to the target of a linear equivalence by evaluating it on
the inverse images of the target momenta. -/
def transportObservable (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) : Multiset W → X :=
  fun s => O (s.map e.symm)

/-- The transported observable is the original observable precomposed with mapping momenta
along the inverse linear equivalence. -/
theorem transportObservable_def (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) :
    transportObservable e O = fun s => O (s.map e.symm) :=
  (rfl)

/-- Evaluation of a transported observable on a target final state. -/
@[simp]
theorem transportObservable_apply (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) (s : Multiset W) :
    transportObservable e O s = O (s.map e.symm) :=
  (rfl)

/-- Simultaneously transporting the observable and the final state preserves the value. -/
theorem transportObservable_apply_map (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) (s : Multiset V) :
    transportObservable e O (s.map e) = O s := by
  simp

/-- Transport along the identity fixes the observable. -/
@[simp]
theorem transportObservable_refl (O : Multiset V → X) :
    transportObservable (LinearEquiv.refl ℝ V) O = O := by
  ext s
  have hrefl : (⇑(LinearEquiv.refl ℝ V)) = fun x => x :=
    funext fun x => LinearEquiv.refl_apply x
  simp only [transportObservable_apply, LinearEquiv.refl_symm, hrefl, Multiset.map_id']

/-- Transport along successive changes of coordinates is transport along their composition. -/
@[simp]
theorem transportObservable_trans [AddCommGroup U] [Module ℝ U]
    (e : V ≃ₗ[ℝ] W) (f : W ≃ₗ[ℝ] U) (O : Multiset V → X) :
    transportObservable f (transportObservable e O) = transportObservable (e.trans f) O := by
  ext s
  simp only [transportObservable_apply, Multiset.map_map]
  have hinv : (⇑(e.trans f).symm : U → V) = e.symm ∘ f.symm :=
    funext fun p => LinearEquiv.symm_trans_apply p
  rw [hinv]

/-- Collinear safety is invariant under invertible linear changes of momentum coordinates. -/
@[simp]
theorem isCollinearSafe_transportObservable_iff (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) :
    IsCollinearSafe (transportObservable e O) ↔ IsCollinearSafe O := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [LinearEquiv.coe_coe, transportObservable_apply_map] using
      h.comp_multisetMap e.toLinearMap
  · simpa only [transportObservable_def, LinearEquiv.coe_coe] using
      h.comp_multisetMap e.symm.toLinearMap

end Collinear

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]

/-- A linear equivalence that is continuous at zero in both directions preserves and reflects
infrared safety. -/
theorem isInfraredSafe_transportObservable_iff_of_tendsto (e : V ≃ₗ[ℝ] W)
    (O : Multiset V → X) (he : Tendsto e (𝓝 0) (𝓝 0))
    (he' : Tendsto e.symm (𝓝 0) (𝓝 0)) :
    IsInfraredSafe (transportObservable e O) ↔ IsInfraredSafe O := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [transportObservable_apply_map] using h.comp_multisetMap he
  · simpa only [transportObservable_def] using h.comp_multisetMap he'

/-- A linear equivalence that is continuous at zero in both directions preserves and reflects
IRC safety. -/
theorem isIRCSafe_transportObservable_iff_of_tendsto (e : V ≃ₗ[ℝ] W)
    (O : Multiset V → X) (he : Tendsto e (𝓝 0) (𝓝 0))
    (he' : Tendsto e.symm (𝓝 0) (𝓝 0)) :
    IsIRCSafe (transportObservable e O) ↔ IsIRCSafe O := by
  have hC := isCollinearSafe_transportObservable_iff e O
  have hIR := isInfraredSafe_transportObservable_iff_of_tendsto e O he he'
  exact ⟨fun h => ⟨hC.mp h.collinear, hIR.mp h.infrared⟩,
    fun h => ⟨hC.mpr h.collinear, hIR.mpr h.infrared⟩⟩

variable [IsModuleTopology ℝ V] [IsModuleTopology ℝ W]

/-- Infrared safety is invariant under invertible linear changes of momentum coordinates
in the real module topologies. -/
@[simp]
theorem isInfraredSafe_transportObservable_iff (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) :
    IsInfraredSafe (transportObservable e O) ↔ IsInfraredSafe O :=
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℝ W
  isInfraredSafe_transportObservable_iff_of_tendsto e O
    ((IsModuleTopology.continuous_of_linearMap e.toLinearMap).tendsto' 0 0 (map_zero _))
    ((IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).tendsto' 0 0 (map_zero _))

/-- Transport preserves and reflects IRC safety in the real module topologies. -/
@[simp]
theorem isIRCSafe_transportObservable_iff (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) :
    IsIRCSafe (transportObservable e O) ↔ IsIRCSafe O :=
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℝ W
  isIRCSafe_transportObservable_iff_of_tendsto e O
    ((IsModuleTopology.continuous_of_linearMap e.toLinearMap).tendsto' 0 0 (map_zero _))
    ((IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).tendsto' 0 0 (map_zero _))

end EpsilonEridani.QFT.Jets
