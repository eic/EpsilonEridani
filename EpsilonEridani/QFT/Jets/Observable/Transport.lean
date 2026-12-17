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

/-- Pulling a collinear-safe observable back along a linear map on momenta preserves
collinear safety. -/
theorem IsCollinearSafe.comp_multisetMap {O : Multiset W → X} (hO : IsCollinearSafe O)
    (f : V →ₗ[ℝ] W) : IsCollinearSafe (fun s => O (s.map f)) :=
  isCollinearSafe_def.mpr fun s p z hz => by
    simpa only [Multiset.map_cons, map_smul] using
      isCollinearSafe_def.mp hO (s.map f) (f p) z hz

/-- Transport an observable to the target of a linear equivalence by evaluating it on
the inverse images of the target momenta. -/
def transportObservable (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) : Multiset W → X :=
  fun s => O (s.map e.symm)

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
  · exact h.comp_multisetMap e.symm.toLinearMap

end Collinear

section Infrared

variable [Zero V] [Zero W] [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]

/-- Pulling an infrared-safe observable back along a momentum map that tends to zero
at zero preserves infrared safety. -/
theorem IsInfraredSafe.comp_multisetMap {O : Multiset W → X} (hO : IsInfraredSafe O)
    {f : V → W} (hf : Tendsto f (𝓝 0) (𝓝 0)) :
    IsInfraredSafe (fun s => O (s.map f)) :=
  isInfraredSafe_def.mpr fun s => by
    convert (isInfraredSafe_def.mp hO (s.map f)).comp hf using 1
    funext p
    rw [Multiset.map_cons, Function.comp_apply]

end Infrared

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]

/-- Pulling an IRC-safe observable back along a linear map on momenta that tends to zero
at zero preserves IRC safety. -/
theorem IsIRCSafe.comp_multisetMap {O : Multiset W → X} (hO : IsIRCSafe O)
    (f : V →ₗ[ℝ] W) (hf : Tendsto f (𝓝 0) (𝓝 0)) :
    IsIRCSafe (fun s => O (s.map f)) :=
  ⟨hO.collinear.comp_multisetMap f, hO.infrared.comp_multisetMap hf⟩

/-- A linear equivalence that is continuous at zero in both directions preserves and reflects
infrared safety. -/
theorem isInfraredSafe_transportObservable_iff_of_tendsto (e : V ≃ₗ[ℝ] W)
    (O : Multiset V → X) (he : Tendsto e (𝓝 0) (𝓝 0))
    (he' : Tendsto e.symm (𝓝 0) (𝓝 0)) :
    IsInfraredSafe (transportObservable e O) ↔ IsInfraredSafe O := by
  refine ⟨fun h => ?_, fun h => h.comp_multisetMap he'⟩
  simpa only [transportObservable_apply_map] using h.comp_multisetMap he

/-- A linear equivalence that is continuous at zero in both directions preserves and reflects
IRC safety. -/
theorem isIRCSafe_transportObservable_iff_of_tendsto (e : V ≃ₗ[ℝ] W)
    (O : Multiset V → X) (he : Tendsto e (𝓝 0) (𝓝 0))
    (he' : Tendsto e.symm (𝓝 0) (𝓝 0)) :
    IsIRCSafe (transportObservable e O) ↔ IsIRCSafe O := by
  refine ⟨fun h => ?_, fun h => h.comp_multisetMap e.symm.toLinearMap he'⟩
  simpa only [LinearEquiv.coe_coe, transportObservable_apply_map] using
    h.comp_multisetMap e.toLinearMap he

variable [IsModuleTopology ℝ V] [IsModuleTopology ℝ W]

/-- Infrared safety is invariant under invertible linear changes of momentum coordinates
in the real module topologies. -/
@[simp]
theorem isInfraredSafe_transportObservable_iff (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) :
    IsInfraredSafe (transportObservable e O) ↔ IsInfraredSafe O := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℝ W
  apply isInfraredSafe_transportObservable_iff_of_tendsto e O
  · simpa only [map_zero, LinearEquiv.coe_coe] using
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap).tendsto (0 : V)
  · simpa only [map_zero, LinearEquiv.coe_coe] using
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).tendsto (0 : W)

/-- Transport preserves and reflects IRC safety in the real module topologies. -/
@[simp]
theorem isIRCSafe_transportObservable_iff (e : V ≃ₗ[ℝ] W) (O : Multiset V → X) :
    IsIRCSafe (transportObservable e O) ↔ IsIRCSafe O := by
  have hIR := isInfraredSafe_transportObservable_iff e O
  have hC := isCollinearSafe_transportObservable_iff e O
  exact ⟨fun h => ⟨hC.mp h.collinear, hIR.mp h.infrared⟩,
    fun h => ⟨hC.mpr h.collinear, hIR.mpr h.infrared⟩⟩

end EpsilonEridani.QFT.Jets
