/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Measurability of the operations on Lorentz vectors

The Borel σ-algebra on `Lorentz.Vector d` is the one Physlib puts on `SpaceTime d`. For it the time
component, the spatial part and the Minkowski product are measurable, and a four-vector depends
measurably on its light-front components. Measures on spaces of four-momenta, such as phase space,
are built from these maps.
-/

public section

namespace Lorentz
namespace Vector

variable {d : ℕ}

/-- The time component is measurable. -/
@[fun_prop]
lemma measurable_timeComponent : Measurable (timeComponent : Vector d → ℝ) := by
  rw [← funext (@temporalCLM_apply_eq_timeComponent d)]
  exact (temporalCLM d).continuous.measurable

/-- The spatial part is measurable. -/
@[fun_prop]
lemma measurable_spatialPart :
    Measurable (spatialPart : Vector d → EuclideanSpace ℝ (Fin d)) := by
  rw [← funext (@spatialCLM_apply d)]
  exact (spatialCLM d).continuous.measurable

/-- The Minkowski product of measurable functions is measurable. -/
@[fun_prop]
lemma _root_.Measurable.minkowskiProduct {α : Type*} [MeasurableSpace α] {f g : α → Vector d}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => ⟪f x, g x⟫ₘ := by
  simp only [minkowskiProduct_eq_timeComponent_spatialPart]
  exact ((measurable_timeComponent.comp hf).mul (measurable_timeComponent.comp hg)).sub
    ((measurable_spatialPart.comp hf).inner (measurable_spatialPart.comp hg))

/-- A four-vector with measurable light-front components is measurable. -/
@[fun_prop]
lemma _root_.Measurable.ofLightFront {α : Type*} [MeasurableSpace α] {a b : α → ℝ}
    {kT : α → EuclideanSpace ℝ (Fin 2)} (ha : Measurable a) (hb : Measurable b)
    (hkT : Measurable kT) :
    Measurable fun x => EpsilonEridani.LightFront.ofLightFront (a x) (b x) (kT x) :=
  (LinearMap.continuous_of_finiteDimensional
    EpsilonEridani.LightFront.lightFrontEquiv.symm.toLinearMap).measurable.comp
      (ha.prodMk (hb.prodMk hkT))

end Vector
end Lorentz
