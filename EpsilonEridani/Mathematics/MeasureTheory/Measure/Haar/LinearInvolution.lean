/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# Linear involutions preserve additive Haar measure

The determinant of a linear involution of a finite-dimensional vector space squares to one, so an
involution, such as a reflection, preserves every additive Haar measure. This specialises TauCeti's
`LinearEquiv.measurePreserving_addHaar_of_det_sq_eq_one`.
-/

public section

open MeasureTheory

namespace LinearMap

/-- A linear involution of a finite-dimensional vector space over a locally compact second countable
field, with the module topology, preserves every additive Haar measure. -/
theorem measurePreserving_addHaar_of_involutive {K V : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [SecondCountableTopology K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [TopologicalSpace V] [IsModuleTopology K V]
    [MeasurableSpace V] [BorelSpace V] (f : V →ₗ[K] V) (μ : Measure V) [μ.IsAddHaarMeasure]
    (hf : Function.Involutive f) : MeasurePreserving f μ μ := by
  have hmul : LinearEquiv.ofInvolutive f hf * LinearEquiv.ofInvolutive f hf = 1 := by
    ext x
    simp [hf x]
  refine (LinearEquiv.ofInvolutive f hf).measurePreserving_addHaar_of_det_sq_eq_one μ ?_
  rw [sq, ← map_mul, hmul, map_one]

end LinearMap
