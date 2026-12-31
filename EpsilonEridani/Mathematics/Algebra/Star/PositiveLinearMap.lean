/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Analysis.StarAlgebra.GNS.Basic

/-!
# Positive linear functionals on complex star-ordered rings

A positive functional preserves the involution and takes the self-adjoint part of an element
to the real part of its value. Star preservation uses Tau Ceti's
`StarPositiveFunctional.ofPositiveLinearMap`.
-/

public section

open scoped ComplexOrder

namespace EpsilonEridani.PositiveLinearMap

variable {A : Type*} [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [Algebra ℂ A] [StarModule ℂ A]

/-- A complex positive functional preserves star. -/
theorem map_star (f : A →ₚ[ℂ] ℂ) (a : A) : f (star a) = star (f a) := by
  simpa only [TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply] using
    (TauCeti.StarPositiveFunctional.ofPositiveLinearMap f).map_star a

/-- A complex positive functional sends the self-adjoint part to the real part of the value. -/
theorem map_selfAdjointPart (f : A →ₚ[ℂ] ℂ) (a : A) :
    f (selfAdjointPart ℝ a) = ((f a).re : ℂ) := by
  let : StarHomClass (A →ₚ[ℂ] ℂ) A ℂ := ⟨map_star⟩
  exact (_root_.map_realPart f a).trans (Complex.coe_realPart _)

end EpsilonEridani.PositiveLinearMap
