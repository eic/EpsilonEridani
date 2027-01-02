/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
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

namespace EpsilonEridani

/-- Complex positive linear functionals preserve star, by Tau Ceti's square-positive bridge. -/
scoped instance {A : Type*} [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
    [Algebra ℂ A] [StarModule ℂ A] : StarHomClass (A →ₚ[ℂ] ℂ) A ℂ where
  map_star f a := by
    simpa only [TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply] using
      (TauCeti.StarPositiveFunctional.ofPositiveLinearMap f).map_star a

end EpsilonEridani
