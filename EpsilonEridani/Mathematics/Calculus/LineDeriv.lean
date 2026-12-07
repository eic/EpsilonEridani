/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Line derivatives as derivatives along a line

This file extends `Mathlib.Analysis.Calculus.LineDeriv.Basic` with the unfolding of
`HasLineDerivAt` as a statement about `HasDerivAt`, so that curve statements apply to line
derivatives.

## Main statements

* `EpsilonEridani.hasLineDerivAt_iff_hasDerivAt`: a line derivative is the derivative along
  the line.
-/

public section

namespace EpsilonEridani

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A line derivative of `f` at `x` in the direction `v` is the derivative of `f` along the line
`t ↦ x + t • v` at `t = 0`. This is Mathlib's definition of `HasLineDerivAt`, stated as a lemma
so that curve statements about `HasDerivAt` can be used for it. -/
theorem hasLineDerivAt_iff_hasDerivAt {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : F} {x v : E} :
    HasLineDerivAt 𝕜 f f' x v ↔ HasDerivAt (fun t : 𝕜 => f (x + t • v)) f' 0 :=
  Iff.rfl

end EpsilonEridani
