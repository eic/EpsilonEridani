/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The chain rule for quadratic maps

Mathlib's `QuadraticMap.hasLineDerivAt` differentiates a quadratic map along a straight line,
with the polar bilinear map as line derivative. This file differentiates it along any
differentiable curve in a finite-dimensional space: the derivative of `s ↦ Q (c s)` is
`polar Q (c t) c'`.

## Main results

- `QuadraticMap.hasDerivAt_comp`: the chain rule. If `HasDerivAt c c' t`, the derivative of
  `s ↦ Q (c s)` at `t` is `polar Q (c t) c'`.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace QuadraticMap

/-- The chain rule for a quadratic map on a finite-dimensional space: along a differentiable
curve `c`, the derivative of `s ↦ Q (c s)` at `t` is the polar bilinear map
`polar Q (c t) c'` at the point and the velocity. -/
theorem hasDerivAt_comp (Q : QuadraticMap 𝕜 E F) {c : 𝕜 → E} {c' : E} {t : 𝕜}
    (hc : HasDerivAt c c' t) : HasDerivAt (fun s => Q (c s)) (polar Q (c t) c') t := by
  -- `Q x = B x x` for the bilinear map `B = Q.toBilin b` of a basis (this needs no
  -- `Invertible (2 : 𝕜)`), and `B` is continuous in finite dimensions, so the product rule applies
  let B := Q.toBilin (Module.finBasis 𝕜 E)
  let B' : E →L[𝕜] E →L[𝕜] F :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  have hB (x y : E) : B' x y = B x y := by
    simp only [B', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
  have hQ (x : E) : Q x = B x x := by
    rw [← LinearMap.BilinMap.toQuadraticMap_apply, toQuadraticMap_toBilin]
  have h := (HasFDerivAt.comp_hasDerivAt t B'.hasFDerivAt hc).clm_apply hc
  simp only [Function.comp_def, hB, ← hQ] at h
  -- the derivative `B c' (c t) + B (c t) c'` is the polar of `Q`
  refine h.congr_deriv ?_
  rw [polar, hQ (c t + c'), hQ, hQ, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  abel

end QuadraticMap
