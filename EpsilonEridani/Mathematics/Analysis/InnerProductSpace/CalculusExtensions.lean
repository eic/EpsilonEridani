/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Iterated derivatives of inner products with a fixed vector

Pairing a real-parameter curve with a fixed vector in the first slot commutes with
iterated differentiation. This identifies the Taylor derivatives of the scalar pairing
with pairings against the Taylor derivatives of the curve.
-/

public section

open scoped InnerProductSpace

namespace EpsilonEridani

/-- The iterated derivative of a pairing with a fixed left vector is the pairing with the
iterated derivative of the curve, provided the curve is smooth to the required order. -/
theorem iteratedDeriv_inner_const_left {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [LinearMap.CompatibleSMul E 𝕜 ℝ 𝕜]
    (w : E) {f : ℝ → E} {t : ℝ} {k : ℕ} (h : ContDiffAt ℝ k f t) :
    iteratedDeriv k (fun s => ⟪w, f s⟫_𝕜) t = ⟪w, iteratedDeriv k f t⟫_𝕜 := by
  simpa only [ContinuousLinearMap.coe_restrictScalars', coe_innerSL_apply, Function.comp_def] using
    ((innerSL 𝕜 w).restrictScalars ℝ).iteratedDeriv_comp_left h le_rfl

end EpsilonEridani
