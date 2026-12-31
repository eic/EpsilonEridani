/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Mathematics.Calculus.Divergence

/-!
# Divergence of a scalar multiple of a fixed vector
-/

public section

namespace EpsilonEridani

/-- The divergence of `c • v` for constant `v` is the derivative of `c` in the direction `v`. -/
theorem divergence_smul_const_of_hasFDerivAt {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {c : V → 𝕜} {c' : V →L[𝕜] 𝕜} {x : V} (hc : HasFDerivAt c c' x) (v : V) :
    divergence 𝕜 (fun y => c y • v) x = c' v := by
  have hRankOne : (c'.smulRight v).toLinearMap = c'.toLinearMap.smulRight v := by
    ext y
    simp
  rw [divergence, (hc.smul_const v).fderiv, hRankOne, LinearMap.trace_smulRight]
  rfl

end EpsilonEridani
