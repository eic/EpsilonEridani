/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Evaluation of continuous linear maps, linear over further scalars

Mathlib's `ContinuousLinearMap.applyₗ` and `ContinuousLinearMap.apply` evaluate a continuous
`𝕜`-linear map at a vector, as a map that is linear over `𝕜`. If the target is also a module over
`S`, with an action that commutes with that of `𝕜`, and multiplication by each fixed element of `S`
is continuous on the target, then the space of continuous `𝕜`-linear maps is also a module over `S`,
and evaluation is linear over `S`. For example, evaluation at a vector is a complex-linear map
from the real-linear maps with values in a complex vector space, so it can be composed with
holomorphic and meromorphic functions valued in such maps. The construction follows Mathlib's
`PointwiseConvergenceCLM.evalCLM`
(`Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM`), the evaluation map for the
topology of pointwise convergence, here for the topology of bounded convergence and for further
scalars `S`.

## Main definition

* `ContinuousLinearMap.evalCLM`: evaluation at a vector as a continuous `S`-linear map.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] [AddCommGroup F] [Module 𝕜₂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- Evaluation at `v` of the continuous semilinear maps from `E` to `F`, as a continuous linear map
over any scalars `S` whose action on `F` commutes with that of `𝕜₂`, if multiplication by each fixed
element of `S` is continuous on `F`. -/
def evalCLM (S : Type*) [Semiring S] [Module S F] [SMulCommClass 𝕜₂ S F] [ContinuousConstSMul S F]
    (v : E) : (E →SL[σ] F) →L[S] F where
  toLinearMap := (coeLMₛₗ (S₃ := S) σ).flip v
  cont := continuous_eval_const v

@[simp]
theorem evalCLM_apply (S : Type*) [Semiring S] [Module S F] [SMulCommClass 𝕜₂ S F]
    [ContinuousConstSMul S F] (v : E) (L : E →SL[σ] F) : evalCLM S v L = L v :=
  (rfl)

end ContinuousLinearMap
