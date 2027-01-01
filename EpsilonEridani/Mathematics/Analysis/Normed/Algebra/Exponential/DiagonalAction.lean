/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.LinearAlgebra.End.DiagonalAction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.DirectSum.Internal

/-!
# The exponential of a diagonal endomorphism

Let a module `M` be the internal direct sum of submodules `V i`, and let `Y` be the endomorphism
that multiplies the elements of `V i` by a scalar `w i`, Tau Ceti's
`DirectSum.IsInternal.diagonalAlgHom`. The endomorphism that multiplies them by `exp (t * w i)` is
the exponential of `t Y`. Since `M` carries no topology, this is stated after applying an arbitrary
linear map from `M` to a topological module or a normed space: the exponential series converges, and
the derivative in `t` is the one of an exponential.

## Main statements

* `DirectSum.IsInternal.hasSum_linearMap_diagonalAlgHom_exp`: convergence of the exponential series.
* `DirectSum.IsInternal.hasDerivAt_linearMap_diagonalAlgHom_exp`: the derivative in `t`.
-/

public section

open scoped Nat

namespace DirectSum.IsInternal

/-- For every linear map `f` to a topological module, the exponential series
`∑ k, t ^ k / k! • f (Y ^ k x)` of the diagonal endomorphism `Y` with weights `w` converges to the
value of `f` at the image of `x` under the diagonal endomorphism with weights `exp (t * w i)`. -/
theorem hasSum_linearMap_diagonalAlgHom_exp {𝕜 M E ι : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℚ 𝕜]
    [CompleteSpace 𝕜] [AddCommMonoid M] [Module 𝕜 M] [DecidableEq ι] {V : ι → Submodule 𝕜 M}
    (hV : DirectSum.IsInternal V) (w : ι → 𝕜) [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] (f : M →ₗ[𝕜] E) (t : 𝕜) (x : M) :
    HasSum (fun k : ℕ => ((k !⁻¹ : ℚ) • t ^ k) • f ((hV.diagonalAlgHom w ^ k) x))
      (f (hV.diagonalAlgHom (fun i => NormedSpace.exp (t * w i)) x)) := by
  induction x using hV.induction with
  | zero => simp
  | add x y hx hy => simpa using hx.add hy
  | mem i x hx =>
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (t * w i)).smul_const (f x)
    simpa [← map_pow, hV.diagonalAlgHom_apply_of_mem _ hx, mul_pow, smul_smul] using h

/-- For every linear map `f` to a normed space, the value of `f` at the image of `x` under the
diagonal endomorphism with weights `exp (t * w i)` has a derivative in `t`, obtained by applying the
diagonal endomorphism with weights `w` to `x`. -/
theorem hasDerivAt_linearMap_diagonalAlgHom_exp {𝕜 M E ι : Type*} [RCLike 𝕜] [AddCommMonoid M]
    [Module 𝕜 M] [DecidableEq ι] {V : ι → Submodule 𝕜 M} (hV : DirectSum.IsInternal V) (w : ι → 𝕜)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : M →ₗ[𝕜] E) (t : 𝕜) (x : M) :
    HasDerivAt (fun s => f (hV.diagonalAlgHom (fun i => NormedSpace.exp (s * w i)) x))
      (f (hV.diagonalAlgHom (fun i => NormedSpace.exp (t * w i)) (hV.diagonalAlgHom w x))) t := by
  induction x using hV.induction with
  | zero => simpa using hasDerivAt_const t (0 : E)
  | add x y hx hy => simpa using hx.fun_add hy
  | mem i x hx =>
    have h := (hasDerivAt_exp_smul_const (𝕂 := 𝕜) (w i) t).smul_const (f x)
    simpa [hV.diagonalAlgHom_apply_of_mem _ hx, smul_smul, mul_comm] using h

end DirectSum.IsInternal
