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

Let a module `M` over a commutative Banach algebra `𝕜` be the internal direct sum of submodules
`V i`, and let `Y` be the endomorphism that multiplies the elements of `V i` by a scalar `w i`, Tau
Ceti's `DirectSum.IsInternal.diagonalAlgHom`. The endomorphism `D_t` that multiplies them by
`exp (t * w i)` is the exponential of `t Y`. Since `M` carries no topology, this is stated after
applying an arbitrary linear map `f` from `M` to a topological module, as convergence of the
exponential series, and to a normed space, as the derivative in a real or complex parameter `t`.

## Main statements

* `DirectSum.IsInternal.hasSum_linearMap_diagonalAlgHom_exp`: over a commutative Banach algebra, the
  series `∑ k, t ^ k / k! • f (Y ^ k x)` converges to `f (D_t x)`.
* `DirectSum.IsInternal.hasDerivAt_linearMap_diagonalAlgHom_exp`: for `t` in `ℝ` or `ℂ`,
  `t ↦ f (D_t x)` has derivative `f (D_t (Y x))`.
-/

public section

open scoped Nat

namespace DirectSum.IsInternal

/-- Over a commutative Banach algebra, for every linear map `f` to a topological module, the
exponential series `∑ k, t ^ k / k! • f (Y ^ k x)` converges to `f (D_t x)`, where `Y` and `D_t` are
the diagonal endomorphisms with weights `w i` and `exp (t * w i)`. -/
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

/-- Let `𝕜` be a commutative Banach algebra over `K = ℝ` or `ℂ`. For every `𝕜`-linear map `f` to a
normed space over `K` on which `𝕜` acts boundedly, `t ↦ f (D_t x)` has derivative `f (D_t (Y x))` in
the parameter `t : K`, where `Y` and `D_t` are the diagonal endomorphisms with weights `w i` and
`exp (t * w i)`. The case `𝕜 = K` is included. -/
theorem hasDerivAt_linearMap_diagonalAlgHom_exp {K 𝕜 M E ι : Type*} [RCLike K] [NormedCommRing 𝕜]
    [NormedAlgebra K 𝕜] [CompleteSpace 𝕜] [AddCommMonoid M] [Module 𝕜 M] [DecidableEq ι]
    {V : ι → Submodule 𝕜 M} (hV : DirectSum.IsInternal V) (w : ι → 𝕜) [NormedAddCommGroup E]
    [NormedSpace K E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [IsScalarTower K 𝕜 E] (f : M →ₗ[𝕜] E) (t : K)
    (x : M) :
    HasDerivAt
      (fun s : K => f (hV.diagonalAlgHom (fun i => NormedSpace.exp (algebraMap K 𝕜 s * w i)) x))
      (f (hV.diagonalAlgHom (fun i => NormedSpace.exp (algebraMap K 𝕜 t * w i))
        (hV.diagonalAlgHom w x))) t := by
  induction x using hV.induction with
  | zero => simpa using hasDerivAt_const t (0 : E)
  | add x y hx hy => simpa using hx.fun_add hy
  | mem i x hx =>
    have h := (hasDerivAt_exp_smul_const (w i) t).smul_const (f x)
    simpa [hV.diagonalAlgHom_apply_of_mem _ hx, smul_smul, mul_comm, Algebra.smul_def] using h

end DirectSum.IsInternal
