/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Ranks of endomorphisms and matrices

For endomorphisms `P` and `Q` of a finite-dimensional vector space `V`, the sandwich map
`Γ ↦ Q Γ P` (`LinearMap.mulLeftRight`) sends the endomorphisms of `V` onto a block: its range
is the space of the endomorphisms that factor through `P` with values in the range of `Q`, the
composites of `P` with a linear map from the range of `P` to the range of `Q`. Its dimension is
therefore the product of the ranks of `P` and `Q`, by `Module.finrank_linearMap`.

The matrix form gives the dimension of a sandwich map in terms of matrix ranks.
If a square matrix squares to a scalar multiple of itself, its trace is that scalar
times its rank.

## Main results

* `LinearMap.finrank_range_mulLeftRight`: for any `P` and `Q`,
  `finrank (range (Γ ↦ Q Γ P)) = finrank (range P) * finrank (range Q)`.
* `EpsilonEridani.finrank_range_mulLeftRight_matrix`: the same dimension in terms of matrix ranks.
* `EpsilonEridani.trace_eq_mul_rank_of_mul_self_eq_smul`: the trace of a matrix whose square
  is a scalar multiple of itself.
-/

public section

namespace LinearMap

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  {P Q : Module.End K V}

/-- **The dimension of a block.** The endomorphisms of the form `Q Γ P` form a space of
dimension `finrank (range P) * finrank (range Q)`: they are the composites of `P` with the
linear maps from the range of `P` to the range of `Q`. -/
theorem finrank_range_mulLeftRight :
    finrank K (range (mulLeftRight K (Q, P))) = finrank K (range P) * finrank K (range Q) := by
  -- the composite of `P` with a map from the range of `P` to the range of `Q`
  let E : (range P →ₗ[K] range Q) →ₗ[K] Module.End K V :=
    compRight K (range Q).subtype ∘ₗ lcomp K (range Q) P.rangeRestrict
  have hE : ∀ f ψ, E f ψ = f (P.rangeRestrict ψ) := fun _ _ => by simp [E]
  have hinj : Function.Injective E := by
    intro f g h
    ext ⟨x, ψ, rfl⟩ : 1
    exact Subtype.ext ((hE f ψ).symm.trans ((LinearMap.congr_fun h ψ).trans (hE g ψ)))
  -- its image is exactly the range of the sandwich map
  have hrange : range E = range (mulLeftRight K (Q, P)) := by
    ext Γ
    constructor
    · -- lift the map along `Q`, which is onto its range, and extend it from the range of `P`
      rintro ⟨f, rfl⟩
      obtain ⟨s, hs⟩ := Q.rangeRestrict.exists_rightInverse_of_surjective Q.range_rangeRestrict
      obtain ⟨Γ', hΓ⟩ := LinearMap.exists_extend (s ∘ₗ f)
      have hQs : ∀ y : range Q, Q (s y) = (y : V) := fun y => by
        simpa using congrArg Subtype.val (LinearMap.congr_fun hs y)
      refine ⟨Γ', LinearMap.ext fun ψ => ?_⟩
      calc mulLeftRight K (Q, P) Γ' ψ = Q (Γ' (P ψ)) := by
            rw [mulLeftRight_apply, mul_apply_eq_comp, mul_apply_eq_comp]
        _ = Q (s (f (P.rangeRestrict ψ))) := by
            simpa using congrArg Q (LinearMap.congr_fun hΓ (P.rangeRestrict ψ))
        _ = (f (P.rangeRestrict ψ) : V) := hQs _
    · rintro ⟨Γ, rfl⟩
      exact ⟨(Q * Γ).codRestrict (range Q) (fun ψ => mem_range_self _ _) ∘ₗ (range P).subtype,
        LinearMap.ext fun ψ => by simp [hE]⟩
  rw [← hrange, finrank_range_of_inj hinj, finrank_linearMap]

end LinearMap

namespace EpsilonEridani

open Matrix Module

/-- If a square matrix over a domain squares to a scalar multiple of itself, its trace is
that scalar times its rank. -/
theorem trace_eq_mul_rank_of_mul_self_eq_smul {R n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] {S : Matrix n n R} {a : R} (h : S * S = a • S) :
    S.trace = a * (S.rank : R) := by
  classical
  have ht := TauCeti.LinearMap.trace_eq_mul_finrank_range
    (f := S.mulVecLin) (by
      calc
        S.mulVecLin * S.mulVecLin = (S * S).mulVecLin := by
          rw [mulVecLin_mul, Module.End.mul_eq_comp]
        _ = a • S.mulVecLin := by
          rw [h]
          apply LinearMap.ext
          intro v
          simp only [Matrix.mulVecLin_apply, LinearMap.smul_apply, Matrix.smul_mulVec])
  rwa [trace_mulVecLin_eq, finrank_range_mulVecLin] at ht

/-- Over a field, the dimension of the space of matrices of the form `Q A P` is the
product of the ranks of `P` and `Q`. -/
theorem finrank_range_mulLeftRight_matrix {K n : Type*} [Field K] [Fintype n]
    {P Q : Matrix n n K} :
    finrank K (LinearMap.range (LinearMap.mulLeftRight K (Q, P))) = P.rank * Q.rank := by
  classical
  let e := (Matrix.toLinAlgEquiv' (R := K) (n := n)).toLinearEquiv
  let f := LinearMap.mulLeftRight K (Q, P)
  let g := LinearMap.mulLeftRight K (Q.mulVecLin, P.mulVecLin)
  have he (A : Matrix n n K) : e A = A.mulVecLin := by
    apply LinearMap.ext
    intro v
    simpa only [e, AlgEquiv.coe_toLinearEquiv, Matrix.mulVecLin_apply] using
      Matrix.toLinAlgEquiv'_apply A v
  have h : g.comp e.toLinearMap = e.toLinearMap.comp f := by
    ext1 A
    simp [f, g, he, LinearMap.mulLeftRight_apply, mulVecLin_mul, Module.End.mul_eq_comp]
  rw [← LinearMap.finrank_range_eq_of_comp_eq f e e.surjective h,
    LinearMap.finrank_range_mulLeftRight]
  rw [finrank_range_mulVecLin, finrank_range_mulVecLin]

end EpsilonEridani
