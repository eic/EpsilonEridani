/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

/-!
# The dimension of a block of endomorphisms

For idempotent endomorphisms `P` and `Q` of a finite-dimensional vector space `V`, the sandwich
map `Γ ↦ Q Γ P` (`LinearMap.mulLeftRight`) projects the endomorphisms of `V` onto a block: its
range consists of the extensions by zero of the linear maps from the range of `P` to the range
of `Q`. Its dimension is therefore the product of the ranks of `P` and `Q`, by
`Module.finrank_linearMap`.

## Main results

* `LinearMap.finrank_range_mulLeftRight_of_isIdempotentElem`: for idempotent `P` and `Q`,
  `finrank (range (Γ ↦ Q Γ P)) = finrank (range P) * finrank (range Q)`.
-/

public section

namespace LinearMap

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  {P Q : Module.End K V}

/-- **The dimension of a block.** For idempotent endomorphisms `P` and `Q`, the endomorphisms of
the form `Q Γ P` form a space of dimension `finrank (range P) * finrank (range Q)`: they are the
extensions by zero of the linear maps from the range of `P` to the range of `Q`. -/
theorem finrank_range_mulLeftRight_of_isIdempotentElem (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) :
    finrank K (range (mulLeftRight K (Q, P))) = finrank K (range P) * finrank K (range Q) := by
  -- extension by zero of a map from the range of `P` to the range of `Q`
  let E : (range P →ₗ[K] range Q) →ₗ[K] Module.End K V :=
    compRight K (range Q).subtype ∘ₗ lcomp K (range Q) P.rangeRestrict
  have hE : ∀ f ψ, E f ψ = f (P.rangeRestrict ψ) := fun _ _ => rfl
  have hinj : Function.Injective E := by
    intro f g h
    ext ⟨x, ψ, rfl⟩ : 1
    exact Subtype.ext ((hE f ψ).symm.trans ((LinearMap.congr_fun h ψ).trans (hE g ψ)))
  -- its image is exactly the range of the sandwich map
  have hrange : range E = range (mulLeftRight K (Q, P)) := by
    ext Γ
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨E f, LinearMap.ext fun ψ => ?_⟩
      have hrr : P.rangeRestrict (P ψ) = P.rangeRestrict ψ :=
        Subtype.ext (LinearMap.congr_fun hP ψ)
      rw [mulLeftRight_apply, mul_apply_eq_comp, mul_apply_eq_comp, hE, hE, hrr]
      exact (IsIdempotentElem.mem_range_iff hQ).1 (f _).2
    · rintro ⟨Γ, rfl⟩
      exact ⟨(Q * Γ).codRestrict (range Q) (fun ψ => mem_range_self _ _) ∘ₗ (range P).subtype,
        LinearMap.ext fun ψ => by simp [hE]⟩
  rw [← hrange, finrank_range_of_inj hinj, finrank_linearMap]

end LinearMap
