/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The dimension of a block of endomorphisms

For endomorphisms `P` and `Q` of a finite-dimensional vector space `V`, the sandwich map
`Γ ↦ Q Γ P` (`LinearMap.mulLeftRight`) sends the endomorphisms of `V` onto a block: its range
is the space of the endomorphisms that factor through `P` with values in the range of `Q`, the
composites of `P` with a linear map from the range of `P` to the range of `Q`. Its dimension is
therefore the product of the ranks of `P` and `Q`, by `Module.finrank_linearMap`.

## Main results

* `LinearMap.finrank_range_mulLeftRight`: for any `P` and `Q`,
  `finrank (range (Γ ↦ Q Γ P)) = finrank (range P) * finrank (range Q)`.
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
  have hE : ∀ f ψ, E f ψ = f (P.rangeRestrict ψ) := fun _ _ => rfl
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
        have h4 : Q.rangeRestrict (s y) = y := LinearMap.congr_fun hs y
        calc Q (s y) = (Q.rangeRestrict (s y) : V) := rfl
          _ = (y : V) := by rw [h4]
      refine ⟨Γ', LinearMap.ext fun ψ => ?_⟩
      calc mulLeftRight K (Q, P) Γ' ψ = Q (Γ' (P ψ)) := by
            rw [mulLeftRight_apply, mul_apply_eq_comp, mul_apply_eq_comp]
        _ = Q (Γ' ((range P).subtype (P.rangeRestrict ψ))) := rfl
        _ = Q (s (f (P.rangeRestrict ψ))) := by
            rw [show s (f (P.rangeRestrict ψ)) = (s ∘ₗ f) (P.rangeRestrict ψ) from
              (LinearMap.comp_apply s f (P.rangeRestrict ψ)).symm,
              ← LinearMap.congr_fun hΓ (P.rangeRestrict ψ), LinearMap.comp_apply]
        _ = (f (P.rangeRestrict ψ) : V) := hQs _
    · rintro ⟨Γ, rfl⟩
      exact ⟨(Q * Γ).codRestrict (range Q) (fun ψ => mem_range_self _ _) ∘ₗ (range P).subtype,
        LinearMap.ext fun ψ => by simp [hE]⟩
  rw [← hrange, finrank_range_of_inj hinj, finrank_linearMap]

end LinearMap
