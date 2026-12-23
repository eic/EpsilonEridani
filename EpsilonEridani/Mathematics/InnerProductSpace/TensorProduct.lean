/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Symmetric operators on tensor products of inner product spaces

`Mathlib.Analysis.InnerProductSpace.TensorProduct` puts an inner product on `E ⊗ F`, with
`⟪x ⊗ y, x' ⊗ y'⟫ = ⟪x, x'⟫ ⟪y, y'⟫`, and computes the adjoint of `TensorProduct.map f g` for
finite-dimensional factors (`TensorProduct.adjoint_map`). This file records, with no
finite-dimensionality assumption, that tensor products of symmetric operators and the swap of the
two factors of `E ⊗ E` are symmetric operators.

## Main statements

* `LinearMap.IsSymmetric.map`: `f ⊗ g` is symmetric when `f` and `g` are.
* `TensorProduct.isSymmetric_comm`: the swap `x ⊗ y ↦ y ⊗ x` of `E ⊗ E` is symmetric.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace LinearMap.IsSymmetric

open TensorProduct

/-- The tensor product `f ⊗ g` of two symmetric operators is symmetric. -/
protected theorem map {f : E →ₗ[𝕜] E} {g : F →ₗ[𝕜] F} (hf : f.IsSymmetric)
    (hg : g.IsSymmetric) : (TensorProduct.map f g).IsSymmetric := fun x y =>
  x.inductionOn
    (fun a b => y.inductionOn (fun c d => by simp only [map_tmul, inner_tmul, hf a c, hg b d])
      fun _ _ h₁ h₂ => by simp only [map_add, inner_add_right, h₁, h₂])
    fun _ _ h₁ h₂ => by simp only [map_add, inner_add_left, h₁, h₂]

end LinearMap.IsSymmetric

namespace TensorProduct

variable (𝕜 E) in
/-- The swap `x ⊗ y ↦ y ⊗ x` of the two factors of `E ⊗ E` is symmetric: being an isometric
involution (`TensorProduct.inner_comm_comm`, `TensorProduct.comm_comm`), it is its own adjoint. -/
theorem isSymmetric_comm : (TensorProduct.comm 𝕜 E E).toLinearMap.IsSymmetric := fun x y => by
  rw [LinearEquiv.coe_toLinearMap, ← inner_comm_comm (TensorProduct.comm 𝕜 E E x) y,
    comm_comm]

end TensorProduct
