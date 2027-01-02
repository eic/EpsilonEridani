/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Affine map extensions

Extensions to `Mathlib.LinearAlgebra.AffineSpace.AffineMap`: an affine map out of a product
`k × E` of the scalars with a module splits into its value at `0`, the scalar first coordinate
times its slope along `(1, 0)`, and its linear part on the second factor
(`AffineMap.apply_prodMk_eq_apply_zero_add_smul_add`). It reads an affine function of a spin
vector `(S_L, S_T)` as its unpolarized value plus its longitudinal and transverse parts, as in
`EpsilonEridani.Particles.Parton.TMD.spinHalf_vector_covariant_iff`.
-/

public section

namespace AffineMap

variable {k E Y : Type*} [Ring k] [AddCommGroup E] [Module k E] [AddCommGroup Y] [Module k Y]

/-- An affine map on `k × E` is its value at `0`, plus `a` times its slope along `(1, 0)`, plus
its linear part on the second factor. -/
theorem apply_prodMk_eq_apply_zero_add_smul_add (f : k × E →ᵃ[k] Y) (a : k) (b : E) :
    f (a, b) = f 0 + a • f.linear (1, 0) + f.linear (0, b) := by
  have hab : ((a, b) : k × E) = a • (1, 0) + (0, b) := by simp
  rw [congrFun f.decomp, hab, Pi.add_apply, map_add, map_smul]
  abel

end AffineMap
