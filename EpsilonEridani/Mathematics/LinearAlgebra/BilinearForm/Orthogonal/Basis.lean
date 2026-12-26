/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bilinear maps on an orthogonal basis

Over a field, as many pairwise orthogonal non-null vectors for a bilinear form `g` as the dimension
of the space form a basis, so a bilinear map is determined by its values on their pairs. For a
symmetric bilinear map the pairs `(i, j)` with `i ≤ j` suffice
(`LinearMap.BilinForm.bilinMap_eq_zero_of_iIsOrtho`).
-/

public section

namespace LinearMap.BilinForm

/-- A symmetric bilinear map that vanishes on the pairs from a `g`-orthogonal family of non-null
vectors, as many as the dimension of the space, is zero. -/
theorem bilinMap_eq_zero_of_iIsOrtho {K V M ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommMonoid M] [Module K M] [Fintype ι] [LinearOrder ι]
    {g : LinearMap.BilinForm K V} {D : V →ₗ[K] V →ₗ[K] M} (hD : ∀ v w, D v w = D w v) {u : ι → V}
    (hcard : Fintype.card ι = Module.finrank K V) (hu : g.iIsOrtho u)
    (hu0 : ∀ i, g (u i) (u i) ≠ 0) (h : ∀ i j, i ≤ j → D (u i) (u j) = 0) : D = 0 := by
  have hli : LinearIndependent K u := linearIndependent_of_iIsOrtho hu hu0
  let b := basisOfLinearIndependentOfCardEqFinrank' u hli hcard
  have hb : ⇑b = u := coe_basisOfLinearIndependentOfCardEqFinrank' u hli hcard
  refine b.ext fun i => b.ext fun j => ?_
  rw [hb, LinearMap.zero_apply, LinearMap.zero_apply]
  exact (le_total i j).elim (h i j) fun hji => (hD _ _).trans (h j i hji)

end LinearMap.BilinForm
