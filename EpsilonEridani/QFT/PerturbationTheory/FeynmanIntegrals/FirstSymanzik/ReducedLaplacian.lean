/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.MatrixTree
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic

/-!
# The first Symanzik polynomial and the reduced Laplacian

The first Symanzik polynomial `U_G` sums over spanning forests the product of the variables of the
edges *outside* the forest, while the matrix-tree theorem sums the product of the weights of the
edges *in* the forest. At nonzero values `x e` of the variables the two are related by inverting
the weights,
`U_G(x) = (∏_e x e) * ∑_F ∏_{e ∈ F} (x e)⁻¹`,
so `U_G(x)` is `∏_e x e` times the determinant of the reduced Laplacian of `G` with weights
`(x e)⁻¹`. In terms of Schwinger parameters these weights are the conductances of the propagators
regarded as resistors.

## Main results

* `eval_symanzikU_eq_finprod_mul_finsum_inv`: `U_G` in terms of the products of inverse variables
  over spanning forests.
* `eval_symanzikU_eq_finprod_mul_det`: `U_G` in terms of the determinant of the reduced weighted
  Laplacian.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §4.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
-/

public section

open Set Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β K : Type*} [Field K] {G : Graph α β} {x : β → K}

/-- At nonzero values of the edge variables, the first Symanzik polynomial is the product of all
the variables times the sum over spanning forests `F` of the products of the inverse variables of
the edges in `F`. -/
theorem eval_symanzikU_eq_finprod_mul_finsum_inv [Finite E(G)] (hx : ∀ e ∈ E(G), x e ≠ 0) :
    eval x (symanzikU K G) =
      (∏ᶠ e ∈ E(G), x e) * ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ e ∈ F, (x e)⁻¹ := by
  rw [symanzikU_eq_sum_prod, map_sum,
    finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFE : F ⊆ E(G) := IsSpanningForest.subset_edgeSet (by simpa using hF)
  have hFfin := (toFinite E(G)).subset hFE
  have hF0 : ∏ᶠ e ∈ F, x e ≠ 0 := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hFfin]
    exact Finset.prod_ne_zero_iff.mpr fun e he => hx e (hFE (by simpa using he))
  -- Split the product over all edges into those in `F`, which cancel, and those outside.
  rw [map_prod, finprod_mem_inv_distrib _ hFfin, ← finprod_mem_mul_sdiff hFE (toFinite E(G)),
    mul_right_comm, mul_inv_cancel₀ hF0, one_mul,
    finprod_mem_eq_finite_toFinset_prod _ (toFinite (E(G) \ F))]
  simp only [eval_X]

/-- **The first Symanzik polynomial from the reduced Laplacian.** At nonzero values of
the edge variables, the first Symanzik polynomial is the product of all the variables times the
determinant of the Laplacian weighted by the inverse variables, with the rows and columns of one
vertex of each connected component deleted. -/
theorem eval_symanzikU_eq_finprod_mul_det [DecidableEq V(G)] [Finite V(G)] [Fintype E(G)]
    {R : Set V(G)} [Fintype {v : V(G) // v ∉ R}] (o : G.Orientation)
    (hR : ∀ v : V(G), ∃! r : V(G), r ∈ R ∧ G.Reachable v r) (hx : ∀ e ∈ E(G), x e ≠ 0) :
    eval x (symanzikU K G) =
      (∏ᶠ e ∈ E(G), x e) *
        ((weightedLapMatrix o.tail o.head fun e => (x e)⁻¹).submatrix
          (fun v : {v : V(G) // v ∉ R} => v.val) fun v => v.val).det := by
  rw [eval_symanzikU_eq_finprod_mul_finsum_inv hx,
    o.det_submatrix_weightedLapMatrix_eq_finsum_isSpanningForest (fun e => (x e)⁻¹) hR]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
