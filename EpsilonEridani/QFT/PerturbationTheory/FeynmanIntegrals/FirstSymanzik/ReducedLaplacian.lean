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
`U_G(x) = (∏_e x e) * ∑_F ∏_{e ∈ F} (x e)⁻¹` (`eval_symanzikU_eq_finprod_mul_finsum_inv`),
so `U_G(x)` is `∏_e x e` times the determinant of the reduced Laplacian of `G` with weights
`(x e)⁻¹`. In terms of Schwinger parameters these weights are the conductances of the propagators
regarded as resistors.

## Main results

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

variable {α β K : Type*} {G : Graph α β} {x : β → K}

/-- **The first Symanzik polynomial from the reduced Laplacian.** At nonzero values of
the edge variables, the first Symanzik polynomial is the product of all the variables times the
determinant of the Laplacian weighted by the inverse variables, with the rows and columns of one
vertex of each connected component deleted. -/
theorem eval_symanzikU_eq_finprod_mul_det [Field K] [DecidableEq V(G)] [Finite V(G)]
    [Fintype E(G)] {R : Set V(G)} [Fintype {v : V(G) // v ∉ R}] (o : G.Orientation)
    (hR : G.IsComponentTransversal R) (hx : ∀ e ∈ E(G), x e ≠ 0) :
    eval x (symanzikU K G) =
      (∏ᶠ e ∈ E(G), x e) *
        (reducedWeightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) R).det := by
  rw [eval_symanzikU_eq_finprod_mul_finsum_inv hx,
    o.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest _ hR]
  -- A spanning forest consists of edges of `G`, so its product may be taken over `E(G)`.
  refine congrArg _ (finsum_mem_congr rfl fun F hF => ?_)
  have hFE : Subtype.val '' {e : E(G) | e.val ∈ F} = F :=
    Subtype.coe_image_of_subset (IsSpanningForest.subset_edgeSet hF)
  conv_lhs => rw [← hFE]
  exact finprod_mem_image Subtype.val_injective.injOn

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
