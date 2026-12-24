/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.IncidenceMatrix
public import EpsilonEridani.Mathematics.Graph.RootedForest
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.Graph.Simple
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.Order.Hom.PowersetCard

/-!
# The matrix-tree theorem for weighted multigraphs

Let `B` be the signed incidence matrix of an orientation of a multigraph `G`, with rows indexed by
edges and columns by vertices, and let `x` assign to each edge a weight in a commutative ring. The
weighted Laplacian is `Λ = Bᵀ diag(x) B`. It does not depend on the orientation, self-loops do not
contribute to it, and parallel edges contribute the sum of their weights.

The rows of `Λ` sum to zero, so its determinant carries no information; the principal minors do.
Deleting the rows and columns of a set `R` of vertices leaves a matrix with determinant
`∑_F ∏_{e ∈ F} x e`, the sum over the forests `F` of `G` rooted at `R`. When `R` contains one vertex
of each connected component of `G` these are the spanning forests of `G`, so the determinant is
the same for every such `R`; for a connected graph this is Kirchhoff's matrix-tree theorem. Applied
to inverse Schwinger parameters it gives the first Symanzik polynomial of a Feynman graph.

The proof expands the minor by the Cauchy–Binet formula. The term of a set `T` of edges is the
square of a minor of `B`, times the weight of `T`, and that minor is `1` or `-1` if `T` is a forest
rooted at `R` and `0` otherwise.

## Main definitions

* `Graph.weightedLapMatrix`: the weighted Laplacian matrix of a multigraph.
* `Graph.reducedWeightedLapMatrix`: the weighted Laplacian with the rows and columns of a set of
  vertices deleted.

## Main results

* `Graph.Orientation.weightedLapMatrix_eq`: the weighted Laplacian is the same for any two
  orientations.
* `Graph.mulVecLin_weightedLapMatrix_inv`: for reciprocal lengths as weights, the weighted Laplacian
  is the matrix of TauCeti's operator `Graph.edgeLaplacian`.
* `Graph.Orientation.weightedLapMatrix_ofSimpleGraph`: for a simple graph with unit weights, the
  weighted Laplacian is `SimpleGraph.lapMatrix`.
* `Graph.Orientation.det_submatrix_signedIncMatrix_eq_one_or_eq_neg_one` and
  `Graph.Orientation.det_submatrix_signedIncMatrix_eq_zero`: the square minors of the incidence
  matrix on the columns off `R`.
* `Graph.Orientation.det_reducedWeightedLapMatrix`: the principal minors of the weighted
  Laplacian are sums over rooted forests.
* `Graph.Orientation.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest`: the matrix-tree
  theorem, for one deleted vertex in each connected component.
* `Graph.Orientation.det_reducedWeightedLapMatrix_of_connected`: the matrix-tree theorem for a
  connected graph.

## References

* TauCeti, `TauCeti.Combinatorics.SimpleGraph.IncMatrix.Minor` and
  `TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree`, the simple-graph case with real or unit
  weights, whose proofs are followed here, especially
  `SimpleGraph.det_submatrix_orientedIncMatrix_sq` and
  `SimpleGraph.det_submatrix_laplacian_weightMatrix`.
* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Theorem 4.7.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach, 1971, Chapter 2.
-/

public section

open Finset Matrix

namespace Graph

variable {α β K : Type*} {G : Graph α β} [DecidableEq V(G)]

/-! ### The weighted Laplacian -/

section Laplacian

variable [Fintype E(G)]

/-- The *weighted Laplacian* of a multigraph with chosen edge ends and edge weights `x`: the matrix
`Λ v w = ∑ e, B e v * x e * B e w`, with `B` the signed incidence matrix. -/
def weightedLapMatrix [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K) :
    Matrix V(G) V(G) K :=
  Matrix.of fun v w =>
    ∑ e, signedIncMatrix K tail head e v * x e * signedIncMatrix K tail head e w

/-- The entries of the weighted Laplacian. -/
theorem weightedLapMatrix_apply [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K)
    (v w : V(G)) :
    weightedLapMatrix tail head x v w =
      ∑ e, signedIncMatrix K tail head e v * x e * signedIncMatrix K tail head e w := (rfl)

/-- The weighted Laplacian factors through the signed incidence matrix as `Bᵀ diag(x) B`. -/
theorem weightedLapMatrix_eq_mul [NonAssocRing K] [DecidableEq E(G)] (tail head : E(G) → V(G))
    (x : E(G) → K) :
    weightedLapMatrix tail head x =
      (signedIncMatrix K tail head)ᵀ * diagonal x * signedIncMatrix K tail head := by
  ext v w
  rw [Matrix.mul_apply]
  simp only [weightedLapMatrix_apply, mul_diagonal, transpose_apply]

/-- The weighted Laplacian is symmetric. -/
theorem isSymm_weightedLapMatrix [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K) :
    (weightedLapMatrix tail head x).IsSymm := by
  ext v w
  simp only [transpose_apply, weightedLapMatrix_apply, signedIncMatrix_apply]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

/-- The rows of the weighted Laplacian sum to zero. -/
@[simp]
theorem sum_weightedLapMatrix_apply [NonAssocRing K] [Fintype V(G)] (tail head : E(G) → V(G))
    (x : E(G) → K) (v : V(G)) : ∑ w, weightedLapMatrix tail head x v w = 0 := by
  simp_rw [weightedLapMatrix_apply]
  rw [sum_comm]
  simp [← mul_sum]

/-- The weighted Laplacian does not depend on the orientation. -/
theorem Orientation.weightedLapMatrix_eq [NonAssocRing K] (o o' : G.Orientation) (x : E(G) → K) :
    weightedLapMatrix o.tail o.head x = weightedLapMatrix o'.tail o'.head x := by
  ext v w
  simp only [weightedLapMatrix_apply]
  refine sum_congr rfl fun e _ => ?_
  -- The two orientations agree on `e` or are opposite, which changes both factors by a sign.
  obtain ⟨ht, hh⟩ | ⟨ht, hh⟩ := (o.isLink e).eq_and_eq_or_eq_and_eq (o'.isLink e)
  · simp only [signedIncMatrix_apply, Subtype.ext ht, Subtype.ext hh]
  · simp only [signedIncMatrix_apply, Subtype.ext ht, Subtype.ext hh]
    split_ifs <;> simp

/-- For the reciprocals of rational edge lengths as weights, the weighted Laplacian is the matrix of
the Laplacian operator `Graph.edgeLaplacian`. -/
theorem mulVecLin_weightedLapMatrix_inv [Field K] [Fintype V(G)] (tail head : E(G) → V(G))
    (length : E(G) → ℚ) :
    (weightedLapMatrix tail head fun e => (length e : K)⁻¹).mulVecLin =
      edgeLaplacian K tail head length := by
  classical
  refine LinearMap.ext fun f => funext fun v => ?_
  have hd : signedIncMatrix K tail head *ᵥ f = edgeDifferential tail head f := by
    rw [← mulVecLin_apply, ← edgeDifferentialLinear_eq_mulVecLin, edgeDifferentialLinear_apply]
  rw [weightedLapMatrix_eq_mul, mulVecLin_apply, ← mulVec_mulVec, hd, edgeLaplacian_apply,
    edgeDivergence_apply]
  simp only [mulVec, dotProduct, mul_diagonal, transpose_apply, signedIncMatrix_apply]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring

/-- **The weighted Laplacian of a simple graph.** For the multigraph of a simple graph `H` with unit
weights, the weighted Laplacian is `H.lapMatrix`, with the vertices of `H` identified with those of
the multigraph by `SimpleGraph.ofSimpleGraphVertexEquiv`. -/
theorem Orientation.weightedLapMatrix_ofSimpleGraph [NonAssocRing K] {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] [DecidableEq V(ofSimpleGraph H)]
    [Fintype E(ofSimpleGraph H)] (o : (ofSimpleGraph H).Orientation) :
    weightedLapMatrix o.tail o.head (fun _ => (1 : K)) =
      (H.lapMatrix K).reindex H.ofSimpleGraphVertexEquiv H.ofSimpleGraphVertexEquiv := by
  classical
  let O := o.toDartOrientation
  let := Fintype.ofFinite O.carrier
  -- The edges correspond to the darts chosen by `o`.
  let φ : E(ofSimpleGraph H) ≃ O.carrier :=
    { toFun e := ⟨o.dart e, o.dart_mem_toDartOrientation e⟩
      invFun d := ⟨d.val.edge, d.val.edge_mem⟩
      left_inv e := Subtype.ext (o.dart_edge e)
      right_inv d := Subtype.ext (o.dart_of_mem_toDartOrientation d.property) }
  ext v w
  rw [reindex_apply, submatrix_apply, ← H.orientedIncMatrix_mul_transpose (O := O),
    Matrix.mul_apply, ← φ.sum_comp, weightedLapMatrix_apply]
  refine sum_congr rfl fun e _ => ?_
  simp [φ, signedIncMatrix_apply, SimpleGraph.orientedIncMatrix_apply, Subtype.ext_iff]

/-- The *reduced weighted Laplacian* of a multigraph: the weighted Laplacian with the rows and
columns of the vertices in `R` deleted. -/
def reducedWeightedLapMatrix [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K)
    (R : Set V(G)) : Matrix {v : V(G) // v ∉ R} {v : V(G) // v ∉ R} K :=
  (weightedLapMatrix tail head x).submatrix Subtype.val Subtype.val

/-- The reduced weighted Laplacian is the principal submatrix of the weighted Laplacian on the
vertices off `R`. -/
theorem reducedWeightedLapMatrix_def [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K)
    (R : Set V(G)) :
    reducedWeightedLapMatrix tail head x R =
      (weightedLapMatrix tail head x).submatrix Subtype.val Subtype.val := (rfl)

/-- The entries of the reduced weighted Laplacian are those of the weighted Laplacian. -/
@[simp]
theorem reducedWeightedLapMatrix_apply [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K)
    (R : Set V(G)) (v w : {v : V(G) // v ∉ R}) :
    reducedWeightedLapMatrix tail head x R v w = weightedLapMatrix tail head x v w := (rfl)

/-- The reduced weighted Laplacian is symmetric. -/
theorem isSymm_reducedWeightedLapMatrix [NonAssocRing K] (tail head : E(G) → V(G)) (x : E(G) → K)
    (R : Set V(G)) : (reducedWeightedLapMatrix tail head x R).IsSymm :=
  (isSymm_weightedLapMatrix tail head x).submatrix _

/-- The reduced weighted Laplacian does not depend on the orientation. -/
theorem Orientation.reducedWeightedLapMatrix_eq [NonAssocRing K] (o o' : G.Orientation)
    (x : E(G) → K) (R : Set V(G)) :
    reducedWeightedLapMatrix o.tail o.head x R = reducedWeightedLapMatrix o'.tail o'.head x R := by
  rw [reducedWeightedLapMatrix_def, o.weightedLapMatrix_eq o', reducedWeightedLapMatrix_def]

end Laplacian

/-! ### Minors of the incidence matrix -/

section Minor

variable {R : Set V(G)} {ι : Type*}

omit [DecidableEq V(G)] in
/-- The extension by zero of `f` along the vertices `c i` off `R` vanishes on `R`. -/
private theorem extend_apply_of_mem [Zero K] (c : ι ≃ {v : V(G) // v ∉ R}) (f : ι → K) {v : V(G)}
    (hv : v ∈ R) : Function.extend (fun i => (c i).val) f 0 v = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => (c i).property (hi ▸ hv)

omit [DecidableEq V(G)] in
/-- The extension by zero of `f` along the vertices `c i` off `R` reads `f` at `c i`. -/
private theorem extend_apply_val [Zero K] (c : ι ≃ {v : V(G) // v ∉ R}) (f : ι → K) (i : ι) :
    Function.extend (fun i => (c i).val) f 0 (c i) = f i :=
  (Subtype.val_injective.comp c.injective).extend_apply f 0 i

omit [DecidableEq V(G)] in
/-- There are `|V| - |R|` vertices off `R`. -/
private theorem card_notMem_add_ncard [Finite V(G)] (R : Set V(G)) :
    Nat.card {v : V(G) // v ∉ R} + R.ncard = V(G).ncard := by
  have hcompl : Nat.card {v : V(G) // v ∉ R} = Rᶜ.ncard := Nat.card_coe_set_eq Rᶜ
  rw [hcompl, add_comm, Set.ncard_add_ncard_compl, Nat.card_coe_set_eq]

omit [DecidableEq V(G)] in
/-- With `ι` equivalent to the vertices off `R`, the edges `g i` number `|V| - |R|` exactly when
they are distinct. -/
private theorem ncard_range_add_ncard_eq_iff [Finite V(G)] (c : ι ≃ {v : V(G) // v ∉ R})
    {g : ι → E(G)} :
    (Set.range fun i => (g i).val).ncard + R.ncard = V(G).ncard ↔ Function.Injective g := by
  have : Finite ι := .of_equiv _ c.symm
  rw [← card_notMem_add_ncard R, ← Nat.card_congr c, add_left_inj, ← Set.image_univ,
    ← Set.ncard_univ, Set.ncard_image_iff, Set.injOn_univ]
  exact Subtype.val_injective.of_comp_iff g

variable [Fintype ι] [DecidableEq ι]

/-- Over an integral domain, the minor of the incidence matrix on the vertices off `R` and the edges
`g i` is nonzero exactly when these edges form a forest rooted at `R`. -/
private theorem det_submatrix_signedIncMatrix_ne_zero_iff_of_isDomain [CommRing K] [IsDomain K]
    [Finite V(G)] (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) (g : ι → E(G)) :
    ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val).det ≠ 0 ↔
      G.IsRootedForest R (Set.range fun i => (g i).val) := by
  classical
  have hsub : (Set.range fun i => (g i).val) ⊆ E(G) := by
    rintro _ ⟨i, rfl⟩
    exact (g i).property
  rw [isRootedForest_iff_ncard_add_ncard (Set.finite_range _), ncard_range_add_ncard_eq_iff c]
  by_cases hg : Function.Injective g
  swap
  · -- A repeated edge gives two equal rows.
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hg
    simp only [hg, and_false, iff_false, not_not]
    exact det_zero_of_row_eq hne (funext fun k => by simp [hij])
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  have hmul (f : ι → K) := submatrix_signedIncMatrix_mulVec K o.tail o.head g
    (c := fun i => (c i).val) (Subtype.val_injective.comp c.injective) f
  simp only [hsub, hg, true_and, and_true, hmul]
  constructor
  · -- The indicator of a component without a root lies in the kernel.
    intro h
    by_contra! hu
    obtain ⟨u, hu⟩ := hu
    have huR : u ∉ R := fun huR => hu u huR (Reachable.refl (by simp))
    let H := G.restrict (Set.range fun i => (g i).val)
    -- The extension by zero is the indicator of the vertices joined to `u`, as these avoid `R`.
    have hext (v : V(G)) : Function.extend (fun i => (c i).val)
        (fun i => if H.Reachable u (c i).val then (1 : K) else 0) 0 v =
          if H.Reachable u v then 1 else 0 := by
      by_cases hv : v ∈ R
      · rw [extend_apply_of_mem c _ hv, ite_eq_right (hu v hv)]
      · obtain ⟨i, rfl⟩ : ∃ i, (c i).val = v := ⟨c.symm ⟨v, hv⟩, by simp⟩
        rw [extend_apply_val]
    refine h ⟨fun i => if H.Reachable u (c i).val then 1 else 0, fun h0 => ?_, funext fun j => ?_⟩
    · have hu1 := congrFun h0 (c.symm ⟨u, huR⟩)
      simp [H] at hu1
    · have hj : H.Reachable (o.tail (g j)) (o.head (g j)) :=
        (o.isLink (g j)).reachable_restrict ⟨j, rfl⟩
      rw [Function.comp_apply, edgeDifferential_apply, hext, hext, Pi.zero_apply, sub_eq_zero]
      exact if_congr ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩ rfl rfl
  · -- A kernel vector, extended by zero, vanishes on each component, as each contains a root.
    rintro h ⟨f, hf, hM⟩
    refine hf (funext fun i => ?_)
    obtain ⟨r, hr, hir⟩ := h (c i)
    rw [Pi.zero_apply, ← extend_apply_val c f i]
    refine (o.eq_of_reachable_restrict ?_ hir).trans (extend_apply_of_mem c f hr)
    rintro e ⟨j, hj⟩
    obtain rfl := Subtype.ext hj
    simpa only [Function.comp_apply, edgeDifferential_apply, Pi.zero_apply, sub_eq_zero] using
      congrFun hM j

/-- The minors over `K` are the images of the integer minors, which are `0`, `1` or `-1`, the
nonzero ones exactly on the forests rooted at `R`. -/
private theorem exists_det_submatrix_signedIncMatrix_eq_cast [CommRing K] [Finite V(G)]
    (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) (g : ι → E(G)) :
    ∃ s : SignType,
      ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val).det = (s : K) ∧
      (s ≠ 0 ↔ G.IsRootedForest R (Set.range fun i => (g i).val)) := by
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp
    (isTotallyUnimodular_signedIncMatrix ℤ o.tail o.head) ι g fun i => (c i).val
  refine ⟨s, ?_, ?_⟩
  · rw [← signedIncMatrix_map (Int.castRingHom K), submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← hs]
    cases s <;> simp
  · rw [← det_submatrix_signedIncMatrix_ne_zero_iff_of_isDomain (K := ℤ) o c g, ← hs]
    cases s <;> simp

/-- **Minors of the incidence matrix on rooted forests.** If the edges `g i` form a forest rooted at
`R`, the square minor of the incidence matrix on these edges and the vertices off `R` is `1` or
`-1`. -/
theorem Orientation.det_submatrix_signedIncMatrix_eq_one_or_eq_neg_one [CommRing K] [Finite V(G)]
    (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) {g : ι → E(G)}
    (hg : G.IsRootedForest R (Set.range fun i => (g i).val)) :
    ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val).det = 1 ∨
      ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val).det = -1 := by
  obtain ⟨s, hs, hF⟩ := exists_det_submatrix_signedIncMatrix_eq_cast (K := K) o c g
  rw [hs]
  cases s <;> simp_all

/-- **Vanishing minors of the incidence matrix.** If the edges `g i` do not form a forest rooted at
`R`, the square minor of the incidence matrix on these edges and the vertices off `R` is zero. -/
theorem Orientation.det_submatrix_signedIncMatrix_eq_zero [CommRing K] [Finite V(G)]
    (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) {g : ι → E(G)}
    (hg : ¬ G.IsRootedForest R (Set.range fun i => (g i).val)) :
    ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val).det = 0 := by
  obtain ⟨s, hs, hF⟩ := exists_det_submatrix_signedIncMatrix_eq_cast (K := K) o c g
  rw [hs, not_not.mp (hF.not.mpr hg), SignType.coe_zero]

end Minor

/-! ### The matrix-tree theorem -/

section MatrixTree

variable [CommRing K] [Finite V(G)] [Fintype E(G)] {R : Set V(G)}

open Classical in
/-- The Cauchy–Binet term of a set `T` of edges in the expansion of a principal minor of
`Bᵀ diag(x) B` is the weight of `T` if `T` is a forest rooted at `R`, and `0` otherwise. -/
private theorem det_submatrix_mul_det_submatrix [LinearOrder E(G)] (o : G.Orientation)
    (x : E(G) → K) {k : ℕ} (c : Fin k ≃ {v : V(G) // v ∉ R}) (T : Set.powersetCard E(G) k) :
    (((signedIncMatrix K o.tail o.head)ᵀ * diagonal x).submatrix (fun i => (c i).val)
        (Set.powersetCard.ofFinEmbEquiv.symm T)).det *
      ((signedIncMatrix K o.tail o.head).submatrix (Set.powersetCard.ofFinEmbEquiv.symm T)
        fun i => (c i).val).det =
      if G.IsRootedForest R (Subtype.val '' (T.val : Set E(G))) then ∏ e ∈ T.val, x e else 0 := by
  set g := Set.powersetCard.ofFinEmbEquiv.symm T
  have hfactor : ((signedIncMatrix K o.tail o.head)ᵀ * diagonal x).submatrix
      (fun i => (c i).val) g =
      ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val)ᵀ *
        diagonal fun a => x (g a) := by
    ext i j
    simp [mul_diagonal]
  -- The edges `g a` enumerate `T`.
  have hrange : (Set.range fun a => (g a).val) = Subtype.val '' (T.val : Set E(G)) := by
    rw [Set.range_comp' Subtype.val g]
    congr 1
    ext e
    simpa using Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T e
  rw [hfactor, det_mul, det_transpose, det_diagonal,
    Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T x, ← hrange]
  split_ifs with hT
  · obtain h | h := o.det_submatrix_signedIncMatrix_eq_one_or_eq_neg_one (K := K) c hT <;>
      rw [h] <;> ring
  · rw [o.det_submatrix_signedIncMatrix_eq_zero c hT, mul_zero]

/-- **Principal minors of the weighted Laplacian.** Deleting the rows and columns of a set `R` of
vertices from the weighted Laplacian of a multigraph leaves a matrix whose determinant is the sum
`∑_F ∏_{e ∈ F} x e` over the forests `F` rooted at `R`. -/
theorem Orientation.det_reducedWeightedLapMatrix [Fintype {v : V(G) // v ∉ R}]
    (o : G.Orientation) (x : β → K) :
    (reducedWeightedLapMatrix o.tail o.head (fun e => x e) R).det =
      ∑ᶠ F ∈ {F | G.IsRootedForest R F}, ∏ᶠ e ∈ F, x e := by
  classical
  let := LinearOrder.lift' (Fintype.equivFin E(G)) (Fintype.equivFin E(G)).injective
  let c : Fin (Fintype.card {v : V(G) // v ∉ R}) ≃ {v : V(G) // v ∉ R} := (Fintype.equivFin _).symm
  rw [reducedWeightedLapMatrix_def, weightedLapMatrix_eq_mul, ← det_submatrix_equiv_self c,
    submatrix_submatrix, det_submatrix_mul_eq_sum]
  refine (sum_congr rfl fun T _ =>
    det_submatrix_mul_det_submatrix o (fun e => x e) c T).trans ?_
  rw [← sum_filter, ← finsum_mem_finset_eq_sum]
  -- A forest rooted at `R` has `|V| - |R|` edges, so it is the image of exactly one `T`.
  refine finsum_mem_eq_of_bijOn (fun T => Subtype.val '' (T.val : Set E(G)))
    ⟨fun T hT => by simpa using hT, fun T _ T' _ h => ?_, fun F hF => ?_⟩ fun T _ => ?_
  · exact Subtype.ext (coe_injective (Set.image_injective.mpr Subtype.val_injective h))
  · have hF' : G.IsRootedForest R F := hF
    have himage : Subtype.val '' ((univ.filter fun e : E(G) => e.val ∈ F : Finset E(G)) :
        Set E(G)) = F := by
      ext e
      simpa using fun he => hF'.subset_edgeSet he
    have hcard : #(univ.filter fun e : E(G) => e.val ∈ F) =
        Fintype.card {v : V(G) // v ∉ R} := by
      have h := hF'.ncard_add_ncard
      rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at h
      have hR := card_notMem_add_ncard R
      rw [Nat.card_eq_fintype_card] at hR
      omega
    exact ⟨⟨_, hcard⟩, mem_filter.mpr ⟨mem_univ _, himage.symm ▸ hF'⟩, himage⟩
  · rw [finprod_mem_image Subtype.val_injective.injOn, finprod_mem_coe_finset]

/-- **The matrix-tree theorem for weighted multigraphs.** If `R` contains exactly one vertex of each
connected component of `G`, deleting the rows and columns of `R` from the weighted Laplacian leaves
a matrix whose determinant is the sum `∑_F ∏_{e ∈ F} x e` over the spanning forests `F` of `G`. In
particular the determinant does not depend on the choice of `R`. -/
theorem Orientation.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest
    [Fintype {v : V(G) // v ∉ R}] (o : G.Orientation) (x : β → K)
    (hR : ∀ v : V(G), ∃! r : V(G), r ∈ R ∧ G.Reachable v r) :
    (reducedWeightedLapMatrix o.tail o.head (fun e => x e) R).det =
      ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ e ∈ F, x e := by
  simp_rw [o.det_reducedWeightedLapMatrix, isRootedForest_iff_isSpanningForest hR]

/-- **The matrix-tree theorem for a connected multigraph.** Deleting the row and the column of any
vertex `r` from the weighted Laplacian of a connected multigraph leaves a matrix whose determinant
is the sum `∑_T ∏_{e ∈ T} x e` over the spanning trees `T`. -/
theorem Orientation.det_reducedWeightedLapMatrix_of_connected (o : G.Orientation)
    (hG : G.Connected) (x : β → K) (r : V(G)) [Fintype {v : V(G) // v ∉ ({r} : Set V(G))}] :
    (reducedWeightedLapMatrix o.tail o.head (fun e => x e) {r}).det =
      ∑ᶠ T ∈ {T | G.IsSpanningForest T}, ∏ᶠ e ∈ T, x e :=
  o.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest x fun v =>
    ⟨r, ⟨rfl, hG.reachable v.property r.property⟩, fun _ hs => hs.1⟩

end MatrixTree

end Graph
