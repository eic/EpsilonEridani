/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.IncidenceMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The weighted Laplacian matrix of a multigraph

Let `B` be the signed incidence matrix of an orientation of a multigraph `G`, with rows indexed by
edges and columns by vertices, and let `x` assign to each edge a weight in a ring. The weighted
Laplacian is `Λ = Bᵀ diag(x) B`. It does not depend on the orientation: its diagonal entry at `v` is
the sum of the weights of the edges at `v` that are not self-loops, and its entry at two distinct
vertices is minus the sum of the weights of the edges joining them. So self-loops do not contribute
to it, and parallel edges contribute the sum of their weights.

## Main definitions

* `Graph.weightedLapMatrix`: the weighted Laplacian matrix of a multigraph.
* `Graph.reducedWeightedLapMatrix`: the weighted Laplacian with the rows and columns of a set of
  vertices deleted.

## Main results

* `Graph.Orientation.weightedLapMatrix_eq`: the weighted Laplacian is the same for any two
  orientations.
* `Graph.Orientation.weightedLapMatrix_apply_self` and
  `Graph.Orientation.weightedLapMatrix_apply_of_ne`: the entries of the weighted Laplacian in terms
  of the edges of the graph.
* `Graph.edgeLaplacian_eq_vecMulLinear_weightedLapMatrix` and
  `Graph.edgeLaplacian_eq_mulVecLin_weightedLapMatrix`: TauCeti's operator `Graph.edgeLaplacian` is
  given by the weighted Laplacian with the reciprocal lengths as weights, over a division ring and
  over a field.
* `Graph.Orientation.weightedLapMatrix_ofSimpleGraph`: for a simple graph with unit weights, the
  weighted Laplacian is `SimpleGraph.lapMatrix`.
* `Graph.det_reducedWeightedLapMatrix_singleton_mul_sub_eq`: Cramer's rule for the potential of a
  unit current between two vertices, in terms of principal minors of the weighted Laplacian.

## References

* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 4.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach, 1971, Chapter 2.
* TauCeti, `TauCeti.Combinatorics.ElectricalNetwork.SpanningTree`, the simple-graph case with
  conductances, whose proof of Kirchhoff's formula by Cramer's rule is followed in
  `Graph.det_reducedWeightedLapMatrix_singleton_mul_sub_eq`.
-/

public section

open Finset Matrix

namespace Graph

variable {α β K : Type*} {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)]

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

/-- The weighted Laplacian of a function on the vertices is the boundary of its differential along
the edges multiplied by the weights. -/
theorem weightedLapMatrix_mulVec [Ring K] [Fintype V(G)] (tail head : E(G) → V(G))
    (x : E(G) → K) (f : V(G) → K) :
    weightedLapMatrix tail head x *ᵥ f =
      boundaryLinear K tail head (fun e => x e * edgeDifferential tail head f e) := by
  classical
  rw [weightedLapMatrix_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    signedIncMatrix_mulVec_eq_edgeDifferential, transpose_signedIncMatrix_mulVec_eq_boundaryLinear]
  exact congrArg _ (funext fun e => mulVec_diagonal ..)

/-- The weighted Laplacian does not depend on the orientation. -/
theorem Orientation.weightedLapMatrix_eq [NonAssocRing K] (o o' : G.Orientation) (x : E(G) → K) :
    weightedLapMatrix o.tail o.head x = weightedLapMatrix o'.tail o'.head x := by
  ext v w
  simp only [weightedLapMatrix_apply]
  refine sum_congr rfl fun e _ => ?_
  -- The two orientations agree on `e` or are opposite, which changes both factors by a sign.
  obtain ⟨ht, hh⟩ | ⟨ht, hh⟩ := o.tail_eq_and_head_eq_or_tail_eq_and_head_eq o' e
  · simp only [signedIncMatrix_apply, ht, hh]
  · simp only [signedIncMatrix_apply, ht, hh]
    split_ifs <;> simp

/-- **Diagonal entries of the weighted Laplacian.** The entry at a vertex `v` is the sum of the
weights of the edges at `v` that are not self-loops. -/
theorem Orientation.weightedLapMatrix_apply_self [NonAssocRing K] (o : G.Orientation)
    (x : E(G) → K) (v : V(G)) [DecidablePred fun e : E(G) => G.IsNonloopAt e v] :
    weightedLapMatrix o.tail o.head x v v = ∑ e : E(G), if G.IsNonloopAt e v then x e else 0 := by
  rw [weightedLapMatrix_apply]
  refine sum_congr rfl fun e _ => ?_
  simp only [o.isNonloopAt_iff, signedIncMatrix_apply]
  split_ifs <;> simp_all

/-- **Off-diagonal entries of the weighted Laplacian.** The entry at two distinct vertices is minus
the sum of the weights of the edges joining them. -/
theorem Orientation.weightedLapMatrix_apply_of_ne [NonAssocRing K] (o : G.Orientation)
    (x : E(G) → K) {v w : V(G)} (hvw : v ≠ w) [DecidablePred fun e : E(G) => G.IsLink e v w] :
    weightedLapMatrix o.tail o.head x v w =
      -∑ e : E(G), if G.IsLink e v w then x e else 0 := by
  rw [weightedLapMatrix_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have he : G.IsLink e v w ↔ o.tail e = v ∧ o.head e = w ∨ o.tail e = w ∧ o.head e = v := by
    simp only [(o.isLink e).isLink_iff, Subtype.ext_iff]
  simp only [he, signedIncMatrix_apply]
  split_ifs <;> simp_all

/-- The Laplacian operator `Graph.edgeLaplacian` for rational edge lengths is given by the weighted
Laplacian with the reciprocal lengths as weights. Over a noncommutative division ring the linear
map of a matrix is multiplication of row vectors by it; for the form with column vectors over a
field see `edgeLaplacian_eq_mulVecLin_weightedLapMatrix`. -/
theorem edgeLaplacian_eq_vecMulLinear_weightedLapMatrix [DivisionRing K] [Fintype V(G)]
    (tail head : E(G) → V(G)) (length : E(G) → ℚ) :
    edgeLaplacian K tail head length =
      (weightedLapMatrix tail head fun e => (length e : K)⁻¹).vecMulLinear := by
  classical
  refine LinearMap.ext fun f => funext fun v => ?_
  have hd : f ᵥ* (signedIncMatrix K tail head)ᵀ = edgeDifferential tail head f := by
    rw [← edgeDifferentialLinear_apply (R := K), edgeDifferentialLinear_eq_vecMulLinear,
      vecMulLinear_apply]
  rw [weightedLapMatrix_eq_mul, vecMulLinear_apply, ← vecMul_vecMul, ← vecMul_vecMul, hd,
    edgeLaplacian_apply, edgeDivergence_apply, vecMul, dotProduct]
  refine sum_congr rfl fun e _ => ?_
  rw [vecMul_diagonal, signedIncMatrix_apply]
  split_ifs <;> simp [div_eq_mul_inv]

/-- Over a field, the Laplacian operator `Graph.edgeLaplacian` for rational edge lengths is
multiplication by the weighted Laplacian with the reciprocal lengths as weights. -/
theorem edgeLaplacian_eq_mulVecLin_weightedLapMatrix [Field K] [Fintype V(G)]
    (tail head : E(G) → V(G)) (length : E(G) → ℚ) :
    edgeLaplacian K tail head length =
      (weightedLapMatrix tail head fun e => (length e : K)⁻¹).mulVecLin := by
  rw [edgeLaplacian_eq_vecMulLinear_weightedLapMatrix, ← vecMulLinear_transpose,
    (isSymm_weightedLapMatrix tail head _).eq]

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

/-- **Cramer's rule for a potential with one source and one sink.** If the weighted Laplacian of `f`
is `1` at `v`, `-1` at `w` and `0` elsewhere, the difference `f v - f w` times the principal minor
off `w` is the principal minor off `v` and `w`. With conductances as weights, `f` is the potential
of a unit current from `v` to `w`, and `f v - f w` is the effective resistance. -/
theorem det_reducedWeightedLapMatrix_singleton_mul_sub_eq [CommRing K] [Fintype V(G)]
    {tail head : E(G) → V(G)} {x : E(G) → K} {f : V(G) → K} {v w : V(G)} (hvw : v ≠ w)
    [Fintype {u : V(G) // u ∉ ({w} : Set V(G))}] [Fintype {u : V(G) // u ∉ ({v, w} : Set V(G))}]
    (hf : weightedLapMatrix tail head x *ᵥ f = Pi.single v 1 - Pi.single w 1) :
    (reducedWeightedLapMatrix tail head x {w}).det * (f v - f w) =
      (reducedWeightedLapMatrix tail head x {v, w}).det := by
  classical
  let v' : {u : V(G) // u ∉ ({w} : Set V(G))} := ⟨v, by simpa using hvw⟩
  let g : {u : V(G) // u ∉ ({w} : Set V(G))} → K := fun u => f u - f w
  -- The Laplacian does not see the constant `f w`, and `f - f w` vanishes at the deleted vertex.
  have hg : reducedWeightedLapMatrix tail head x {w} *ᵥ g = Pi.single v' 1 := by
    ext u
    have hu : u.val ≠ w := by simpa using u.property
    calc
      _ = ∑ i : {i : V(G) // i ∉ ({w} : Set V(G))}, weightedLapMatrix tail head x u i *
          (f i - f w) := by
        simp only [mulVec, dotProduct, reducedWeightedLapMatrix_apply, g]
      _ = ∑ i, weightedLapMatrix tail head x u i * (f i - f w) := by
        rw [← sum_subtype (univ.erase w) (by simp)
          fun i => weightedLapMatrix tail head x u i * (f i - f w)]
        exact sum_erase _ (by simp)
      _ = (weightedLapMatrix tail head x *ᵥ f) u := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_weightedLapMatrix_apply, zero_mul,
          sub_zero, mulVec, dotProduct]
      _ = _ := by
        rw [hf]
        simp [Pi.single_apply, hu, v', Subtype.ext_iff]
  have hadj := congrFun (congrArg ((reducedWeightedLapMatrix tail head x {w}).adjugate *ᵥ ·) hg) v'
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single_one, col_apply, adjugate_apply_self_eq_det_submatrix] at hadj
  refine hadj.trans ?_
  -- The vertices off `{v, w}` are those off `{w}` other than `v`.
  let e : {u : V(G) // u ∉ ({v, w} : Set V(G))} ≃ {u // u ≠ v'} :=
    ((Equiv.subtypeSubtypeEquivSubtypeExists (· ∉ ({w} : Set V(G))) (· ≠ v')).trans
      (Equiv.subtypeEquivRight fun u => by simp [v', Subtype.ext_iff, not_or, and_comm])).symm
  have he (i) : ((e i).val : V(G)) = i := by simp [e]
  rw [← det_submatrix_equiv_self e]
  refine congrArg det (Matrix.ext fun i j => ?_)
  simp only [submatrix_apply, reducedWeightedLapMatrix_apply, he]

end Graph
