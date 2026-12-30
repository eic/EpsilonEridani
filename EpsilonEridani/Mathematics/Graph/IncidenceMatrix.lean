/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.Graph.Orientation.Laplacian
public import TauCeti.LinearAlgebra.LinearMap.Comp
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import TauCeti.LinearAlgebra.Pi.Coordinates
import EpsilonEridani.Mathematics.Algebra.BigOperators.GroupWithZero.ActionExtensions
import EpsilonEridani.Mathematics.Algebra.Module.BigOperatorsExtensions

/-!
# Incidence matrices and the cycle space of multigraphs

We use TauCeti's `Graph.Orientation` and `Graph.signedIncMatrix`, whose rows are edges
and whose columns are vertices. The boundary operator on edge momenta is therefore the
transpose of this matrix, with positive sign at the tail and negative sign at the head.
For edge coefficients with values in a module it is the linear map `Graph.boundaryLinear`.
The cut space is the existing `Graph.exactCochains`, the range of the edge differential.
The commutative-ring cycle-space results generalize TauCeti's results for unit-length harmonic
cochains over a field. The equality `cycleSpace_eq_harmonicCochains` relates the two spaces.

For finitely many vertices, the rank is the vertex count minus the connected-component
count over commutative rings satisfying the strong rank condition. Over such rings,
the cycle space has dimension the loop number. Over a commutative ring, the cycle and cut spaces
are mutual orthogonal complements. More generally, edge coefficients with values in a module
are the differential of a vertex potential exactly when their signed sums around all cycles
vanish. For a finite vertex set, a vertex source is a boundary exactly when its sum on each
component is zero.
The coordinates outside a spanning forest give a fundamental cycle basis for momentum
routing. Total unimodularity of the incidence matrix is useful for integral edge momenta
and the matrix-tree theorem.

The native multigraph edge-coordinate cycle equivalence and basis are analogues of
TauCeti's Serre-graph API in `TauCeti.Combinatorics.Graph.Serre.Cycle.Basis`.

## References

* TauCeti, `TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented`, the simple-graph
  model for the incidence matrix results here, especially
  `SimpleGraph.sum_orientedIncMatrix_apply`, `SimpleGraph.isTotallyUnimodular_orientedIncMatrix`,
  `SimpleGraph.rank_orientedIncMatrix` and `SimpleGraph.mem_range_transpose_orientedIncMatrix_iff`.
  The rank proof here uses TauCeti's `Graph.ker_edgeDifferentialLinear`.
* TauCeti, `Graph.sum_mul_edgeDivergence_of_forall_mem` and
  `Graph.orthogonal_exactCochains` in `TauCeti.Combinatorics.Graph.HarmonicCochain`.
* TauCeti, `Graph.Orientation.apply_eq_zero_of_mem_harmonicCochains_of_isBridge` and
  `Graph.Orientation.harmonicCochains_eq_bot_iff_isForest` in
  `TauCeti.Combinatorics.Graph.Orientation.Bridge`, the weighted model for the bridge
  and forest vanishing results.
* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 2.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach, 1971, Chapter 1.
-/

public section

open Matrix Finset

namespace Graph

universe u w

variable {α : Type u} {β : Type*} {G : Graph α β} [DecidableEq V(G)]

/-- An edge is at `v` without being a self-loop exactly when one of its oriented ends is `v` and the
other is not. -/
theorem Orientation.isNonloopAt_iff {G : Graph α β} (o : G.Orientation) (e : E(G)) (v : V(G)) :
    G.IsNonloopAt e v ↔ o.tail e = v ∧ o.head e ≠ v ∨ o.tail e ≠ v ∧ o.head e = v := by
  simp only [IsNonloopAt, (o.isLink e).isLink_iff, ne_eq, Subtype.ext_iff]
  constructor
  · rintro ⟨y, hy, ⟨ht, rfl⟩ | ⟨rfl, hh⟩⟩
    exacts [.inl ⟨ht, hy⟩, .inr ⟨hy, hh⟩]
  · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
    exacts [⟨_, hh, .inl ⟨ht, rfl⟩⟩, ⟨_, ht, .inr ⟨rfl, hh⟩⟩]

/-- Any two orientations differ by a reversal: reversing the edges on which the tails of `o` and
`o'` disagree turns `o` into `o'`. -/
theorem Orientation.reverseOn_tail_ne_eq {G : Graph α β} (o o' : G.Orientation)
    [DecidablePred fun e => o.tail e ≠ o'.tail e] :
    o.reverseOn (fun e => o.tail e ≠ o'.tail e) = o' := by
  ext e
  rcases o.tail_eq_and_head_eq_or_tail_eq_and_head_eq o' e with h | h
  · simp [h.1]
  · by_cases ht : o.tail e = o'.tail e <;> simp [ht, h.2]

section Entries

variable (R : Type*) [AddGroupWithOne R] (o : G.Orientation)

/-- Each incidence matrix row is the difference of the endpoint indicators. -/
@[simp]
theorem signedIncMatrix_row (tail head : E(G) → V(G)) (e : E(G)) :
    (signedIncMatrix R tail head).row e = Pi.single (tail e) 1 - Pi.single (head e) 1 := by
  ext v
  simp [signedIncMatrix_apply, Pi.single_apply, eq_comm]

/-- An edge row vanishes exactly for a self-loop, provided the coefficient one is nonzero. -/
@[simp]
theorem signedIncMatrix_row_eq_zero_iff [NeZero (1 : R)] (e : E(G)) :
    signedIncMatrix R o.tail o.head e = 0 ↔ G.IsLoopAt e.val (o.tail e).val := by
  rw [← o.tail_eq_head_iff_isLoopAt]
  constructor
  · intro h
    by_contra hne
    have hv := congrFun h (o.tail e)
    simp [signedIncMatrix_apply, Ne.symm hne] at hv
  · intro h
    funext v
    simp [signedIncMatrix_apply, h]

/-- Reversing selected edges negates their rows of the signed incidence matrix. -/
@[simp]
theorem signedIncMatrix_reverseOn_apply (p : E(G) → Prop) [DecidablePred p]
    (e : E(G)) (v : V(G)) :
    signedIncMatrix R (o.reverseOn p).tail (o.reverseOn p).head e v =
      if p e then -signedIncMatrix R o.tail o.head e v
      else signedIncMatrix R o.tail o.head e v := by
  by_cases h : p e <;> simp [signedIncMatrix_apply, h, neg_sub]

end Entries

/-- Each row of the signed incidence matrix sums to zero, including rows for self-loops. -/
@[simp]
theorem sum_signedIncMatrix_apply (R : Type*) [AddCommGroupWithOne R] [Fintype V(G)]
    (tail head : E(G) → V(G)) (e : E(G)) :
    ∑ v, signedIncMatrix R tail head e v = 0 := by
  simp [signedIncMatrix_apply, sum_sub_distrib]

/-- A submatrix of the signed incidence matrix on distinct vertices `c i` sends `f` to the
differences, along the selected edges, of the extension of `f` by zero to all vertices. -/
theorem submatrix_signedIncMatrix_mulVec (R : Type*) [NonAssocRing R] [Finite V(G)] {ι κ : Type*}
    [Fintype ι] (tail head : E(G) → V(G)) (g : κ → E(G)) {c : ι → V(G)}
    (hc : Function.Injective c) (f : ι → R) :
    (signedIncMatrix R tail head).submatrix g c *ᵥ f =
      edgeDifferential tail head (Function.extend c f 0) ∘ g := by
  let := Fintype.ofFinite V(G)
  funext j
  have hrow : ((signedIncMatrix R tail head).submatrix g c *ᵥ f) j =
      ((signedIncMatrix R tail head).row (g j) ∘ c) ⬝ᵥ f := by
    simp only [mulVec, dotProduct, submatrix_apply, row_apply, Function.comp_apply]
  rw [hrow, ← dotProduct_extend_zero hc, signedIncMatrix_row, sub_dotProduct,
    single_one_dotProduct, single_one_dotProduct, Function.comp_apply, edgeDifferential_apply]

/-- The signed incidence matrix acts on functions on the vertices as the differential along the
edges. -/
theorem signedIncMatrix_mulVec_eq_edgeDifferential (R : Type*) [NonAssocRing R] [Fintype V(G)]
    (tail head : E(G) → V(G)) (f : V(G) → R) :
    signedIncMatrix R tail head *ᵥ f = edgeDifferential tail head f := by
  simpa only [submatrix_id_id, Function.extend_id, Function.comp_id] using
    submatrix_signedIncMatrix_mulVec R tail head id Function.injective_id f

/-- The signed incidence matrix is totally unimodular over any commutative ring, including
when some of its edge rows are zero. -/
theorem isTotallyUnimodular_signedIncMatrix (R : Type*) [CommRing R]
    (tail head : E(G) → V(G)) : (signedIncMatrix R tail head).IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  refine isTotallyUnimodular_of_col_eq_indicator_sub_indicator fun e =>
    ⟨{tail e}, {head e}, Set.subsingleton_singleton, Set.subsingleton_singleton, ?_⟩
  intro v
  simp [signedIncMatrix_apply, Set.indicator, eq_comm]

/-- Restricting an orientation to a subgraph restricts its incidence matrix to the corresponding
rows and columns. -/
@[simp]
theorem signedIncMatrix_restrict_apply (R : Type*) [AddGroupWithOne R] {H : Graph α β}
    [DecidableEq V(H)] (o : G.Orientation) (h : H ≤ G) (e : E(H)) (v : V(H)) :
    signedIncMatrix R (o.restrict h).tail (o.restrict h).head e v =
      signedIncMatrix R o.tail o.head (Set.inclusion h.edgeSet_mono e)
        (Set.inclusion h.vertexSet_mono v) := by
  have ht : (o.restrict h).tail e = v ↔
      o.tail (Set.inclusion h.edgeSet_mono e) = Set.inclusion h.vertexSet_mono v := by
    simp only [Subtype.ext_iff, Orientation.coe_restrict_tail]
  have hh : (o.restrict h).head e = v ↔
      o.head (Set.inclusion h.edgeSet_mono e) = Set.inclusion h.vertexSet_mono v := by
    simp only [Subtype.ext_iff, Orientation.coe_restrict_head]
  simp only [signedIncMatrix_apply, ht, hh]

/-- The boundary at a vertex is the sum of coefficients on edges leaving it minus the sum
on edges entering it. -/
@[simp]
theorem transpose_signedIncMatrix_mulVec_apply (R : Type*) [NonAssocRing R] [Fintype E(G)]
    (tail head : E(G) → V(G)) (c : E(G) → R) (v : V(G)) :
    ((signedIncMatrix R tail head)ᵀ *ᵥ c) v =
      (∑ e with tail e = v, c e) - ∑ e with head e = v, c e := by
  simp [mulVec, dotProduct, signedIncMatrix_apply, sub_mul, ite_mul, sum_sub_distrib, sum_filter]

section BoundaryLinear

variable (R : Type*) {M : Type*} [AddCommGroup M] [Fintype E(G)]

/-- The boundary of edge coefficients with values in a module `M`: at each vertex, the sum of the
coefficients on the edges leaving it minus the sum on the edges entering it. This is the transpose
of the signed incidence matrix acting on `M`-valued coefficients. -/
def boundaryLinear [Semiring R] [Module R M] (tail head : E(G) → V(G)) :
    (E(G) → M) →ₗ[R] (V(G) → M) :=
  LinearMap.pi fun v =>
    ∑ e with tail e = v, LinearMap.proj e - ∑ e with head e = v, LinearMap.proj e

/-- The boundary at a vertex is the sum of the coefficients on the edges leaving it minus the sum
on the edges entering it. -/
@[simp]
theorem boundaryLinear_apply [Semiring R] [Module R M] (tail head : E(G) → V(G)) (c : E(G) → M)
    (v : V(G)) : boundaryLinear R tail head c v =
      (∑ e with tail e = v, c e) - ∑ e with head e = v, c e := by
  simp [boundaryLinear]

/-- On scalar coefficients the boundary is the action of the transposed incidence matrix. -/
theorem transpose_signedIncMatrix_mulVec_eq_boundaryLinear [Ring R] (tail head : E(G) → V(G))
    (c : E(G) → R) : (signedIncMatrix R tail head)ᵀ *ᵥ c = boundaryLinear R tail head c := by
  ext v
  rw [transpose_signedIncMatrix_mulVec_apply, boundaryLinear_apply]

/-- Over a commutative ring, the linear map of the transposed incidence matrix is the boundary on
scalar coefficients. -/
theorem transpose_signedIncMatrix_mulVecLin_eq_boundaryLinear [CommRing R]
    (tail head : E(G) → V(G)) :
    (signedIncMatrix R tail head)ᵀ.mulVecLin = boundaryLinear R tail head :=
  LinearMap.ext fun c => transpose_signedIncMatrix_mulVec_eq_boundaryLinear R tail head c

/-- The boundary of scalar coefficients multiplied by a fixed vector `x` is the scalar boundary
multiplied by `x`. -/
theorem boundaryLinear_smul_const {S : Type*} [Semiring S] [Module S M] [Ring R] [Module R M]
    (tail head : E(G) → V(G)) (c : E(G) → R) (x : M) :
    boundaryLinear S tail head (fun e => c e • x) =
      fun v => boundaryLinear R tail head c v • x := by
  ext v
  simp only [boundaryLinear_apply, sub_smul, sum_smul]

/-- Reversing selected edges and negating their module-valued coefficients leaves the boundary
unchanged. -/
@[simp]
theorem boundaryLinear_reverseOn_piSignChange [Semiring R] [Module R M] (o : G.Orientation)
    (p : E(G) → Prop) [DecidablePred p] (c : E(G) → M) :
    boundaryLinear R (o.reverseOn p).tail (o.reverseOn p).head (TauCeti.piSignChange R p c) =
      boundaryLinear R o.tail o.head c := by
  ext v
  simp only [boundaryLinear_apply, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : p e
  · simp only [Orientation.reverseOn_tail, Orientation.reverseOn_head, TauCeti.piSignChange_apply,
      he, ite_true]
    split_ifs <;> simp
  · simp [he]

/-- Summing module-valued edge coefficients against the differential of a function `f` on the
vertices equals summing their boundary against `f`, over any finite set containing all edge
endpoints. -/
theorem sum_edgeDifferential_smul_eq_sum_smul_boundaryLinear [Ring R] [Module R M]
    (tail head : E(G) → V(G)) (f : V(G) → R) (z : E(G) → M) (s : Finset V(G))
    (ht : ∀ e, tail e ∈ s) (hh : ∀ e, head e ∈ s) :
    ∑ e, edgeDifferential tail head f e • z e =
      ∑ v ∈ s, f v • boundaryLinear R tail head z v := by
  simp only [boundaryLinear_apply, edgeDifferential_apply, smul_sub, sub_smul, sum_sub_distrib]
  rw [sum_smul_sum_fiberwise_of_maps_to (fun e _ => ht e),
    sum_smul_sum_fiberwise_of_maps_to (fun e _ => hh e)]

/-- **Summation by parts.** Summing scalar edge coefficients against the differential of a
module-valued function `f` on the vertices equals summing their boundary against `f`, over any
finite set containing all edge endpoints. -/
theorem sum_smul_edgeDifferential_eq_sum_boundaryLinear_smul [Ring R] [Module R M]
    (tail head : E(G) → V(G)) (f : V(G) → M) (z : E(G) → R) (s : Finset V(G))
    (ht : ∀ e, tail e ∈ s) (hh : ∀ e, head e ∈ s) :
    ∑ e, z e • edgeDifferential tail head f e =
      ∑ v ∈ s, boundaryLinear R tail head z v • f v := by
  simp only [boundaryLinear_apply, edgeDifferential_apply, smul_sub, sub_smul, sum_sub_distrib]
  rw [sum_sum_fiberwise_smul_of_maps_to (fun e _ => ht e),
    sum_sum_fiberwise_smul_of_maps_to (fun e _ => hh e)]

/-- If the boundary of module-valued edge coefficients is the source with the elements `x i` at the
vertices `g i`, then summing the coefficients against the differential of a function `f` on the
vertices equals summing the `x i` against the values of `f`. -/
theorem sum_edgeDifferential_smul_eq_sum_smul_of_boundaryLinear_eq {ι : Type*} [Fintype ι]
    [Ring R] [Module R M] {tail head : E(G) → V(G)} {c : E(G) → M} {g : ι → V(G)} {x : ι → M}
    (hc : boundaryLinear R tail head c = fun v => ∑ i with g i = v, x i) (f : V(G) → R) :
    ∑ e, edgeDifferential tail head f e • c e = ∑ i, f (g i) • x i := by
  let s := univ.image tail ∪ univ.image head ∪ univ.image g
  rw [sum_edgeDifferential_smul_eq_sum_smul_boundaryLinear R tail head f c s
    (by simp [s]) (by simp [s]), hc, sum_smul_sum_fiberwise_of_maps_to (by simp [s])]

end BoundaryLinear

/-- Reversing selected edges and negating their coefficients leaves the vertex boundary
unchanged. -/
@[simp]
theorem transpose_signedIncMatrix_reverseOn_mulVec_piSignChange (R : Type*) [Ring R]
    (o : G.Orientation) [Fintype E(G)]
    (p : E(G) → Prop) [DecidablePred p] (c : E(G) → R) :
    (signedIncMatrix R (o.reverseOn p).tail (o.reverseOn p).head)ᵀ *ᵥ
      TauCeti.piSignChange R p c = (signedIncMatrix R o.tail o.head)ᵀ *ᵥ c := by
  simp only [transpose_signedIncMatrix_mulVec_eq_boundaryLinear,
    boundaryLinear_reverseOn_piSignChange]

/-- The boundary of an edge with coefficient one is the difference of its endpoint indicators. -/
theorem transpose_signedIncMatrix_mulVecLin_single (R : Type*) [CommRing R]
    [Fintype E(G)] [DecidableEq E(G)] (tail head : E(G) → V(G)) (e : E(G)) :
    (signedIncMatrix R tail head)ᵀ.mulVecLin (Pi.single e 1) =
      Pi.single (tail e) 1 - Pi.single (head e) 1 := by
  rw [mulVecLin_apply, mulVec_single_one, col_transpose, signedIncMatrix_row]

section Boundary

variable (R : Type*) [CommRing R] (o : G.Orientation)

/-- The cycle space is the space of edge coefficients with zero boundary at every vertex. -/
def cycleSpace [Fintype E(G)] : Submodule R (E(G) → R) :=
  LinearMap.ker (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin

/-- The cycle space is the kernel of the transpose incidence map. -/
theorem cycleSpace_def [Fintype E(G)] :
    cycleSpace R o = LinearMap.ker (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin := by
  rw [cycleSpace]

/-- Membership in the cycle space is precisely conservation of the edge coefficients at
all vertices. -/
@[simp]
theorem mem_cycleSpace_iff [Fintype E(G)] (c : E(G) → R) :
    c ∈ cycleSpace R o ↔ (signedIncMatrix R o.tail o.head)ᵀ *ᵥ c = 0 := by
  rw [cycleSpace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- A cycle has equal incoming and outgoing coefficient sums at every vertex. -/
theorem mem_cycleSpace_iff_forall_vertex [Fintype E(G)] (c : E(G) → R) :
    c ∈ cycleSpace R o ↔ ∀ v, (∑ e with o.tail e = v, c e) = ∑ e with o.head e = v, c e := by
  simp [mem_cycleSpace_iff, funext_iff, sub_eq_zero]

/-- Over a field the cycle space is the space of harmonic cochains with unit edge lengths. -/
theorem cycleSpace_eq_harmonicCochains (K : Type*) [Field K] [Fintype E(G)] :
    cycleSpace K o = harmonicCochains K o.tail o.head (fun _ => 1) := by
  ext c
  rw [mem_cycleSpace_iff_forall_vertex, mem_harmonicCochains_iff]
  simp [funext_iff, edgeDivergence_apply, sum_sub_distrib, sum_filter, sub_eq_zero]

/-- Reversing selected edges sends the entire cycle space through the corresponding coordinate
sign change. -/
theorem cycleSpace_reverseOn [Fintype E(G)] (p : E(G) → Prop) [DecidablePred p] :
    cycleSpace R (o.reverseOn p) = (cycleSpace R o).map (TauCeti.piSignChange R p).toLinearMap := by
  ext c
  rw [Submodule.mem_map_equiv, TauCeti.piSignChange_symm]
  have h := transpose_signedIncMatrix_reverseOn_mulVec_piSignChange R (o.reverseOn p) p c
  rw [Orientation.reverseOn_reverseOn] at h
  rw [mem_cycleSpace_iff, mem_cycleSpace_iff, ← h]

/-- A cycle supported on a subgraph's edges restricts to a cycle on that subgraph. -/
theorem mem_cycleSpace_restrict_of_support_subset [Fintype E(G)] {H : Graph α β}
    [DecidableEq V(H)] [Fintype E(H)] (h : H ≤ G) {c : E(G) → R}
    (hc : c ∈ cycleSpace R o) (hs : ∀ e : E(G), e.val ∉ E(H) → c e = 0) :
    c ∘ Set.inclusion h.edgeSet_mono ∈ cycleSpace R (o.restrict h) := by
  classical
  rw [mem_cycleSpace_iff] at hc ⊢
  have hext : Function.extend (Set.inclusion h.edgeSet_mono)
      (c ∘ Set.inclusion h.edgeSet_mono) 0 = c := by
    funext e
    by_cases he : e ∈ Set.range (Set.inclusion h.edgeSet_mono)
    · obtain ⟨e, rfl⟩ := he
      rw [(Set.inclusion_injective _).extend_apply, Function.comp_apply]
    · rw [Function.extend_apply' _ _ _ he, Pi.zero_apply]
      exact (hs e (by simpa [Set.range_inclusion] using he)).symm
  have hsub : (signedIncMatrix R (o.restrict h).tail (o.restrict h).head)ᵀ =
      ((signedIncMatrix R o.tail o.head)ᵀ.submatrix (Set.inclusion h.vertexSet_mono) id).submatrix
        id (Set.inclusion h.edgeSet_mono) := by
    ext v e
    simp only [transpose_apply, submatrix_apply, id_eq, signedIncMatrix_restrict_apply]
  rw [hsub, ← Matrix.mulVec_extend_zero (Set.inclusion_injective _), hext]
  funext v
  simpa only [mulVec_apply_eq_sum, submatrix_apply, id_eq, Pi.zero_apply] using
    congrFun hc (Set.inclusion h.vertexSet_mono v)

end Boundary

/-- The rank of the signed incidence matrix is the number of vertices minus the number
of connected components. Only the vertex set needs to be finite. -/
theorem rank_signedIncMatrix (K : Type w) [CommRing K] [StrongRankCondition K]
    (o : G.Orientation) [Finite V(G)] :
    (signedIncMatrix K o.tail o.head).rank = V(G).ncard - G.componentCount := by
  classical
  let : Fintype V(G) := Fintype.ofFinite _
  have hrep (C : G.toSimpleGraph.ConnectedComponent) :
      ∃ v, G.toSimpleGraph.connectedComponentMk v = C := C.exists_rep
  choose r hr using hrep
  let d := edgeDifferentialLinear K (A := K) o.tail o.head
  let p := LinearMap.funLeft K K r
  -- Evaluating at the component representatives splits the inclusion of constant potentials.
  have hleft : Function.LeftInverse p
      (LinearMap.funLeft K K G.toSimpleGraph.connectedComponentMk) := by
    intro f
    funext C
    simp [p, LinearMap.funLeft_apply, hr]
  have hcompl : IsCompl (LinearMap.ker d) (LinearMap.ker p) := by
    rw [Graph.ker_edgeDifferentialLinear K o]
    exact LinearMap.isCompl_range_ker_of_leftInverse hleft
  have hker : LinearMap.ker p = Pi.spanSubset K (Set.range r)ᶜ := by
    ext f
    rw [LinearMap.mem_ker_funLeft, Pi.mem_spanSubset_iff]
    simp
  have hrange : Module.finrank K (LinearMap.range d) = Module.finrank K (LinearMap.ker p) := by
    rw [← d.quotKerEquivRange.finrank_eq, (Submodule.quotientEquivOfIsCompl _ _ hcompl).finrank_eq]
  have hdim : Module.finrank K (LinearMap.ker p) = V(G).ncard - (Set.range r).ncard := by
    rw [hker, Pi.dim_spanSubset, Set.ncard_compl, Nat.card_coe_set_eq]
  have hcount : (Set.range r).ncard = G.componentCount := by
    rw [Set.ncard_range_of_injective (Function.LeftInverse.injective hr),
      componentCount_eq_natCard_toSimpleGraph]
  rw [← finrank_range_mulVecLin, ← edgeDifferentialLinear_eq_mulVecLin, hrange, hdim, hcount]

/-- Pairing the edge differential with edge coefficients equals pairing the potential with
the boundary, summing over any finite set containing all edge endpoints. This is the unweighted
analogue of TauCeti’s `Graph.sum_mul_edgeDivergence_of_forall_mem`. -/
theorem edgeDifferential_dotProduct_eq_sum (R : Type*) [Ring R] (tail head : E(G) → V(G))
    [Fintype E(G)] (f : V(G) → R) (z : E(G) → R)
    (s : Finset V(G)) (ht : ∀ e, tail e ∈ s) (hh : ∀ e, head e ∈ s) :
    edgeDifferential tail head f ⬝ᵥ z =
      ∑ v ∈ s, f v * ((signedIncMatrix R tail head)ᵀ *ᵥ z) v := by
  simpa only [dotProduct, smul_eq_mul, transpose_signedIncMatrix_mulVec_eq_boundaryLinear] using
    sum_edgeDifferential_smul_eq_sum_smul_boundaryLinear R tail head f z s ht hh

section TailSide

variable {G : Graph α β}

open Classical in
/-- The indicator function, with values in `R`, of the vertices joined to the tail of `e` by the
edges of `F` other than `e`. -/
noncomputable def Orientation.tailSide (o : G.Orientation) (R : Type*) [Zero R] [One R]
    (F : Set β) (e : E(G)) : V(G) → R :=
  fun v => if (G.restrict (F \ {e.val})).Reachable (o.tail e) v then 1 else 0

variable (o : G.Orientation) (R : Type*) {F : Set β} {e : E(G)}

open Classical in
/-- The indicator function of the tail side of `e` is one exactly at the vertices joined to the tail
of `e` by the other edges of `F`. -/
theorem Orientation.tailSide_apply [Zero R] [One R] (F : Set β) (e : E(G)) (v : V(G)) :
    o.tailSide R F e v =
      if (G.restrict (F \ {e.val})).Reachable (o.tail e) v then 1 else 0 := by
  rw [Orientation.tailSide]

/-- The indicator function of the tail side of a bridge drops by one along the bridge. -/
theorem edgeDifferential_tailSide_self [AddCommGroup R] [One R]
    (hb : (G.restrict F).IsBridge e.val) :
    edgeDifferential o.tail o.head (o.tailSide R F e) e = 1 := by
  have he : e.val ∈ F := by simpa using hb.mem_edgeSet
  have hl : (G.restrict F).IsLink e.val (o.tail e).val (o.head e).val :=
    (restrict_isLink ..).mpr ⟨he, o.isLink e⟩
  have hn := hb.not_reachable_deleteEdges hl
  rw [restrict_deleteEdges] at hn
  simp [edgeDifferential_apply, Orientation.tailSide_apply, hn]

/-- The indicator function of the tail side of `e` is constant along every other edge of `F`. -/
theorem edgeDifferential_tailSide_of_mem_of_ne [AddCommGroup R] [One R] {d : E(G)} (hd : d.val ∈ F)
    (hde : d ≠ e) : edgeDifferential o.tail o.head (o.tailSide R F e) d = 0 := by
  have hl : (G.restrict (F \ {e.val})).IsLink d.val (o.tail d).val (o.head d).val :=
    (restrict_isLink ..).mpr ⟨⟨hd, fun h => hde (Subtype.ext h)⟩, o.isLink d⟩
  have h : (G.restrict (F \ {e.val})).Reachable (o.tail e) (o.tail d) ↔
      (G.restrict (F \ {e.val})).Reachable (o.tail e) (o.head d) :=
    ⟨fun h => h.trans hl.reachable, fun h => h.trans hl.reachable.symm⟩
  rw [edgeDifferential_apply, Orientation.tailSide_apply, Orientation.tailSide_apply, sub_eq_zero]
  classical exact if_congr h rfl rfl

variable {M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Fintype E(G)]
  [Fintype (E(G) \ F : Set β)]

/-- Summing module-valued edge coefficients against the differential of the tail side of a bridge
`e` of the subgraph with edge set `F` leaves only the coefficient of `e` and the terms of the edges
outside `F`. -/
theorem sum_edgeDifferential_tailSide_smul (hb : (G.restrict F).IsBridge e.val) (c : E(G) → M) :
    ∑ d, edgeDifferential o.tail o.head (o.tailSide R F e) d • c d =
      c e + ∑ i : (E(G) \ F : Set β), edgeDifferential o.tail o.head (o.tailSide R F e)
        (Set.inclusion Set.sdiff_subset i) • c (Set.inclusion Set.sdiff_subset i) := by
  classical
  have he : e.val ∈ F := by simpa using hb.mem_edgeSet
  rw [← sum_filter_add_sum_filter_not univ (fun d : E(G) => d.val ∈ F)]
  congr 1
  · rw [sum_eq_single_of_mem e (by simpa using he) fun d hd hde => by
      rw [edgeDifferential_tailSide_of_mem_of_ne o R (mem_filter.mp hd).2 hde, zero_smul],
      edgeDifferential_tailSide_self o R hb, one_smul]
  · exact (sum_bij (fun i _ => Set.inclusion Set.sdiff_subset i)
      (fun i _ => by simpa using i.property.2) (fun _ _ _ _ h => Set.inclusion_injective _ h)
      (fun d hd => ⟨⟨d.val, d.property, (mem_filter.mp hd).2⟩, mem_univ _, rfl⟩)
      fun _ _ => rfl).symm

open Classical in
/-- **Conservation across a cut.** Let the boundary of module-valued edge coefficients be the source
with the elements `x i` at the vertices `g i`, and let `e` be a bridge of the subgraph with edge set
`F`. The coefficient of `e` and the signed coefficients of the edges outside `F` that cross the cut
between the two sides of `e` add up to the sum of the `x i` attached on the side of the tail. -/
theorem apply_add_sum_edgeDifferential_tailSide_smul_eq_sum {ι : Type*} [Fintype ι]
    [DecidableEq V(G)] {c : E(G) → M} {g : ι → V(G)} {x : ι → M}
    (hb : (G.restrict F).IsBridge e.val)
    (hc : boundaryLinear R o.tail o.head c = fun v => ∑ i with g i = v, x i) :
    c e + ∑ i : (E(G) \ F : Set β), edgeDifferential o.tail o.head (o.tailSide R F e)
        (Set.inclusion Set.sdiff_subset i) • c (Set.inclusion Set.sdiff_subset i) =
      ∑ i with (G.restrict (F \ {e.val})).Reachable (o.tail e) (g i), x i := by
  rw [← sum_edgeDifferential_tailSide_smul o R hb,
    sum_edgeDifferential_smul_eq_sum_smul_of_boundaryLinear_eq R hc]
  simp [Orientation.tailSide_apply, ite_smul, sum_filter]

end TailSide

section CycleCoordinates

variable (R : Type*) [CommRing R] (o : G.Orientation) [Fintype E(G)]

private theorem exists_single_chain_of_isLink [DecidableEq E(G)] {e : E(G)} {x y : V(G)}
    (h : G.IsLink e.val x.val y.val) :
    ∃ a : R, (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin (Pi.single e a) =
      Pi.single x 1 - Pi.single y 1 := by
  rcases (o.isLink e).eq_and_eq_or_eq_and_eq h with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · refine ⟨1, ?_⟩
    rw [transpose_signedIncMatrix_mulVecLin_single, Subtype.ext ht, Subtype.ext hh]
  · refine ⟨-1, ?_⟩
    rw [Pi.single_neg, map_neg, transpose_signedIncMatrix_mulVecLin_single,
      Subtype.ext ht, Subtype.ext hh]
    abel

/-- Reachability using edges in `S` yields a chain supported on `S` whose boundary is the
difference of the two vertex indicators. -/
theorem exists_supported_chain_of_reachable {S : Set β} {x y : V(G)}
    (h : (G.restrict S).Reachable x.val y.val) :
    ∃ c : E(G) → R, (∀ e : E(G), e.val ∉ S → c e = 0) ∧
      (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin c = Pi.single x 1 - Pi.single y 1 := by
  classical
  have hw : ∀ {u v : α} (p : (G.restrict S).Walk u v)
      (hu : u ∈ V(G)) (hv : v ∈ V(G)),
      ∃ c : E(G) → R, (∀ e : E(G), e.val ∉ S → c e = 0) ∧
        (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin c =
          Pi.single ⟨u, hu⟩ 1 - Pi.single ⟨v, hv⟩ 1 := by
    intro u v p
    induction p with
    | nil =>
      intro hu hv
      exact ⟨0, by simp, by simp⟩
    | @cons u w v e he p ih =>
      intro hu hv
      have he' : e ∈ S ∧ G.IsLink e u w := by simpa only [restrict_isLink] using he
      let d : E(G) := ⟨e, he'.2.edge_mem⟩
      let t : V(G) := ⟨w, he'.2.right_mem⟩
      obtain ⟨c, hc, hb⟩ := ih t.property hv
      obtain ⟨a, ha⟩ := exists_single_chain_of_isLink R o (e := d)
        (x := ⟨u, hu⟩) (y := t) he'.2
      refine ⟨Pi.single d a + c, ?_, ?_⟩
      · intro f hf
        have hne : d ≠ f := fun hdf => hf (congrArg Subtype.val hdf ▸ he'.1)
        simp [Pi.add_apply, Pi.single_eq_of_ne hne.symm, hc f hf]
      · rw [map_add, ha, hb]
        abel
  obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp h
  exact hw p x.property y.property

/-- **Summation by parts on a cycle.** The differential of a module-valued vertex potential sums to
zero against every cycle. -/
theorem sum_smul_edgeDifferential_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (f : V(G) → M) {z : E(G) → R} (hz : z ∈ cycleSpace R o) :
    ∑ e, z e • edgeDifferential o.tail o.head f e = 0 := by
  classical
  rw [mem_cycleSpace_iff, transpose_signedIncMatrix_mulVec_eq_boundaryLinear] at hz
  let s := univ.image o.tail ∪ univ.image o.head
  rw [sum_smul_edgeDifferential_eq_sum_boundaryLinear_smul R o.tail o.head f z s
    (by simp [s]) (by simp [s]), hz]
  simp

private theorem edgeDifferential_dotProduct_eq_zero (f : V(G) → R) {z : E(G) → R}
    (hz : z ∈ cycleSpace R o) : edgeDifferential o.tail o.head f ⬝ᵥ z = 0 := by
  rw [dotProduct_comm]
  simpa only [dotProduct, smul_eq_mul] using sum_smul_edgeDifferential_eq_zero R o f hz

/-- A cycle supported on an edge set vanishes at every bridge of the restricted graph. -/
theorem apply_eq_zero_of_mem_cycleSpace_of_isBridge_restrict
    {F : Set β} {e : E(G)} (hb : (G.restrict F).IsBridge e.val) {c : E(G) → R}
    (hc : c ∈ cycleSpace R o) (hs : ∀ e : E(G), e.val ∉ F → c e = 0) : c e = 0 := by
  have : Fintype (E(G) \ F : Set β) := Fintype.ofFinite _
  have hz := edgeDifferential_dotProduct_eq_zero R o (o.tailSide R F e) hc
  simp only [dotProduct, ← smul_eq_mul] at hz
  rwa [sum_edgeDifferential_tailSide_smul o R hb, sum_eq_zero, add_zero] at hz
  exact fun i _ => by rw [hs _ i.property.2, smul_zero]

/-- A cycle supported on the edges of a forest is identically zero. -/
theorem eq_zero_of_mem_cycleSpace_of_isForest_restrict
    {F : Set β} (hF : (G.restrict F).IsForest) {c : E(G) → R}
    (hc : c ∈ cycleSpace R o) (hs : ∀ e : E(G), e.val ∉ F → c e = 0) : c = 0 := by
  classical
  funext e
  by_cases he : e.val ∈ F
  · exact apply_eq_zero_of_mem_cycleSpace_of_isBridge_restrict R o
      (hF.isBridge (by rw [edgeSet_restrict]; exact ⟨e.property, he⟩)) hc hs
  · exact hs e he

/-- The linear map restricting a cycle to the edges outside a given edge set. -/
def cycleChordCoordinates (F : Set β) : cycleSpace R o →ₗ[R] ((E(G) \ F : Set β) → R) :=
  (LinearMap.funLeft R R (Set.inclusion Set.sdiff_subset : (E(G) \ F : Set β) → E(G))).comp
    (cycleSpace R o).subtype

/-- Chord restriction reads the original edge coefficient. -/
@[simp]
theorem cycleChordCoordinates_apply {F : Set β} (c : cycleSpace R o)
    (e : (E(G) \ F : Set β)) :
    cycleChordCoordinates R o F c e = c.val ⟨e.val, e.property.1⟩ := by
  rw [cycleChordCoordinates, LinearMap.comp_apply, LinearMap.funLeft_apply,
    Submodule.subtype_apply]

/-- A cycle is determined by its coefficients outside any acyclic edge set. -/
theorem cycleChordCoordinates_injective_of_isForest {F : Set β} (hF : (G.restrict F).IsForest) :
    Function.Injective (cycleChordCoordinates R o F) := by
  rw [← LinearMap.ker_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun c hc => ?_
  rw [LinearMap.mem_ker] at hc
  apply Subtype.ext
  refine eq_zero_of_mem_cycleSpace_of_isForest_restrict R o hF c.property ?_
  intro e he
  simpa only [cycleChordCoordinates_apply, Pi.zero_apply] using
    congrFun hc ⟨e.val, e.property, he⟩

/-- Restriction to the edges outside a set is injective on cycles exactly when the set
contains no cycle. -/
theorem _root_.EpsilonEridani.cycleChordCoordinates_injective_iff [Nontrivial R] (S : Set β) :
    Function.Injective (cycleChordCoordinates R o S) ↔ (G.restrict S).IsForest := by
  classical
  refine ⟨fun hinj => isForest_iff_forall_isBridge.mpr fun e he => ?_,
    cycleChordCoordinates_injective_of_isForest R o⟩
  have he' : e ∈ E(G) ∩ S := by simpa only [edgeSet_restrict] using he
  let d : E(G) := ⟨e, he'.1⟩
  have hl : (G.restrict S).IsLink e (o.tail d).val (o.head d).val :=
    (restrict_isLink ..).mpr ⟨he'.2, o.isLink d⟩
  by_contra hb
  have hr := not_not.mp (hl.isBridge_iff_not_reachable_deleteEdges.not.mp hb)
  rw [restrict_deleteEdges] at hr
  obtain ⟨c, hc, hboundary⟩ := exists_supported_chain_of_reachable R o hr
  let z : E(G) → R := Pi.single d 1 - c
  have hz : z ∈ cycleSpace R o := by
    simp only [z, cycleSpace_def, LinearMap.mem_ker, map_sub,
      transpose_signedIncMatrix_mulVecLin_single, hboundary, sub_self]
  have hres : cycleChordCoordinates R o S ⟨z, hz⟩ = 0 := by
    ext f
    have hne : d ≠ (⟨f.val, f.property.1⟩ : E(G)) := fun h =>
      f.property.2 (congrArg Subtype.val h ▸ he'.2)
    have hc' := hc (⟨f.val, f.property.1⟩ : E(G)) (fun hf => f.property.2 hf.1)
    simp [z, Pi.single_eq_of_ne hne.symm, hc']
  have heq : (⟨z, hz⟩ : cycleSpace R o) = 0 := hinj (by simpa only [map_zero] using hres)
  have hc' : c d = 0 := hc d (fun hd => hd.2 (Set.mem_singleton _))
  have hd := congrArg (fun x : cycleSpace R o => x.val d) heq
  simp [z, hc'] at hd

/-- Every assignment of coefficients outside an edge set preserving reachability extends to a
cycle. -/
theorem cycleChordCoordinates_surjective_of_reachable {F : Set β}
    (hF : ∀ ⦃x y⦄, G.Reachable x y → (G.restrict F).Reachable x y) :
    Function.Surjective (cycleChordCoordinates R o F) := by
  classical
  let i : (E(G) \ F : Set β) → E(G) := Set.inclusion Set.sdiff_subset
  let : Fintype (E(G) \ F : Set β) := Fintype.ofFinite _
  rw [← LinearMap.range_eq_top, ← top_le_iff,
    ← (Pi.basisFun R (E(G) \ F : Set β)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨e, rfl⟩
  obtain ⟨c, hc, hb⟩ := exists_supported_chain_of_reachable R o
    (hF (o.isLink (i e)).reachable)
  let z := Pi.single (i e) 1 - c
  have hz : z ∈ cycleSpace R o := by
    rw [cycleSpace_def, LinearMap.mem_ker]
    dsimp only [z]
    rw [map_sub, hb, transpose_signedIncMatrix_mulVecLin_single, sub_self]
  refine ⟨⟨z, hz⟩, ?_⟩
  ext d
  have hcd := hc (i d) d.property.2
  simp [z, i, Pi.basisFun_apply, Pi.single_apply, hcd, Subtype.ext_iff]

end CycleCoordinates

namespace IsSpanningForest

variable {F : Set β} (hF : G.IsSpanningForest F)
include hF
variable (R : Type*) [CommRing R] (o : G.Orientation) [Fintype E(G)]

/-- Restricting cycles to the edges outside a spanning forest is bijective. -/
theorem cycleChordCoordinates_bijective : Function.Bijective (cycleChordCoordinates R o F) :=
  ⟨cycleChordCoordinates_injective_of_isForest R o hF.isForest,
    cycleChordCoordinates_surjective_of_reachable R o hF.reachable⟩

/-- Coefficients on the complement of a spanning forest uniquely determine a cycle, and
every assignment on that complement arises from a cycle. These are the free loop momenta. -/
noncomputable def cycleEquiv :
    cycleSpace R o ≃ₗ[R] ((E(G) \ F : Set β) → R) :=
  LinearEquiv.ofBijective (cycleChordCoordinates R o F)
    (cycleChordCoordinates_bijective hF R o)

/-- The cycle coordinate equivalence reads the original edge coefficient at each chord. -/
@[simp]
theorem cycleEquiv_apply
    (c : cycleSpace R o) (e : (E(G) \ F : Set β)) :
    cycleEquiv hF R o c e = c.val ⟨e.val, e.property.1⟩ := by
  rw [cycleEquiv, LinearEquiv.ofBijective_apply, cycleChordCoordinates_apply]

/-- Completing chord coordinates preserves every prescribed coefficient. -/
@[simp]
theorem cycleEquiv_symm_apply
    (a : (E(G) \ F : Set β) → R) (d : E(G)) (hd : d.val ∉ F) :
    ((cycleEquiv hF R o).symm a).val d = a ⟨d.val, d.property, hd⟩ := by
  rw [← cycleEquiv_apply hF R o (e := ⟨d.val, d.property, hd⟩), LinearEquiv.apply_symm_apply]

/-- The fundamental cycle basis associated to a spanning forest, normalized to coefficient one
on its distinguished chord and zero on every other chord. -/
noncomputable def cycleBasis :
    Module.Basis (E(G) \ F : Set β) R (cycleSpace R o) :=
  Module.Basis.ofEquivFun (cycleEquiv hF R o)

/-- The basis coordinates of a cycle are its coefficients on the complementary edges. -/
@[simp]
theorem cycleBasis_repr
    (c : cycleSpace R o) (e : (E(G) \ F : Set β)) :
    (cycleBasis hF R o).repr c e = c.val ⟨e.val, e.property.1⟩ := by
  rw [cycleBasis, Module.Basis.ofEquivFun_repr_apply, cycleEquiv_apply]

/-- The chord coefficients of a fundamental cycle are one at its indexing edge and zero
elsewhere. -/
@[simp]
theorem cycleBasis_apply_chord [DecidableEq E(G)]
    (e : (E(G) \ F : Set β)) (d : E(G)) (hd : d.val ∉ F) :
    (cycleBasis hF R o e).val d = (Pi.single ⟨e.val, e.property.1⟩ 1 : E(G) → R) d := by
  classical
  rw [← cycleBasis_repr hF R o (e := ⟨d.val, d.property, hd⟩), Module.Basis.repr_self_apply]
  simp [Pi.single_apply, Subtype.ext_iff, eq_comm]

/-- The complete chord-coordinate vector of a fundamental cycle is its unit vector. -/
@[simp]
theorem cycleChordCoordinates_cycleBasis [DecidableEq (E(G) \ F : Set β)]
    (e : (E(G) \ F : Set β)) :
    cycleChordCoordinates R o F (cycleBasis hF R o e) = Pi.single e 1 := by
  classical
  ext d
  rw [cycleChordCoordinates_apply, cycleBasis_apply_chord hF R o e _ d.property.2]
  simp [Pi.single_apply, Subtype.ext_iff]

/-- The fundamental cycles over a commutative ring are the images of the integral ones. -/
@[simp]
theorem intCast_cycleBasis_apply (e : (E(G) \ F : Set β)) (d : E(G)) :
    ((cycleBasis hF ℤ o e).val d : R) = (cycleBasis hF R o e).val d := by
  classical
  have hc : (fun d => ((cycleBasis hF ℤ o e).val d : R)) ∈ cycleSpace R o := by
    rw [mem_cycleSpace_iff_forall_vertex]
    intro v
    have h := (mem_cycleSpace_iff_forall_vertex ℤ o _).mp (cycleBasis hF ℤ o e).property v
    simpa only [Int.cast_sum] using congrArg (Int.cast (R := R)) h
  -- Both cycles have the same coefficients outside the forest.
  have h : (⟨_, hc⟩ : cycleSpace R o) = cycleBasis hF R o e :=
    (cycleChordCoordinates_bijective hF R o).injective <| funext fun j => by
      simp only [cycleChordCoordinates_apply,
        cycleBasis_apply_chord hF _ o e ⟨j.val, j.property.1⟩ j.property.2]
      simp [Pi.single_apply]
  exact congrFun (congrArg Subtype.val h) d

end IsSpanningForest

/-- The dimension of the cycle space equals the number of independent loops. -/
theorem finrank_cycleSpace (K : Type*) [CommRing K] [StrongRankCondition K]
    (o : G.Orientation) [Finite V(G)] [Fintype E(G)] :
    Module.finrank K (cycleSpace K o) = G.loopNumber := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  rw [Module.finrank_eq_nat_card_basis (hF.cycleBasis K o), Nat.card_coe_set_eq,
    hF.ncard_sdiff_eq_loopNumber]

section CycleCoordinates

variable (R : Type*) [CommRing R] (o : G.Orientation) [Fintype E(G)]

/-- The cycle space is trivial exactly when the graph is a forest. -/
@[simp]
theorem cycleSpace_eq_bot_iff_isForest [Nontrivial R] : cycleSpace R o = ⊥ ↔ G.IsForest := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := G.exists_isSpanningForest
    have hsub : E(G) ⊆ F := by
      intro e he
      by_contra hn
      let d : (E(G) \ F : Set β) := ⟨e, he, hn⟩
      classical
      let z := (hF.cycleEquiv R o).symm (Pi.single d 1)
      have hz : z.val ∈ (⊥ : Submodule R (E(G) → R)) := h ▸ z.property
      rw [Submodule.mem_bot] at hz
      -- The inverse preserves the chosen unit chord coefficient of `z`.
      have hd : z.val ⟨d.val, d.property.1⟩ = 1 := by
        simpa only [Pi.single_eq_same] using
          hF.cycleEquiv_symm_apply R o (Pi.single d 1)
            ⟨d.val, d.property.1⟩ d.property.2
      simp [hz] at hd
    have hEq := Set.Subset.antisymm hF.subset_edgeSet hsub
    exact isSpanningForest_edgeSet_iff.mp (hEq ▸ hF)
  · intro h
    apply (Submodule.eq_bot_iff _).mpr
    intro c hc
    refine eq_zero_of_mem_cycleSpace_of_isForest_restrict R o (F := E(G)) ?_ hc ?_
    · simpa using h
    · intro e he
      exact (he e.property).elim

private theorem exists_component_chains :
    ∃ (r : G.toSimpleGraph.ConnectedComponent → V(G)) (a : V(G) → E(G) → R),
      ∀ v, (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin (a v) =
        Pi.single v 1 - Pi.single (r (G.toSimpleGraph.connectedComponentMk v)) 1 := by
  classical
  choose r hr using fun C : G.toSimpleGraph.ConnectedComponent => C.exists_rep
  have hreach (v : V(G)) : (G.restrict E(G)).Reachable v.val
      (r (G.toSimpleGraph.connectedComponentMk v)).val := by
    simpa using toSimpleGraph_connectedComponentMk_eq_iff.mp (hr _).symm
  choose a _ ha using fun v => exists_supported_chain_of_reachable R o (hreach v)
  exact ⟨r, a, ha⟩

/-- The cycle space consists of precisely the edge coefficients orthogonal to the cut space
for the bilinear dot product. -/
theorem mem_cycleSpace_iff_forall_mem_exactCochains_dotProduct_eq_zero (z : E(G) → R) :
    z ∈ cycleSpace R o ↔ ∀ c ∈ exactCochains R o.tail o.head, c ⬝ᵥ z = 0 := by
  classical
  constructor
  · intro hz c hc
    obtain ⟨f, rfl⟩ := (mem_exactCochains_iff R o.tail o.head c).mp hc
    exact edgeDifferential_dotProduct_eq_zero R o f hz
  · intro h
    rw [mem_cycleSpace_iff]
    funext v
    let f : V(G) → R := Pi.single v 1
    have hv := h (edgeDifferential o.tail o.head f)
      ((mem_exactCochains_iff R o.tail o.head _).mpr ⟨f, rfl⟩)
    let s := insert v (univ.image o.tail ∪ univ.image o.head)
    rw [edgeDifferential_dotProduct_eq_sum R o.tail o.head f z s
      (by simp [s]) (by simp [s])] at hv
    simpa [f, Pi.single_apply, s] using hv

/-- **Module-valued exact cochains.** Edge coefficients with values in a module are the differential
of a vertex potential exactly when their signed sum around every cycle vanishes. -/
theorem mem_exactCochains_iff_forall_mem_cycleSpace_sum_smul_eq_zero {M : Type*} [AddCommGroup M]
    [Module R M] (c : E(G) → M) :
    c ∈ exactCochains R o.tail o.head ↔ ∀ z ∈ cycleSpace R o, ∑ e, z e • c e = 0 := by
  classical
  rw [mem_exactCochains_iff]
  constructor
  · rintro ⟨f, rfl⟩ z hz
    exact sum_smul_edgeDifferential_eq_zero R o f hz
  · intro h
    obtain ⟨r, a, ha⟩ := exists_component_chains R o
    refine ⟨fun v => ∑ d, a v d • c d, ?_⟩
    funext e
    have hroot : r (G.toSimpleGraph.connectedComponentMk (o.tail e)) =
        r (G.toSimpleGraph.connectedComponentMk (o.head e)) :=
      congrArg r (toSimpleGraph_connectedComponentMk_eq_iff.mpr (o.isLink e).reachable)
    let z := a (o.tail e) - a (o.head e) - Pi.single e 1
    have hz : z ∈ cycleSpace R o := by
      rw [cycleSpace_def, LinearMap.mem_ker]
      simp only [z, map_sub, ha, hroot, transpose_signedIncMatrix_mulVecLin_single]
      abel
    have hc := h z hz
    simp only [z, Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, sum_ite_eq', mem_univ, ite_true] at hc
    rw [edgeDifferential_apply]
    exact sub_eq_zero.mp hc

/-- The cut space consists of precisely the edge coefficients orthogonal to the cycle space
for the bilinear dot product. -/
theorem mem_exactCochains_iff_forall_mem_cycleSpace_dotProduct_eq_zero (c : E(G) → R) :
    c ∈ exactCochains R o.tail o.head ↔ ∀ z ∈ cycleSpace R o, c ⬝ᵥ z = 0 := by
  simp only [mem_exactCochains_iff_forall_mem_cycleSpace_sum_smul_eq_zero, dotProduct, smul_eq_mul,
    mul_comm (c _)]

/-- **Module-valued sources that are boundaries.** Attach finitely many elements `x i` of a module
to the vertices `g i`. The resulting vertex source is the boundary of edge coefficients exactly when
the elements attached to each connected component sum to zero. -/
theorem mem_range_boundaryLinear_iff {ι S M : Type*} [Fintype ι] [Ring S] [AddCommGroup M]
    [Module S M] [DecidableEq G.toSimpleGraph.ConnectedComponent] (g : ι → V(G)) (x : ι → M) :
    (fun v => ∑ i with g i = v, x i) ∈ LinearMap.range (boundaryLinear S o.tail o.head) ↔
      ∀ C : G.toSimpleGraph.ConnectedComponent,
        ∑ i with G.toSimpleGraph.connectedComponentMk (g i) = C, x i = 0 := by
  classical
  constructor
  · rintro ⟨c, hc⟩ C
    let f : V(G) → S := fun v => if G.toSimpleGraph.connectedComponentMk v = C then 1 else 0
    have hf : edgeDifferential o.tail o.head f = 0 := by
      funext e
      simp [edgeDifferential_apply, f,
        toSimpleGraph_connectedComponentMk_eq_iff.mpr (o.isLink e).reachable]
    have h := sum_edgeDifferential_smul_eq_sum_smul_of_boundaryLinear_eq S hc f
    rw [hf] at h
    simpa [f, ite_smul, sum_filter] using h.symm
  · intro h
    -- Carry each element from its vertex to the representative of the component; there the elements
    -- of the component add up to zero.
    obtain ⟨r, a, ha⟩ := exists_component_chains ℤ o
    refine ⟨∑ i, fun e => a (g i) e • x i, funext fun v => ?_⟩
    have hi (i : ι) : boundaryLinear S o.tail o.head (fun e => a (g i) e • x i) v =
        (if g i = v then x i else 0) -
          if r (G.toSimpleGraph.connectedComponentMk (g i)) = v then x i else 0 := by
      rw [boundaryLinear_smul_const ℤ, ← transpose_signedIncMatrix_mulVecLin_eq_boundaryLinear, ha]
      simp [Pi.single_apply, sub_smul, ite_smul, eq_comm]
    have hroot : ∑ i, (if r (G.toSimpleGraph.connectedComponentMk (g i)) = v then x i else 0) =
        0 := by
      have hsum := sum_smul_sum_fiberwise_of_maps_to (s := univ)
        (fun i hi => mem_image_of_mem (fun i => G.toSimpleGraph.connectedComponentMk (g i)) hi)
        (fun C => if r C = v then (1 : ℤ) else 0) x
      simpa only [h, smul_zero, sum_const_zero, ite_smul, one_smul, zero_smul] using hsum.symm
    rw [map_sum, Finset.sum_apply]
    simp only [hi, sum_sub_distrib, hroot, sub_zero, sum_filter]

/-- A scalar vertex source can be realized as the boundary of edge coefficients exactly
when the sum of the sources in each connected component is zero. -/
theorem mem_range_transpose_signedIncMatrix_iff [Fintype V(G)]
    [DecidableEq G.toSimpleGraph.ConnectedComponent] (b : V(G) → R) :
    b ∈ LinearMap.range (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin ↔
      ∀ C : G.toSimpleGraph.ConnectedComponent,
        ∑ v with G.toSimpleGraph.connectedComponentMk v = C, b v = 0 := by
  rw [transpose_signedIncMatrix_mulVecLin_eq_boundaryLinear]
  simpa [sum_filter] using mem_range_boundaryLinear_iff (S := R) o id b

end CycleCoordinates

end Graph
