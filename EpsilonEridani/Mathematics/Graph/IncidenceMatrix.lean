/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
public import TauCeti.Combinatorics.Graph.Orientation.Laplacian
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import TauCeti.LinearAlgebra.Matrix.Range
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Incidence matrices and the cycle space of multigraphs

We use TauCeti's `Graph.Orientation` and `Graph.signedIncMatrix`, whose rows are edges
and whose columns are vertices. The boundary operator on edge momenta is therefore the
transpose of this matrix, with positive sign at the tail and negative sign at the head.
The cut space is the existing `Graph.exactCochains`, the range of the edge differential.

The rank of the incidence matrix follows from TauCeti's
`Graph.finrank_ker_edgeDifferentialLinear`, which counts potentials constant on connected
components. The cycle space has dimension the loop number. Its orthogonality to the cut
space and the characterization of the boundary range give the linear constraints needed
for momentum routing, including for disconnected graphs. The coordinates outside a spanning
forest give a linear equivalence with the cycle space and thereby a fundamental cycle basis.
Total unimodularity follows the argument of TauCeti's
`SimpleGraph.isTotallyUnimodular_orientedIncMatrix`, using its theorem for matrices whose
columns are differences of singleton indicators.

## References

* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 2.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach, 1971, Chapter 1.
-/

public section

open Graph Matrix Finset

namespace EpsilonEridani

variable {α β : Type*} {G : Graph α β} [DecidableEq V(G)]

section Entries

variable (R : Type*) [AddGroupWithOne R] (o : G.Orientation)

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

section Boundary

variable (R : Type*) [CommRing R] (o : G.Orientation)

/-- Reversing selected edges and negating their coefficients leaves the vertex boundary
unchanged. -/
@[simp]
theorem transpose_signedIncMatrix_reverseOn_mulVec_piSignChange [Fintype E(G)]
    (p : E(G) → Prop) [DecidablePred p] (c : E(G) → R) :
    (signedIncMatrix R (o.reverseOn p).tail (o.reverseOn p).head)ᵀ *ᵥ
      TauCeti.piSignChange R p c = (signedIncMatrix R o.tail o.head)ᵀ *ᵥ c := by
  funext v
  simp only [mulVec, dotProduct, transpose_apply, signedIncMatrix_reverseOn_apply,
    TauCeti.piSignChange_apply]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : p e <;> simp [he]

/-- The cycle space is the space of edge coefficients with zero boundary at every vertex. -/
def cycleSpace [Fintype E(G)] : Submodule R (E(G) → R) :=
  LinearMap.ker (signedIncMatrix R o.tail o.head)ᵀ.mulVecLin

/-- Membership in the cycle space is precisely conservation of the edge coefficients at
all vertices. -/
@[simp]
theorem mem_cycleSpace_iff [Fintype E(G)] (c : E(G) → R) :
    c ∈ cycleSpace R o ↔ (signedIncMatrix R o.tail o.head)ᵀ *ᵥ c = 0 := by
  rw [cycleSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Reversing selected edges sends the entire cycle space through the corresponding coordinate
sign change. -/
theorem cycleSpace_reverseOn [Fintype E(G)] (p : E(G) → Prop) [DecidablePred p] :
    cycleSpace R (o.reverseOn p) = (cycleSpace R o).map (TauCeti.piSignChange R p).toLinearMap := by
  ext c
  rw [Submodule.mem_map_equiv, TauCeti.piSignChange_symm]
  have h := transpose_signedIncMatrix_reverseOn_mulVec_piSignChange R (o.reverseOn p) p c
  simpa only [Orientation.reverseOn_reverseOn, mem_cycleSpace_iff] using
    Iff.of_eq (congrArg (· = 0) h).symm

/-- A cycle supported on a subgraph's edges restricts to a cycle on that subgraph. -/
theorem mem_cycleSpace_restrict_of_support_subset [Fintype E(G)] {H : Graph α β}
    [DecidableEq V(H)] [Fintype E(H)] (h : H ≤ G) {c : E(G) → R}
    (hc : c ∈ cycleSpace R o) (hs : ∀ e : E(G), e.val ∉ E(H) → c e = 0) :
    c ∘ Set.inclusion h.edgeSet_mono ∈ cycleSpace R (o.restrict h) := by
  classical
  rw [mem_cycleSpace_iff]
  funext v
  have hv := congrFun ((mem_cycleSpace_iff R o c).mp hc)
    (Set.inclusion h.vertexSet_mono v)
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hv ⊢
  calc
    ∑ e : E(H), signedIncMatrix R (o.restrict h).tail (o.restrict h).head e v *
        c (Set.inclusion h.edgeSet_mono e) =
        ∑ e with e.val ∈ E(H), signedIncMatrix R o.tail o.head e
          (Set.inclusion h.vertexSet_mono v) * c e := by
      refine sum_nbij (Set.inclusion h.edgeSet_mono) ?_ ?_ ?_ ?_
      · intro e _
        exact mem_filter.mpr ⟨mem_univ _, e.property⟩
      · exact (Set.inclusion_injective _).injOn
      · intro e he
        exact ⟨⟨e.val, (mem_filter.mp he).2⟩, mem_univ _, Subtype.ext rfl⟩
      · intro e _
        rw [signedIncMatrix_restrict_apply]
    _ = ∑ e : E(G), signedIncMatrix R o.tail o.head e
          (Set.inclusion h.vertexSet_mono v) * c e := by
      apply sum_subset (filter_subset _ _)
      intro e _ he
      simp [hs e (by simpa using he)]
    _ = 0 := hv

end Boundary

section CycleSpace

variable (K : Type*) [Field K] (o : G.Orientation)

/-- The rank of the signed incidence matrix is the number of vertices minus the number
of connected components. Only the vertex set needs to be finite. -/
theorem rank_signedIncMatrix [Finite V(G)] :
    (signedIncMatrix K o.tail o.head).rank = V(G).ncard - G.componentCount := by
  let : Fintype V(G) := Fintype.ofFinite _
  have h := (edgeDifferentialLinear K (A := K) o.tail o.head).finrank_range_add_finrank_ker
  rw [finrank_ker_edgeDifferentialLinear K o, edgeDifferentialLinear_eq_mulVecLin,
    finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq] at h
  omega

/-- The dimension of the cycle space equals the number of independent loops. -/
theorem finrank_cycleSpace [Finite V(G)] [Fintype E(G)] :
    Module.finrank K (cycleSpace K o) = G.loopNumber := by
  let : Fintype V(G) := Fintype.ofFinite _
  rw [cycleSpace, Matrix.finrank_ker_mulVecLin, rank_transpose, rank_signedIncMatrix,
    Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have h := G.loopNumber_add_ncard_vertexSet
  have hc := componentCount_le_ncard_vertexSet (G := G)
  omega

/-- The cycle space is trivial exactly when the graph is a forest. -/
theorem cycleSpace_eq_bot_iff [Finite V(G)] [Fintype E(G)] :
    cycleSpace K o = ⊥ ↔ G.IsForest := by
  rw [← Submodule.finrank_eq_zero, finrank_cycleSpace, loopNumber_eq_zero_iff]

/-- The cut space consists of precisely the edge coefficients orthogonal to the cycle space
for the bilinear dot product over the coefficient field. -/
theorem mem_exactCochains_iff_dotProduct [Finite V(G)] [Fintype E(G)] (c : E(G) → K) :
    c ∈ exactCochains K o.tail o.head ↔ ∀ z ∈ cycleSpace K o, c ⬝ᵥ z = 0 := by
  let : Fintype V(G) := Fintype.ofFinite _
  rw [exactCochains_eq_range, edgeDifferentialLinear_eq_mulVecLin, cycleSpace,
    ← Matrix.mem_range_mulVecLin_transpose_iff, transpose_transpose]

/-- A scalar vertex source can be realized as the boundary of edge coefficients exactly
when the sum of the sources in each connected component is zero. -/
theorem mem_range_transpose_signedIncMatrix_iff [Fintype V(G)] [Fintype E(G)]
    [DecidableEq G.toSimpleGraph.ConnectedComponent] (b : V(G) → K) :
    b ∈ LinearMap.range (signedIncMatrix K o.tail o.head)ᵀ.mulVecLin ↔
      ∀ C : G.toSimpleGraph.ConnectedComponent,
        ∑ v with G.toSimpleGraph.connectedComponentMk v = C, b v = 0 := by
  rw [Matrix.mem_range_mulVecLin_transpose_iff, ← edgeDifferentialLinear_eq_mulVecLin]
  constructor
  · intro h C
    let f : V(G) → K := fun v => if G.toSimpleGraph.connectedComponentMk v = C then 1 else 0
    have hf : f ∈ LinearMap.ker (edgeDifferentialLinear K o.tail o.head) := by
      rw [mem_ker_edgeDifferentialLinear_iff]
      intro x y hxy
      simp only [f, toSimpleGraph_connectedComponentMk_eq_iff.mpr hxy]
    simpa [f, dotProduct, sum_filter, mul_ite] using h f hf
  · intro h f hf
    rw [ker_edgeDifferentialLinear, LinearMap.mem_range] at hf
    obtain ⟨g, rfl⟩ := hf
    let : Fintype G.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
    simp only [dotProduct, LinearMap.funLeft_apply]
    rw [← Finset.sum_fiberwise univ G.toSimpleGraph.connectedComponentMk]
    apply sum_eq_zero
    intro C _
    trans ∑ v with G.toSimpleGraph.connectedComponentMk v = C, b v * g C
    · apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    · rw [← sum_mul, h C, zero_mul]

/-- A cycle supported on the edges of a forest is identically zero. -/
theorem eq_zero_of_mem_cycleSpace_of_isForest_restrict [Finite V(G)] [Fintype E(G)]
    {F : Set β} (hF : (G.restrict F).IsForest) {c : E(G) → K}
    (hc : c ∈ cycleSpace K o) (hs : ∀ e : E(G), e.val ∉ F → c e = 0) : c = 0 := by
  classical
  let H := G.restrict F
  let hHG : H ≤ G := restrict_le
  let i : E(H) → E(G) := Set.inclusion hHG.edgeSet_mono
  let oH := o.restrict hHG
  have : Finite E(H) := Finite.of_injective i (Set.inclusion_injective _)
  let : Fintype E(H) := Fintype.ofFinite _
  have hd : (c ∘ i) ∈ cycleSpace K oH :=
    mem_cycleSpace_restrict_of_support_subset K o hHG hc fun e he =>
      hs e fun heF => he ⟨e.property, heF⟩
  rw [(cycleSpace_eq_bot_iff K oH).mpr hF, Submodule.mem_bot] at hd
  funext e
  by_cases he : e.val ∈ F
  · exact congrFun hd ⟨e.val, e.property, he⟩
  · exact hs e he

/-- Coefficients on the complement of a spanning forest uniquely determine a cycle, and
every assignment on that complement arises from a cycle. These are the free loop momenta. -/
noncomputable def cycleSpaceEquiv [Finite V(G)] [Fintype E(G)] {F : Set β}
    (hF : G.IsSpanningForest F) : cycleSpace K o ≃ₗ[K] ((E(G) \ F : Set β) → K) := by
  classical
  let i : (E(G) \ F : Set β) → E(G) := Set.inclusion Set.sdiff_subset
  let f := (LinearMap.funLeft K K i).comp (cycleSpace K o).subtype
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).mpr fun c hc => ?_
    rw [LinearMap.mem_ker] at hc
    apply Subtype.ext
    refine eq_zero_of_mem_cycleSpace_of_isForest_restrict K o hF.isForest c.property ?_
    intro e he
    exact congrFun hc ⟨e.val, e.property, he⟩
  let : Finite (E(G) \ F : Set β) := Finite.Set.subset _ Set.sdiff_subset
  let : Fintype (E(G) \ F : Set β) := Fintype.ofFinite _
  refine f.linearEquivOfInjective hi ?_
  rw [finrank_cycleSpace, Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq, hF.ncard_sdiff_eq_loopNumber]

/-- The cycle coordinate equivalence reads the original edge coefficient at each chord. -/
@[simp]
theorem cycleSpaceEquiv_apply [Finite V(G)] [Fintype E(G)] {F : Set β}
    (hF : G.IsSpanningForest F) (c : cycleSpace K o) (e : (E(G) \ F : Set β)) :
    cycleSpaceEquiv K o hF c e = c.val ⟨e.val, e.property.1⟩ := by
  rfl

/-- The fundamental cycle basis associated to a spanning forest, normalized to coefficient one
on its distinguished chord and zero on every other chord. -/
noncomputable def fundamentalCycleBasis [Finite V(G)] [Fintype E(G)] {F : Set β}
    (hF : G.IsSpanningForest F) : Module.Basis (E(G) \ F : Set β) K (cycleSpace K o) := by
  let : Finite (E(G) \ F : Set β) := Finite.Set.subset _ Set.sdiff_subset
  exact (Pi.basisFun K (E(G) \ F : Set β)).map (cycleSpaceEquiv K o hF).symm

/-- The basis coordinates of a cycle are its coefficients on the complementary edges. -/
@[simp]
theorem fundamentalCycleBasis_repr [Finite V(G)] [Fintype E(G)] {F : Set β}
    (hF : G.IsSpanningForest F) (c : cycleSpace K o) (e : (E(G) \ F : Set β)) :
    (fundamentalCycleBasis K o hF).repr c e = c.val ⟨e.val, e.property.1⟩ := by
  simp [fundamentalCycleBasis]

/-- Each fundamental cycle has its only nonzero chord coefficient at the indexing edge. -/
@[simp]
theorem fundamentalCycleBasis_apply_chord [Finite V(G)] [Fintype E(G)] {F : Set β}
    [DecidableEq (E(G) \ F : Set β)] (hF : G.IsSpanningForest F)
    (e d : (E(G) \ F : Set β)) :
    (fundamentalCycleBasis K o hF e).val ⟨d.val, d.property.1⟩ = if e = d then 1 else 0 := by
  rw [← fundamentalCycleBasis_repr K o hF, Module.Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

end CycleSpace

end EpsilonEridani
