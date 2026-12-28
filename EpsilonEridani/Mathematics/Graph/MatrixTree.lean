/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.LapMatrix
public import EpsilonEridani.Mathematics.Graph.RootedForest
import EpsilonEridani.Mathematics.Algebra.BigOperators.FinprodExtensions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.Order.Hom.PowersetCard

/-!
# The matrix-tree theorem for weighted multigraphs

Let `B` be the signed incidence matrix of an orientation of a multigraph `G`, with rows indexed by
edges and columns by vertices, and let `x` assign to each edge a weight in a commutative ring. The
weighted Laplacian `Graph.weightedLapMatrix` is `Λ = Bᵀ diag(x) B`.

The rows of `Λ` sum to zero, so its determinant carries no information; the principal minors do.
Deleting the rows and columns of a set `R` of vertices leaves a matrix with determinant
`∑_F ∏_{e ∈ F} x e`, the sum over the forests `F` of `G` rooted at `R`. When `R` contains one vertex
of each connected component of `G` these are the spanning forests of `G`, so the determinant is
the same for every such `R`; for a connected graph this is Kirchhoff's matrix-tree theorem. When `G`
is connected and `R` has `k` vertices, the sum is over the spanning `k`-forests that separate the
vertices of `R`. With the inverse Schwinger parameters of a Feynman graph as weights, `∏_e x_e`
times the determinant for one vertex of each component is the first Symanzik polynomial at nonzero
values of the parameters
(`EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.eval_symanzikU_eq_finprod_mul_det`).

The proof expands the minor by the Cauchy–Binet formula. The term of a set `T` of edges is the
square of a minor of `B`, times the weight of `T`, and that minor is `1` or `-1` if `T` is a forest
rooted at `R` and `0` otherwise.

## Main results

* `Graph.Orientation.det_submatrix_signedIncMatrix_eq_one_or_eq_neg_one` and
  `Graph.Orientation.det_submatrix_signedIncMatrix_eq_zero`: the square minors of the incidence
  matrix on the columns off `R`.
* `Graph.Orientation.det_reducedWeightedLapMatrix`: the principal minors of the weighted
  Laplacian are sums over rooted forests.
* `Graph.Orientation.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest`: the matrix-tree
  theorem, for one deleted vertex in each connected component.
* `Graph.Orientation.det_reducedWeightedLapMatrix_eq_of_isComponentTransversal`: the determinant
  does not depend on which vertex of each connected component is deleted.
* `Graph.Orientation.det_reducedWeightedLapMatrix_singleton_eq_finsum_isSpanningForest`: the
  matrix-tree theorem for a connected graph with one vertex deleted.
* `Graph.Orientation.det_reducedWeightedLapMatrix_eq_finsum_isSpanningKForest_and_eq_of_reachable`:
  for `k` deleted vertices of a connected graph, the sum over the spanning `k`-forests separating
  them.
* `Graph.Orientation.finprod_mul_det_reducedWeightedLapMatrix_inv` and
  `Graph.Orientation.finprod_mul_det_reducedWeightedLapMatrix_inv_pair`: the principal minors with
  inverse weights as sums over the edges omitted from the forests, for any set of deleted vertices
  and for two vertices of a connected graph.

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

variable [Fintype ι]

/-- If the edges `g i` do not join `u` to any vertex of `R`, the submatrix of the incidence matrix
on these edges and the vertices off `R` has a nonzero kernel vector: the indicator of the component
of `u`. -/
private theorem exists_submatrix_signedIncMatrix_mulVec_eq_zero [NonAssocRing K] [Nontrivial K]
    [Finite V(G)] (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) (g : ι → E(G)) {u : V(G)}
    (hu : ∀ r ∈ R, ¬ (G.restrict (Set.range fun i => (g i).val)).Reachable u r) :
    ∃ f : ι → K, f ≠ 0 ∧
      (signedIncMatrix K o.tail o.head).submatrix g (fun i => (c i).val) *ᵥ f = 0 := by
  classical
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
  refine ⟨fun i => if H.Reachable u (c i).val then 1 else 0, fun h0 => ?_, ?_⟩
  · have hu1 := congrFun h0 (c.symm ⟨u, huR⟩)
    simp [H] at hu1
  · rw [submatrix_signedIncMatrix_mulVec K o.tail o.head g
      (c := fun i => (c i).val) (Subtype.val_injective.comp c.injective)]
    funext j
    have hj : H.Reachable (o.tail (g j)) (o.head (g j)) :=
      (o.isLink (g j)).reachable_restrict ⟨j, rfl⟩
    rw [Function.comp_apply, edgeDifferential_apply, hext, hext, Pi.zero_apply, sub_eq_zero]
    exact if_congr ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩ rfl rfl

/-- If the edges `g i` join every vertex to a vertex of `R`, the submatrix of the incidence matrix
on these edges and the vertices off `R` has trivial kernel: a kernel vector, extended by zero, is
constant on each component, and each component contains a vertex of `R`. -/
private theorem eq_zero_of_submatrix_signedIncMatrix_mulVec_eq_zero [NonAssocRing K]
    [Finite V(G)] (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) (g : ι → E(G))
    (h : ∀ v : V(G), ∃ r ∈ R, (G.restrict (Set.range fun i => (g i).val)).Reachable v r)
    {f : ι → K}
    (hf : (signedIncMatrix K o.tail o.head).submatrix g (fun i => (c i).val) *ᵥ f = 0) :
    f = 0 := by
  rw [submatrix_signedIncMatrix_mulVec K o.tail o.head g
    (c := fun i => (c i).val) (Subtype.val_injective.comp c.injective)] at hf
  let H := G.restrict (Set.range fun i => (g i).val)
  have hle : H ≤ G := restrict_le
  have hd : edgeDifferential (o.restrict hle).tail (o.restrict hle).head
      (Function.extend (fun i => (c i).val) f 0 ∘ Set.inclusion hle.vertexSet_mono) = 0 := by
    funext e
    obtain ⟨j, hj⟩ : e.val ∈ Set.range fun i => (g i).val :=
      ((G.edgeSet_restrict _).subset e.property).2
    have he : Set.inclusion hle.edgeSet_mono e = g j := Subtype.ext hj.symm
    have ht : Set.inclusion hle.vertexSet_mono ((o.restrict hle).tail e) = o.tail (g j) :=
      Subtype.ext (by simp [← he])
    have hh : Set.inclusion hle.vertexSet_mono ((o.restrict hle).head e) = o.head (g j) :=
      Subtype.ext (by simp [← he])
    simpa only [edgeDifferential_apply, Function.comp_apply, Pi.zero_apply, ht, hh] using
      congrFun hf j
  funext i
  obtain ⟨r, hr, hir⟩ := h (c i)
  rw [Pi.zero_apply, ← extend_apply_val c f i, ← extend_apply_of_mem c f hr]
  exact (edgeDifferential_eq_zero_iff (o.restrict hle) _).mp hd ⟨_, hir.left_mem⟩
    ⟨_, hir.right_mem⟩ hir

variable [DecidableEq ι]

/-- Over an integral domain, the minor of the incidence matrix on the vertices off `R` and the edges
`g i` is nonzero exactly when these edges form a forest rooted at `R`. -/
private theorem det_submatrix_signedIncMatrix_ne_zero_iff_of_isDomain [CommRing K] [IsDomain K]
    [Finite V(G)] (o : G.Orientation) (c : ι ≃ {v : V(G) // v ∉ R}) (g : ι → E(G)) :
    ((signedIncMatrix K o.tail o.head).submatrix g fun i => (c i).val).det ≠ 0 ↔
      G.IsRootedForest R (Set.range fun i => (g i).val) := by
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
  simp only [hsub, hg, true_and, and_true]
  constructor
  · intro h
    by_contra! hu
    obtain ⟨u, hu⟩ := hu
    exact h (exists_submatrix_signedIncMatrix_mulVec_eq_zero o c g hu)
  · rintro h ⟨f, hf, hM⟩
    exact hf (eq_zero_of_submatrix_signedIncMatrix_mulVec_eq_zero o c g h hM)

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
    (o : G.Orientation) (x : E(G) → K) :
    (reducedWeightedLapMatrix o.tail o.head x R).det =
      ∑ᶠ F ∈ {F | G.IsRootedForest R F}, ∏ᶠ (e : E(G)) (_ : e.val ∈ F), x e := by
  classical
  let := LinearOrder.lift' (Fintype.equivFin E(G)) (Fintype.equivFin E(G)).injective
  let c : Fin (Fintype.card {v : V(G) // v ∉ R}) ≃ {v : V(G) // v ∉ R} := (Fintype.equivFin _).symm
  rw [reducedWeightedLapMatrix_def, weightedLapMatrix_eq_mul, ← det_submatrix_equiv_self c,
    submatrix_submatrix, det_submatrix_mul_eq_sum]
  refine (sum_congr rfl fun T _ =>
    det_submatrix_mul_det_submatrix o x c T).trans ?_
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
  · exact (finprod_cond_eq_prod_of_cond_iff x fun _ =>
      Subtype.val_injective.mem_set_image.trans mem_coe).symm

/-- **The matrix-tree theorem for weighted multigraphs.** If `R` contains exactly one vertex of each
connected component of `G`, deleting the rows and columns of `R` from the weighted Laplacian leaves
a matrix whose determinant is the sum `∑_F ∏_{e ∈ F} x e` over the spanning forests `F` of `G`. -/
theorem Orientation.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest
    [Fintype {v : V(G) // v ∉ R}] (o : G.Orientation) (x : E(G) → K)
    (hR : G.IsComponentTransversal R) :
    (reducedWeightedLapMatrix o.tail o.head x R).det =
      ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ (e : E(G)) (_ : e.val ∈ F), x e := by
  simp_rw [o.det_reducedWeightedLapMatrix, isRootedForest_iff_isSpanningForest hR]

/-- **Independence of the deleted vertices.** If `R` and `R'` each contain exactly one vertex of
each connected component of `G`, the weighted Laplacians with the rows and columns of `R` and of
`R'` deleted have the same determinant. -/
theorem Orientation.det_reducedWeightedLapMatrix_eq_of_isComponentTransversal {R' : Set V(G)}
    [Fintype {v : V(G) // v ∉ R}] [Fintype {v : V(G) // v ∉ R'}] (o : G.Orientation) (x : E(G) → K)
    (hR : G.IsComponentTransversal R) (hR' : G.IsComponentTransversal R') :
    (reducedWeightedLapMatrix o.tail o.head x R).det =
      (reducedWeightedLapMatrix o.tail o.head x R').det := by
  rw [o.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest x hR,
    o.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest x hR']

/-- **The matrix-tree theorem for a connected multigraph.** Deleting the row and the column of any
vertex `r` from the weighted Laplacian of a connected multigraph leaves a matrix whose determinant
is the sum `∑_F ∏_{e ∈ F} x e` over the spanning forests `F`, which are the spanning trees since the
graph is connected. -/
theorem Orientation.det_reducedWeightedLapMatrix_singleton_eq_finsum_isSpanningForest
    (o : G.Orientation) (hG : G.Connected) (x : E(G) → K) (r : V(G))
    [Fintype {v : V(G) // v ∉ ({r} : Set V(G))}] :
    (reducedWeightedLapMatrix o.tail o.head x {r}).det =
      ∑ᶠ F ∈ {F | G.IsSpanningForest F}, ∏ᶠ (e : E(G)) (_ : e.val ∈ F), x e :=
  o.det_reducedWeightedLapMatrix_eq_finsum_isSpanningForest x
    (hG.isComponentTransversal_singleton r)

/-- **Principal minors of the weighted Laplacian of a connected multigraph.** Deleting the rows and
columns of a set `R` of `k` vertices leaves a matrix whose determinant is the sum
`∑_F ∏_{e ∈ F} x e` over the spanning `k`-forests `F` that separate the vertices of `R`. -/
theorem Orientation.det_reducedWeightedLapMatrix_eq_finsum_isSpanningKForest_and_eq_of_reachable
    [Fintype {v : V(G) // v ∉ R}] (o : G.Orientation) (hG : G.Connected) (x : E(G) → K) :
    (reducedWeightedLapMatrix o.tail o.head x R).det =
      ∑ᶠ F ∈ {F | G.IsSpanningKForest R.ncard F ∧
        ∀ r ∈ R, ∀ s ∈ R, (G.restrict F).Reachable r s → r = s},
          ∏ᶠ (e : E(G)) (_ : e.val ∈ F), x e := by
  simp_rw [o.det_reducedWeightedLapMatrix,
    hG.isRootedForest_iff_isSpanningKForest_and_eq_of_reachable]

/-- **Principal minors with inverse weights.** For nonzero weights, the product of all weights times
the principal minor off `R` of the Laplacian with the inverse weights is the sum
`∑_F ∏_{e ∉ F} x e` over the forests `F` rooted at `R`, the products running over the omitted
edges. -/
theorem Orientation.finprod_mul_det_reducedWeightedLapMatrix_inv {K : Type*} [Field K]
    [Fintype {v : V(G) // v ∉ R}] (o : G.Orientation) {x : β → K} (hx : ∀ e ∈ E(G), x e ≠ 0) :
    (∏ᶠ e ∈ E(G), x e) * (reducedWeightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) R).det =
      ∑ᶠ F ∈ {F | G.IsRootedForest R F}, ∏ᶠ e ∈ E(G) \ F, x e := by
  have hfin : {F | G.IsRootedForest R F}.Finite :=
    (Set.toFinite E(G)).finite_subsets.subset fun F hF => hF.subset_edgeSet
  rw [o.det_reducedWeightedLapMatrix, mul_finsum_mem' _ _ hfin]
  refine finsum_mem_congr rfl fun F hF => ?_
  have hFE : F ⊆ E(G) := hF.subset_edgeSet
  rw [finprod_subtype_mem_eq_finprod_mem hFE fun e => (x e)⁻¹,
    finprod_mem_mul_finprod_mem_inv hFE (Set.toFinite _) fun e he => hx e (hFE he)]

/-- **The two-vertex principal minor with inverse weights.** For nonzero weights on a connected
multigraph and two distinct vertices `v` and `w`, the product of all weights times the principal
minor off `v` and `w` of the Laplacian with the inverse weights is the sum `∑_F ∏_{e ∉ F} x e` over
the spanning two-forests `F` that separate `v` from `w`. -/
theorem Orientation.finprod_mul_det_reducedWeightedLapMatrix_inv_pair {K : Type*} [Field K]
    (o : G.Orientation) (hG : G.Connected) {x : β → K} (hx : ∀ e ∈ E(G), x e ≠ 0) {v w : V(G)}
    (hvw : v ≠ w) [Fintype {u : V(G) // u ∉ ({v, w} : Set V(G))}] :
    (∏ᶠ e ∈ E(G), x e) *
        (reducedWeightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) {v, w}).det =
      ∑ᶠ F ∈ {F | G.IsSpanningKForest 2 F ∧ ¬ (G.restrict F).Reachable v w},
        ∏ᶠ e ∈ E(G) \ F, x e := by
  have hset : {F | G.IsRootedForest ({v, w} : Set V(G)) F} =
      {F | G.IsSpanningKForest 2 F ∧ ¬ (G.restrict F).Reachable v w} := by
    ext F
    rw [Set.mem_ofPred_eq, hG.isRootedForest_iff_isSpanningKForest_and_eq_of_reachable,
      Set.ncard_pair hvw]
    refine and_congr_right fun _ => ⟨fun h hr => hvw (h v (by simp) w (by simp) hr), ?_⟩
    rintro h r (rfl | rfl) s (rfl | rfl) hr
    exacts [rfl, (h hr).elim, (h hr.symm).elim, rfl]
  rw [o.finprod_mul_det_reducedWeightedLapMatrix_inv hx, hset]

end MatrixTree

end Graph
