/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.IncidenceMatrix

import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Fundamental cycle matrices

A spanning forest gives an integral basis of the cycles by reading off the coefficients of
its complementary edges. A maximal minor of this basis matrix has determinant of absolute
value one when the unselected edges form a spanning forest, and zero otherwise. This is the
minor criterion for the dual matrix-tree theorem.

## References

* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 5
  (Cycles and Cuts), Lemmas 5.9 and 5.12.
* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010),
  §3.
-/

public section

open Graph Matrix Set

namespace EpsilonEridani

variable {α β : Type*} {G : Graph α β}

/-- The complements of two spanning forests have the same cardinality. -/
theorem ncard_sdiff_eq_of_isSpanningForest {F T : Set β}
    (hF : G.IsSpanningForest F) (hT : G.IsSpanningForest T) :
    (E(G) \ F).ncard = (E(G) \ T).ncard := by
  simpa only [cycleMatroid_ground] using
    (cycleMatroid_isBase_iff.mpr hF).compl_isBase_dual.ncard_eq_ncard_of_isBase
      (cycleMatroid_isBase_iff.mpr hT).compl_isBase_dual

/-- A forest with finite complement of the same size as a spanning forest's complement
is itself spanning. -/
theorem isSpanningForest_of_isForest_of_ncard_sdiff_eq {F T : Set β}
    (hF : (G.restrict F).IsForest) (hFE : F ⊆ E(G)) (hfin : (E(G) \ F).Finite)
    (hT : G.IsSpanningForest T) (hcard : (E(G) \ F).ncard = (E(G) \ T).ncard) :
    G.IsSpanningForest F := by
  obtain ⟨U, hU, hFU⟩ := exists_isSpanningForest_superset hFE hF
  have heq : E(G) \ U = E(G) \ F :=
    eq_of_subset_of_ncard_le (sdiff_subset_sdiff_right hFU)
      (hcard.trans (ncard_sdiff_eq_of_isSpanningForest hT hU)).le hfin
  have hUF : U = F := by
    simpa only [sdiff_sdiff_cancel_left hU.subset_edgeSet, sdiff_sdiff_cancel_left hFE]
      using congrArg (E(G) \ ·) heq
  exact hUF ▸ hU

private noncomputable def selectedEdges {ι : Type*} (f : ι ↪ E(G)) :
    ι ≃ (E(G) \ (E(G) \ range (Subtype.val ∘ f)) : Set β) :=
  have hf : range (Subtype.val ∘ f) ⊆ E(G) := range_subset_iff.mpr fun i => (f i).property
  (Equiv.ofInjective (Subtype.val ∘ f) (Subtype.val_injective.comp f.injective)).trans
    (Equiv.subtypeEquivRight fun _ => by rw [sdiff_sdiff_cancel_left hf])

@[simp]
private theorem selectedEdges_apply_val {ι : Type*} (f : ι ↪ E(G)) (i : ι) :
    (selectedEdges f i).val = (f i).val := by
  simp [selectedEdges, Equiv.subtypeEquivRight_apply]

variable [DecidableEq V(G)] [Fintype E(G)]

/-- Restriction to the edges outside a set is injective on cycles exactly when the set
contains no cycle. -/
theorem cycleChordCoordinates_injective_iff (R : Type*) [CommRing R] [Nontrivial R]
    (o : G.Orientation)
    (S : Set β) :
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
  have hc' : c d = 0 := hc d (fun hd => hd.2 (mem_singleton _))
  have hd := congrArg (fun x : cycleSpace R o => x.val d) heq
  simp [z, hc'] at hd

variable {T : Set β} (o : G.Orientation) (hT : G.IsSpanningForest T)

/-- The integral matrix whose rows are the fundamental cycles of a spanning forest,
indexed by their distinguished edges outside the forest. -/
noncomputable def fundamentalCycleMatrix : Matrix (E(G) \ T : Set β) E(G) ℤ :=
  of fun i e => (hT.cycleBasis ℤ o i).val e

/-- An entry of the fundamental cycle matrix is the corresponding edge coefficient. -/
@[simp]
theorem fundamentalCycleMatrix_apply (i : (E(G) \ T : Set β)) (e : E(G)) :
    fundamentalCycleMatrix o hT i e = (hT.cycleBasis ℤ o i).val e := (rfl)

private noncomputable def fromChords {ι : Type*} (r : ι ≃ (E(G) \ T : Set β)) :
    (ι → ℤ) ≃ₗ[ℤ] cycleSpace ℤ o :=
  (LinearEquiv.funCongrLeft ℤ ℤ r.symm).trans (hT.cycleBasis ℤ o).equivFun.symm

private noncomputable def chordCoordinateChange
    {ι : Type*} (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) :
    (ι → ℤ) →ₗ[ℤ] (ι → ℤ) :=
  (LinearEquiv.funCongrLeft ℤ ℤ (selectedEdges f)).toLinearMap ∘ₗ
    cycleChordCoordinates ℤ o (E(G) \ range (Subtype.val ∘ f)) ∘ₗ
    (fromChords o hT r).toLinearMap

private theorem chordCoordinateChange_apply
    {ι : Type*} (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) (x : ι → ℤ) (i : ι) :
    chordCoordinateChange o hT r f x i = (fromChords o hT r x).val (f i) := by
  simp [chordCoordinateChange, LinearEquiv.funCongrLeft_apply]

private theorem det_submatrix_eq_det_chordCoordinates
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) :
    ((fundamentalCycleMatrix o hT).submatrix r f).det =
      (LinearMap.toMatrix' (chordCoordinateChange o hT r f)).det := by
  classical
  rw [← det_transpose]
  congr 1
  ext i j
  have hs : LinearEquiv.funCongrLeft ℤ ℤ r.symm (Pi.single j 1) = Pi.single (r j) 1 := by
    ext k
    simp [LinearEquiv.funCongrLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
  rw [transpose_apply, submatrix_apply, fundamentalCycleMatrix_apply, LinearMap.toMatrix'_apply]
  simp [chordCoordinateChange_apply, fromChords, LinearEquiv.trans_apply, hs]

private theorem isSpanningForest_of_det_submatrix_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G))
    (hdet : ((fundamentalCycleMatrix o hT).submatrix r f).det ≠ 0) :
    G.IsSpanningForest (E(G) \ range (Subtype.val ∘ f)) := by
  classical
  let S := E(G) \ range (Subtype.val ∘ f)
  have hinj : Function.Injective (chordCoordinateChange o hT r f) := by
    rw [det_submatrix_eq_det_chordCoordinates] at hdet
    intro x y heq
    rw [← LinearMap.mulVecLin_toMatrix' (chordCoordinateChange o hT r f)] at heq
    exact mulVec_injective_of_det_ne_zero hdet heq
  have hc : Function.Injective (cycleChordCoordinates ℤ o S) := by
    intro x y heq
    apply (fromChords o hT r).symm.injective
    apply hinj
    dsimp only [S] at heq
    simp [chordCoordinateChange, heq]
  have hcard : (E(G) \ S).ncard = (E(G) \ T).ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr ((selectedEdges f).symm.trans r)
  exact isSpanningForest_of_isForest_of_ncard_sdiff_eq
    ((cycleChordCoordinates_injective_iff ℤ o S).mp hc)
    sdiff_subset ((toFinite E(G)).sdiff) hT hcard

/-- A square selection of columns from all rows has unit determinant precisely when the
omitted edges form a spanning forest. -/
theorem isUnit_det_submatrix_fundamentalCycleMatrix_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) :
    IsUnit ((fundamentalCycleMatrix o hT).submatrix r f).det ↔
      G.IsSpanningForest (E(G) \ range (Subtype.val ∘ f)) := by
  classical
  refine ⟨fun h => isSpanningForest_of_det_submatrix_ne_zero o hT r f h.ne_zero, fun hS => ?_⟩
  rw [det_submatrix_eq_det_chordCoordinates]
  -- The minor represents a change between integral cycle coordinates.
  let changeBasis :=
    ((fromChords o hT r).trans (hS.cycleEquiv ℤ o)).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (selectedEdges f))
  have hchange : changeBasis.toLinearMap = chordCoordinateChange o hT r f := by
    ext x i
    simp [changeBasis, chordCoordinateChange]
  apply isUnit_det_of_left_inverse (B := LinearMap.toMatrix' changeBasis.symm.toLinearMap)
  rw [← hchange, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]

/-- A square selection of columns from all rows has zero determinant precisely when the
omitted edges fail to form a spanning forest. -/
theorem det_submatrix_fundamentalCycleMatrix_eq_zero_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) :
    ((fundamentalCycleMatrix o hT).submatrix r f).det = 0 ↔
      ¬ G.IsSpanningForest (E(G) \ range (Subtype.val ∘ f)) :=
  ⟨fun hd hS => ((isUnit_det_submatrix_fundamentalCycleMatrix_iff o hT r f).mpr hS).ne_zero hd,
    fun hS => not_ne_iff.mp fun hd => hS (isSpanningForest_of_det_submatrix_ne_zero o hT r f hd)⟩

end EpsilonEridani
