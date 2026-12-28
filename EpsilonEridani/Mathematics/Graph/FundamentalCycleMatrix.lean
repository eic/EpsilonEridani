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
its complementary edges. On an edge of the forest, the coefficients of the basis cycles are
given by the cut that separates the two ends of that edge in the forest. A maximal minor of
this basis matrix has determinant of absolute value one when the unselected edges form a
spanning forest, and zero otherwise. This is the minor criterion for the dual matrix-tree
theorem. Over every commutative ring, the rows of the matrix are the fundamental cycles of that ring
and span the cycle space.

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

variable {T : Set β} (o : G.Orientation) (hT : G.IsSpanningForest T)

/-- The integral matrix whose rows are the fundamental cycles of a spanning forest,
indexed by their distinguished edges outside the forest. -/
noncomputable def fundamentalCycleMatrix : Matrix (E(G) \ T : Set β) E(G) ℤ :=
  of fun i e => (hT.cycleBasis ℤ o i).val e

/-- An entry of the fundamental cycle matrix is the corresponding edge coefficient. -/
@[simp]
theorem fundamentalCycleMatrix_apply (i : (E(G) \ T : Set β)) (e : E(G)) :
    fundamentalCycleMatrix o hT i e = (hT.cycleBasis ℤ o i).val e := (rfl)

/-- On the edges outside the forest, the fundamental cycle matrix is the identity: the cycle of `i`
runs once through `i` and through no other edge outside the forest. -/
theorem fundamentalCycleMatrix_apply_of_notMem [DecidableEq β] {e : E(G)} (he : e.val ∉ T)
    (i : (E(G) \ T : Set β)) :
    fundamentalCycleMatrix o hT i e = if i.val = e.val then 1 else 0 := by
  rw [fundamentalCycleMatrix_apply, hT.cycleBasis_apply_chord ℤ o i e he]
  simp [Pi.single_apply, Subtype.ext_iff, eq_comm]

/-- The rows of the fundamental cycle matrix are linearly independent over every ring. -/
theorem linearIndependent_row_map_fundamentalCycleMatrix {R : Type*} [Ring R] :
    LinearIndependent R ((fundamentalCycleMatrix o hT).map (Int.castRingHom R)).row := by
  classical
  -- Restricting the columns to the edges outside the forest leaves the identity matrix.
  refine .of_comp (LinearMap.funLeft R R (inclusion (sdiff_subset (s := E(G)) (t := T)))) ?_
  convert Pi.linearIndependent_single_one (E(G) \ T : Set β) R using 1
  ext i j
  have hj : (inclusion sdiff_subset j : E(G)).val ∉ T := j.property.2
  simp [-fundamentalCycleMatrix_apply, LinearMap.funLeft_apply,
    fundamentalCycleMatrix_apply_of_notMem o hT hj, Pi.single_apply, Subtype.ext_iff, eq_comm]

/-- Over every commutative ring, the rows of the fundamental cycle matrix are the fundamental cycles
of that ring. -/
theorem intCast_fundamentalCycleMatrix_apply {R : Type*} [CommRing R] (i : (E(G) \ T : Set β))
    (e : E(G)) : (fundamentalCycleMatrix o hT i e : R) = (hT.cycleBasis R o i).val e := by
  classical
  have hi : (fun e => (fundamentalCycleMatrix o hT i e : R)) ∈ cycleSpace R o := by
    rw [mem_cycleSpace_iff_forall_vertex]
    intro v
    have h := (mem_cycleSpace_iff_forall_vertex ℤ o _).mp (hT.cycleBasis ℤ o i).property v
    simpa only [fundamentalCycleMatrix_apply, Int.cast_sum] using congrArg (Int.cast (R := R)) h
  -- Both cycles have the same coefficients outside the forest.
  have h : (⟨_, hi⟩ : cycleSpace R o) = hT.cycleBasis R o i :=
    (hT.cycleChordCoordinates_bijective R o).injective <| funext fun j => by
      rw [cycleChordCoordinates_apply, cycleChordCoordinates_apply,
        hT.cycleBasis_apply_chord R o i _ j.property.2]
      simp only [fundamentalCycleMatrix_apply_of_notMem o hT (e := ⟨j.val, _⟩) j.property.2]
      simp [Pi.single_apply, Subtype.ext_iff, eq_comm]
  exact congrFun (congrArg Subtype.val h) e

/-- **The row space of the fundamental cycle matrix is the cycle space.** Over every commutative
ring, the cycles are the combinations of the rows. -/
theorem range_mulVecLin_transpose_map_fundamentalCycleMatrix (R : Type*) [CommRing R]
    [Fintype (E(G) \ T : Set β)] :
    LinearMap.range ((fundamentalCycleMatrix o hT).map (Int.castRingHom R))ᵀ.mulVecLin =
      cycleSpace R o := by
  have h : ((fundamentalCycleMatrix o hT).map (Int.castRingHom R)).row =
      (cycleSpace R o).subtype ∘ hT.cycleBasis R o := by
    ext i e
    simp [-fundamentalCycleMatrix_apply, intCast_fundamentalCycleMatrix_apply]
  rw [range_mulVecLin, col_transpose, h, range_comp, Submodule.span_image,
    (hT.cycleBasis R o).span_eq, Submodule.map_top, Submodule.range_subtype]

/-- **Fundamental cycles and fundamental cuts.** For an edge `e` of the forest and an edge `i`
outside it, the coefficient of `e` in the fundamental cycle of `i` is minus the sign with which `i`
crosses the cut that separates the two ends of `e` in the forest. -/
theorem fundamentalCycleMatrix_apply_of_mem {e : E(G)} (he : e.val ∈ T)
    (i : (E(G) \ T : Set β)) :
    fundamentalCycleMatrix o hT i e = -edgeDifferential o.tail o.head (o.tailSide ℤ T e)
      (Set.inclusion sdiff_subset i) := by
  classical
  have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
  have hb : (G.restrict T).IsBridge e.val := hT.isForest.isBridge (by simp [he])
  have h := (mem_cycleSpace_iff_forall_mem_exactCochains_dotProduct_eq_zero ℤ o _).mp
    (hT.cycleBasis ℤ o i).property _
    ((mem_exactCochains_iff ℤ o.tail o.head _).mpr ⟨o.tailSide ℤ T e, rfl⟩)
  simp only [dotProduct, ← smul_eq_mul] at h
  have hi (j : (E(G) \ T : Set β)) : (hT.cycleBasis ℤ o i).val (Set.inclusion sdiff_subset j) =
      (Pi.single i 1 : (E(G) \ T : Set β) → ℤ) j := by
    rw [← hT.cycleChordCoordinates_cycleBasis ℤ o i]
    exact (cycleChordCoordinates_apply ..).symm
  rw [sum_edgeDifferential_tailSide_smul o ℤ hb] at h
  simp only [hi, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [fundamentalCycleMatrix_apply]
  exact eq_neg_of_add_eq_zero_left h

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
