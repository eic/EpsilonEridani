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

* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 2.
* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010),
  §3.
-/

public section

open Graph Matrix Set

namespace EpsilonEridani

variable {α β : Type*} {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)]

/-- Restriction to the edges outside a set is injective on cycles exactly when the set
contains no cycle. -/
theorem cycleChordCoordinates_injective_iff (R : Type*) [CommRing R] [Nontrivial R]
    (o : G.Orientation) (S : Set β) :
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
    rw [cycleSpace_def, LinearMap.mem_ker, map_sub,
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

omit [DecidableEq V(G)] [Fintype E(G)] in
/-- The complements of two spanning forests have the same cardinality. -/
theorem ncard_sdiff_eq_of_isSpanningForest [Finite E(G)] {U : Set β}
    (hT : G.IsSpanningForest T) (hU : G.IsSpanningForest U) :
    (E(G) \ T).ncard = (E(G) \ U).ncard := by
  classical
  let : Fintype E(G) := Fintype.ofFinite _
  let o := Orientation.ofEdgeEnds G
  simpa only [Nat.card_coe_set_eq] using
    (Module.finrank_eq_nat_card_basis (hT.cycleBasis ℤ o)).symm.trans
      (Module.finrank_eq_nat_card_basis (hU.cycleBasis ℤ o))

private theorem transpose_submatrix_fundamentalCycleMatrix_eq_toMatrix'
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι ≃ (E(G) \ T : Set β)) (f : ι → E(G)) :
    ((fundamentalCycleMatrix o hT).submatrix r f).transpose =
      LinearMap.toMatrix' (LinearMap.funLeft ℤ ℤ f ∘ₗ (cycleSpace ℤ o).subtype ∘ₗ
        (hT.cycleBasis ℤ o).equivFun.symm.toLinearMap ∘ₗ
          (LinearEquiv.funCongrLeft ℤ ℤ r.symm).toLinearMap) := by
  classical
  ext i j
  rw [transpose_apply, submatrix_apply, fundamentalCycleMatrix_apply, LinearMap.toMatrix'_apply]
  have hs : LinearEquiv.funCongrLeft ℤ ℤ r.symm (Pi.single j 1) = Pi.single (r j) 1 := by
    ext k
    simp [LinearEquiv.funCongrLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
  simp [hs]

/-- A square selection of columns from all rows of the fundamental cycle matrix has determinant
of absolute value one if the omitted edges form a spanning forest, and zero otherwise. -/
theorem det_submatrix_fundamentalCycleMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) :
    let d := ((fundamentalCycleMatrix o hT).submatrix r f).det
    let S := E(G) \ range (Subtype.val ∘ f)
    (G.IsSpanningForest S → IsUnit d) ∧ (¬ G.IsSpanningForest S → d = 0) := by
  classical
  dsimp only
  let S := E(G) \ range (Subtype.val ∘ f)
  have hsub : range (Subtype.val ∘ f) ⊆ E(G) := by
    rintro _ ⟨i, rfl⟩
    exact (f i).property
  have hcompl : E(G) \ S = range (Subtype.val ∘ f) := sdiff_sdiff_cancel_left hsub
  let selectedEdges : ι ≃ (E(G) \ S : Set β) :=
    (Equiv.ofInjective (Subtype.val ∘ f) (Subtype.val_injective.comp f.injective)).trans
      (Equiv.subtypeEquivRight fun e => by rw [hcompl])
  let fromChords := (LinearEquiv.funCongrLeft ℤ ℤ r.symm).trans (hT.cycleBasis ℤ o).equivFun.symm
  let coordinates := (LinearEquiv.funCongrLeft ℤ ℤ selectedEdges).toLinearMap ∘ₗ
    cycleChordCoordinates ℤ o S ∘ₗ fromChords.toLinearMap
  have hd : ((fundamentalCycleMatrix o hT).submatrix r f).transpose =
      LinearMap.toMatrix' coordinates := by
    rw [transpose_submatrix_fundamentalCycleMatrix_eq_toMatrix']
    congr 1
    apply LinearMap.ext
    intro x
    funext i
    simp [coordinates, selectedEdges, fromChords]
  rw [← det_transpose, hd]
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  -- For a spanning forest the minor is a change between integral cycle coordinates.
  · let changeBasis :=
      (fromChords.trans (hS.cycleEquiv ℤ o)).trans (LinearEquiv.funCongrLeft ℤ ℤ selectedEdges)
    have hchange : changeBasis.toLinearMap = coordinates := by
      apply LinearMap.ext
      intro x
      funext i
      simp [changeBasis, coordinates]
    apply isUnit_det_of_left_inverse (B := LinearMap.toMatrix' changeBasis.symm.toLinearMap)
    rw [← hchange, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  -- A nonzero minor detects every cycle, so its complementary edges contain no cycle.
  · by_contra hdet
    have hinj : Function.Injective coordinates := by
      have hinj := mulVec_injective_of_det_ne_zero hdet
      intro x y heq
      rw [← LinearMap.mulVecLin_toMatrix' coordinates] at heq
      exact hinj heq
    have hc : Function.Injective (cycleChordCoordinates ℤ o S) := by
      intro x y heq
      apply fromChords.symm.injective
      apply hinj
      simp [coordinates, heq]
    have hforest := (cycleChordCoordinates_injective_iff ℤ o S).mp hc
    obtain ⟨U, hU, hSU⟩ := exists_isSpanningForest_superset (sdiff_subset (s := E(G))) hforest
    have hcard : (E(G) \ S).ncard = (E(G) \ U).ncard := by
      rw [hcompl, ncard_range_of_injective (Subtype.val_injective.comp f.injective),
        Nat.card_congr r, Nat.card_coe_set_eq, ncard_sdiff_eq_of_isSpanningForest hT hU]
    have hEq := eq_of_subset_of_ncard_le (sdiff_subset_sdiff_right hSU) hcard.le
      ((toFinite E(G)).sdiff (t := S))
    have hSU' : S = U := by
      simpa only [sdiff_sdiff_cancel_left (sdiff_subset (s := E(G))),
        sdiff_sdiff_cancel_left hU.subset_edgeSet] using congrArg (E(G) \ ·) hEq.symm
    have hspan : G.IsSpanningForest S := by rwa [hSU']
    exact hS hspan

end EpsilonEridani
