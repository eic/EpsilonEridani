/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import TauCeti.Order.Hom.PowersetCard

/-!
# Loop determinant of the first Symanzik polynomial

The loop matrix is the weighted Gram matrix of an integral cycle matrix. For the fundamental
cycles of a spanning forest, its determinant evaluates the first Symanzik polynomial, independently
of the orientation and the choice of spanning forest. The determinant is invariant under unimodular
changes of cycle basis. This is the dual matrix-tree identity used when integrating over loop
momenta in the Schwinger representation. At positive edge weights the loop matrix of linearly
independent cycles, in particular of the fundamental cycles of a spanning forest, is positive
definite, so the Gaussian integral over the loop momenta converges.

## References

* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 5
  (Cycles and Cuts), Exercise 3, for cycle Gram determinants and cotrees.
* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010), §3.
-/

public section

open Finset Graph Matrix MvPolynomial Set

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommRing R] {G : Graph α β} [Fintype E(G)]

variable {ι : Type*}

/-- The weighted Gram matrix of an integral cycle matrix, with one weight per edge. -/
noncomputable def loopMatrix (C : Matrix ι E(G) ℤ) (x : E(G) → R) : Matrix ι ι R :=
  letI := Classical.decEq E(G)
  let A := C.map (Int.castRingHom R)
  A * Matrix.diagonal x * Aᵀ

/-- The loop matrix factors through the diagonal matrix of edge weights. -/
theorem loopMatrix_def [DecidableEq E(G)] (C : Matrix ι E(G) ℤ) (x : E(G) → R) :
    loopMatrix C x = C.map (Int.castRingHom R) * Matrix.diagonal x *
      (C.map (Int.castRingHom R))ᵀ := by
  unfold loopMatrix
  rw [Subsingleton.elim (Classical.decEq E(G)) ‹DecidableEq E(G)›]

/-- Each loop-matrix entry is the sum of the products of the two cycle coefficients
weighted by the corresponding edge parameters. -/
@[simp]
theorem loopMatrix_apply (C : Matrix ι E(G) ℤ) (x : E(G) → R) (i j : ι) :
    loopMatrix C x i j = ∑ e, (C i e : R) * x e * (C j e : R) := by
  classical
  rw [loopMatrix_def, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

/-- A ring homomorphism sends the loop matrix to the loop matrix of the mapped weights. -/
@[simp]
theorem map_loopMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (C : Matrix ι E(G) ℤ) (x : E(G) → R) :
    (loopMatrix C x).map f = loopMatrix C (f ∘ x) := by
  ext i j
  simp only [Matrix.map_apply, loopMatrix_apply, map_sum, map_mul, map_intCast, Function.comp_apply]

/-- The loop matrix is symmetric over any commutative coefficient ring. -/
theorem isSymm_loopMatrix (C : Matrix ι E(G) ℤ) (x : E(G) → R) :
    (loopMatrix C x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [loopMatrix_apply]
  exact sum_congr rfl fun e _ => by ac_rfl

/-- Left multiplication of the cycle matrix transforms the loop matrix by congruence. -/
theorem loopMatrix_mul {κ : Type*} [Fintype ι] (U : Matrix κ ι ℤ)
    (C : Matrix ι E(G) ℤ) (x : E(G) → R) :
    loopMatrix (U * C) x = U.map (Int.castRingHom R) * loopMatrix C x *
      (U.map (Int.castRingHom R))ᵀ := by
  classical
  simp only [loopMatrix_def, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]

/-- A unimodular change of the integral cycle basis preserves the loop determinant. -/
theorem det_loopMatrix_mul_of_isUnit [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ)
    (C : Matrix ι E(G) ℤ) (x : E(G) → R) (hU : IsUnit U.det) :
    (loopMatrix (U * C) x).det = (loopMatrix C x).det := by
  have hcast : (U.map (Int.castRingHom R)).det = (U.det : R) :=
    ((Int.castRingHom R).map_det U).symm
  simp only [loopMatrix_mul, det_mul, det_transpose, hcast]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]

/-- At positive edge weights, the loop matrix of linearly independent cycles is positive
definite. -/
theorem posDef_loopMatrix {C : Matrix ι E(G) ℤ}
    (hC : LinearIndependent ℝ (C.map (Int.castRingHom ℝ)).row) {x : E(G) → ℝ}
    (hx : ∀ e, 0 < x e) : (loopMatrix C x).PosDef := by
  classical
  have := hC.finite
  have := Fintype.ofFinite ι
  rw [loopMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.diagonal hx).mul_mul_conjTranspose_same (vecMul_injective_iff.mpr hC)

variable [DecidableEq V(G)] {T : Set β} (o : G.Orientation) (hT : G.IsSpanningForest T)

/-- At positive edge weights, the loop matrix of the fundamental cycles of a spanning forest is
positive definite. -/
theorem posDef_loopMatrix_fundamentalCycleMatrix {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    (loopMatrix (fundamentalCycleMatrix o hT) x).PosDef :=
  posDef_loopMatrix (linearIndependent_row_map_fundamentalCycleMatrix o hT) hx

open Classical in
private theorem loopMatrix_minor_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι ≃ (E(G) \ T : Set β)) (f : ι ↪ E(G)) (x : E(G) → R) :
    (((fundamentalCycleMatrix o hT).map (Int.castRingHom R) * Matrix.diagonal x).submatrix
      r f).det * (((fundamentalCycleMatrix o hT).map (Int.castRingHom R))ᵀ.submatrix f r).det =
      if G.IsSpanningForest (E(G) \ Set.range (Subtype.val ∘ f))
      then ∏ i, x (f i) else 0 := by
  classical
  set C := (fundamentalCycleMatrix o hT).map (Int.castRingHom R) with hC
  have hw : (C * Matrix.diagonal x).submatrix r f = C.submatrix r f * Matrix.diagonal (x ∘ f) := by
    ext i j
    simp [mul_diagonal]
  have hcast : (C.submatrix r f).det =
      ↑(((fundamentalCycleMatrix o hT).submatrix r f).det) := by
    rw [hC]
    exact ((Int.castRingHom R).map_det ((fundamentalCycleMatrix o hT).submatrix r f)).symm
  rw [hw, det_mul, det_diagonal, ← transpose_submatrix, det_transpose, hcast]
  split_ifs with h
  · rcases Int.isUnit_iff.mp ((isUnit_det_submatrix_fundamentalCycleMatrix_iff o hT r f).mpr h)
      with hs | hs <;> simp [hs]
  · simp [(det_submatrix_fundamentalCycleMatrix_eq_zero_iff o hT r f).mpr h]

omit [DecidableEq V(G)] in
open Classical in
private theorem sum_spanningForest_complement
    (k : ℕ) (hk : ∀ F, G.IsSpanningForest F → (E(G) \ F).ncard = k) (x : β → R) :
    (∑ A : powersetCard E(G) k,
      if G.IsSpanningForest (E(G) \ ((A.val.image Subtype.val : Finset β) : Set β))
      then ∏ e ∈ A.val, x e.val else 0) = MvPolynomial.eval x (symanzikU R G) := by
  classical
  rw [symanzikU_eq_sum_prod, map_sum, ← sum_filter]
  have hsub (D : Finset E(G)) : (↑(D.image Subtype.val) : Set β) ⊆ E(G) := by
    rw [coe_image]
    exact Set.image_subset_iff.mpr fun e _ => e.property
  refine sum_bij
    (fun A _ => E(G) \ ((A.val.image Subtype.val : Finset β) : Set β))
    (fun A ha => by simpa using (mem_filter.mp ha).2) ?_ ?_ ?_
  · intro A _ B _ heq
    have himage := congrArg (E(G) \ ·) heq
    rw [sdiff_sdiff_cancel_left (hsub A.val), sdiff_sdiff_cancel_left (hsub B.val)] at himage
    exact Subtype.ext (image_injective Subtype.val_injective (Finset.coe_injective himage))
  · intro F hF
    have hf : G.IsSpanningForest F := by simpa using hF
    let D : Finset E(G) := univ.filter fun e => e.val ∉ F
    have himage : (↑(D.image Subtype.val) : Set β) = E(G) \ F := by
      ext e
      simp only [D, Finset.mem_coe, Finset.mem_image, mem_filter, Set.mem_sdiff]
      exact ⟨fun ⟨d, hd, he⟩ => he ▸ ⟨d.property, hd.2⟩,
        fun ⟨he, hn⟩ => ⟨⟨e, he⟩, ⟨mem_univ _, hn⟩, rfl⟩⟩
    have hD : D.card = k := by
      rw [← card_image_of_injective D Subtype.val_injective, ← Set.ncard_coe_finset,
        himage, hk F hf]
    refine ⟨⟨D, hD⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [himage, sdiff_sdiff_cancel_left hf.subset_edgeSet] using hf
    · exact (congrArg (E(G) \ ·) himage).trans (sdiff_sdiff_cancel_left hf.subset_edgeSet)
  · intro A _
    simp only [map_prod, eval_X, sdiff_sdiff_cancel_left (hsub A.val)]
    rw [← Finset.prod_image (f := x) (g := Subtype.val) Subtype.val_injective.injOn]
    congr 1
    apply Finset.coe_injective
    rw [Finite.coe_toFinset]

-- This proof adapts TauCeti’s `SimpleGraph.det_submatrix_eq_sum_rootedForests`
-- (`TauCeti/Combinatorics/SimpleGraph/LapMatrix/MatrixTree.lean`), using the Cauchy–Binet minor
-- expansion `Matrix.det_submatrix_mul_eq_sum` and reindexing the surviving terms by forests.

/-- **Dual matrix-tree theorem.** The determinant of the loop matrix of the fundamental cycle
basis of any spanning forest and orientation is the first Symanzik polynomial evaluated at the
edge weights. -/
theorem det_loopMatrix_eq_eval_symanzikU
    [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] (x : β → R) :
    (loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)).det =
      MvPolynomial.eval x (symanzikU R G) := by
  classical
  let : LinearOrder E(G) := (Fintype.equivFin E(G)).linearOrder
  let k := Fintype.card (E(G) \ T : Set β)
  let r : Fin k ≃ (E(G) \ T : Set β) := (Fintype.equivFin _).symm
  have hk (F : Set β) (hF : G.IsSpanningForest F) : (E(G) \ F).ncard = k := by
    simpa only [k, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      ncard_sdiff_eq_of_isSpanningForest hF hT
  rw [← det_submatrix_equiv_self r, loopMatrix_def, det_submatrix_mul_eq_sum,
    ← sum_spanningForest_complement k hk x]
  refine sum_congr rfl fun A _ => ?_
  let f := (powersetCard.ofFinEmbEquiv.symm A).toEmbedding
  have hf : Set.range (Subtype.val ∘ f) = (↑(A.val.image Subtype.val) : Set β) := by
    rw [range_comp, coe_image]
    congr 1
    exact Set.ext (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem A)
  trans if G.IsSpanningForest (E(G) \ Set.range (Subtype.val ∘ f))
    then ∏ i, x (f i).val else 0
  · have hcoe : (f : Fin k → E(G)) = powersetCard.ofFinEmbEquiv.symm A := by
      simp only [f, RelEmbedding.coe_toEmbedding]
    rw [← hcoe, loopMatrix_minor_term o hT r f (x ∘ Subtype.val)]
    simp only [Function.comp_apply]
  rw [hf]
  split_ifs
  · exact powersetCard.prod_comp_ofFinEmbEquiv_symm A (x ∘ Subtype.val)
  · rfl

/-- At weights where the first Symanzik polynomial is nonzero, its value times an entry
of the inverse loop matrix equals the evaluation of the corresponding polynomial adjugate
entry. This specializes TauCeti's `Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map`. -/
theorem eval_symanzikU_mul_inv_loopMatrix {K : Type*} [Field K]
    [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)]
    {x : β → K} (hU : eval x (symanzikU K G) ≠ 0) (i j : (E(G) \ T : Set β)) :
    eval x (symanzikU K G) *
        (loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j =
      eval x ((loopMatrix (fundamentalCycleMatrix o hT)
        (fun e => X e.val : E(G) → MvPolynomial β K)).adjugate i j) := by
  let A := loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)
  have hdet : A.det = eval x (symanzikU K G) := det_loopMatrix_eq_eval_symanzikU o hT x
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A (hdet.trans_ne hU)
  have hg : (g : Matrix _ _ K) = A := Matrix.GeneralLinearGroup.val_mkOfDetNeZero ..
  have heval : (g : Matrix _ _ K) = (loopMatrix (fundamentalCycleMatrix o hT)
      (fun e => X e.val : E(G) → MvPolynomial β K)).map (eval x) := by
    simp only [map_loopMatrix, Function.comp_def, eval_X, hg, A]
  have h := congrFun₂ (Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map
    (eval x) heval) i j
  simpa only [Matrix.GeneralLinearGroup.coe_inv, hg, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, hdet, A] using h

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
