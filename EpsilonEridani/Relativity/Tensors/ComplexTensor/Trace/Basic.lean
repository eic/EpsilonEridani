/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import Physlib.Relativity.LorentzGroup.Basic

/-!
# Trace projections for the complexified Minkowski metric

The metric lies in the trace sector, and its trace and traceless projections commute with the
Lorentz action on two contravariant indices in any spacetime dimension.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

/-- The trace projection fixes the complexified Minkowski matrix in any spacetime dimension. -/
@[simp]
theorem tracePart_minkowskiMatrix_map {d : ℕ} :
    tracePart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      minkowskiMatrix.map ofRealHom :=
  tracePart_self (by
      have hdet : ofRealHom (minkowskiMatrix (d := d)).det =
          ((minkowskiMatrix (d := d)).map ofRealHom).det := RingHom.map_det _ _
      rw [← hdet, minkowskiMatrix.det_eq_neg_one_pow_d, map_pow, map_neg, map_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.one_add, Nat.cast_ne_zero]
      exact Nat.succ_ne_zero d)

/-- The trace projection is invariant under the Lorentz action on two contravariant indices. -/
@[simp]
theorem tracePart_minkowskiMatrix_toComplex_mul_mul_transpose {d : ℕ} (s : LorentzGroup d)
    (X : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℂ) :
    tracePart (minkowskiMatrix.map ofRealHom)
      (LorentzGroup.toComplex s * X * (LorentzGroup.toComplex s)ᵀ) =
        tracePart (minkowskiMatrix.map ofRealHom) X := by
  simpa only [transpose_transpose] using
    tracePart_transpose_mul_mul
      (Λ := (LorentzGroup.toComplex s)ᵀ)
      (by simpa only [transpose_transpose] using
        LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose s) X

/-- The complexified Minkowski matrix has zero traceless part in any spacetime dimension. -/
@[simp]
theorem tracelessPart_minkowskiMatrix_map {d : ℕ} :
    tracelessPart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      0 := by
  simpa only [tracePart_minkowskiMatrix_map] using
    tracelessPart_tracePart (g := (minkowskiMatrix (d := d)).map ofRealHom)
      (minkowskiMatrix.map ofRealHom)

/-- The traceless projection commutes with the Lorentz action on two contravariant indices. -/
@[simp]
theorem tracelessPart_minkowskiMatrix_toComplex_mul_mul_transpose {d : ℕ} (s : LorentzGroup d)
    (X : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℂ) :
    tracelessPart (minkowskiMatrix.map ofRealHom)
      (LorentzGroup.toComplex s * X * (LorentzGroup.toComplex s)ᵀ) =
        LorentzGroup.toComplex s * tracelessPart (minkowskiMatrix.map ofRealHom) X *
          (LorentzGroup.toComplex s)ᵀ := by
  simpa only [transpose_transpose] using
    tracelessPart_equivariant
      (Λ := (LorentzGroup.toComplex s)ᵀ)
      (by simpa only [transpose_transpose] using
        LorentzGroup.toComplex_mul_minkowskiMatrix_mul_transpose s) X

end EpsilonEridani
