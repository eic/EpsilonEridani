/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Compactness and determinants of the special orthogonal group

The special orthogonal group of a finite-dimensional real inner product space is compact.
Its elements correspond to linear isometries of determinant one. The determinant of any linear
isometry squares to one (`LinearIsometryEquiv.det_mul_self_eq_one`), so a sign picked up twice
under an isometry, as by a pseudoscalar or pseudovector, cancels.
-/

public section

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The special orthogonal group of a finite-dimensional real inner product space is compact. -/
instance compactSpace_specialOrthogonalGroup [FiniteDimensional ℝ E] :
    CompactSpace (TauCeti.specialOrthogonalGroup E) :=
  isCompact_iff_compactSpace.mp
    (TauCeti.isClosed_specialOrthogonalGroup (V := E)).isCompact

/-- The linear isometry corresponding to a special orthogonal transformation has determinant
one. -/
@[simp]
theorem det_linearIsometryEquiv_specialOrthogonalGroup_eq_one [CompleteSpace E]
    (a : TauCeti.specialOrthogonalGroup E) :
    LinearMap.det (Unitary.linearIsometryEquiv a.val).toLinearEquiv.toLinearMap = 1 := by
  rw [← LinearEquiv.coe_det, ← Unitary.det_coe_symm_linearIsometryEquiv,
    MulEquiv.symm_apply_apply]
  exact TauCeti.mem_specialOrthogonalGroup_iff.mp a.property

end EpsilonEridani

namespace LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The determinant of a linear isometry squares to one. -/
@[simp]
theorem det_mul_self_eq_one (R : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) * LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) =
      1 :=
  mul_self_eq_one_iff.2 R.det_eq_one_or_neg_one

end LinearIsometryEquiv
