/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.NormalizedBasis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Normalized magnetic basis

The weight vectors of the standard complex angular momentum representation are rescaled
to unit length using the squared norms of the contravariant form.
-/

public section

open PhyslibAlpha.Sl2

namespace EpsilonEridani

/-- The normalized magnetic basis of the complex highest-weight-`n` representation.
Its vectors use the normalization of `PhyslibAlpha.Sl2.normVec`, with squared norms
given by `PhyslibAlpha.Sl2.normSq`. -/
noncomputable def magneticBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℂ (StandardSl2Module ℂ n) :=
  (Pi.basisFun ℂ _).isUnitSMul (w := fun a ↦ ((Real.sqrt (normSq n a) : ℝ) : ℂ)⁻¹)
    fun a ↦ isUnit_iff_ne_zero.mpr <| inv_ne_zero <| Complex.ofReal_ne_zero.mpr <|
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ a.isLt))

/-- A magnetic basis vector is the standard weight vector divided by its norm. -/
theorem magneticBasis_apply (n : ℕ) (a : Fin (n + 1)) :
    magneticBasis n a =
      ((Real.sqrt (normSq n a) : ℝ) : ℂ)⁻¹ • Pi.single a 1 := by
  rw [magneticBasis, Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]

end EpsilonEridani
