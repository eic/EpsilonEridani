/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fréchet derivatives of coordinate insertion

Inserting a constant coordinate into a tuple has a derivative that inserts zero
into the corresponding tangent vector.
-/

public section

namespace EpsilonEridani

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

/-- Inserting a fixed coordinate has derivative zero in that coordinate and the
coordinate projections in the remaining coordinates. -/
theorem hasFDerivAt_finInsertNth_const {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (i : Fin (n + 1)) (c : F) (x : Fin n → F) :
    HasFDerivAt (𝕜 := 𝕜) (fun y : Fin n → F ↦ i.insertNth (α := fun _ ↦ F) c y)
      (ContinuousLinearMap.pi (fun j ↦ i.succAboveCases (α := fun _ ↦ (Fin n → F) →L[𝕜] F) 0
        (fun k ↦ ContinuousLinearMap.proj k) j)) x := by
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simpa only [Fin.succAbove_cases_eq_insertNth, Fin.insertNth_apply_same] using
      (hasFDerivAt_const c x)
  · simpa only [Fin.succAbove_cases_eq_insertNth, Fin.insertNth_apply_succAbove] using
      (hasFDerivAt_apply (𝕜 := 𝕜) k x)

/-- The derivative of coordinate insertion sends the `j`-th standard basis vector
to the `i.succAbove j`-th standard basis vector. -/
theorem fderiv_finInsertNth_const_apply_single (i : Fin (n + 1)) (c : 𝕜)
    (x : Fin n → 𝕜) (j : Fin n) :
    fderiv 𝕜 (fun y : Fin n → 𝕜 ↦ i.insertNth (α := fun _ ↦ 𝕜) c y) x (Pi.single j 1) =
      Pi.single (i.succAbove j) 1 := by
  rw [(hasFDerivAt_finInsertNth_const (𝕜 := 𝕜) i c x).fderiv]
  ext k
  refine i.succAboveCases ?_ (fun l ↦ ?_) k
  · simp
  · simp [Pi.single_apply, i.succAbove_right_injective.eq_iff]

/-- After inserting a fixed coordinate, the derivative in the `j`-th basis direction
is the original derivative in the `i.succAbove j`-th basis direction. -/
theorem fderiv_comp_finInsertNth_const_apply_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : (Fin (n + 1) → 𝕜) → E}
    {i : Fin (n + 1)} {c : 𝕜} {x : Fin n → 𝕜}
    (hH : DifferentiableAt 𝕜 H (i.insertNth c x)) (j : Fin n) :
    fderiv 𝕜 (fun y ↦ H (i.insertNth (α := fun _ ↦ 𝕜) c y)) x (Pi.single j 1) =
      fderiv 𝕜 H (i.insertNth c x) (Pi.single (i.succAbove j) 1) := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    fderiv_finInsertNth_const_apply_single]
    using congrArg (fun L : (Fin n → 𝕜) →L[𝕜] E ↦ L (Pi.single j 1))
      (fderiv_comp x hH (hasFDerivAt_finInsertNth_const (𝕜 := 𝕜) i c x).differentiableAt)

end EpsilonEridani
