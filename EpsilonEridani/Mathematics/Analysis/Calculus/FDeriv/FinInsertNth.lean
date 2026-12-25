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
# Fréchet derivatives of real coordinate insertion

Inserting a constant coordinate into a real tuple has a derivative that inserts zero
into the corresponding tangent vector.
-/

public section

namespace EpsilonEridani

variable {n : ℕ}

/-- Inserting a fixed real coordinate has derivative zero in that coordinate and the
coordinate projections in the remaining coordinates. -/
theorem hasFDerivAt_insertNth (i : Fin (n + 1)) (c : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) c y)
      (ContinuousLinearMap.pi (fun j ↦ i.succAboveCases (α := fun _ ↦ (Fin n → ℝ) →L[ℝ] ℝ) 0
        (fun k ↦ ContinuousLinearMap.proj k) j)) x := by
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simpa only [Fin.succAbove_cases_eq_insertNth, Fin.insertNth_apply_same] using
      (hasFDerivAt_const c x)
  · simpa only [Fin.succAbove_cases_eq_insertNth, Fin.insertNth_apply_succAbove] using
      (hasFDerivAt_apply (𝕜 := ℝ) k x)

/-- The derivative of real coordinate insertion sends the `j`-th standard basis vector
to the `i.succAbove j`-th standard basis vector. -/
theorem fderiv_insertNth_apply_single (i : Fin (n + 1)) (c : ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) c y) x (Pi.single j 1) =
      Pi.single (i.succAbove j) 1 := by
  rw [(hasFDerivAt_insertNth i c x).fderiv]
  ext k
  refine i.succAboveCases ?_ (fun l ↦ ?_) k
  · simp
  · simp [Pi.single_apply, i.succAbove_right_injective.eq_iff]

/-- After inserting a fixed coordinate, the derivative in the `j`-th basis direction
is the original derivative in the `i.succAbove j`-th basis direction. -/
theorem fderiv_comp_insertNth_apply_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : (Fin (n + 1) → ℝ) → E}
    {i : Fin (n + 1)} {c : ℝ} {x : Fin n → ℝ}
    (hH : DifferentiableAt ℝ H (i.insertNth c x)) (j : Fin n) :
    fderiv ℝ (fun y ↦ H (i.insertNth (α := fun _ ↦ ℝ) c y)) x (Pi.single j 1) =
      fderiv ℝ H (i.insertNth c x) (Pi.single (i.succAbove j) 1) := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_insertNth_apply_single]
    using congrArg (fun L : (Fin n → ℝ) →L[ℝ] E ↦ L (Pi.single j 1))
      (fderiv_comp x hH (hasFDerivAt_insertNth i c x).differentiableAt)

end EpsilonEridani
