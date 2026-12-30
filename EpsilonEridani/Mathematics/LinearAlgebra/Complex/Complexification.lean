/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Complex.Complexification
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Complexification of coordinate spaces

The algebraic complexification of real-valued functions on any type is the space of
complex-valued functions on that type. The equivalence uses Tau Ceti’s
`TensorProduct.piRightHom_bijective_of_finitePresentation` for arbitrary products.
-/

public section

noncomputable section

open Complex TauCeti TensorProduct

namespace EpsilonEridani

variable {α : Type*}

/-- Pair the real and imaginary parts at each coordinate via scalar extension of the product. -/
def complexificationPiEquiv : Complexification (α → ℝ) ≃ₗ[ℂ] (α → ℂ) :=
  letI : Module.FinitePresentation ℝ ℂ := Module.finitePresentation_of_finite ℝ ℂ
  (tensorEquivComplexification _).symm.trans <|
    (LinearEquiv.ofBijective (piRightHom ℝ ℂ ℂ (fun _ : α => ℝ))
      (piRightHom_bijective_of_finitePresentation ℂ)).trans <|
        LinearEquiv.piCongrRight fun _ => AlgebraTensorModule.rid ℝ ℂ ℂ

/-- At each coordinate the equivalence pairs the corresponding real and imaginary values. -/
@[simp]
theorem complexificationPiEquiv_apply {z : Complexification (α → ℝ)} (i : α) :
    complexificationPiEquiv z i = ⟨z.re i, z.im i⟩ := by
  simp only [complexificationPiEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    tensorEquivComplexification_symm_apply, LinearEquiv.ofBijective_apply, map_add,
    piRightHom_tmul, Pi.add_apply, AlgebraTensorModule.rid_tmul]
  apply Complex.ext <;> simp [real_smul]

/-- Under the coordinate equivalence, the real embedding is pointwise coercion to ℂ. -/
@[simp]
theorem complexificationPiEquiv_ofReal (f : α → ℝ) :
    complexificationPiEquiv (Complexification.ofReal f) = fun i => (f i : ℂ) := by
  funext i
  apply Complex.ext <;> simp

/-- The inverse equivalence takes the real part coordinatewise. -/
@[simp]
theorem complexificationPiEquiv_symm_re (f : α → ℂ) :
    (complexificationPiEquiv.symm f).re = fun i => (f i).re := by
  funext i
  have h := congrArg Complex.re
    (complexificationPiEquiv_apply (z := complexificationPiEquiv.symm f) i)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- The inverse equivalence takes the imaginary part coordinatewise. -/
@[simp]
theorem complexificationPiEquiv_symm_im (f : α → ℂ) :
    (complexificationPiEquiv.symm f).im = fun i => (f i).im := by
  funext i
  have h := congrArg Complex.im
    (complexificationPiEquiv_apply (z := complexificationPiEquiv.symm f) i)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

end EpsilonEridani
