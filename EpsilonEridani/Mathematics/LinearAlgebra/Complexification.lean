/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Complex.Complexification

/-!
# Complexification of coordinate spaces

The algebraic complexification of real-valued functions on any type is the space of
complex-valued functions on that type. Transport along this equivalence extends real-linear
maps between coordinate spaces to complex-linear maps.
-/

public section

noncomputable section

open Complex TauCeti

namespace EpsilonEridani

variable {α β : Type*}

/-- Pair the real and imaginary parts at each coordinate. -/
def complexificationPiEquiv : Complexification (α → ℝ) ≃ₗ[ℂ] (α → ℂ) where
  toFun z i := ⟨z.re i, z.im i⟩
  invFun f := ⟨fun i => (f i).re, fun i => (f i).im⟩
  left_inv z := Complexification.ext (by rfl) (by rfl)
  right_inv f := funext fun i => Complex.ext rfl rfl
  map_add' z w := by
    funext i
    apply Complex.ext <;> simp only [Complexification.add_re, Complexification.add_im,
      Pi.add_apply, add_re, add_im]
  map_smul' c z := by
    funext i
    apply Complex.ext <;> simp only [Complexification.smul_re, Complexification.smul_im,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_re, mul_im]
    rw [add_comm]

/-- At each coordinate the equivalence pairs the corresponding real and imaginary values. -/
@[simp]
theorem complexificationPiEquiv_apply {z : Complexification (α → ℝ)} (i : α) :
    complexificationPiEquiv z i = ⟨z.re i, z.im i⟩ := by
  rfl

/-- The inverse equivalence takes the real part coordinatewise. -/
@[simp]
theorem complexificationPiEquiv_symm_re (f : α → ℂ) :
    (complexificationPiEquiv.symm f).re = fun i => (f i).re := by
  rfl

/-- The inverse equivalence takes the imaginary part coordinatewise. -/
@[simp]
theorem complexificationPiEquiv_symm_im (f : α → ℂ) :
    (complexificationPiEquiv.symm f).im = fun i => (f i).im := by
  rfl

/-- Scalar extension in function coordinates, bundled as a real-linear map on Hom spaces. -/
def complexifyPiMap : ((α → ℝ) →ₗ[ℝ] (β → ℝ)) →ₗ[ℝ] ((α → ℂ) →ₗ[ℂ] (β → ℂ)) :=
  ((complexificationPiEquiv.arrowCongr complexificationPiEquiv).restrictScalars ℝ).toLinearMap ∘ₗ
    ((Complexification.linearMapEquiv (α → ℝ) (β → ℝ)).restrictScalars ℝ).toLinearMap ∘ₗ
    Complexification.ofRealLm _

/-- Coordinate scalar extension is the transport of TauCeti's complexification of a linear map. -/
theorem complexifyPiMap_def {Z : (α → ℝ) →ₗ[ℝ] (β → ℝ)} :
    complexifyPiMap Z =
      complexificationPiEquiv.arrowCongr complexificationPiEquiv Z.complexify := by
  simp only [complexifyPiMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, Complexification.ofRealLm_apply,
    Complexification.linearMapEquiv_ofReal]

end EpsilonEridani
