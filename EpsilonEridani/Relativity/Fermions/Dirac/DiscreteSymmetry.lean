/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell
public import EpsilonEridani.Relativity.Fermions.Dirac.Reflection
public import EpsilonEridani.Relativity.Fermions.Dirac.SpaceTimeReflection
import EpsilonEridani.Mathematics.Algebra.Group.Basic
import EpsilonEridani.Mathematics.Data.Matrix.Mul

/-!
# Reflections and the space-time reflection on Dirac spinors

Matrix elements between Dirac spinors in the Dirac representation are constrained by the discrete
symmetries of the theory. This file gives the action on spinors, slashes and Dirac bilinears of

* the reflection `v ↦ v - 2 (e·v / e²) e` in the hyperplane orthogonal to a non-null vector `e`
  (`LinearMap.BilinForm.reflection` for the Minkowski product). It acts on spinors by
  `diracReflection e = /e γ⁵`, the matrix of `reflectionSpin e`, which is linear in `e` and
  intertwines the slash of a vector with the slash of its reflection
  (`diracReflection_mul_diracSlash`), so it maps solutions of `/p ψ = m ψ` to solutions for
  the reflected momentum (`diracSlash_reflection_mulVec_diracReflection_mulVec`). It is fixed by the
  Dirac bar and squares to `-e²`, so for space-like `e` it is a positive multiple of a spin matrix
  that preserves the scalar bilinear `ψbar' ψ` and carries the bilinear of `/v` to that of the
  reflected vector. In general it conjugates the matrix of a bilinear
  (`diracBilinear_diracReflection_mulVec`). For `e = (0, n)` with `n` a unit vector it is parity
  combined with the rotation by `π` about `n`;
* the space-time reflection `x ↦ -x`, which is antiunitary, fixes momenta and acts on spinors by
  the conjugate-linear map `ψ ↦ S ψ*` (`spaceTimeReflectionSpinor`), with `S = γ⁵ γ²` the matrix of
  `spaceTimeReflectionSpin`. Applied twice it is `-1` on spinors
  (`spaceTimeReflectionSpinor_spaceTimeReflectionSpinor`). The complex conjugate of a Dirac
  bilinear of two reflected spinors is the bilinear of the original spinors with the matrix
  `S Γ* S` (`spaceTimeReflectionConj`, `star_diracBilinear_spaceTimeReflectionSpinor`), a
  conjugate-linear multiplicative involution that fixes every slash.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley
  (1995), §3.6.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac Fermion.Dirac.Slash

/-! ### Reflections in a hyperplane -/

section Reflection

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- The spin matrix `/e γ⁵` of the reflection in the hyperplane orthogonal to `e`, in the Dirac
representation and as a linear map of `e`: the matrix of `reflectionSpin e`. -/
def diracReflection : Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  (endEquivMatrix.toLinearEquiv.restrictScalars ℝ).toLinearMap ∘ₗ reflectionSpin

theorem diracReflection_eq_endEquivMatrix (e : Vector 3) :
    diracReflection e = endEquivMatrix (reflectionSpin e) := (rfl)

theorem diracReflection_apply (e : Vector 3) : diracReflection e = slash e * γ5 := by
  rw [diracReflection_eq_endEquivMatrix, reflectionSpin_apply, map_mul, ← γ5_eq_endEquivMatrix,
    slash]

/-- The spin matrix of a reflection squares to `-e²`. -/
@[simp]
theorem diracReflection_mul_self (e : Vector 3) :
    diracReflection e * diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • 1 := by
  rw [diracReflection_eq_endEquivMatrix, ← map_mul, reflectionSpin_mul_self, ← Complex.coe_smul,
    map_smul, map_one, Complex.ofReal_neg]

/-- The spin matrix of a reflection is fixed by the Dirac bar. -/
@[simp]
theorem diracBar_diracReflection (e : Vector 3) :
    diracBar (diracReflection e) = diracReflection e := by
  rw [diracReflection_apply, diracBar_mul, diracBar_γ5, diracBar_diracSlash, neg_mul,
    gamma5_mul_diracSlash, neg_neg]

/-- The Dirac bilinear of two reflected spinors is the bilinear of the original spinors with the
matrix conjugated by the spin matrix of the reflection. -/
theorem diracBilinear_diracReflection_mulVec (e : Vector 3) (ψ' ψ : Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    diracBilinear (diracReflection e *ᵥ ψ') Γ (diracReflection e *ᵥ ψ) =
      diracBilinear ψ' (diracReflection e * Γ * diracReflection e) ψ := by
  rw [diracBilinear_mulVec_left, diracBilinear_mulVec_right, diracBar_diracReflection]

/-- The spin matrices of reflections in orthogonal directions anticommute. -/
theorem diracReflection_mul_diracReflection_of_orthogonal {e f : Vector 3} (h : ⟪e, f⟫ₘ = 0) :
    diracReflection e * diracReflection f = -(diracReflection f * diracReflection e) := by
  simp only [diracReflection_eq_endEquivMatrix, ← map_mul, ← map_neg,
    reflectionSpin_mul_reflectionSpin_of_orthogonal h]

/-- The spin matrix of the reflection in a non-null vector is invertible. -/
theorem isUnit_diracReflection {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) : IsUnit (diracReflection e) :=
  (isUnit_reflectionSpin he).map endEquivMatrix

/-- The spin matrix of the reflection in a non-null vector can be cancelled on the left. -/
theorem diracReflection_mul_eq_zero_iff {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    {Y : Matrix (Fin 4) (Fin 4) ℂ} : diracReflection e * Y = 0 ↔ Y = 0 :=
  (isUnit_diracReflection he).mul_right_eq_zero

/-- The spin matrix of a reflection intertwines the slash of a vector with the slash of its
reflection. -/
theorem diracReflection_mul_diracSlash {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) (v : Vector 3) :
    diracReflection e * slash v =
      slash (LinearMap.BilinForm.reflection η e v) * diracReflection e := by
  rw [diracReflection_eq_endEquivMatrix, slash, slash, ← map_mul, ← map_mul,
    reflectionSpin_mul_gammaMatrix he]

/-- The spin matrix of a reflection intertwines the mass-shell numerators of a momentum and of its
reflection. -/
theorem diracReflection_mul_diracMassShellNumerator {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (p : Vector 3) (m : ℝ) :
    diracReflection e * diracMassShellNumerator p m =
      diracMassShellNumerator (LinearMap.BilinForm.reflection η e p) m * diracReflection e := by
  simp only [diracMassShellNumerator_def, mul_add, add_mul, diracReflection_mul_diracSlash he,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The spin matrix of a reflection commutes with the mass-shell numerator of a momentum that the
reflection fixes. -/
theorem commute_diracMassShellNumerator_diracReflection {e p : Vector 3} (hep : ⟪e, p⟫ₘ = 0)
    (m : ℝ) : Commute (diracMassShellNumerator p m) (diracReflection e) := by
  have h : Commute (slash p) (diracReflection e) :=
    (commute_reflectionSpin_gammaMatrix hep).symm.map endEquivMatrix
  rw [diracMassShellNumerator_def]
  exact h.add_left ((Commute.one_left _).smul_left _)

/-- The spin matrix of a reflection maps solutions of the Dirac equation at the momentum `p` to
solutions at the reflected momentum. -/
theorem diracSlash_reflection_mulVec_diracReflection_mulVec {e p : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    {m : ℝ} {ψ : Fin 4 → ℂ} (hψ : slash p *ᵥ ψ = (m : ℂ) • ψ) :
    slash (LinearMap.BilinForm.reflection η e p) *ᵥ (diracReflection e *ᵥ ψ) =
      (m : ℂ) • (diracReflection e *ᵥ ψ) := by
  rw [mulVec_mulVec, ← diracReflection_mul_diracSlash he, ← mulVec_mulVec, hψ, mulVec_smul]

end Reflection

/-! ### The space-time reflection -/

section SpaceTimeReflection

local notation "S" => endEquivMatrix spaceTimeReflectionSpin

/-- The space-time reflection matrix is an involution in the Dirac representation too. -/
theorem endEquivMatrix_spaceTimeReflectionSpin_mul_self : S * S = 1 := by
  rw [← map_mul, spaceTimeReflectionSpin_mul_self, map_one]

/-- The space-time reflection matrix is imaginary in the Dirac representation too. -/
theorem map_conj_endEquivMatrix_spaceTimeReflectionSpin : (S).map (starRingEnd ℂ) = -S := by
  rw [← endEquivMatrix_chiralConj, chiralConj_spaceTimeReflectionSpin, map_neg]

/-- The space-time reflection matrix is fixed by the Dirac bar. -/
theorem diracBar_endEquivMatrix_spaceTimeReflectionSpin : diracBar S = S := by
  have hS : S = γ5 * γ2 := by
    rw [spaceTimeReflectionSpin_def, map_mul, ← γ5_eq_endEquivMatrix, ← spaceTime.γ2]
  rw [hS, diracBar_mul, diracBar_γ5, ← γ_two, diracBar_γ, mul_neg, γ5_mul_γ]

/-- The action `ψ ↦ S ψ*` of the space-time reflection `x ↦ -x` on spinors in the Dirac
representation, a conjugate-linear map. -/
def spaceTimeReflectionSpinor : (Fin 4 → ℂ) →ₗ⋆[ℂ] (Fin 4 → ℂ) where
  toFun ψ := S *ᵥ star ψ
  map_add' ψ φ := by rw [star_add, mulVec_add]
  map_smul' c ψ := by rw [star_smul, mulVec_smul, Complex.star_def]

theorem spaceTimeReflectionSpinor_apply (ψ : Fin 4 → ℂ) :
    spaceTimeReflectionSpinor ψ = S *ᵥ star ψ := (rfl)

/-- The space-time reflection squares to `-1` on spinors. -/
@[simp]
theorem spaceTimeReflectionSpinor_spaceTimeReflectionSpinor (ψ : Fin 4 → ℂ) :
    spaceTimeReflectionSpinor (spaceTimeReflectionSpinor ψ) = -ψ := by
  rw [spaceTimeReflectionSpinor_apply, spaceTimeReflectionSpinor_apply,
    star_mulVec_eq_map_mulVec, star_star, map_conj_endEquivMatrix_spaceTimeReflectionSpin,
    mulVec_mulVec, mul_neg,
    endEquivMatrix_spaceTimeReflectionSpin_mul_self, neg_mulVec, one_mulVec]

/-- The action `Γ ↦ S Γ* S` of the space-time reflection on Dirac matrices, a conjugate-linear map
(`star_diracBilinear_spaceTimeReflectionSpinor`). -/
def spaceTimeReflectionConj : Matrix (Fin 4) (Fin 4) ℂ →ₗ⋆[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Γ := S * Γ.map (starRingEnd ℂ) * S
  map_add' A B := by
    rw [Matrix.map_add _ (map_add _), mul_add, add_mul]
  map_smul' c A := by
    rw [Matrix.map_smul' _ c A (map_mul _), mul_smul_comm, smul_mul_assoc]

theorem spaceTimeReflectionConj_apply (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj Γ = S * Γ.map (starRingEnd ℂ) * S := (rfl)

/-- The action of the space-time reflection on Dirac matrices is an involution. -/
@[simp]
theorem spaceTimeReflectionConj_spaceTimeReflectionConj (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj (spaceTimeReflectionConj Γ) = Γ := by
  have hS := endEquivMatrix_spaceTimeReflectionSpin_mul_self
  have hΓ : (Γ.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Γ := by
    ext i j
    simp
  rw [spaceTimeReflectionConj_apply, spaceTimeReflectionConj_apply, Matrix.map_mul, Matrix.map_mul,
    map_conj_endEquivMatrix_spaceTimeReflectionSpin, hΓ, mul_neg, neg_mul, neg_mul, neg_neg,
    mul_assoc S Γ, ← mul_assoc, hS, one_mul, mul_assoc, hS, mul_one]

@[simp]
theorem spaceTimeReflectionConj_one : spaceTimeReflectionConj 1 = 1 := by
  rw [spaceTimeReflectionConj_apply, Matrix.map_one _ (map_zero _) (map_one _), mul_one,
    endEquivMatrix_spaceTimeReflectionSpin_mul_self]

@[simp]
theorem spaceTimeReflectionConj_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj (A * B) = spaceTimeReflectionConj A * spaceTimeReflectionConj B := by
  simp only [spaceTimeReflectionConj_apply, Matrix.map_mul]
  exact mul_mul_mul_of_mul_self_eq_one endEquivMatrix_spaceTimeReflectionSpin_mul_self _ _

/-- A complex multiple of a non-zero matrix `Z` is a real multiple when the space-time reflection
fixes both matrices. -/
theorem exists_eq_ofReal_smul_of_spaceTimeReflectionConj_eq {Y Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ0 : Z ≠ 0) (hZ : spaceTimeReflectionConj Z = Z) (hY : spaceTimeReflectionConj Y = Y)
    (h : ∃ c : ℂ, Y = c • Z) : ∃ r : ℝ, Y = (r : ℂ) • Z := by
  obtain ⟨c, rfl⟩ := h
  rw [map_smulₛₗ, hZ] at hY
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp (smul_left_injective ℂ hZ0 hY)
  exact ⟨r, rfl⟩

/-- The space-time reflection fixes the slash of every real Lorentz vector. -/
@[simp]
theorem spaceTimeReflectionConj_diracSlash (v : Vector 3) :
    spaceTimeReflectionConj (slash v) = slash v := by
  rw [spaceTimeReflectionConj_apply, slash, ← endEquivMatrix_chiralConj, ← map_mul, ← map_mul,
    spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul]

/-- The space-time reflection fixes the mass-shell numerator. -/
@[simp]
theorem spaceTimeReflectionConj_diracMassShellNumerator (p : Vector 3) (m : ℝ) :
    spaceTimeReflectionConj (diracMassShellNumerator p m) = diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, map_add, map_smulₛₗ, spaceTimeReflectionConj_diracSlash,
    spaceTimeReflectionConj_one, Complex.conj_ofReal]

/-- The space-time reflection preserves the solutions of the Dirac equation at each momentum. -/
theorem diracSlash_mulVec_spaceTimeReflectionSpinor {p : Vector 3} {m : ℝ} {ψ : Fin 4 → ℂ}
    (hψ : slash p *ᵥ ψ = (m : ℂ) • ψ) :
    slash p *ᵥ spaceTimeReflectionSpinor ψ = (m : ℂ) • spaceTimeReflectionSpinor ψ := by
  have hconj : (slash p).map (starRingEnd ℂ) *ᵥ star ψ = (m : ℂ) • star ψ := by
    rw [← star_mulVec_eq_map_mulVec, hψ, star_smul, Complex.star_def, Complex.conj_ofReal]
  have hS : slash p * S = S * (slash p).map (starRingEnd ℂ) := by
    conv_lhs => rw [← spaceTimeReflectionConj_diracSlash p, spaceTimeReflectionConj_apply,
      mul_assoc, endEquivMatrix_spaceTimeReflectionSpin_mul_self, mul_one]
  rw [spaceTimeReflectionSpinor_apply, mulVec_mulVec, hS, ← mulVec_mulVec, hconj, mulVec_smul]

/-- The complex conjugate of a Dirac bilinear of two space-time-reflected spinors is the bilinear
of the original spinors with the reflected matrix. -/
theorem star_diracBilinear_spaceTimeReflectionSpinor (ψ' ψ : Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    star (diracBilinear (spaceTimeReflectionSpinor ψ') Γ (spaceTimeReflectionSpinor ψ)) =
      diracBilinear ψ' (spaceTimeReflectionConj Γ) ψ := by
  rw [spaceTimeReflectionSpinor_apply, spaceTimeReflectionSpinor_apply, diracBilinear_mulVec_left,
    diracBilinear_mulVec_right, diracBar_endEquivMatrix_spaceTimeReflectionSpin,
    star_diracBilinear_star, Matrix.map_mul, Matrix.map_mul,
    map_conj_endEquivMatrix_spaceTimeReflectionSpin, spaceTimeReflectionConj_apply]
  congr 1
  noncomm_ring

end SpaceTimeReflection

end EpsilonEridani
