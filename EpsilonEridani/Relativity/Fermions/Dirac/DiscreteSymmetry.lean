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
import EpsilonEridani.Mathematics.Algebra.Ring.Regular
import EpsilonEridani.Mathematics.Data.Matrix.Mul
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.IdempotentCommutant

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
  reflected vector (`diracReflection_mul_diracSlash_mul_diracReflection`). In general it conjugates
  the matrix of a bilinear (`diracBilinear_diracReflection_mulVec`). For `e = (0, n)` with `n` a
  unit vector it is parity combined with the rotation by `π` about `n`. The spin matrices of two
  orthogonal reflections that fix a momentum act irreducibly on its two spin states
  (`exists_eq_smul_diracMassShellNumerator_mul_of_commute_diracReflection`);
* the space-time reflection `x ↦ -x`, which is antiunitary, fixes momenta and acts on spinors by
  the conjugate-linear map `ψ ↦ S ψ*` (`spaceTimeReflectionSpinor`), with `S = γ⁵ γ²` the matrix of
  `spaceTimeReflectionSpin`. Applied twice it is `-1` on spinors
  (`spaceTimeReflectionSpinor_spaceTimeReflectionSpinor`). The complex conjugate of a Dirac
  bilinear of two reflected spinors is the bilinear of the original spinors with the matrix
  `S Γ* S` (`spaceTimeReflectionConj`, `star_diracBilinear_spaceTimeReflectionSpinor`), a
  conjugate-linear multiplicative involution that fixes every slash and changes the sign of `γ⁵`.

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

/-- The spin matrix of a reflection anticommutes with `γ⁵`. -/
theorem diracReflection_mul_γ5 (e : Vector 3) :
    diracReflection e * γ5 = -(γ5 * diracReflection e) := by
  rw [diracReflection_apply, ← mul_assoc, gamma5_mul_diracSlash, neg_mul, neg_neg]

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
theorem isUnit_diracReflection {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) : IsUnit (diracReflection e) := by
  rw [diracReflection_eq_endEquivMatrix]
  exact (isUnit_reflectionSpin he).map endEquivMatrix

local instance : HasUniqueDiv (Matrix (Fin 4) (Fin 4) ℂ) := .of_isTorsionFree ℂ _

/-- If an even matrix and an odd matrix under a spin reflection with non-null normal
sum to zero, both matrices vanish. -/
theorem eq_zero_and_eq_zero_of_reflection_parity {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    {x y : Matrix (Fin 4) (Fin 4) ℂ} (hx : Commute (diracReflection e) x)
    (hy : diracReflection e * y = -(y * diracReflection e))
    (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have hy' : y * diracReflection e =
      -(diracReflection e * y) := by rw [hy, neg_neg]
  have hsplit := (isUnit_diracReflection he).isRegular.left
    |>.mul_add_eq_zero_iff_of_commute_of_anticommute (Commute.one_left _) hx.symm hy'
  simp only [one_mul] at hsplit
  exact hsplit.mp h

/-- The spin matrix of a reflection intertwines the slash of a vector with the slash of its
reflection. -/
theorem diracReflection_mul_diracSlash {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) (v : Vector 3) :
    diracReflection e * slash v =
      slash (LinearMap.BilinForm.reflection η e v) * diracReflection e := by
  rw [diracReflection_eq_endEquivMatrix, slash, slash, ← map_mul, ← map_mul,
    reflectionSpin_mul_gammaMatrix he]

/-- Moving the spin reflection past the slash of a reflected vector recovers the original slash. -/
theorem diracReflection_mul_diracSlash_reflection {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (v : Vector 3) :
    diracReflection e * slash (LinearMap.BilinForm.reflection η e v) =
      slash v * diracReflection e := by
  rw [diracReflection_mul_diracSlash he, LinearMap.BilinForm.reflection_reflection_apply]

/-- Conjugation by the spin matrix of a reflection reflects a slash, up to the factor `-e²`, the
square of the spin matrix. -/
theorem diracReflection_mul_diracSlash_mul_diracReflection {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (v : Vector 3) : diracReflection e * slash v * diracReflection e =
      (-(⟪e, e⟫ₘ : ℂ)) • slash (LinearMap.BilinForm.reflection η e v) := by
  rw [diracReflection_mul_diracSlash he, mul_assoc, diracReflection_mul_self, mul_smul_comm,
    mul_one]

/-- The spin matrix of a reflection intertwines the mass-shell numerators of a momentum and of its
reflection. -/
theorem diracReflection_mul_diracMassShellNumerator {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (p : Vector 3) (m : ℝ) :
    diracReflection e * diracMassShellNumerator p m =
      diracMassShellNumerator (LinearMap.BilinForm.reflection η e p) m * diracReflection e := by
  simp only [diracMassShellNumerator_def, mul_add, add_mul, diracReflection_mul_diracSlash he,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The spin matrix of a reflection commutes with the slash of a vector orthogonal to its normal. -/
theorem commute_diracReflection_diracSlash {e v : Vector 3} (h : ⟪e, v⟫ₘ = 0) :
    Commute (diracReflection e) (slash v) := by
  rw [diracReflection_eq_endEquivMatrix, slash]
  exact (commute_reflectionSpin_gammaMatrix h).map endEquivMatrix

/-- The spin matrix of a reflection commutes with the mass-shell numerator of a momentum that the
reflection fixes. -/
theorem commute_diracMassShellNumerator_diracReflection {e p : Vector 3} (hep : ⟪e, p⟫ₘ = 0)
    (m : ℝ) : Commute (diracMassShellNumerator p m) (diracReflection e) := by
  rw [diracMassShellNumerator_def]
  exact (commute_diracReflection_diracSlash hep).symm.add_left
    ((Commute.one_left _).smul_left _)

/-- A reflection that fixes both momenta intertwines their mass-shell sandwiches whenever it
intertwines the middle matrices. -/
theorem semiconjBy_diracReflection_massShellSandwich {e p p' : Vector 3} {m : ℝ}
    (hp : ⟪e, p⟫ₘ = 0) (hp' : ⟪e, p'⟫ₘ = 0) {B C : Matrix (Fin 4) (Fin 4) ℂ}
    (h : SemiconjBy (diracReflection e) B C) :
    SemiconjBy (diracReflection e)
      (diracMassShellNumerator p' m * B * diracMassShellNumerator p m)
      (diracMassShellNumerator p' m * C * diracMassShellNumerator p m) :=
  (SemiconjBy.mul_right (commute_diracMassShellNumerator_diracReflection hp' m).symm h).mul_right
    (commute_diracMassShellNumerator_diracReflection hp m).symm

/-- The spin matrix of a reflection maps solutions of the Dirac equation at the momentum `p` to
solutions at the reflected momentum. -/
theorem diracSlash_reflection_mulVec_diracReflection_mulVec {e p : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    {m : ℝ} {ψ : Fin 4 → ℂ} (hψ : slash p *ᵥ ψ = (m : ℂ) • ψ) :
    slash (LinearMap.BilinForm.reflection η e p) *ᵥ (diracReflection e *ᵥ ψ) =
      (m : ℂ) • (diracReflection e *ᵥ ψ) := by
  rw [mulVec_mulVec, ← diracReflection_mul_diracSlash he, ← mulVec_mulVec, hψ, mulVec_smul]

/-- **Schur's lemma for the spin states of a transition.** A matrix from the solutions of
`/p ψ = m ψ` to those of `/p' ψ' = m ψ'` that commutes with the reflections in two orthogonal unit
vectors orthogonal to `p` is a multiple of `(/p' + m) (/p + m)`: the two reflections anticommute, so
they act irreducibly on the two spin states. The converse is not claimed; it needs the two vectors
to be orthogonal to `p'` as well. The condition `p'·p + m² ≠ 0` holds when both momenta are
future-directed. -/
theorem exists_eq_smul_diracMassShellNumerator_mul_of_commute_diracReflection
    {p p' e f : Vector 3} {m : ℝ} (hm : m ≠ 0) (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hpp' : ⟪p', p⟫ₘ + m ^ 2 ≠ 0) (he : ⟪e, e⟫ₘ = -1) (hf : ⟪f, f⟫ₘ = -1) (hef : ⟪e, f⟫ₘ = 0)
    (hpe : ⟪e, p⟫ₘ = 0) (hpf : ⟪f, p⟫ₘ = 0) {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hl : diracMassShellNumerator p' m * X = (2 * (m : ℂ)) • X)
    (hr : X * diracMassShellNumerator p m = (2 * (m : ℂ)) • X)
    (hXe : Commute X (diracReflection e)) (hXf : Commute X (diracReflection f)) :
    ∃ c : ℂ, X = c • (diracMassShellNumerator p' m * diracMassShellNumerator p m) := by
  have hM : 2 * (m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hm)
  have hκ := diracMassShellNumerator_mul_diracMassShellNumerator_mul_self hp' p m
  have hN := diracMassShellNumerator_mul_self hp
  have hcomm {a : Vector 3} (hap : ⟪a, p⟫ₘ = 0) :=
    commute_diracMassShellNumerator_diracReflection hap m
  have htr : ((2 * (m : ℂ))⁻¹ • diracMassShellNumerator p m).trace = 2 := by
    rw [trace_smul, trace_diracMassShellNumerator, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hM]
    ring
  have hidem := isIdempotentElem_smul_diracMassShellNumerator hp hm
  generalize diracMassShellNumerator p m = N at *
  generalize diracMassShellNumerator p' m = N' at *
  obtain ⟨c, hc⟩ := IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two hidem htr
    (a := diracReflection e) (b := diracReflection f) (by simp [he]) (by simp [hf])
    (diracReflection_mul_diracReflection_of_orthogonal hef)
    ((hcomm hpe).smul_left _) ((hcomm hpf).smul_left _) (A := N * X)
    (by
      rw [Commute, SemiconjBy, mul_smul_comm, mul_assoc, hr, smul_mul_assoc, ← mul_assoc, hN,
        mul_smul_comm, smul_mul_assoc])
    ((hcomm hpe).mul_left hXe) ((hcomm hpf).mul_left hXf)
  rw [mul_smul_comm, mul_assoc, hr, mul_smul_comm, smul_smul, inv_mul_cancel₀ hM, one_smul] at hc
  -- `N' N N' = κ N'` with `κ = 2 (p'·p + m²) ≠ 0`
  have hκ0 : ((2 * ⟪p', p⟫ₘ + 2 * m * m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h => hpp' (by linear_combination h / 2)
  generalize ((2 * ⟪p', p⟫ₘ + 2 * m * m : ℝ) : ℂ) = κ at hκ hκ0
  refine ⟨κ⁻¹ * (c * (2 * (m : ℂ))⁻¹), ?_⟩
  have h2 : N' * (N * X) = κ • X := by
    have h3 := congrArg (· * X) hκ
    simp only [mul_assoc, hl, smul_mul_assoc, mul_smul_comm] at h3
    rw [smul_comm] at h3
    exact smul_right_injective _ hM h3
  rw [hc] at h2
  rw [mul_smul, mul_smul, eq_inv_smul_iff₀ hκ0, ← h2]
  simp only [mul_smul_comm]

end Reflection

/-! ### The space-time reflection -/

section SpaceTimeReflection

local notation "S" => endEquivMatrix spaceTimeReflectionSpin

/-- The space-time reflection matrix is an involution in the Dirac representation too. -/
@[simp] theorem endEquivMatrix_spaceTimeReflectionSpin_mul_self : S * S = 1 := by
  rw [← map_mul, spaceTimeReflectionSpin_mul_self, map_one]

/-- The space-time reflection matrix is imaginary in the Dirac representation too. -/
@[simp]
theorem map_starRingEnd_endEquivMatrix_spaceTimeReflectionSpin : (S).map (starRingEnd ℂ) = -S := by
  rw [← endEquivMatrix_chiralConj, chiralConj_spaceTimeReflectionSpin, map_neg]

/-- The space-time reflection matrix is fixed by the Dirac bar. -/
@[simp]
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
  simp [spaceTimeReflectionSpinor_apply, star_mulVec_eq_map_mulVec, neg_mulVec, mulVec_neg]

/-- The action `Γ ↦ S Γ* S` of the space-time reflection on Dirac matrices, a conjugate-linear map
(`star_diracBilinear_spaceTimeReflectionSpinor`). -/
def spaceTimeReflectionConj : Matrix (Fin 4) (Fin 4) ℂ →ₗ⋆[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Γ := S * Γ.map (starRingEnd ℂ) * S
  map_add' A B := by rw [Matrix.map_add _ (map_add _), mul_add, add_mul]
  map_smul' c A := by rw [Matrix.map_smul' _ c A (map_mul _), mul_smul_comm, smul_mul_assoc]

theorem spaceTimeReflectionConj_apply (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj Γ = S * Γ.map (starRingEnd ℂ) * S := (rfl)

/-- The action of the space-time reflection on Dirac matrices is an involution. -/
@[simp]
theorem spaceTimeReflectionConj_spaceTimeReflectionConj (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj (spaceTimeReflectionConj Γ) = Γ := by
  have hΓ : (Γ.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Γ := by ext; simp
  simp only [spaceTimeReflectionConj_apply, Matrix.map_mul, hΓ, mul_assoc, mul_neg, neg_mul,
    neg_neg, map_starRingEnd_endEquivMatrix_spaceTimeReflectionSpin,
    endEquivMatrix_spaceTimeReflectionSpin_mul_self, mul_one]
  rw [← mul_assoc, endEquivMatrix_spaceTimeReflectionSpin_mul_self, one_mul]

@[simp] theorem spaceTimeReflectionConj_one : spaceTimeReflectionConj 1 = 1 := by
  rw [spaceTimeReflectionConj_apply, Matrix.map_one _ (map_zero _) (map_one _), mul_one,
    endEquivMatrix_spaceTimeReflectionSpin_mul_self]

@[simp]
theorem spaceTimeReflectionConj_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj (A * B) = spaceTimeReflectionConj A * spaceTimeReflectionConj B := by
  simp only [spaceTimeReflectionConj_apply, Matrix.map_mul]
  exact mul_mul_mul_of_mul_self_eq_one endEquivMatrix_spaceTimeReflectionSpin_mul_self _ _

/-- The space-time reflection fixes the slash of every real Lorentz vector. -/
@[simp]
theorem spaceTimeReflectionConj_diracSlash (v : Vector 3) :
    spaceTimeReflectionConj (slash v) = slash v := by
  rw [spaceTimeReflectionConj_apply, slash, ← endEquivMatrix_chiralConj, ← map_mul, ← map_mul,
    spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul]

/-- The space-time reflection changes the sign of `γ⁵`. -/
@[simp] theorem spaceTimeReflectionConj_γ5 : spaceTimeReflectionConj γ5 = -γ5 := by
  rw [spaceTimeReflectionConj_apply, γ5_eq_endEquivMatrix, ← endEquivMatrix_chiralConj, ← map_mul,
    ← map_mul, chiralConj_gamma5, spaceTimeReflectionSpin_mul_gamma5_mul, map_neg]

/-- The space-time reflection fixes the mass-shell numerator. -/
@[simp]
theorem spaceTimeReflectionConj_diracMassShellNumerator (p : Vector 3) (m : ℝ) :
    spaceTimeReflectionConj (diracMassShellNumerator p m) = diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, map_add, map_smulₛₗ, spaceTimeReflectionConj_diracSlash,
    spaceTimeReflectionConj_one, Complex.conj_ofReal]

/-- The actions of the space-time reflection on matrices and on spinors are compatible. -/
theorem spaceTimeReflectionSpinor_mulVec (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ψ : Fin 4 → ℂ) :
    spaceTimeReflectionSpinor (Γ *ᵥ ψ) =
      spaceTimeReflectionConj Γ *ᵥ spaceTimeReflectionSpinor ψ := by
  simp only [spaceTimeReflectionSpinor_apply, spaceTimeReflectionConj_apply, mulVec_mulVec,
    star_mulVec_eq_map_mulVec, mul_assoc, endEquivMatrix_spaceTimeReflectionSpin_mul_self, mul_one]

/-- The space-time reflection preserves the solutions of the Dirac equation at each momentum. -/
theorem diracSlash_mulVec_spaceTimeReflectionSpinor {p : Vector 3} {m : ℝ} {ψ : Fin 4 → ℂ}
    (hψ : slash p *ᵥ ψ = (m : ℂ) • ψ) :
    slash p *ᵥ spaceTimeReflectionSpinor ψ = (m : ℂ) • spaceTimeReflectionSpinor ψ := by
  rw [← spaceTimeReflectionConj_diracSlash p, ← spaceTimeReflectionSpinor_mulVec, hψ, map_smulₛₗ,
    Complex.conj_ofReal]

/-- The complex conjugate of a Dirac bilinear of two space-time-reflected spinors is the bilinear
of the original spinors with the reflected matrix. -/
theorem star_diracBilinear_spaceTimeReflectionSpinor (ψ' ψ : Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    star (diracBilinear (spaceTimeReflectionSpinor ψ') Γ (spaceTimeReflectionSpinor ψ)) =
      diracBilinear ψ' (spaceTimeReflectionConj Γ) ψ := by
  rw [spaceTimeReflectionSpinor_apply, spaceTimeReflectionSpinor_apply, diracBilinear_mulVec_left,
    diracBilinear_mulVec_right, diracBar_endEquivMatrix_spaceTimeReflectionSpin,
    star_diracBilinear_star, Matrix.map_mul, Matrix.map_mul,
    map_starRingEnd_endEquivMatrix_spaceTimeReflectionSpin, spaceTimeReflectionConj_apply]
  congr 1
  noncomm_ring

end SpaceTimeReflection

end EpsilonEridani
