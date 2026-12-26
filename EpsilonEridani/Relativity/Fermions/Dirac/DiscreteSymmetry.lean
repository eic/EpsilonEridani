/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell
public import EpsilonEridani.Relativity.Fermions.Dirac.SpaceTimeReflection
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection

/-!
# Reflections and the space-time reflection on Dirac spinors

Matrix elements between Dirac spinors in the Dirac representation are constrained by the discrete
symmetries of the theory. This file gives the action on spinors, slashes and Dirac bilinears of

* the reflection `v ↦ v - 2 (e·v / e²) e` in the hyperplane orthogonal to a non-null vector `e`
  (`LinearMap.BilinForm.reflection` for the Minkowski product). It acts on spinors by
  `diracReflection e = /e γ⁵`, which intertwines the slash of a vector with the slash of its
  reflection (`diracReflection_mul_slash`), so it maps solutions of `/p ψ = m ψ` to solutions for
  the reflected momentum (`slash_reflection_mulVec_diracReflection_mulVec`). It is fixed by the
  Dirac bar and squares to `-e²`, so for space-like `e` it is a positive multiple of a spin matrix
  that preserves Dirac bilinears. For `e = (0, n)` with `n` a unit vector it is parity combined
  with the rotation by `π` about `n`;
* the space-time reflection `x ↦ -x`, which is antiunitary, fixes momenta and acts on spinors by
  `ψ ↦ S ψ*` (`spaceTimeReflectionSpinor`), with `S = γ⁵ γ²` the matrix of
  `spaceTimeReflectionSpin`. The complex conjugate of a Dirac bilinear of two reflected spinors is
  the bilinear of the original spinors with the matrix `S Γ* S` (`spaceTimeReflectionConj`,
  `star_diracBilinear_spaceTimeReflectionSpinor`), a conjugate-linear multiplicative operation
  that fixes every slash.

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

/-- The spin matrix `/e γ⁵` of the reflection in the hyperplane orthogonal to `e`. -/
def diracReflection (e : Vector 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  slash e * γ5

theorem diracReflection_def (e : Vector 3) : diracReflection e = slash e * γ5 := (rfl)

theorem diracReflection_sub (e f : Vector 3) :
    diracReflection (e - f) = diracReflection e - diracReflection f := by
  rw [diracReflection_def, diracSlash_sub, sub_mul, ← diracReflection_def, ← diracReflection_def]

/-- The spin matrix of a reflection squares to `-e²`. -/
@[simp]
theorem diracReflection_mul_self (e : Vector 3) :
    diracReflection e * diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • 1 := by
  have h := gamma5_mul_diracSlash e
  calc slash e * γ5 * (slash e * γ5) = slash e * (γ5 * slash e) * γ5 := by noncomm_ring
    _ = -((slash e * slash e) * (γ5 * γ5)) := by rw [h]; noncomm_ring
    _ = _ := by rw [γ5_mul_self, diracSlash_mul_self, mul_one, _root_.neg_smul]

/-- The spin matrix of a reflection is fixed by the Dirac bar. -/
@[simp]
theorem diracBar_diracReflection (e : Vector 3) :
    diracBar (diracReflection e) = diracReflection e := by
  rw [diracReflection_def, diracBar_mul, diracBar_γ5, diracBar_diracSlash, neg_mul,
    gamma5_mul_diracSlash, neg_neg]

/-- The spin matrices of reflections in orthogonal directions anticommute. -/
theorem diracReflection_mul_diracReflection_of_orthogonal {e f : Vector 3} (h : ⟪e, f⟫ₘ = 0) :
    diracReflection e * diracReflection f = -(diracReflection f * diracReflection e) := by
  have hef := diracSlash_anticomm e f
  rw [h, Complex.ofReal_zero, mul_zero, zero_smul] at hef
  have key (a b : Vector 3) : slash a * γ5 * (slash b * γ5) = -(slash a * slash b) := by
    calc slash a * γ5 * (slash b * γ5) = slash a * (γ5 * slash b) * γ5 := by noncomm_ring
      _ = -(slash a * slash b * (γ5 * γ5)) := by rw [gamma5_mul_diracSlash]; noncomm_ring
      _ = _ := by rw [γ5_mul_self, mul_one]
  rw [diracReflection_def, diracReflection_def, key, key, eq_neg_of_add_eq_zero_left hef]

/-- The spin matrix of a reflection intertwines the slash of a vector with the slash of its
reflection. -/
theorem diracReflection_mul_slash {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) (v : Vector 3) :
    diracReflection e * slash v =
      slash (LinearMap.BilinForm.reflection η e v) * diracReflection e := by
  have hc : (⟪e, e⟫ₘ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  -- both sides are `∓ (/e /v) γ⁵`, compared with `/e /v + /v /e = 2 e·v` and `/e² = e²`
  have h1 : slash e * slash v = (2 * (⟪e, v⟫ₘ : ℂ)) • 1 - slash v * slash e :=
    eq_sub_of_add_eq (diracSlash_anticomm e v)
  have hR : slash (LinearMap.BilinForm.reflection η e v) * slash e = -(slash e * slash v) := by
    rw [LinearMap.BilinForm.reflection_apply, diracSlash_sub, slash_smul, ← Complex.coe_smul,
      sub_mul, smul_mul_assoc, diracSlash_mul_self, h1]
    simp only [ContinuousLinearMap.toBilinForm_apply]
    push_cast
    match_scalars <;> field_simp
  rw [diracReflection_def, mul_assoc, gamma5_mul_diracSlash, ← mul_assoc, hR]
  noncomm_ring

/-- The spin matrix of a reflection intertwines the mass-shell numerators of a momentum and of its
reflection. -/
theorem diracReflection_mul_diracMassShellNumerator {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (p : Vector 3) (m : ℝ) :
    diracReflection e * diracMassShellNumerator p m =
      diracMassShellNumerator (LinearMap.BilinForm.reflection η e p) m * diracReflection e := by
  simp only [diracMassShellNumerator_def, mul_add, add_mul, diracReflection_mul_slash he,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The spin matrix of a reflection commutes with the mass-shell numerator of a momentum that the
reflection fixes. -/
theorem commute_diracMassShellNumerator_diracReflection {e p : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (hep : ⟪e, p⟫ₘ = 0) (m : ℝ) : Commute (diracMassShellNumerator p m) (diracReflection e) := by
  have h := diracReflection_mul_diracMassShellNumerator he p m
  rw [LinearMap.BilinForm.reflection_apply_of_orthogonal η e _ hep] at h
  exact h.symm

/-- The spin matrix of a reflection maps solutions of the Dirac equation at the momentum `p` to
solutions at the reflected momentum. -/
theorem slash_reflection_mulVec_diracReflection_mulVec {e p : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    {m : ℝ} {ψ : Fin 4 → ℂ} (hψ : slash p *ᵥ ψ = (m : ℂ) • ψ) :
    slash (LinearMap.BilinForm.reflection η e p) *ᵥ (diracReflection e *ᵥ ψ) =
      (m : ℂ) • (diracReflection e *ᵥ ψ) := by
  rw [mulVec_mulVec, ← diracReflection_mul_slash he, ← mulVec_mulVec, hψ, mulVec_smul]

end Reflection

/-! ### The space-time reflection -/

section SpaceTimeReflection

local notation "S" => endEquivMatrix spaceTimeReflectionSpin

/-- The action `ψ ↦ S ψ*` of the space-time reflection `x ↦ -x` on spinors in the Dirac
representation. -/
def spaceTimeReflectionSpinor (ψ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  S *ᵥ star ψ

theorem spaceTimeReflectionSpinor_def (ψ : Fin 4 → ℂ) :
    spaceTimeReflectionSpinor ψ = S *ᵥ star ψ := (rfl)

/-- The action `Γ ↦ S Γ* S` of the space-time reflection on Dirac matrices, a conjugate-linear map
(`star_diracBilinear_spaceTimeReflectionSpinor`). -/
def spaceTimeReflectionConj : Matrix (Fin 4) (Fin 4) ℂ →ₗ⋆[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Γ := S * Γ.map star * S
  map_add' A B := by
    rw [Matrix.map_add star star_add, mul_add, add_mul]
  map_smul' c A := by
    rw [Matrix.map_smul' star c A star_mul', mul_smul_comm, smul_mul_assoc]
    rfl

theorem spaceTimeReflectionConj_apply (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj Γ = S * Γ.map star * S := (rfl)

/-- The change from the chiral to the Dirac basis is real, so the complex conjugation of
endomorphisms in the chiral basis is the entrywise conjugation in the Dirac representation. -/
theorem endEquivMatrix_chiralConj (A : Module.End ℂ Fermion.Dirac) :
    endEquivMatrix (chiralConj A) = (endEquivMatrix A).map star := by
  have hmap (A B : Matrix (Fin 4) (Fin 4) ℂ) : (A * B).map star = A.map star * B.map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  rw [endEquivMatrix_apply, endEquivMatrix_apply, Module.End.toMatrix_chiralConj, hmap, hmap]
  congr 1
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

private lemma endEquivMatrix_spaceTimeReflectionSpin_mul_self : S * S = 1 := by
  rw [← map_mul, spaceTimeReflectionSpin_mul_self, map_one]

@[simp]
theorem spaceTimeReflectionConj_one : spaceTimeReflectionConj 1 = 1 := by
  rw [spaceTimeReflectionConj_apply, Matrix.map_one star (star_zero ℂ) (star_one ℂ), mul_one,
    endEquivMatrix_spaceTimeReflectionSpin_mul_self]

@[simp]
theorem spaceTimeReflectionConj_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    spaceTimeReflectionConj (A * B) = spaceTimeReflectionConj A * spaceTimeReflectionConj B := by
  have hmap : (A * B).map star = A.map star * B.map star := Matrix.map_mul (f := starRingEnd ℂ)
  have hS := endEquivMatrix_spaceTimeReflectionSpin_mul_self
  simp only [spaceTimeReflectionConj_apply, hmap]
  calc S * (A.map star * B.map star) * S = S * A.map star * 1 * B.map star * S := by noncomm_ring
    _ = _ := by rw [← hS]; noncomm_ring

/-- The space-time reflection fixes the slash of every real Lorentz vector. -/
@[simp]
theorem spaceTimeReflectionConj_slash (v : Vector 3) :
    spaceTimeReflectionConj (slash v) = slash v := by
  rw [spaceTimeReflectionConj_apply, slash, ← endEquivMatrix_chiralConj, ← map_mul, ← map_mul,
    spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul]

/-- The space-time reflection fixes the mass-shell numerator. -/
@[simp]
theorem spaceTimeReflectionConj_diracMassShellNumerator (p : Vector 3) (m : ℝ) :
    spaceTimeReflectionConj (diracMassShellNumerator p m) = diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, map_add, map_smulₛₗ, spaceTimeReflectionConj_slash,
    spaceTimeReflectionConj_one, Complex.conj_ofReal]

/-- The space-time reflection preserves the solutions of the Dirac equation at each momentum. -/
theorem slash_mulVec_spaceTimeReflectionSpinor {p : Vector 3} {m : ℝ} {ψ : Fin 4 → ℂ}
    (hψ : slash p *ᵥ ψ = (m : ℂ) • ψ) :
    slash p *ᵥ spaceTimeReflectionSpinor ψ = (m : ℂ) • spaceTimeReflectionSpinor ψ := by
  have hconj : (slash p).map star *ᵥ star ψ = (m : ℂ) • star ψ := by
    have h := congrArg star hψ
    rw [star_smul, Complex.star_def, Complex.conj_ofReal] at h
    rw [← h]
    ext i
    simp [mulVec, dotProduct]
  have hS : slash p * S = S * (slash p).map star := by
    conv_lhs => rw [← spaceTimeReflectionConj_slash p, spaceTimeReflectionConj_apply, mul_assoc,
      endEquivMatrix_spaceTimeReflectionSpin_mul_self, mul_one]
  rw [spaceTimeReflectionSpinor_def, mulVec_mulVec, hS, ← mulVec_mulVec, hconj, mulVec_smul]

/-- The complex conjugate of a Dirac bilinear of two space-time-reflected spinors is the bilinear
of the original spinors with the reflected matrix. -/
theorem star_diracBilinear_spaceTimeReflectionSpinor (ψ' ψ : Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    star (diracBilinear (spaceTimeReflectionSpinor ψ') Γ (spaceTimeReflectionSpinor ψ)) =
      diracBilinear ψ' (spaceTimeReflectionConj Γ) ψ := by
  have hS : S = γ5 * γ2 := by
    rw [spaceTimeReflectionSpin_def, map_mul, ← γ5_eq_endEquivMatrix, ← spaceTime.γ2]
  have hbar : diracBar S = S := by
    rw [hS, diracBar_mul, diracBar_γ5, ← γ_two, diracBar_γ, mul_neg, γ5_mul_γ]
  have hSconj : (S).map star = -S := by
    rw [← endEquivMatrix_chiralConj, chiralConj_spaceTimeReflectionSpin, map_neg]
  have hγ0 : γ0.map star = γ0 := by
    rw [γ0_eq_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmap (A B : Matrix (Fin 4) (Fin 4) ℂ) : (A * B).map star = A.map star * B.map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  have hstar (M : Matrix (Fin 4) (Fin 4) ℂ) :
      star (diracBilinear (star ψ') M (star ψ)) = diracBilinear ψ' (M.map star) ψ := by
    rw [diracBilinear_def, diracBilinear_def, ← hγ0, ← hmap, hγ0]
    simp [dotProduct, mulVec]
  rw [spaceTimeReflectionSpinor_def, spaceTimeReflectionSpinor_def, diracBilinear_mulVec_left,
    diracBilinear_mulVec_right, hbar, hstar, hmap, hmap, hSconj, spaceTimeReflectionConj_apply]
  congr 1
  noncomm_ring

end SpaceTimeReflection

end EpsilonEridani
