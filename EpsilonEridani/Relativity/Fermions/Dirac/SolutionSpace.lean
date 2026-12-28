/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.DiscreteSymmetry
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Sesquilinear forms on the solutions of the Dirac equation

The solutions of `/p u = m u` form the subspace `diracSolutionSpace p m` of the spinors. They label
the states of a spin-half particle of momentum `p` and mass `m`, so a matrix element between two
such states is a sesquilinear form on `diracSolutionSpace p' m` and `diracSolutionSpace p m`,
conjugate-linear in the outgoing spinor.

A matrix `Γ` defines the form `ubar' Γ u` (`diracBilinearForm`). At nonzero mass and on the mass
shell every form is of this kind (`diracBilinearForm_surjective`), and two matrices define the same
form exactly when they agree between the numerators `/p' + m` and `/p + m`
(`diracBilinearForm_eq_iff`). So the classification of the matrix elements is that of the
sandwiched matrices.

The spin matrix `/e γ⁵` of a reflection acts on the solutions at every momentum orthogonal to `e`
(`diracReflectionSolution`). Reflecting both spinors conjugates the matrix of a form by `/e γ⁵`
(`diracBilinearForm_diracReflectionSolution`).

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley
  (1995), §§3.3 and 3.6.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz Lorentz.Vector Matrix spaceTime Fermion.Dirac.Slash

/-- The solutions `u` of the momentum-space Dirac equation `/p u = m u`. -/
def diracSolutionSpace (p : Vector 3) (m : ℝ) : Submodule ℂ (Fin 4 → ℂ) :=
  Module.End.eigenspace (slash p).mulVecLin (m : ℂ)

@[simp]
theorem mem_diracSolutionSpace_iff {p : Vector 3} {m : ℝ} {u : Fin 4 → ℂ} :
    u ∈ diracSolutionSpace p m ↔ slash p *ᵥ u = (m : ℂ) • u := by
  rw [diracSolutionSpace, Module.End.mem_eigenspace_iff, mulVecLin_apply]

variable {p p' : Vector 3} {m : ℝ}

/-! ### Dirac bilinears as sesquilinear forms -/

/-- The sesquilinear form `(v, u) ↦ vbar Γ u` on the solutions of the Dirac equation at the outgoing
momentum `p'` and the incoming momentum `p`, as a linear map of the matrix `Γ`. -/
def diracBilinearForm (p p' : Vector 3) (m : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ]
      (diracSolutionSpace p' m →ₗ⋆[ℂ] diracSolutionSpace p m →ₗ[ℂ] ℂ) where
  toFun Γ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v u => diracBilinear v Γ u) (by simp) (by simp) (by simp) (by simp)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem diracBilinearForm_apply (Γ : Matrix (Fin 4) (Fin 4) ℂ) (v : diracSolutionSpace p' m)
    (u : diracSolutionSpace p m) :
    diracBilinearForm p p' m Γ v u = diracBilinear v Γ u := (rfl)

/-- At nonzero mass two matrices define the same form on the on-shell spinors exactly when they
agree between the mass-shell numerators. -/
theorem diracBilinearForm_eq_iff (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hm : m ≠ 0)
    {Γ Γ' : Matrix (Fin 4) (Fin 4) ℂ} :
    diracBilinearForm p p' m Γ = diracBilinearForm p p' m Γ' ↔
      diracMassShellNumerator p' m * Γ * diracMassShellNumerator p m =
        diracMassShellNumerator p' m * Γ' * diracMassShellNumerator p m := by
  rw [diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq hp hp' hm]
  simp only [LinearMap.ext_iff, diracBilinearForm_apply, Subtype.forall,
    mem_diracSolutionSpace_iff]
  exact ⟨fun h v u hv hu => h v hv u hu, fun h v hv u hu => h v u hv hu⟩

/-- The numerator `/p + m` of an on-shell momentum as a linear map from the spinors to the solutions
of the Dirac equation. -/
def diracMassShellNumeratorToSolutionSpace (hp : ⟪p, p⟫ₘ = m ^ 2) :
    (Fin 4 → ℂ) →ₗ[ℂ] diracSolutionSpace p m :=
  (diracMassShellNumerator p m).mulVecLin.codRestrict _ fun u =>
    mem_diracSolutionSpace_iff.2 (diracSlash_mulVec_diracMassShellNumerator hp u)

@[simp]
theorem coe_diracMassShellNumeratorToSolutionSpace_apply (hp : ⟪p, p⟫ₘ = m ^ 2) (u : Fin 4 → ℂ) :
    (diracMassShellNumeratorToSolutionSpace hp u : Fin 4 → ℂ) =
      diracMassShellNumerator p m *ᵥ u := (rfl)

/-- On a solution of the Dirac equation the numerator acts by `2m`. -/
theorem diracMassShellNumeratorToSolutionSpace_coe (hp : ⟪p, p⟫ₘ = m ^ 2)
    (u : diracSolutionSpace p m) :
    diracMassShellNumeratorToSolutionSpace hp u = (2 * (m : ℂ)) • u :=
  Subtype.ext (diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq
    (mem_diracSolutionSpace_iff.1 u.property))

/-- **Every matrix element between spin-half states is a Dirac bilinear.** At nonzero mass and on
the mass shell every sesquilinear form on the outgoing and incoming solutions of the Dirac equation
is `(v, u) ↦ vbar Γ u` for some matrix `Γ`. -/
theorem diracBilinearForm_surjective (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hm : m ≠ 0) : Function.Surjective (diracBilinearForm p p' m) := by
  intro B
  have hmC : 2 * (m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hm)
  -- extend `B` to all spinors by the numerators, and read off its matrix
  let C : (Fin 4 → ℂ) →ₗ⋆[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    (B.comp (diracMassShellNumeratorToSolutionSpace hp')).compl₂
      (diracMassShellNumeratorToSolutionSpace hp)
  let A : Matrix (Fin 4) (Fin 4) ℂ := LinearMap.toMatrixₛₗ₂' ℂ C
  have hC (v u : Fin 4 → ℂ) : star v ⬝ᵥ A *ᵥ u = C v u := by
    rw [← Matrix.toLinearMapₛₗ₂'_toMatrix' (R := ℂ) (starRingEnd ℂ) (RingHom.id ℂ) C,
      Matrix.toLinearMapₛₗ₂'_apply]
    simp [A, dotProduct, mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  refine ⟨((2 * (m : ℂ)) * (2 * (m : ℂ)))⁻¹ • (γ0 * A), ?_⟩
  ext v u
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, diracBilinearForm_apply,
    diracBilinear_def, ← mul_assoc γ0, γ0_mul_γ0, one_mul, hC, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hmC hmC)]
  simp [C, diracMassShellNumeratorToSolutionSpace_coe, mul_assoc, map_ofNat (starRingEnd ℂ) 2]

/-! ### Reflections -/

section Reflection

variable {e : Vector 3}

/-- The spin matrix `/e γ⁵` of a reflection as an endomorphism of the solutions of the Dirac
equation at a momentum orthogonal to `e`, which the reflection fixes. -/
def diracReflectionSolution (h : ⟪e, p⟫ₘ = 0) (m : ℝ) :
    diracSolutionSpace p m →ₗ[ℂ] diracSolutionSpace p m :=
  (diracReflection e).mulVecLin.restrict fun u hu => by
    rw [mem_diracSolutionSpace_iff] at hu ⊢
    rw [mulVecLin_apply, mulVec_mulVec, ← (commute_diracReflection_diracSlash h).eq,
      ← mulVec_mulVec, hu, mulVec_smul]

@[simp]
theorem coe_diracReflectionSolution_apply (h : ⟪e, p⟫ₘ = 0) (u : diracSolutionSpace p m) :
    (diracReflectionSolution h m u : Fin 4 → ℂ) = diracReflection e *ᵥ u := (rfl)

/-- The form of a matrix on two reflected spinors is the form of the conjugated matrix. -/
theorem diracBilinearForm_diracReflectionSolution (hp : ⟪e, p⟫ₘ = 0) (hp' : ⟪e, p'⟫ₘ = 0)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (v : diracSolutionSpace p' m) (u : diracSolutionSpace p m) :
    diracBilinearForm p p' m Γ (diracReflectionSolution hp' m v)
        (diracReflectionSolution hp m u) =
      diracBilinearForm p p' m (diracReflection e * Γ * diracReflection e) v u := by
  simp only [diracBilinearForm_apply, coe_diracReflectionSolution_apply,
    diracBilinear_diracReflection_mulVec]

end Reflection

end EpsilonEridani
