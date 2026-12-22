/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.Slash

/-!
# Dirac bilinears on the mass shell

For an on-shell momentum `p` the numerator `/p + m` maps every spinor to a solution of
`/p u = m u` and acts by `2m` on that solution space. Consequently, at nonzero mass,
bilinears restricted to the two solution spaces are determined exactly by their matrices
sandwiched between the outgoing and incoming numerators.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz Lorentz.Vector Matrix spaceTime Fermion.Dirac.Slash

/-- The Dirac numerator `/p + m`. On the mass shell it has image in
the solution space of the Dirac equation. -/
def diracMassShellNumerator (p : Vector 3) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  slash p + (m : ℂ) • 1

theorem diracMassShellNumerator_def (p : Vector 3) (m : ℝ) :
    diracMassShellNumerator p m = slash p + (m : ℂ) • 1 := (rfl)

/-- The numerator is fixed by the Dirac adjoint. -/
@[simp]
theorem diracBar_diracMassShellNumerator (p : Vector 3) (m : ℝ) :
    diracBar (diracMassShellNumerator p m) = diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, diracBar_add, diracBar_smul,
    diracBar_diracSlash, diracBar_one, Complex.star_def, Complex.conj_ofReal]

/-- Clifford multiplication acts by `m` on the image of the numerator on shell. -/
theorem diracSlash_mul_diracMassShellNumerator {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) :
    slash p * diracMassShellNumerator p m = (m : ℂ) • diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, mul_add, mul_smul_comm, mul_one,
    diracSlash_mul_self, hp, Complex.ofReal_pow]
  module

/-- The numerator commutes with the slash and the product equals `m` times the numerator. -/
theorem diracMassShellNumerator_mul_diracSlash {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) :
    diracMassShellNumerator p m * slash p = (m : ℂ) • diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, add_mul, smul_mul_assoc, one_mul,
    diracSlash_mul_self, hp, Complex.ofReal_pow]
  module

/-- Every image of the numerator solves the momentum-space Dirac equation on shell. -/
theorem diracSlash_mulVec_diracMassShellNumerator {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (u : Fin 4 → ℂ) :
    slash p *ᵥ (diracMassShellNumerator p m *ᵥ u) =
      (m : ℂ) • (diracMassShellNumerator p m *ᵥ u) := by
  rw [mulVec_mulVec, diracSlash_mul_diracMassShellNumerator hp, smul_mulVec]

/-- The numerator acts by `2m` on a solution of the Dirac equation. -/
theorem diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq {p : Vector 3} {m : ℝ}
    {u : Fin 4 → ℂ} (hu : slash p *ᵥ u = (m : ℂ) • u) :
    diracMassShellNumerator p m *ᵥ u = (2 * (m : ℂ)) • u := by
  simp only [diracMassShellNumerator_def, add_mulVec, smul_mulVec, one_mulVec, hu,
    mul_smul, two_smul]

/-- Equality of Dirac bilinears on the two on-shell solution spaces implies equality of
the sandwiched matrices, even at zero mass. -/
theorem diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v →
      slash p *ᵥ u = (m : ℂ) • u → diracBilinear v A u = diracBilinear v B u) :
    diracMassShellNumerator p' m * A * diracMassShellNumerator p m =
      diracMassShellNumerator p' m * B * diracMassShellNumerator p m := by
  have he (v u : Fin 4 → ℂ) := h _ _ (diracSlash_mulVec_diracMassShellNumerator hp' v)
    (diracSlash_mulVec_diracMassShellNumerator hp u)
  simp only [diracBilinear_mulVec_left, diracBilinear_mulVec_right,
    diracBar_diracMassShellNumerator, ← mul_assoc] at he
  simp only [diracBilinear_def] at he
  have hm : γ0 * (diracMassShellNumerator p' m * A * diracMassShellNumerator p m) =
      γ0 * (diracMassShellNumerator p' m * B * diracMassShellNumerator p m) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    apply dotProduct_eq
    intro v
    rw [dotProduct_comm _ v, dotProduct_comm _ v]
    simpa only [star_star, mul_assoc] using he (star v) u
  simpa only [← mul_assoc, γ0_mul_γ0, one_mul] using congrArg (γ0 * ·) hm

/-- At nonzero mass, equality of sandwiched matrices is equivalent to equality of all
on-shell Dirac bilinears. -/
theorem diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hm : m ≠ 0)
    {A B : Matrix (Fin 4) (Fin 4) ℂ} :
    diracMassShellNumerator p' m * A * diracMassShellNumerator p m =
        diracMassShellNumerator p' m * B * diracMassShellNumerator p m ↔
      ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v →
        slash p *ᵥ u = (m : ℂ) • u → diracBilinear v A u = diracBilinear v B u := by
  refine ⟨?_, diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq hp hp'⟩
  intro h v u hv hu
  have he : diracBilinear (diracMassShellNumerator p' m *ᵥ v) A
      (diracMassShellNumerator p m *ᵥ u) =
      diracBilinear (diracMassShellNumerator p' m *ᵥ v) B
        (diracMassShellNumerator p m *ᵥ u) := by
    simp only [diracBilinear_mulVec_left, diracBilinear_mulVec_right,
      diracBar_diracMassShellNumerator, ← mul_assoc, h]
  simp only [diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq hv,
    diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq hu, diracBilinear_smul_left,
    diracBilinear_smul_right, star_mul, star_ofNat, Complex.star_def, Complex.conj_ofReal,
    ← mul_assoc] at he
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hmC) hmC) two_ne_zero) he

/-- A linear family of vertices between the outgoing and incoming Dirac numerators. -/
def diracMassShellSandwich {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (p p' : Vector 3) (m : ℝ) (V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) :
    C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.mulLeftRight ℂ (diracMassShellNumerator p' m,
    diracMassShellNumerator p m)).comp V

@[simp]
theorem diracMassShellSandwich_apply {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (p p' : Vector 3) (m : ℝ) (V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) (c : C) :
    diracMassShellSandwich p p' m V c =
      diracMassShellNumerator p' m * V c * diracMassShellNumerator p m := (rfl)

/-- An injective sandwiched vertex family has unique coefficients on the physical spinor spaces. -/
theorem diracMassShellSandwich_coeff_eq {C : Type*} [AddCommMonoid C] [Module ℂ C]
    {p p' : Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    {V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hi : Function.Injective (diracMassShellSandwich p p' m V)) {c c' : C}
    (h : ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v →
      slash p *ᵥ u = (m : ℂ) • u → diracBilinear v (V c) u = diracBilinear v (V c') u) :
    c = c' := by
  apply hi
  simp only [diracMassShellSandwich_apply]
  exact diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq hp hp' h

/-- The linear equivalence extracting coefficients from an injective sandwiched vertex family. -/
def diracMassShellDecomposition {C : Type*} [AddCommMonoid C] [Module ℂ C]
    {p p' : Vector 3} {m : ℝ} {V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hi : Function.Injective (diracMassShellSandwich p p' m V)) :
    C ≃ₗ[ℂ] LinearMap.range (diracMassShellSandwich p p' m V) :=
  LinearEquiv.ofInjective _ hi

/-- Synthesis by the decomposition equivalence gives the sandwiched vertex matrix. -/
@[simp]
theorem coe_diracMassShellDecomposition_apply {C : Type*} [AddCommMonoid C] [Module ℂ C]
    {p p' : Vector 3} {m : ℝ} {V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hi : Function.Injective (diracMassShellSandwich p p' m V)) (c : C) :
    (diracMassShellDecomposition hi c : Matrix (Fin 4) (Fin 4) ℂ) =
      diracMassShellSandwich p p' m V c := by
  rw [diracMassShellDecomposition, LinearEquiv.ofInjective_apply]

/-- At nonzero mass a matrix with vanishing mass-shell sandwich has zero bilinear on every
pair of physical spinors. -/
theorem diracBilinear_eq_zero_of_diracMassShellNumerator_mul_eq_zero {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hm : m ≠ 0)
    {A : Matrix (Fin 4) (Fin 4) ℂ}
    (h : diracMassShellNumerator p' m * A * diracMassShellNumerator p m = 0)
    {v u : Fin 4 → ℂ} (hv : slash p' *ᵥ v = (m : ℂ) • v)
    (hu : slash p *ᵥ u = (m : ℂ) • u) : diracBilinear v A u = 0 := by
  have he := (diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq hp hp' hm).1
    (h.trans (by simp only [mul_zero, zero_mul] :
      0 = diracMassShellNumerator p' m * (0 : Matrix (Fin 4) (Fin 4) ℂ) *
        diracMassShellNumerator p m)) v u hv hu
  simpa only [diracBilinear_zero] using he

end EpsilonEridani
