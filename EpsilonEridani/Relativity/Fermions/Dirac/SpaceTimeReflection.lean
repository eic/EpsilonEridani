/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
import EpsilonEridani.Mathematics.Algebra.Group.Basic

/-!
# Spin action of the space-time reflection

The space-time reflection `x ↦ -x` (the product `PT` of parity and time reversal) is antiunitary.
On a Dirac field it acts by `ψ(x) ↦ S ψ*(-x)`, where `ψ*` is the field with complex-conjugated
chiral components and `S` is a fixed spin matrix. The Dirac equation `(i /∂ - m) ψ = 0` is
preserved when `S⁻¹ γ^μ S` is the complex conjugate of `γ^μ` for every `μ`: the
reflection of the coordinates reverses `∂`, the complex conjugation reverses `i`, and the mass
term is untouched. In the chiral basis `γ⁰`, `γ¹`, `γ³` are real and `γ²` is imaginary, so this
asks for `S` to commute with the first three and anticommute with `γ²`. This module takes

  `S = γ⁵ γ² = i γ⁰ γ¹ γ³`,

the product of the parity matrix `γ⁰` and the time-reversal matrix `γ¹ γ³` of Peskin and
Schroeder, up to a phase (`spaceTimeReflectionSpin_eq_I_smul`). It is a self-adjoint involution
(`spaceTimeReflectionSpin_mul_self`, `chiralAdjoint_spaceTimeReflectionSpin`), and conjugation by
it undoes the complex conjugation of every Clifford multiplication by a real Lorentz vector
(`spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul`) while reversing chirality
(`chiralConj_gamma5`, `spaceTimeReflectionSpin_mul_gamma5_mul`).

Under an antiunitary symmetry whose spin action is `S`, the spin insertion `A` of a quark bilinear
`\bar{ψ} Γ ψ`, `A = γ⁰ Γ`, is carried to `S * chiralConj A * S`
(`chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul`). For the three leading-twist Dirac
structures of parton physics this is a sign:

* `γ⁺`, more generally `/v` for a real vector `v`, is fixed,
* `γ⁺ γ⁵`, more generally `/v γ⁵`, changes sign,
* `i σ^{j+} γ⁵`, more generally `i σ^{vw} γ⁵`, changes sign,

and the insertion `γ⁰ Γ` transforms with the same sign
(`chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul`). These signs enter the
space-time reflection law of the quark correlator, which relates the two staple-shaped gauge links
between space-time-reflected hadron states
(`EpsilonEridani.Particles.Parton.GTMD.Correlator.SpaceTimeReflection`).

## Main definitions

* `spaceTimeReflectionSpin`: the spin matrix `γ⁵ γ²` of the space-time reflection.

## Main statements

* `spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul`: `S (/v)* S = /v` for real `v`.
* `spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul`: `S (i σ^{vw})* S = i σ^{vw}` for
  real `v`, `w`.
* `spaceTimeReflectionSpin_mul_gamma5_mul`: `S γ⁵ S = -γ⁵`, with `γ⁵` real.
* `chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul`: `(S† A S)* = S A* S`.
* `spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul`,
  `spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul_gamma5_mul`: the axial and
  tensor structures change sign.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley
  (1995), §3.6: the spin matrices `γ⁰` of parity and `γ¹ γ³` of time reversal, and the
  transformation of the Dirac bilinears.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323, §2: the time-reversal constraint on the
  generalized quark correlator.
-/

public section

noncomputable section

namespace EpsilonEridani

open Fermion Fermion.Dirac Matrix Complex

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis

/-- The spin matrix `γ⁵ γ² = i γ⁰ γ¹ γ³` of the space-time reflection `x ↦ -x`, the product of the
spin matrices of parity and of time reversal up to a phase. -/
def spaceTimeReflectionSpin : Module.End ℂ Dirac :=
  gamma5 * gamma (Sum.inr 1)

theorem spaceTimeReflectionSpin_def : spaceTimeReflectionSpin = gamma5 * gamma (Sum.inr 1) :=
  (rfl)

/-- The chiral matrix of the space-time reflection spin matrix. -/
theorem toMatrix_spaceTimeReflectionSpin :
    mat spaceTimeReflectionSpin = !![0, 0, 0, I; 0, 0, -I, 0; 0, I, 0, 0; -I, 0, 0, 0] := by
  rw [spaceTimeReflectionSpin_def, LinearMap.toMatrix_mul, gamma5_toMatrix, gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The space-time reflection spin matrix is `i γ⁰ γ¹ γ³`, the product of the parity matrix `γ⁰`
and the time-reversal matrix `γ¹ γ³` times `i`. -/
theorem spaceTimeReflectionSpin_eq_I_smul :
    spaceTimeReflectionSpin = I • (gamma (Sum.inl 0) * gamma (Sum.inr 0) * gamma (Sum.inr 2)) := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [toMatrix_spaceTimeReflectionSpin, map_smul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
    gamma_toMatrix, gamma_toMatrix, gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The space-time reflection spin matrix is an involution. -/
@[simp]
theorem spaceTimeReflectionSpin_mul_self :
    spaceTimeReflectionSpin * spaceTimeReflectionSpin = 1 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [LinearMap.toMatrix_mul, toMatrix_spaceTimeReflectionSpin, LinearMap.toMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The space-time reflection spin matrix is self-adjoint. -/
@[simp]
theorem chiralAdjoint_spaceTimeReflectionSpin :
    chiralAdjoint spaceTimeReflectionSpin = spaceTimeReflectionSpin := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [Module.End.toMatrix_chiralAdjoint, toMatrix_spaceTimeReflectionSpin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The space-time reflection spin matrix is imaginary in the chiral basis. -/
@[simp]
theorem chiralConj_spaceTimeReflectionSpin :
    chiralConj spaceTimeReflectionSpin = -spaceTimeReflectionSpin := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [Module.End.toMatrix_chiralConj, map_neg, toMatrix_spaceTimeReflectionSpin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Space-time reflection of the gamma matrices.** Conjugation by `S` undoes the complex
conjugation of each `γ^μ`: `S (γ^μ)* S = γ^μ`. -/
@[simp]
theorem spaceTimeReflectionSpin_mul_chiralConj_gamma_mul (μ : Fin 1 ⊕ Fin 3) :
    spaceTimeReflectionSpin * chiralConj (gamma μ) * spaceTimeReflectionSpin = gamma μ := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Module.End.toMatrix_chiralConj,
    toMatrix_spaceTimeReflectionSpin, gamma_toMatrix]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- **Space-time reflection of Clifford multiplication.** For every real Lorentz vector `v`,
conjugation by `S` undoes the complex conjugation of `/v`: `S (/v)* S = /v`. -/
@[simp]
theorem spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul (v : Lorentz.Vector) :
    spaceTimeReflectionSpin * chiralConj (gammaMatrix v) * spaceTimeReflectionSpin =
      gammaMatrix v := by
  simp only [gammaMatrix_eq_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Complex.coe_smul,
    chiralConj_smul, Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc,
    spaceTimeReflectionSpin_mul_chiralConj_gamma_mul]

/-- **Space-time reflection reverses chirality**: `S γ⁵ S = -γ⁵`. Since `γ⁵` is real in the chiral
basis (`chiralConj_gamma5`), this is `S (γ⁵)* S = -γ⁵`. -/
@[simp]
theorem spaceTimeReflectionSpin_mul_gamma5_mul :
    spaceTimeReflectionSpin * gamma5 * spaceTimeReflectionSpin = -gamma5 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, map_neg, toMatrix_spaceTimeReflectionSpin,
    gamma5_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- **The spin insertion under space-time reflection.** The complex conjugate of the congruence
`S† A S` of a spin insertion `A` by the space-time reflection spin matrix is `S A* S`. This is
the form in which the insertion enters the space-time reflection of the quark correlator. -/
theorem chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul (A : Module.End ℂ Dirac) :
    chiralConj (chiralAdjoint spaceTimeReflectionSpin * (A * spaceTimeReflectionSpin)) =
      spaceTimeReflectionSpin * chiralConj A * spaceTimeReflectionSpin := by
  simp [mul_assoc]

/-- **The insertion `γ⁰ Γ` under space-time reflection.** The spin insertion `γ⁰ Γ` of a bilinear
`\bar{ψ} Γ ψ` transforms like the Dirac structure `Γ`: `(S† γ⁰ Γ S)* = γ⁰ (S Γ* S)`. -/
theorem chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul_gamma_inl_zero_mul
    (Γ : Module.End ℂ Dirac) :
    chiralConj (chiralAdjoint spaceTimeReflectionSpin *
        (gamma (Sum.inl 0) * Γ * spaceTimeReflectionSpin)) =
      gamma (Sum.inl 0) * (spaceTimeReflectionSpin * chiralConj Γ * spaceTimeReflectionSpin) := by
  rw [chiralConj_chiralAdjoint_spaceTimeReflectionSpin_mul, Module.End.chiralConj_mul,
    mul_mul_mul_of_mul_self_eq_one spaceTimeReflectionSpin_mul_self,
    spaceTimeReflectionSpin_mul_chiralConj_gamma_mul]

/-- **The axial structure is odd under space-time reflection**: `S (/v γ⁵)* S = -(/v γ⁵)` for
every real Lorentz vector `v`; for `v = n₋` this is the helicity structure `γ⁺ γ⁵`. -/
theorem spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul (v : Lorentz.Vector) :
    spaceTimeReflectionSpin * chiralConj (gammaMatrix v * gamma5) * spaceTimeReflectionSpin =
      -(gammaMatrix v * gamma5) := by
  rw [Module.End.chiralConj_mul, mul_mul_mul_of_mul_self_eq_one spaceTimeReflectionSpin_mul_self,
    spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul, chiralConj_gamma5,
    spaceTimeReflectionSpin_mul_gamma5_mul, mul_neg]

/-- The vector structure `/v` is carried by space-time reflection to the multiple `1 • /v` of
itself: the form `S Γ* S = c • Γ`, with `c = 1`, of
`spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul`. -/
theorem spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_eq_one_smul (v : Lorentz.Vector) :
    spaceTimeReflectionSpin * chiralConj (gammaMatrix v) * spaceTimeReflectionSpin =
      (1 : ℂ) • gammaMatrix v := by
  rw [one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul]

/-- The axial structure `/v γ⁵` is carried by space-time reflection to the multiple
`(-1) • (/v γ⁵)` of itself: the form `S Γ* S = c • Γ`, with `c = -1`, of
`spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul`. -/
theorem spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul_eq_neg_one_smul
    (v : Lorentz.Vector) :
    spaceTimeReflectionSpin * chiralConj (gammaMatrix v * gamma5) * spaceTimeReflectionSpin =
      (-1 : ℂ) • (gammaMatrix v * gamma5) := by
  rw [neg_one_smul, spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul]

/-- **The spin tensor under space-time reflection**: `S (i σ^{vw})* S = i σ^{vw}` for all real
Lorentz vectors `v`, `w`. Since `i σ^{vw} = -(1/2) [/v, /w]` has real coefficients, it is fixed
like `/v` and `/w`. -/
theorem spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul (v w : Lorentz.Vector) :
    spaceTimeReflectionSpin * chiralConj (I • sigmaMatrix v w) * spaceTimeReflectionSpin =
      I • sigmaMatrix v w := by
  have h : I • sigmaMatrix v w = ((-1 / 2 : ℝ) : ℂ) •
      (gammaMatrix v * gammaMatrix w - gammaMatrix w * gammaMatrix v) := by
    rw [sigmaMatrix_def, smul_smul]
    congr 1
    field_simp
    simp
  rw [h]
  simp [Module.End.chiralConj_mul,
    mul_mul_mul_of_mul_self_eq_one spaceTimeReflectionSpin_mul_self, mul_sub, sub_mul]

/-- **The tensor structure is odd under space-time reflection**: `S (i σ^{vw} γ⁵)* S = -(i σ^{vw}
γ⁵)` for all real Lorentz vectors `v`, `w`; for `w = n₋` and transverse `v` this is the
transversity structure `i σ^{j+} γ⁵`. -/
theorem spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul_gamma5_mul
    (v w : Lorentz.Vector) :
    spaceTimeReflectionSpin * chiralConj (I • sigmaMatrix v w * gamma5) *
        spaceTimeReflectionSpin = -(I • sigmaMatrix v w * gamma5) := by
  rw [Module.End.chiralConj_mul, mul_mul_mul_of_mul_self_eq_one spaceTimeReflectionSpin_mul_self,
    spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul, chiralConj_gamma5,
    spaceTimeReflectionSpin_mul_gamma5_mul, mul_neg]

end EpsilonEridani
