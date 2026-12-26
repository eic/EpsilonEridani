/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.DiscreteSymmetry

/-!
# The symmetries of the energy-momentum tensor of a spin-half target

The matrix elements `ψbar' Γ^{μν} ψ` of a part of the symmetric energy-momentum tensor between
states of a spin-half particle are constrained by Lorentz covariance, parity, time reversal and
hermiticity. This file states these constraints for a family of vertices `Γ K`, one for each elastic
transition `K : p → p'`, and shows that the decomposition into gravitational form factors satisfies
them.

* `SpinHalf.HasEnergyMomentumSymmetries Γ` says that the target has spin one half and is the
  conjunction of the constraints, imposed only on matrix elements between on-shell spinors. For a
  given target it depends only on those (`SpinHalf.HasEnergyMomentumSymmetries.congr`). Lorentz
  covariance and parity together are covariance under the reflections in space-like vectors, which
  act on transitions by `ElasticKinematics.reflect` and on spinors by `diracReflection`. Parity and
  time reversal together are the antiunitary space-time reflection
  `spaceTimeReflectionSpinor`, which fixes every momentum.
* The constraints are real-linear: for a spin-half target the vertices that satisfy them are closed
  under sums and real multiples (`SpinHalf.HasEnergyMomentumSymmetries.add`,
  `SpinHalf.HasEnergyMomentumSymmetries.smul`), so the total of the parts satisfies them when each
  part does (`SpinHalf.HasEnergyMomentumSymmetries.sum`).
* `SpinHalf.formFactorVertex` is covariant under reflections
  (`SpinHalf.diracReflection_mul_formFactorVertex_mul_diracReflection`), its Dirac bar is the vertex
  of the exchanged transition (`SpinHalf.diracBar_formFactorVertex`), and it is fixed by the
  space-time reflection (`SpinHalf.spaceTimeReflectionConj_formFactorVertex`). With real functions
  of `Q²` as coefficients it therefore has the symmetries for a spin-half target
  (`SpinHalf.hasEnergyMomentumSymmetries_formFactorVertex`).

That conversely every vertex with the symmetries has this form on the mass shell is shown in
`EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Existence`.

## References

* X. Ji, *Gauge-invariant decomposition of nucleon spin*, Phys. Rev. Lett. **78** (1997) 610
  (arXiv:hep-ph/9603249).
* M. V. Polyakov and P. Schweitzer, *Forces inside hadrons: pressure, surface tension, mechanical
  radius, and all that*, Int. J. Mod. Phys. A **33** (2018) 1830025 (arXiv:1805.06596), §2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Hadron
namespace GravitationalFormFactors

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac Fermion.Dirac.Slash
open scoped NNReal

variable {T : Target}

namespace SpinHalf

open ElasticKinematics Particles.OnShellPair

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))
local notation "ρ" => LinearMap.BilinForm.reflection η

/-- A family `Γ K` of tensor vertices, one for each elastic transition `K : p → p'` of the target
and contracted with two Lorentz vectors as `Γ^{μν} v_μ w_ν`, has the symmetries of the matrix
elements `ψbar' Γ^{μν} ψ` of the symmetric energy-momentum tensor between states of a spin-half
particle. The target has spin one half, `T.twiceSpin = 1`, and every other condition is imposed only
between on-shell spinors, `/p ψ = M ψ` and `/p' ψ' = M ψ'`, where the matrix elements are defined;
off the mass shell `Γ K` is unconstrained.

Lorentz covariance and parity are the single condition `reflect`, covariance under the reflections
in space-like vectors: parity is the product of the reflections in the three spatial axes, and a
rotation or a boost is a product of two reflections. No dependence of `Γ K` on `K` beyond these
conditions is assumed. -/
structure HasEnergyMomentumSymmetries
    (Γ : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) :
    Prop where
  /-- The target has spin one half. -/
  twiceSpin_eq_one : T.twiceSpin = 1
  /-- The tensor is symmetric, `ψbar' Γ^{μν} ψ = ψbar' Γ^{νμ} ψ`. -/
  symm : ∀ K v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
    slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
    diracBilinear ψ' (Γ K v w) ψ = diracBilinear ψ' (Γ K w v) ψ
  /-- Covariance under the reflection in a space-like vector `e`, which acts on spinors by
  `/e γ⁵`. The factor `-e² > 0` is the square of that matrix, and is one for a unit vector. -/
  reflect : ∀ K (e : Vector 3) (he : ⟪e, e⟫ₘ < 0) v w (ψ' ψ : Fin 4 → ℂ),
    slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
    diracBilinear (diracReflection e *ᵥ ψ') (Γ (K.reflect e he) (ρ e v) (ρ e w))
      (diracReflection e *ᵥ ψ) = (-(⟪e, e⟫ₘ : ℂ)) * diracBilinear ψ' (Γ K v w) ψ
  /-- The energy-momentum tensor is hermitian: exchanging the two states conjugates the matrix
  element. -/
  hermitian : ∀ K v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
    slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
    diracBilinear ψ (Γ K.swap v w) ψ' = star (diracBilinear ψ' (Γ K v w) ψ)
  /-- Invariance under the space-time reflection, parity times time reversal. It is antiunitary,
  fixes the momenta, and leaves a tensor of even rank unchanged. -/
  spaceTimeReflection : ∀ K v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
    slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
    diracBilinear (spaceTimeReflectionSpinor ψ') (Γ K v w) (spaceTimeReflectionSpinor ψ) =
      star (diracBilinear ψ' (Γ K v w) ψ)

/-- Having the symmetries depends only on the matrix elements between on-shell spinors. -/
theorem HasEnergyMomentumSymmetries.congr
    {Γ Γ' : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ : HasEnergyMomentumSymmetries Γ)
    (h : ∀ K v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
      slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
      diracBilinear ψ' (Γ' K v w) ψ = diracBilinear ψ' (Γ K v w) ψ) :
    HasEnergyMomentumSymmetries Γ' where
  twiceSpin_eq_one := hΓ.twiceSpin_eq_one
  symm K v w ψ' ψ hψ' hψ := by
    rw [h K v w ψ' ψ hψ' hψ, h K w v ψ' ψ hψ' hψ, hΓ.symm K v w ψ' ψ hψ' hψ]
  reflect K e he v w ψ' ψ hψ' hψ := by
    rw [h K v w ψ' ψ hψ' hψ, ← hΓ.reflect K e he v w ψ' ψ hψ' hψ]
    refine h (K.reflect e he) _ _ _ _ ?_ ?_
    · rw [toOnShellPair_reflect, pPrime_reflect]
      exact diracSlash_reflection_mulVec_diracReflection_mulVec he.ne hψ'
    · rw [toOnShellPair_reflect, p_reflect]
      exact diracSlash_reflection_mulVec_diracReflection_mulVec he.ne hψ
  hermitian K v w ψ' ψ hψ' hψ := by
    rw [h K v w ψ' ψ hψ' hψ, ← hΓ.hermitian K v w ψ' ψ hψ' hψ]
    refine h K.swap v w ψ ψ' ?_ ?_
    · rw [toOnShellPair_swap, pPrime_swap]
      exact hψ
    · rw [toOnShellPair_swap, p_swap]
      exact hψ'
  spaceTimeReflection K v w ψ' ψ hψ' hψ := by
    rw [h K v w ψ' ψ hψ' hψ, ← hΓ.spaceTimeReflection K v w ψ' ψ hψ' hψ]
    exact h K v w _ _ (diracSlash_mulVec_spaceTimeReflectionSpinor hψ')
      (diracSlash_mulVec_spaceTimeReflectionSpinor hψ)

/-! ### The symmetries are linear conditions -/

/-- For a spin-half target the zero vertex has the symmetries. -/
theorem hasEnergyMomentumSymmetries_zero (hT : T.twiceSpin = 1) :
    HasEnergyMomentumSymmetries
      (0 : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) where
  twiceSpin_eq_one := hT
  symm K v w ψ' ψ _ _ := by simp
  reflect K e he v w ψ' ψ _ _ := by simp
  hermitian K v w ψ' ψ _ _ := by simp
  spaceTimeReflection K v w ψ' ψ _ _ := by simp

namespace HasEnergyMomentumSymmetries

variable {Γ Γ' : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}

/-- The sum of two vertices with the symmetries has the symmetries. -/
theorem add (hΓ : HasEnergyMomentumSymmetries Γ) (hΓ' : HasEnergyMomentumSymmetries Γ') :
    HasEnergyMomentumSymmetries (Γ + Γ') where
  twiceSpin_eq_one := hΓ.twiceSpin_eq_one
  symm K v w ψ' ψ hψ' hψ := by
    simp only [Pi.add_apply, LinearMap.add_apply, diracBilinear_add,
      hΓ.symm K v w ψ' ψ hψ' hψ, hΓ'.symm K v w ψ' ψ hψ' hψ]
  reflect K e he v w ψ' ψ hψ' hψ := by
    simp only [Pi.add_apply, LinearMap.add_apply, diracBilinear_add, mul_add,
      hΓ.reflect K e he v w ψ' ψ hψ' hψ, hΓ'.reflect K e he v w ψ' ψ hψ' hψ]
  hermitian K v w ψ' ψ hψ' hψ := by
    simp only [Pi.add_apply, LinearMap.add_apply, diracBilinear_add, star_add,
      hΓ.hermitian K v w ψ' ψ hψ' hψ, hΓ'.hermitian K v w ψ' ψ hψ' hψ]
  spaceTimeReflection K v w ψ' ψ hψ' hψ := by
    simp only [Pi.add_apply, LinearMap.add_apply, diracBilinear_add, star_add,
      hΓ.spaceTimeReflection K v w ψ' ψ hψ' hψ, hΓ'.spaceTimeReflection K v w ψ' ψ hψ' hψ]

/-- A real multiple of a vertex with the symmetries has the symmetries. The factor has to be real:
hermiticity and the space-time reflection are conjugate-linear conditions. -/
theorem smul (hΓ : HasEnergyMomentumSymmetries Γ) (c : ℝ) :
    HasEnergyMomentumSymmetries (c • Γ) where
  twiceSpin_eq_one := hΓ.twiceSpin_eq_one
  symm K v w ψ' ψ hψ' hψ := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, ← Complex.coe_smul, diracBilinear_smul,
      hΓ.symm K v w ψ' ψ hψ' hψ]
  reflect K e he v w ψ' ψ hψ' hψ := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, ← Complex.coe_smul, diracBilinear_smul,
      hΓ.reflect K e he v w ψ' ψ hψ' hψ, mul_left_comm]
  hermitian K v w ψ' ψ hψ' hψ := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, ← Complex.coe_smul, diracBilinear_smul,
      hΓ.hermitian K v w ψ' ψ hψ' hψ, star_mul', Complex.star_def, Complex.conj_ofReal]
  spaceTimeReflection K v w ψ' ψ hψ' hψ := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, ← Complex.coe_smul, diracBilinear_smul,
      hΓ.spaceTimeReflection K v w ψ' ψ hψ' hψ, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- The negative of a vertex with the symmetries has the symmetries. -/
theorem neg (hΓ : HasEnergyMomentumSymmetries Γ) : HasEnergyMomentumSymmetries (-Γ) :=
  (hΓ.smul (-1)).congr fun K v w ψ' ψ _ _ => by simp

/-- The difference of two vertices with the symmetries has the symmetries. -/
theorem sub (hΓ : HasEnergyMomentumSymmetries Γ) (hΓ' : HasEnergyMomentumSymmetries Γ') :
    HasEnergyMomentumSymmetries (Γ - Γ') :=
  (hΓ.add hΓ'.neg).congr fun K v w ψ' ψ _ _ => by simp [sub_eq_add_neg]

/-- For a spin-half target the sum over a finite set of parts has the symmetries when each part
does. The spin is a separate hypothesis because the set may be empty. -/
theorem sum {ι : Type*} (hT : T.twiceSpin = 1) {s : Finset ι}
    {Γ : ι → ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ : ∀ a ∈ s, HasEnergyMomentumSymmetries (Γ a)) :
    HasEnergyMomentumSymmetries (∑ a ∈ s, Γ a) :=
  Finset.sum_induction Γ _ (fun _ _ => add) (hasEnergyMomentumSymmetries_zero hT) hΓ

end HasEnergyMomentumSymmetries

section Transition

variable (K : ElasticKinematics T 3)

local notation "N'" => diracMassShellNumerator K.pPrime T.mass
local notation "N" => diracMassShellNumerator K.p T.mass

/-! ### The decomposition is covariant -/

/-- Reflection covariance of the decomposition. -/
theorem diracReflection_mul_formFactorVertex_mul_diracReflection {e : Vector 3}
    (he : ⟪e, e⟫ₘ < 0) (A B C Cbar : ℝ) (v w : Vector 3) :
    diracReflection e * formFactorVertex (K.reflect e he) A B C Cbar (ρ e v) (ρ e w) *
        diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • formFactorVertex K A B C Cbar v w := by
  have hU (a : Vector 3) : diracReflection e * slash (ρ e a) = slash a * diracReflection e := by
    rw [diracReflection_mul_diracSlash he.ne, LinearMap.BilinForm.reflection_reflection_apply]
  have hs (a : Vector 3) : diracReflection e * slash (ρ e a) * diracReflection e =
      (-(⟪e, e⟫ₘ : ℂ)) • slash a := by
    rw [diracReflection_mul_diracSlash_mul_diracReflection he.ne,
      LinearMap.BilinForm.reflection_reflection_apply]
  have hss (a b : Vector 3) : diracReflection e * (slash (ρ e a) * slash (ρ e b)) *
      diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • (slash a * slash b) := by
    rw [← mul_assoc, hU, mul_assoc (slash a), hU, ← mul_assoc, mul_assoc _ (diracReflection e),
      diracReflection_mul_self, mul_smul_comm, mul_one]
  simp only [formFactorVertex_apply, toOnShellPair_reflect, avgMomentum_reflect, delta_reflect,
    tMom_reflect, minkowskiProduct_reflection_reflection, I_smul_endEquivMatrix_sigmaMatrix,
    mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hs, hss, mul_one,
    diracReflection_mul_self]
  module

/-- The Dirac bar of the decomposition is the decomposition of the exchanged transition. -/
theorem diracBar_formFactorVertex (A B C Cbar : ℝ) (v w : Vector 3) :
    diracBar (formFactorVertex K A B C Cbar v w) = formFactorVertex K.swap A B C Cbar v w := by
  simp only [formFactorVertex_apply, I_smul_endEquivMatrix_sigmaMatrix, toOnShellPair_swap,
    avgMomentum_swap, delta_swap, tMom_swap, diracSlash_neg]
  simp only [diracBar_add, diracBar_smul, diracBar_sub, diracBar_mul,
    diracBar_diracSlash, diracBar_one, map_neg, _root_.neg_apply, mul_neg, neg_mul,
    Complex.star_def, Complex.conj_ofReal, map_inv₀, map_ofNat]
  module

/-- The decomposition is invariant under the space-time reflection. -/
theorem spaceTimeReflectionConj_formFactorVertex (A B C Cbar : ℝ) (v w : Vector 3) :
    spaceTimeReflectionConj (formFactorVertex K A B C Cbar v w) =
      formFactorVertex K A B C Cbar v w := by
  simp only [formFactorVertex_apply, I_smul_endEquivMatrix_sigmaMatrix, map_add, map_sub,
    map_smulₛₗ, spaceTimeReflectionConj_mul, spaceTimeReflectionConj_diracSlash,
    spaceTimeReflectionConj_one, Complex.conj_ofReal, map_inv₀, map_ofNat]

end Transition

/-- For a spin-half target the decomposition, with real coefficients that are any functions of
`Q²`, has the symmetries of the matrix elements of the energy-momentum tensor. -/
theorem hasEnergyMomentumSymmetries_formFactorVertex (hT : T.twiceSpin = 1) (A B C Cbar : ℝ≥0 → ℝ) :
    HasEnergyMomentumSymmetries fun K : ElasticKinematics T 3 =>
      formFactorVertex K (A K.Q2) (B K.Q2) (C K.Q2) (Cbar K.Q2) where
  twiceSpin_eq_one := hT
  symm K v w _ _ _ _ := by rw [formFactorVertex_comm]
  reflect K e he v w ψ' ψ _ _ := by
    rw [diracBilinear_diracReflection_mulVec, Q2_reflect,
      diracReflection_mul_formFactorVertex_mul_diracReflection, diracBilinear_smul]
  hermitian K v w ψ' ψ _ _ := by rw [star_diracBilinear, diracBar_formFactorVertex, Q2_swap]
  spaceTimeReflection K v w ψ' ψ _ _ := by
    rw [← star_star (diracBilinear (spaceTimeReflectionSpinor ψ') _ _),
      star_diracBilinear_spaceTimeReflectionSpinor, spaceTimeReflectionConj_formFactorVertex]

end SpinHalf

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani
