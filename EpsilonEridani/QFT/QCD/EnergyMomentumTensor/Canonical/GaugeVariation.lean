/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Canonical.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Gauge variation of the canonical QCD energy-momentum tensor

For a local gauge transformation with quark matrix `U` and adjoint matrix `R`, write
`χ_ν = (∂_ν U) U⁻¹` in colour coefficients, and `ωχ_ν = ad(χ_ν)`.
The ordinary derivatives in the canonical tensor acquire inhomogeneous terms:
`∂_ν ψ' = U ∂_ν ψ + χ_ν ψ'` and
`∂_ν A'_ρ = R ∂_ν A_ρ + ωχ_ν (R A_ρ) - ∂_ν χ_ρ`.
The Lagrangian terms remain invariant by `quarkCovariantDeriv_gaugeTransform` and
`gluonCurvature_gaugeTransform`, which establish the homogeneous transformation laws for
the covariant quark derivatives and curvature. Consequently the difference of the canonical tensors
is a contraction of the rotated colour current with `χ` and of the rotated curvature with
`ωχ_ν (R A_ρ) - ∂_ν χ_ρ`. No field equations are needed.

## References

* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235,
  for the distinction between the canonical and kinetic tensors.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype ι]

/-- The quark Lagrangian is invariant under a simultaneous rotation of the quark field and
its covariant derivatives preserving the vector and mass bilinears. -/
theorem quarkLagrangian_mulVec (g : Matrix n n ℝ) (β : Matrix m m ℂ)
    (γ : n → Matrix m m ℂ) (M : Matrix m m ℂ)
    {U : Matrix m m ℂ} (hU : ∀ μ, Uᴴ * (β * γ μ) * U = β * γ μ)
    (hM : Uᴴ * (β * M) * U = β * M) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkLagrangian g β γ M (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) =
      quarkLagrangian g β γ M ψ Dψ := by
  have hbilin (μ ν : n) :
      star (U *ᵥ ψ) ⬝ᵥ β *ᵥ (γ μ *ᵥ (U *ᵥ Dψ ν)) =
        star ψ ⬝ᵥ β *ᵥ (γ μ *ᵥ Dψ ν) := by
    rw [mulVec_mulVec (U *ᵥ Dψ ν) β (γ μ), mulVec_mulVec (Dψ ν) β (γ μ),
      star_mulVec_dotProduct_mulVec_mulVec, hU μ]
  simp only [quarkLagrangian_def, mulVec_sub, dotProduct_sub, sub_re, diracOpApply_def,
    mulVec_smul, mulVec_sum, dotProduct_smul, dotProduct_sum, hbilin]
  rw [mulVec_mulVec (U *ᵥ ψ) β M, mulVec_mulVec ψ β M,
    star_mulVec_dotProduct_mulVec_mulVec, hM]

/-- Under a colour rotation of the curvature and ordinary potential derivatives, with an
additional inhomogeneous term `E` in the latter, only the contraction of the rotated curvature
with `E` contributes to the change in the canonical gluon tensor. -/
theorem gluonCanonicalPart_gaugeRotate_add [DecidableEq ι] (g : Matrix n n ℝ)
    {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ) (F : ι → Matrix n n ℝ)
    (dA E : n → n → ι → ℝ) :
    gluonCanonicalPart g (gaugeRotate R F) (fun ν ρ => R *ᵥ dA ν ρ + E ν ρ) =
      gluonCanonicalPart g F dA + of (fun μ ν =>
        ∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => gaugeRotate R F a κ μ) ⬝ᵥ E ν ρ)) := by
  have hdot := mem_orthogonalGroup_iff_dotProduct_mulVec.mp hR
  have hrot (κ μ : n) : (fun a => gaugeRotate R F a κ μ) =
      R *ᵥ (fun a => F a κ μ) := by
    funext a
    simp [gaugeRotate_apply, mulVec, dotProduct]
  ext μ ν
  simp only [gluonCanonicalPart_apply, gluonFieldSq_gaugeRotate g hR, Matrix.add_apply, of_apply,
    hrot, dotProduct_add, hdot, mul_add, Finset.sum_add_distrib]
  ring

/-- The finite local gauge variation of the canonical translation current at a point.
The primed jets are related to the unprimed jets by the inhomogeneous derivative laws with
right logarithmic derivative `χ`, its adjoint action `ωχ` and derivative `dχ`. The representation
intertwining laws `hT` and `hω`, the bracket antisymmetry `hbracket` and the Maurer–Cartan
identity `hMC` give the homogeneous transformation of the covariant derivatives and curvature.
The signs use `Dψ = ∂ψ + Aψ`. -/
theorem canonical_sub_canonical_of_gauge [DecidableEq ι] (g : Matrix n n ℝ)
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (M : Matrix m m ℂ)
    (hγ : ∀ μ, (β * γ μ).IsHermitian) (T : ι → Matrix m m ℂ)
    {U : Matrix m m ℂ} (hU : ∀ μ, Uᴴ * (β * γ μ) * U = β * γ μ)
    (hM : Uᴴ * (β * M) * U = β * M) {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ)
    (ψ : m → ℂ) (dψ : n → m → ℂ) (A : n → ι → ℝ)
    (dA : n → n → ι → ℝ) (ω ω' : n → Matrix ι ι ℝ)
    (χ : n → ι → ℝ) (ωχ : n → Matrix ι ι ℝ) (dχ : n → n → ι → ℝ)
    (hT : ∀ ν, (∑ a, ((R *ᵥ A ν) a : ℂ) • T a) * U =
      U * (∑ a, (A ν a : ℂ) • T a))
    (hω : ∀ ρ, (ω' ρ + ωχ ρ) * R = R * ω ρ)
    (hbracket : ∀ ν ρ, ωχ ν *ᵥ (R *ᵥ A ρ - χ ρ) = -(ω' ρ *ᵥ χ ν))
    (hMC : ∀ ν ρ, dχ ν ρ - dχ ρ ν = ωχ ν *ᵥ χ ρ) :
    canonical g β γ M T (U *ᵥ ψ)
        (quarkCovariantDeriv T (U *ᵥ ψ) (fun ν => U *ᵥ dψ ν) χ)
        (fun ν => R *ᵥ A ν - χ ν)
        (fun ν ρ => R *ᵥ dA ν ρ + (ωχ ν *ᵥ (R *ᵥ A ρ) - dχ ν ρ)) ω' -
      canonical g β γ M T ψ dψ A dA ω =
      of (fun μ ν => ∑ ρ, ∑ κ, g⁻¹ ρ κ *
        ((fun a => gaugeRotate R (gluonCurvature A dA ω) a κ μ) ⬝ᵥ
          (ωχ ν *ᵥ (R *ᵥ A ρ) - dχ ν ρ))) -
        of (fun μ ν => (fun a => quarkColorCurrent β γ T (U *ᵥ ψ) a μ) ⬝ᵥ χ ν) := by
  rw [canonical_def, canonical_def, quarkCovariantDeriv_gaugeTransform T U R ψ dψ A χ hT,
    gluonCurvature_gaugeTransform R A χ dA dχ ω ω' ωχ hω hbracket hMC,
    quarkLagrangian_mulVec g β γ M hU hM,
    quarkKinetic_quarkCovariantDeriv β γ hγ, quarkKinetic_mulVec hU,
    gluonCanonicalPart_gaugeRotate_add g hR]
  abel

/-- A gauge transformation equal to the identity with vanishing first derivative at a point
can still change the ordinary potential derivatives by a symmetric Hessian `H`. The curvature
is unchanged, and the canonical tensor changes by the indicated curvature-Hessian contraction.
This is the case `χ = 0` of a local transformation. -/
theorem canonical_sub_symmetricHessian (g : Matrix n n ℝ)
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (M : Matrix m m ℂ)
    (T : ι → Matrix m m ℂ) (ψ : m → ℂ) (dψ : n → m → ℂ) (A : n → ι → ℝ)
    (dA H : n → n → ι → ℝ) (ω : n → Matrix ι ι ℝ) (hH : ∀ ν ρ, H ν ρ = H ρ ν) :
    canonical g β γ M T ψ dψ A (dA - H) ω - canonical g β γ M T ψ dψ A dA ω =
      -of (fun μ ν => ∑ ρ, ∑ κ, g⁻¹ ρ κ *
        ((fun a => gluonCurvature A dA ω a κ μ) ⬝ᵥ H ν ρ)) := by
  have hF : gluonCurvature A (dA - H) ω = gluonCurvature A dA ω := by
    funext a
    ext ν ρ
    simp only [gluonCurvature_apply, Pi.sub_apply, hH ν ρ]
    ring
  classical
  have hId : gaugeRotate (1 : Matrix ι ι ℝ) (gluonCurvature A dA ω) =
      gluonCurvature A dA ω := by
    funext a
    simp [gaugeRotate_apply, Matrix.one_apply, ite_smul]
  have h := gluonCanonicalPart_gaugeRotate_add g (R := 1) (by simp)
    (gluonCurvature A dA ω) dA (-H)
  simp only [hId, one_mulVec, Pi.neg_apply, ← sub_eq_add_neg, dotProduct_neg, mul_neg,
    Finset.sum_neg_distrib] at h
  have hdA : (fun ν ρ => dA ν ρ - H ν ρ) = dA - H := by
    funext ν ρ
    simp only [Pi.sub_apply]
  rw [hdA] at h
  rw [canonical_def, canonical_def, hF, h]
  ext μ ν
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, of_apply]
  ring

/-- In four-dimensional Minkowski coordinates the canonical tensor can change even when
`U = 1`, `χ = 0` and the connection vanishes at the point. In a single colour direction `a`,
choose the derivative of the connection from `A₁ = x⁰ T_a` and the Hessian of the gauge parameter
`(x⁰)² T_a / 2`, at the origin. The `10` component changes by `-1`, with the same curvature
and the same quark data. This example works in any colour multiplet containing `a`. -/
theorem exists_canonical_sub_symmetricHessian_apply_eq_neg_one
    (a : ι) (β : Matrix m m ℂ) (γ : Fin 1 ⊕ Fin 3 → Matrix m m ℂ) (M : Matrix m m ℂ)
    (T : ι → Matrix m m ℂ) (ψ : m → ℂ) (dψ : Fin 1 ⊕ Fin 3 → m → ℂ) :
    ∃ dA H : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ι → ℝ, (∀ ν ρ, H ν ρ = H ρ ν) ∧
      (canonical minkowskiMatrix β γ M T ψ dψ 0 (dA - H) 0 -
        canonical minkowskiMatrix β γ M T ψ dψ 0 dA 0) (Sum.inr 0) (Sum.inl 0) = -1 := by
  classical
  let dA : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ι → ℝ := fun ν ρ =>
    if ν = Sum.inl 0 ∧ ρ = Sum.inr 0 then Pi.single a 1 else 0
  let H : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ι → ℝ := fun ν ρ =>
    if ν = Sum.inl 0 ∧ ρ = Sum.inl 0 then Pi.single a 1 else 0
  have hH (ν ρ : Fin 1 ⊕ Fin 3) : H ν ρ = H ρ ν := by
    simp [H, and_comm]
  refine ⟨dA, H, hH, ?_⟩
  rw [canonical_sub_symmetricHessian _ β γ M T ψ dψ _ dA H _ hH,
    Matrix.inv_eq_left_inv minkowskiMatrix.sq]
  simp [H, dA, gluonCurvature_apply, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
    Fin.sum_univ_three]

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
