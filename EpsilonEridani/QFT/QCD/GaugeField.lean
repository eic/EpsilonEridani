/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# QCD gauge fields

Pointwise expressions for colour rotations of field strengths, the curvature of a colour
connection and the covariant derivative of a quark field, with the gauge coupling absorbed into
the connection coefficients.
The adjoint action of the connection `A ρ` is `ω ρ`, while its action on the quark field is
`Σ_a A ρ a • T a` for colour generators `T a`. These expressions supply the field strength
and the quark derivative in the Dirac–Yang–Mills equations and energy-momentum tensors.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory* (1995), §15.2 and
  §16.1, for the covariant derivative and its curvature.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD

open Matrix

/-- A colour multiplet rotated by `R : Matrix ι ι ℝ`, `F^a ↦ Σ_b R_{ab} F^b`, the linear action of
an arbitrary `R`. For an orthogonal `R` in the adjoint representation it is a finite gauge
rotation. For an antisymmetric `R = ω` in the Lie algebra, such as the adjoint action of the
gauge potential `A_ρ`, it is an infinitesimal rotation, the generator `δF = ω F` of
`F ↦ F + ε ω F` that gives the connection term of the gauge-covariant derivative. -/
def gaugeRotate {n ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (F : ι → Matrix n n ℝ) :
    ι → Matrix n n ℝ :=
  fun a => ∑ b, R a b • F b

@[simp]
lemma gaugeRotate_apply {n ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (F : ι → Matrix n n ℝ) (a : ι) :
    gaugeRotate R F a = ∑ b, R a b • F b := (rfl)

/-- The curvature at a point of the colour connection `A`, with ordinary derivatives
`dA ν ρ a` and adjoint actions `ω ρ`. Its components are
`F_{νρ} = ∂_ν A_ρ - ∂_ρ A_ν - ω_ρ A_ν`. -/
def gluonCurvature {n ι : Type*} [Fintype ι] (A : n → ι → ℝ) (dA : n → n → ι → ℝ)
    (ω : n → Matrix ι ι ℝ) : ι → Matrix n n ℝ :=
  fun a => of fun ν ρ => dA ν ρ a - dA ρ ν a - (ω ρ *ᵥ A ν) a

@[simp]
lemma gluonCurvature_apply {n ι : Type*} [Fintype ι] (A : n → ι → ℝ)
    (dA : n → n → ι → ℝ) (ω : n → Matrix ι ι ℝ) (a : ι) (ν ρ : n) :
    gluonCurvature A dA ω a ν ρ = dA ν ρ a - dA ρ ν a - (ω ρ *ᵥ A ν) a := (rfl)

/-- The curvature of a colour connection is antisymmetric when the adjoint actions satisfy
`ω ν *ᵥ A ρ = -(ω ρ *ᵥ A ν)`, as for the Lie bracket of the connection coefficients. -/
theorem transpose_gluonCurvature {n ι : Type*} [Fintype ι] (A : n → ι → ℝ)
    (dA : n → n → ι → ℝ) (ω : n → Matrix ι ι ℝ)
    (hω : ∀ ν ρ, ω ν *ᵥ A ρ = -(ω ρ *ᵥ A ν)) (a : ι) :
    (gluonCurvature A dA ω a)ᵀ = -gluonCurvature A dA ω a := by
  ext ν ρ
  simp only [transpose_apply, Matrix.neg_apply, gluonCurvature_apply]
  have h := congrFun (hω ν ρ) a
  rw [Pi.neg_apply] at h
  rw [h]
  ring

/-- The quark covariant derivative at a point in the representation with generators `T a`,
for ordinary derivatives `dψ` and connection coefficients `A ν a`. -/
def quarkCovariantDeriv {n m ι : Type*} [Fintype m] [Fintype ι] (T : ι → Matrix m m ℂ)
    (ψ : m → ℂ) (dψ : n → m → ℂ) (A : n → ι → ℝ) : n → m → ℂ :=
  fun ν => dψ ν + (∑ a, (A ν a : ℂ) • T a) *ᵥ ψ

@[simp]
lemma quarkCovariantDeriv_apply {n m ι : Type*} [Fintype m] [Fintype ι] (T : ι → Matrix m m ℂ)
    (ψ : m → ℂ) (dψ : n → m → ℂ) (A : n → ι → ℝ) (ν : n) :
    quarkCovariantDeriv T ψ dψ A ν = dψ ν + (∑ a, (A ν a : ℂ) • T a) *ᵥ ψ := (rfl)

end EpsilonEridani.QFT.QCD
