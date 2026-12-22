/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# QCD gauge fields

Pointwise expressions for colour rotations of field strengths, the curvature of a colour
connection and the covariant derivative of a quark field, with the gauge coupling absorbed into
the connection coefficients.
The adjoint action of the connection `A ρ` is `ω ρ`, while its action on the quark field is
`Σ_a A ρ a • T a` for colour generators `T a`. These expressions supply the field strength
and the quark derivative in the Dirac–Yang–Mills equations and energy-momentum tensors.
The homogeneous gauge transformation laws follow from the inhomogeneous connection and
ordinary derivative transformations, representation intertwining, and the Maurer–Cartan identity.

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

/-- At fixed spacetime indices, a colour rotation acts by matrix-vector multiplication. -/
lemma gaugeRotate_apply_apply_eq_mulVec {n ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (F : ι → Matrix n n ℝ) (κ μ : n) :
    (fun a => gaugeRotate R F a κ μ) = R *ᵥ (fun a => F a κ μ) := by
  funext a
  simp only [gaugeRotate_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mulVec_apply_eq_sum]

/-- The identity colour rotation leaves the field unchanged. -/
@[simp]
lemma gaugeRotate_one {n ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Matrix n n ℝ) :
    gaugeRotate 1 F = F := by
  funext a
  ext κ μ
  simpa only [one_mulVec] using congrFun (gaugeRotate_apply_apply_eq_mulVec 1 F κ μ) a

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

/-- The quark covariant derivative transforms homogeneously. The rotated connection acts on
quarks by conjugation (`hT`), while `χ` is the right logarithmic derivative of the gauge
transformation. Its contributions from the ordinary derivative and the connection cancel. -/
theorem quarkCovariantDeriv_gaugeTransform {n m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) (U : Matrix m m ℂ) (R : Matrix ι ι ℝ)
    (ψ : m → ℂ) (dψ : n → m → ℂ) (A χ : n → ι → ℝ)
    (hT : ∀ ν, (∑ a, ((R *ᵥ A ν) a : ℂ) • T a) * U =
      U * (∑ a, (A ν a : ℂ) • T a)) :
    quarkCovariantDeriv T (U *ᵥ ψ)
        (quarkCovariantDeriv T (U *ᵥ ψ) (fun ν => U *ᵥ dψ ν) χ)
        (fun ν => R *ᵥ A ν - χ ν) =
      fun ν => U *ᵥ quarkCovariantDeriv T ψ dψ A ν := by
  funext ν
  simp only [quarkCovariantDeriv_apply, Pi.sub_apply, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib, sub_mulVec, mulVec_add, mulVec_mulVec, Matrix.sub_mul, hT ν]
  abel

/-- The curvature transforms homogeneously under the local gauge transformation with right
logarithmic derivative `χ`. The rotated adjoint action is `ω' + ωχ` (`hω`), `hbracket`
expresses antisymmetry of the Lie bracket of `χ` and the transformed connection, and `hMC`
is the right Maurer–Cartan identity. These cancel the inhomogeneous derivative terms. -/
theorem gluonCurvature_gaugeTransform {n ι : Type*} [Fintype ι]
    (R : Matrix ι ι ℝ) (A χ : n → ι → ℝ) (dA dχ : n → n → ι → ℝ)
    (ω ω' ωχ : n → Matrix ι ι ℝ)
    (hω : ∀ ρ, (ω' ρ + ωχ ρ) * R = R * ω ρ)
    (hbracket : ∀ ν ρ, ωχ ν *ᵥ (R *ᵥ A ρ - χ ρ) = -(ω' ρ *ᵥ χ ν))
    (hMC : ∀ ν ρ, dχ ν ρ - dχ ρ ν = ωχ ν *ᵥ χ ρ) :
    gluonCurvature (fun ν => R *ᵥ A ν - χ ν)
        (fun ν ρ => R *ᵥ dA ν ρ + (ωχ ν *ᵥ (R *ᵥ A ρ) - dχ ν ρ)) ω' =
      gaugeRotate R (gluonCurvature A dA ω) := by
  have hcurv (ν ρ : n) :
      R *ᵥ dA ν ρ + (ωχ ν *ᵥ (R *ᵥ A ρ) - dχ ν ρ) -
          (R *ᵥ dA ρ ν + (ωχ ρ *ᵥ (R *ᵥ A ν) - dχ ρ ν)) -
          ω' ρ *ᵥ (R *ᵥ A ν - χ ν) =
        R *ᵥ (dA ν ρ - dA ρ ν - ω ρ *ᵥ A ν) := by
    have hωA := congrArg (fun Z : Matrix ι ι ℝ => Z *ᵥ A ν) (hω ρ)
    simp only [← mulVec_mulVec, add_mulVec] at hωA
    have hb := hbracket ν ρ
    rw [mulVec_sub] at hb
    rw [← hMC ν ρ] at hb
    have hc : ωχ ν *ᵥ (R *ᵥ A ρ) = dχ ν ρ - dχ ρ ν - ω' ρ *ᵥ χ ν := by
      rw [sub_eq_add_neg, ← hb]
      abel
    simp only [mulVec_sub]
    rw [hc, ← hωA]
    abel
  funext a
  ext ν ρ
  exact congrFun ((hcurv ν ρ).trans
    (gaugeRotate_apply_apply_eq_mulVec R (gluonCurvature A dA ω) ν ρ).symm) a

/-- Subtracting a symmetric tensor from the ordinary potential derivatives preserves curvature. -/
theorem gluonCurvature_sub_of_symm {n ι : Type*} [Fintype ι] (A : n → ι → ℝ)
    (dA H : n → n → ι → ℝ) (ω : n → Matrix ι ι ℝ) (hH : ∀ ν ρ, H ν ρ = H ρ ν) :
    gluonCurvature A (dA - H) ω = gluonCurvature A dA ω := by
  classical
  change gluonCurvature A (fun ν ρ => dA ν ρ - H ν ρ) ω = _
  simpa only [one_mulVec, Pi.zero_apply, zero_mulVec, sub_zero, zero_sub, add_zero,
    ← sub_eq_add_neg, gaugeRotate_one] using
    gluonCurvature_gaugeTransform (1 : Matrix ι ι ℝ) A 0 dA H ω ω 0
      (by simp) (by simp) (by intro ν ρ; simp [hH ν ρ])

end EpsilonEridani.QFT.QCD
