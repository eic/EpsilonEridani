/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import TauCeti.Algebra.Ring.Commute

/-!
# Spin action of a reflection

The reflection `R v = v - 2 (e·v / e²) e` in the hyperplane orthogonal to a non-null Lorentz vector
`e` (`LinearMap.BilinForm.reflection` for the Minkowski product) acts on Dirac spinors by
`/e γ⁵`, which is `reflectionSpin e`. It is linear in `e`, squares to `-e²`
(`reflectionSpin_mul_self`) and intertwines Clifford multiplication by a vector with that by its
reflection, `(/e γ⁵) /v = /(R v) (/e γ⁵)` (`reflectionSpin_mul_gammaMatrix`). The spin matrices of
reflections in orthogonal directions anticommute
(`reflectionSpin_mul_reflectionSpin_of_orthogonal`), and each reverses chirality
(`reflectionSpin_mul_gamma5`).

The spin matrix commutes with Clifford multiplication by a vector orthogonal to `e`
(`commute_reflectionSpin_gammaMatrix`).

Both `/e` and `/e γ⁵` are fixed by the Dirac bar (`chiralAdjoint_reflectionSpin`), but `/e` squares
to `e²` and intertwines with a sign, `/e /v = -(/(R v)) /e`. The factor `γ⁵` turns the square into
`-e²`, which is positive for space-like `e`, and removes the sign. For space-like `e` the spin
matrix is therefore a positive multiple of a matrix that preserves the scalar bilinear `ψbar' ψ`,
carries the bilinear of `/v` to that of the reflected vector, and maps solutions of `/p ψ = m ψ` to
solutions at `R p`.

For `e = (0, n)` with `n` a unit vector it is parity combined with the rotation by `π` about `n`.
The case of a transverse `n` is light-front parity,
`EpsilonEridani.LightFront.transverseReflectionSpin`.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley
  (1995), §3.6, for the spin matrix `γ⁰` of parity.
-/

public section

noncomputable section

namespace EpsilonEridani

open Fermion Fermion.Dirac Lorentz.Vector

/-- The spin matrix `/e γ⁵` of the reflection in the hyperplane orthogonal to `e`, linear
in `e`. -/
def reflectionSpin : Lorentz.Vector →ₗ[ℝ] Module.End ℂ Dirac :=
  LinearMap.mulRight ℝ gamma5 ∘ₗ gammaMatrix

theorem reflectionSpin_apply (e : Lorentz.Vector) :
    reflectionSpin e = gammaMatrix e * gamma5 := (rfl)

/-- The spin matrix of a reflection squares to `-e²`. -/
@[simp]
theorem reflectionSpin_mul_self (e : Lorentz.Vector) :
    reflectionSpin e * reflectionSpin e = (-⟪e, e⟫ₘ) • (1 : Module.End ℂ Dirac) := by
  rw [reflectionSpin_apply, gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
    gammaMatrix_mul_self, _root_.neg_smul]

/-- The spin matrices of reflections in orthogonal directions anticommute. -/
theorem reflectionSpin_mul_reflectionSpin_of_orthogonal {e f : Lorentz.Vector}
    (h : ⟪e, f⟫ₘ = 0) :
    reflectionSpin e * reflectionSpin f = -(reflectionSpin f * reflectionSpin e) := by
  simp only [reflectionSpin_apply]
  exact
    gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5_eq_neg_mul_of_minkowskiProduct_eq_zero h

/-- The spin matrix of a reflection anticommutes with `γ⁵`: a reflection exchanges the two
chiralities. -/
theorem reflectionSpin_mul_gamma5 (e : Lorentz.Vector) :
    reflectionSpin e * gamma5 = -(gamma5 * reflectionSpin e) := by
  rw [reflectionSpin_apply]
  exact gammaMatrix_mul_gamma5_mul_gamma5_eq_neg_gamma5_mul _

/-- The spin matrix of a reflection is fixed by the Dirac bar: its adjoint is its conjugate by
`γ⁰`. -/
@[simp]
theorem chiralAdjoint_reflectionSpin (e : Lorentz.Vector) :
    chiralAdjoint (reflectionSpin e) =
      gamma (Sum.inl 0) * reflectionSpin e * gamma (Sum.inl 0) := by
  rw [reflectionSpin_apply, Module.End.chiralAdjoint_mul, chiralAdjoint_gamma5,
    chiralAdjoint_gammaMatrix, ← mul_assoc, ← mul_assoc, gamma5_mul_gamma, neg_mul,
    mul_assoc _ gamma5, gamma5_mul_gammaMatrix, mul_neg, neg_neg]

/-- The spin matrix of the reflection in a non-null vector is invertible. -/
theorem isUnit_reflectionSpin {e : Lorentz.Vector} (he : ⟪e, e⟫ₘ ≠ 0) :
    IsUnit (reflectionSpin e) := by
  rw [reflectionSpin_apply]
  exact (isUnit_gammaMatrix_of_minkowskiProduct_self_ne_zero he).mul isUnit_gamma5

/-- The spin matrix of a reflection intertwines Clifford multiplication by a vector with Clifford
multiplication by its reflection. -/
theorem reflectionSpin_mul_gammaMatrix {e : Lorentz.Vector} (he : ⟪e, e⟫ₘ ≠ 0)
    (v : Lorentz.Vector) :
    reflectionSpin e * gammaMatrix v =
      gammaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v) *
        reflectionSpin e := by
  -- both sides are `-(/e /v) γ⁵`, compared with `/e /v + /v /e = 2 e·v` and `/e² = e²`
  have h1 : gammaMatrix e * gammaMatrix v =
      (2 * ⟪e, v⟫ₘ) • (1 : Module.End ℂ Dirac) - gammaMatrix v * gammaMatrix e :=
    eq_sub_of_add_eq (gammaMatrix_anticomm e v)
  have hR : gammaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v) *
      gammaMatrix e = -(gammaMatrix e * gammaMatrix v) := by
    rw [LinearMap.BilinForm.reflection_apply, map_sub, map_smul, sub_mul, smul_mul_assoc,
      gammaMatrix_mul_self, h1, smul_smul, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, mul_right_comm, mul_assoc 2, inv_mul_cancel₀ he,
      mul_one, neg_sub]
  rw [reflectionSpin_apply, mul_assoc, gamma5_mul_gammaMatrix, ← mul_assoc, hR, mul_neg, neg_mul,
    mul_assoc]

/-- The spin matrix of a reflection commutes with Clifford multiplication by a vector orthogonal to
`e`, which the reflection fixes. -/
theorem commute_reflectionSpin_gammaMatrix {e v : Lorentz.Vector} (h : ⟪e, v⟫ₘ = 0) :
    Commute (reflectionSpin e) (gammaMatrix v) := by
  rw [reflectionSpin_apply]
  exact TauCeti.commute_mul_of_mul_eq_neg_mul
    (gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero h)
    (gamma5_mul_gammaMatrix v)

/-- Conjugation by the spin matrix of a reflection reflects Clifford multiplication, up to the
factor `-e²`, the square of the spin matrix. -/
theorem reflectionSpin_mul_gammaMatrix_mul_reflectionSpin {e : Lorentz.Vector}
    (he : ⟪e, e⟫ₘ ≠ 0) (v : Lorentz.Vector) :
    reflectionSpin e * gammaMatrix v * reflectionSpin e =
      (-⟪e, e⟫ₘ) •
        gammaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v) := by
  rw [reflectionSpin_mul_gammaMatrix he, mul_assoc, reflectionSpin_mul_self, mul_smul_comm,
    mul_one]

end EpsilonEridani
