/-
Copyright (c) 2026 witeg4, Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import EpsilonEridani.Relativity.Fermions.Dirac.Chirality
import TauCeti.Algebra.Ring.Commute

/-!
# Spin action of a reflection

The reflection `R v = v - 2 (e·v / e²) e` in the hyperplane orthogonal to a non-null Lorentz vector
`e` (`LinearMap.BilinForm.reflection` for the Minkowski product) acts on Dirac spinors by
`/e γ⁵`, which is `reflectionSpin e`. It is linear in `e`, squares to `-e²`
(`reflectionSpin_mul_self`) and intertwines Clifford multiplication by a vector with that by its
reflection, `(/e γ⁵) /v = /(R v) (/e γ⁵)` (`reflectionSpin_mul_gammaMatrix`). The spin matrices of
reflections in orthogonal directions anticommute
(`reflectionSpin_mul_reflectionSpin_of_orthogonal`). The spin matrix commutes with Clifford
multiplication by a vector orthogonal to `e` (`commute_reflectionSpin_gammaMatrix`) and
anticommutes with `γ⁵` (`reflectionSpin_mul_gamma5`). Congruence by it sends the insertion `γ⁰ /v`
of a vector current to `-e² γ⁰ /v + 2 (e·v) γ⁰ /e`, for every `e` and `v`
(`reflectionSpin_congr_vectorSpinInsertion`), and the insertion `γ⁰ /v γ⁵` of an axial current to
the same combination with the opposite sign (`reflectionSpin_congr_vectorSpinInsertion_mul_gamma5`).
For `v` orthogonal to `e` these are the factors `-e²` and `e²`. The insertion `i γ⁰ σ^{vw}` of a
tensor current is multiplied by `-e²` and both its vectors are reflected
(`reflectionSpin_congr_tensorSpinInsertion`).

Both `/e` and `/e γ⁵` are fixed by the Dirac bar, but `/e` squares to `e²` and intertwines with a
sign, `/e /v = -(/(R v)) /e`. The factor `γ⁵` turns the square into `-e²`, which is positive for
space-like `e`, and removes the sign. For space-like `e` the spin matrix is therefore a positive
multiple of a matrix that preserves the scalar bilinear `ψbar' ψ`, carries the bilinear of `/v` to
that of the reflected vector, and maps solutions of `/p ψ = m ψ` to solutions at `R p`.

For `e = (0, n)` with `n` a unit vector it is parity combined with the rotation by `π` about `n`.
The case of a transverse `n` is light-front parity,
`EpsilonEridani.LightFront.transverseReflectionSpin`, which this construction generalises.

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
  rw [reflectionSpin_apply, reflectionSpin_apply,
    gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5_eq_neg_mul_of_minkowskiProduct_eq_zero h]

/-- The spin matrix of a reflection anticommutes with `γ⁵`: it exchanges the two chiralities. -/
theorem reflectionSpin_mul_gamma5 (e : Lorentz.Vector) :
    reflectionSpin e * gamma5 = -(gamma5 * reflectionSpin e) := by
  rw [reflectionSpin_apply, gammaMatrix_mul_gamma5_mul_gamma5_eq_neg_gamma5_mul]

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
  have hR : gammaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v) *
      gammaMatrix e = -(gammaMatrix e * gammaMatrix v) := by
    rw [LinearMap.BilinForm.reflection_apply, map_sub, map_smul, sub_mul, smul_mul_assoc,
      gammaMatrix_mul_self, gammaMatrix_mul_gammaMatrix_eq_sub e v, smul_smul,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      mul_right_comm, mul_assoc 2, inv_mul_cancel₀ he,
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

/-- Conjugation of Clifford multiplication by the spin matrix of a reflection, for every `e` and
`v`. For non-null `e` the right side is `-e²` times Clifford multiplication by the reflected vector
(`reflectionSpin_mul_gammaMatrix_mul_reflectionSpin`). -/
theorem reflectionSpin_mul_gammaMatrix_mul_reflectionSpin_eq_add (e v : Lorentz.Vector) :
    reflectionSpin e * gammaMatrix v * reflectionSpin e =
      (-⟪e, e⟫ₘ) • gammaMatrix v + (2 * ⟪e, v⟫ₘ) • gammaMatrix e := by
  -- the two factors `γ⁵` cancel and leave the triple product `/e /v /e`
  calc
    reflectionSpin e * gammaMatrix v * reflectionSpin e =
        -(gammaMatrix e * (gammaMatrix v * gamma5 * (gammaMatrix e * gamma5))) := by
      rw [reflectionSpin_apply, mul_assoc (gammaMatrix e) gamma5, gamma5_mul_gammaMatrix]
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = gammaMatrix e * gammaMatrix v * gammaMatrix e := by
      rw [gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5, mul_neg, neg_neg, mul_assoc]
    _ = (-⟪e, e⟫ₘ) • gammaMatrix v + (2 * ⟪e, v⟫ₘ) • gammaMatrix e := by
      rw [gammaMatrix_mul_gammaMatrix_mul_gammaMatrix_self]
      module

/-- Conjugation by the spin matrix of a reflection reflects both arguments of the spin tensor, up to
the factor `-e²`, the square of the spin matrix. -/
theorem reflectionSpin_mul_sigmaMatrix_mul_reflectionSpin {e : Lorentz.Vector}
    (he : ⟪e, e⟫ₘ ≠ 0) (v w : Lorentz.Vector) :
    reflectionSpin e * sigmaMatrix v w * reflectionSpin e =
      (-⟪e, e⟫ₘ) • sigmaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v)
        (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e w) := by
  have h (a b : Lorentz.Vector) : reflectionSpin e * (gammaMatrix a * gammaMatrix b) =
      gammaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e a) *
        gammaMatrix (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e b) *
          reflectionSpin e :=
    SemiconjBy.mul_right (reflectionSpin_mul_gammaMatrix he a) (reflectionSpin_mul_gammaMatrix he b)
  simp only [sigmaMatrix_def, mul_smul_comm, mul_sub, h, ← sub_mul, smul_mul_assoc]
  simp only [mul_assoc, reflectionSpin_mul_self, mul_smul_comm, mul_one]
  rw [smul_comm]

/-! ### Congruence of spin insertions -/

/-- The chiral adjoint of the spin matrix of a reflection moves through `γ⁰` to the spin matrix
itself: the Dirac bar fixes `/e γ⁵`, because the axial insertion `γ⁰ /e γ⁵` is self-adjoint. -/
theorem chiralAdjoint_reflectionSpin_mul_gamma_inl_zero (e : Lorentz.Vector) :
    chiralAdjoint (reflectionSpin e) * gamma (Sum.inl 0) =
      gamma (Sum.inl 0) * reflectionSpin e := by
  have h := chiralAdjoint_vectorSpinInsertion_mul_gamma5 e
  rwa [vectorSpinInsertion_apply, mul_assoc, ← reflectionSpin_apply, Module.End.chiralAdjoint_mul,
    chiralAdjoint_gamma_inl_zero] at h

/-- Congruence of a Dirac insertion `γ⁰ Γ` by the spin matrix of a reflection conjugates `Γ`. -/
theorem reflectionSpin_congr_gamma_inl_zero_mul (e : Lorentz.Vector) (Γ : Module.End ℂ Dirac) :
    chiralAdjoint (reflectionSpin e) * ((gamma (Sum.inl 0) * Γ) * reflectionSpin e) =
      gamma (Sum.inl 0) * (reflectionSpin e * Γ * reflectionSpin e) := by
  simp only [← mul_assoc, chiralAdjoint_reflectionSpin_mul_gamma_inl_zero]

/-- Congruence of the vector insertion `γ⁰ /v` by the spin matrix of a reflection, for every `e` and
`v`. -/
theorem reflectionSpin_congr_vectorSpinInsertion (e v : Lorentz.Vector) :
    chiralAdjoint (reflectionSpin e) * (vectorSpinInsertion v * reflectionSpin e) =
      (-(⟪e, e⟫ₘ : ℂ)) • vectorSpinInsertion v + (2 * (⟪e, v⟫ₘ : ℂ)) • vectorSpinInsertion e := by
  simp only [vectorSpinInsertion_apply, reflectionSpin_congr_gamma_inl_zero_mul,
    reflectionSpin_mul_gammaMatrix_mul_reflectionSpin_eq_add, mul_add, mul_smul_comm,
    ← Complex.coe_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Congruence of the axial insertion `γ⁰ /v γ⁵` by the spin matrix of a reflection, for every `e`
and `v`: the sign is opposite to that of the vector insertion. -/
theorem reflectionSpin_congr_vectorSpinInsertion_mul_gamma5 (e v : Lorentz.Vector) :
    chiralAdjoint (reflectionSpin e) * (vectorSpinInsertion v * gamma5 * reflectionSpin e) =
      (⟪e, e⟫ₘ : ℂ) • (vectorSpinInsertion v * gamma5) -
        (2 * (⟪e, v⟫ₘ : ℂ)) • (vectorSpinInsertion e * gamma5) := by
  have h5 : gamma5 * reflectionSpin e = -(reflectionSpin e * gamma5) := by
    rw [reflectionSpin_mul_gamma5, neg_neg]
  rw [mul_assoc, h5, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, mul_assoc (chiralAdjoint _),
    reflectionSpin_congr_vectorSpinInsertion, add_mul, smul_mul_assoc, smul_mul_assoc]
  module

/-- Congruence of the vector insertion `γ⁰ /v` by the spin matrix of a reflection that fixes `v`
multiplies it by `-e²`, the square of the spin matrix. -/
theorem reflectionSpin_congr_vectorSpinInsertion_of_orthogonal {e v : Lorentz.Vector}
    (h : ⟪e, v⟫ₘ = 0) :
    chiralAdjoint (reflectionSpin e) * (vectorSpinInsertion v * reflectionSpin e) =
      (-(⟪e, e⟫ₘ : ℂ)) • vectorSpinInsertion v := by
  simp [reflectionSpin_congr_vectorSpinInsertion, h]

/-- Congruence of the axial insertion `γ⁰ /v γ⁵` by the spin matrix of a reflection that fixes `v`
multiplies it by `e²`: the sign is opposite to that of the vector insertion. -/
theorem reflectionSpin_congr_vectorSpinInsertion_mul_gamma5_of_orthogonal {e v : Lorentz.Vector}
    (h : ⟪e, v⟫ₘ = 0) :
    chiralAdjoint (reflectionSpin e) * (vectorSpinInsertion v * gamma5 * reflectionSpin e) =
      (⟪e, e⟫ₘ : ℂ) • (vectorSpinInsertion v * gamma5) := by
  simp [reflectionSpin_congr_vectorSpinInsertion_mul_gamma5, h]

/-- Congruence of the tensor insertion `i γ⁰ σ^{vw}` by the spin matrix of a reflection reflects
both vectors and multiplies by `-e²`, the square of the spin matrix. -/
theorem reflectionSpin_congr_tensorSpinInsertion {e : Lorentz.Vector} (he : ⟪e, e⟫ₘ ≠ 0)
    (v w : Lorentz.Vector) :
    chiralAdjoint (reflectionSpin e) * (tensorSpinInsertion v w * reflectionSpin e) =
      (-(⟪e, e⟫ₘ : ℂ)) • tensorSpinInsertion
        (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v)
        (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e w) := by
  simp only [tensorSpinInsertion_apply, smul_mul_assoc, mul_smul_comm,
    reflectionSpin_congr_gamma_inl_zero_mul, reflectionSpin_mul_sigmaMatrix_mul_reflectionSpin he,
    ← Complex.coe_smul, Complex.ofReal_neg]
  rw [smul_comm]

end EpsilonEridani
