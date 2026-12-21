/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront

/-!
# Spin action of light-front parity

Light-front parity is reflection in a line of the transverse plane. For a unit normal
`n` to that line, the lifted spacelike vector `t = (0, 0, n)` has Minkowski square `-1`.
The spin action `/t γ⁵` is a self-adjoint involution (up to an irrelevant common phase),
implementing reflection of Clifford multiplication and changing the sign of chirality.
In particular it acts by congruence on the vector, axial and transversity insertions `γ⁰ Γ`
of the quark correlator.

## References

* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark and gluon
  for a spin-1/2 target*, JHEP 09 (2013) 138, [arXiv:1307.4497](https://arxiv.org/abs/1307.4497),
  §3.2, Eq. (3.25). For the first transverse coordinate normal, the spin representative is
  `γ¹ γ⁵` up to sign. Here the construction allows an arbitrary unit transverse normal.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, [arXiv:0906.5323](https://arxiv.org/abs/0906.5323), Eq. (2.5),
  uses ordinary spatial parity, with projection action `γ⁰ Γ γ⁰`.
-/

public section

noncomputable section

namespace EpsilonEridani.LightFront

open Lorentz.Vector Fermion Fermion.Dirac
open scoped InnerProductSpace

/-- Spin representative of reflection across the transverse line normal to the unit vector
`n`. The Clifford vector has no longitudinal or temporal component. -/
def transverseReflectionSpin (n : EuclideanSpace ℝ (Fin 2)) : Module.End ℂ Dirac :=
  gammaMatrix (ofLightFront 0 0 n) * gamma5

theorem transverseReflectionSpin_def (n : EuclideanSpace ℝ (Fin 2)) :
    transverseReflectionSpin n = gammaMatrix (ofLightFront 0 0 n) * gamma5 := (rfl)

/-- The spin representative squares to the identity for a unit normal. -/
@[simp]
theorem transverseReflectionSpin_mul_self {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    transverseReflectionSpin n * transverseReflectionSpin n = 1 := by
  rw [transverseReflectionSpin_def, gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
    gammaMatrix_mul_self]
  simp [hn]

private theorem transverseReflectionSpin_conj_mul {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (B C : Module.End ℂ Dirac) :
    transverseReflectionSpin n * (B * C) * transverseReflectionSpin n =
      (transverseReflectionSpin n * B * transverseReflectionSpin n) *
        (transverseReflectionSpin n * C * transverseReflectionSpin n) := by
  simp only [mul_assoc]
  rw [← mul_assoc (transverseReflectionSpin n) (transverseReflectionSpin n),
    transverseReflectionSpin_mul_self hn, one_mul]

/-- The Clifford conjugation by the spin representative implements light-front parity. -/
theorem transverseReflectionSpin_mul_gammaMatrix_mul {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (p : Lorentz.Vector) :
    transverseReflectionSpin n * gammaMatrix p * transverseReflectionSpin n =
      gammaMatrix (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) := by
  let t := ofLightFront 0 0 n
  have ht : gammaMatrix t * gammaMatrix t = -(1 : Module.End ℂ Dirac) := by
    rw [gammaMatrix_mul_self]
    simp [t, hn]
  have hc : gamma5 * (gammaMatrix p * gammaMatrix t) =
      (gammaMatrix p * gammaMatrix t) * gamma5 := by
    rw [← mul_assoc, gamma5_mul_gammaMatrix]
    simp only [neg_mul, mul_assoc, gamma5_mul_gammaMatrix, mul_neg, neg_neg]
  have hs : gammaMatrix t * gammaMatrix p =
      (2 * ⟪t, p⟫ₘ) • (1 : Module.End ℂ Dirac) - gammaMatrix p * gammaMatrix t :=
    eq_sub_of_add_eq (gammaMatrix_anticomm t p)
  calc
    transverseReflectionSpin n * gammaMatrix p * transverseReflectionSpin n =
        gammaMatrix t * (gammaMatrix p * gammaMatrix t) * (gamma5 * gamma5) := by
      simp only [transverseReflectionSpin_def, mul_assoc]
      rw [← mul_assoc (gammaMatrix p) (gammaMatrix t),
        ← mul_assoc gamma5 (gammaMatrix p * gammaMatrix t), hc]
      simp only [mul_assoc]
      rfl
    _ = gammaMatrix t * gammaMatrix p * gammaMatrix t := by
      simp only [gamma5_mul_self, mul_one, mul_assoc]
    _ = gammaMatrix p + (2 * ⟪t, p⟫ₘ) • gammaMatrix t := by
      rw [hs]
      simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc, ht, mul_neg, mul_one,
        sub_neg_eq_add, add_comm]
    _ = gammaMatrix (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) := by
      simp only [transverseIsometry_reflection hn, map_add, map_smul, t]

/-- The transverse reflection spin representative is self-adjoint. -/
@[simp]
theorem chiralAdjoint_transverseReflectionSpin (n : EuclideanSpace ℝ (Fin 2)) :
    chiralAdjoint (transverseReflectionSpin n) = transverseReflectionSpin n := by
  let t := ofLightFront 0 0 n
  have h : gamma (Sum.inl 0) * gammaMatrix t = -(gammaMatrix t * gamma (Sum.inl 0)) := by
    have h₀ : ⟪basis (Sum.inl 0), t⟫ₘ = 0 := by
      simp [t, ofLightFront_inl]
    simpa [gammaMatrix_basis] using
      gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero h₀
  rw [transverseReflectionSpin_def, Module.End.chiralAdjoint_mul, chiralAdjoint_gamma5,
    chiralAdjoint_gammaMatrix, h]
  simp only [neg_mul, mul_assoc, gamma_inl_zero_mul_self, mul_one, mul_neg,
    gamma5_mul_gammaMatrix, neg_neg, t]

/-- Chirality changes sign under the transverse reflection. -/
theorem transverseReflectionSpin_mul_gamma5_mul {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) :
    transverseReflectionSpin n * gamma5 * transverseReflectionSpin n = -gamma5 := by
  have h : gamma5 * transverseReflectionSpin n = -(transverseReflectionSpin n * gamma5) := by
    rw [transverseReflectionSpin_def, ← mul_assoc, gamma5_mul_gammaMatrix]
    simp only [neg_mul]
  calc
    transverseReflectionSpin n * gamma5 * transverseReflectionSpin n =
        -(transverseReflectionSpin n * transverseReflectionSpin n * gamma5) := by
      rw [mul_assoc, h]
      simp only [mul_neg, mul_assoc]
    _ = -gamma5 := by simp only [transverseReflectionSpin_mul_self hn, one_mul]

/-- The factor `γ⁰` used for the Dirac adjoint is invariant under light-front parity. -/
theorem transverseReflectionSpin_congr_gamma_inl_zero_mul {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (Γ : Module.End ℂ Dirac) :
    chiralAdjoint (transverseReflectionSpin n) * ((gamma (Sum.inl 0) * Γ) *
      transverseReflectionSpin n) =
      gamma (Sum.inl 0) * (transverseReflectionSpin n * Γ * transverseReflectionSpin n) := by
  let S := transverseReflectionSpin n
  have h₀ : S * gamma (Sum.inl 0) * S = gamma (Sum.inl 0) := by
    have h := transverseReflectionSpin_mul_gammaMatrix_mul hn (basis (Sum.inl 0))
    rw [transverseIsometry_reflection hn] at h
    simpa [gammaMatrix_basis, ofLightFront_inl] using h
  rw [chiralAdjoint_transverseReflectionSpin]
  calc
    S * (gamma (Sum.inl 0) * Γ * S) =
        (S * gamma (Sum.inl 0) * S) * (S * Γ * S) := by
      rw [← mul_assoc, transverseReflectionSpin_conj_mul hn]
    _ = _ := by rw [h₀]

/-- Conjugation of the vector insertion `γ⁰ /p` implements reflection of the vector argument. -/
theorem transverseReflectionSpin_congr_vectorSpinInsertion {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (p : Lorentz.Vector) :
    chiralAdjoint (transverseReflectionSpin n) * (vectorSpinInsertion p *
      transverseReflectionSpin n) =
      vectorSpinInsertion (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) := by
  rw [vectorSpinInsertion_apply, transverseReflectionSpin_congr_gamma_inl_zero_mul hn,
    transverseReflectionSpin_mul_gammaMatrix_mul hn, vectorSpinInsertion_apply]

/-- The axial insertion `γ⁰ /p γ⁵` acquires an additional minus sign under reflection. -/
theorem transverseReflectionSpin_congr_axialSpinInsertion {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (p : Lorentz.Vector) :
    chiralAdjoint (transverseReflectionSpin n) * (vectorSpinInsertion p * gamma5 *
      transverseReflectionSpin n) =
      -(vectorSpinInsertion (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) * gamma5) := by
  let S := transverseReflectionSpin n
  rw [chiralAdjoint_transverseReflectionSpin]
  calc
    S * (vectorSpinInsertion p * gamma5 * S) =
        (S * (vectorSpinInsertion p * S)) * (S * gamma5 * S) := by
      rw [← mul_assoc, transverseReflectionSpin_conj_mul hn, mul_assoc S]
    _ = _ := by
      have hv := transverseReflectionSpin_congr_vectorSpinInsertion hn p
      rw [chiralAdjoint_transverseReflectionSpin] at hv
      rw [hv, transverseReflectionSpin_mul_gamma5_mul hn, mul_neg]

/-- The insertion `γ⁰ (c σ^{vw} γ⁵)` acquires a minus sign under reflection of both vector
arguments. This includes the leading-twist transversity projection when `c = i`, `v` is transverse
and `w` is the minus light-cone basis vector. -/
theorem transverseReflectionSpin_congr_sigmaMatrix_mul_gamma5 {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (c : ℂ) (v w : Lorentz.Vector) :
    chiralAdjoint (transverseReflectionSpin n) *
        ((gamma (Sum.inl 0) * (c • sigmaMatrix v w * gamma5)) * transverseReflectionSpin n) =
      -(gamma (Sum.inl 0) * (c • sigmaMatrix
        (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) v)
        (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) w) * gamma5)) := by
  let S := transverseReflectionSpin n
  have hσ : S * (c • sigmaMatrix v w) * S = c • sigmaMatrix
      (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) v)
      (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) w) := by
    simp only [S, sigmaMatrix_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      transverseReflectionSpin_conj_mul hn, transverseReflectionSpin_mul_gammaMatrix_mul hn]
  rw [transverseReflectionSpin_congr_gamma_inl_zero_mul hn, transverseReflectionSpin_conj_mul hn,
    hσ, transverseReflectionSpin_mul_gamma5_mul hn]
  simp only [mul_neg]

end EpsilonEridani.LightFront
