/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import EpsilonEridani.Mathematics.Algebra.Group.Basic
import TauCeti.Algebra.Ring.Commute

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

/-- The Clifford conjugation by the spin representative implements light-front parity. -/
theorem transverseReflectionSpin_mul_gammaMatrix_mul {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (p : Lorentz.Vector) :
    transverseReflectionSpin n * gammaMatrix p * transverseReflectionSpin n =
      gammaMatrix (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) := by
  let t := ofLightFront 0 0 n
  have hS : transverseReflectionSpin n = gammaMatrix t * gamma5 := rfl
  have ht : gammaMatrix t * gammaMatrix t = -(1 : Module.End ℂ Dirac) := by
    rw [gammaMatrix_mul_self]
    simp [t, hn]
  have hs : gammaMatrix t * gammaMatrix p =
      (2 * ⟪t, p⟫ₘ) • (1 : Module.End ℂ Dirac) - gammaMatrix p * gammaMatrix t :=
    eq_sub_of_add_eq (gammaMatrix_anticomm t p)
  calc
    transverseReflectionSpin n * gammaMatrix p * transverseReflectionSpin n =
        gammaMatrix t * ((gamma5 * gammaMatrix p) * transverseReflectionSpin n) := by
      simp [hS, mul_assoc]
    _ = -(gammaMatrix t * (gammaMatrix p * gamma5 * transverseReflectionSpin n)) := by
      simp [gamma5_mul_gammaMatrix]
    _ = gammaMatrix t * (gammaMatrix p * gammaMatrix t) := by
      simp [hS, gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5]
    _ = gammaMatrix t * gammaMatrix p * gammaMatrix t := by simp [mul_assoc]
    _ = gammaMatrix p + (2 * ⟪t, p⟫ₘ) • gammaMatrix t := by
      simp [hs, sub_mul, mul_assoc, ht, add_comm]
    _ = gammaMatrix (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) := by
      simp only [transverseIsometry_reflection hn, map_add, map_smul, t]

private theorem gamma_inl_zero_mul_gammaMatrix_ofLightFront_zero_zero
    (n : EuclideanSpace ℝ (Fin 2)) :
    gamma (Sum.inl 0) * gammaMatrix (ofLightFront 0 0 n) =
      -(gammaMatrix (ofLightFront 0 0 n) * gamma (Sum.inl 0)) := by
  have h₀ : ⟪basis (Sum.inl 0), ofLightFront 0 0 n⟫ₘ = 0 := by simp [ofLightFront_inl]
  simpa [gammaMatrix_basis] using
    gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero h₀

/-- The transverse reflection spin representative is self-adjoint. -/
@[simp]
theorem chiralAdjoint_transverseReflectionSpin (n : EuclideanSpace ℝ (Fin 2)) :
    chiralAdjoint (transverseReflectionSpin n) = transverseReflectionSpin n := by
  let t := ofLightFront 0 0 n
  have h : gamma (Sum.inl 0) * gammaMatrix t = -(gammaMatrix t * gamma (Sum.inl 0)) :=
    gamma_inl_zero_mul_gammaMatrix_ofLightFront_zero_zero n
  have hAdj : chiralAdjoint (gammaMatrix t) = -gammaMatrix t := by
    calc
      chiralAdjoint (gammaMatrix t) =
          gamma (Sum.inl 0) * gammaMatrix t * gamma (Sum.inl 0) := chiralAdjoint_gammaMatrix t
      _ = -(gammaMatrix t * (gamma (Sum.inl 0) * gamma (Sum.inl 0))) := by
        simp [h, mul_assoc]
      _ = _ := by simp [gamma_inl_zero_mul_self]
  rw [transverseReflectionSpin_def, Module.End.chiralAdjoint_mul, hAdj]
  simp [gamma5_mul_gammaMatrix, t]

/-- Chirality changes sign under the transverse reflection. -/
theorem transverseReflectionSpin_mul_gamma5_mul {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) :
    transverseReflectionSpin n * gamma5 * transverseReflectionSpin n = -gamma5 := by
  have h : transverseReflectionSpin n * gamma5 = -(gamma5 * transverseReflectionSpin n) :=
    gammaMatrix_mul_gamma5_mul_gamma5_eq_neg_gamma5_mul _
  calc
    transverseReflectionSpin n * gamma5 * transverseReflectionSpin n =
        -(gamma5 * transverseReflectionSpin n * transverseReflectionSpin n) := by simp [h]
    _ = -gamma5 := by simp [mul_assoc, hn]

/-- The transverse spin representative commutes with `γ⁰` for every transverse normal. -/
theorem transverseReflectionSpin_commute_gamma_inl_zero (n : EuclideanSpace ℝ (Fin 2)) :
    Commute (transverseReflectionSpin n) (gamma (Sum.inl 0)) := by
  rw [transverseReflectionSpin_def]
  exact TauCeti.commute_mul_of_mul_eq_neg_mul (by
    rw [gamma_inl_zero_mul_gammaMatrix_ofLightFront_zero_zero, neg_neg]) (gamma5_mul_gamma _)

/-- The transverse spin reflection is invariant under conjugation by `γ⁰`. Together with
`chiralAdjoint_transverseReflectionSpin`, this gives its invariance under the Dirac adjoint. -/
@[simp]
theorem gamma_inl_zero_mul_transverseReflectionSpin_mul (n : EuclideanSpace ℝ (Fin 2)) :
    gamma (Sum.inl 0) * transverseReflectionSpin n * gamma (Sum.inl 0) =
      transverseReflectionSpin n := by
  rw [(transverseReflectionSpin_commute_gamma_inl_zero n).symm.eq, mul_assoc,
    gamma_inl_zero_mul_self, mul_one]

/-- The `γ⁰` factor of a Dirac insertion commutes with the transverse spin representative. -/
theorem transverseReflectionSpin_congr_gamma_inl_zero_mul (n : EuclideanSpace ℝ (Fin 2))
    (Γ : Module.End ℂ Dirac) :
    chiralAdjoint (transverseReflectionSpin n) * ((gamma (Sum.inl 0) * Γ) *
      transverseReflectionSpin n) =
      gamma (Sum.inl 0) * (transverseReflectionSpin n * Γ * transverseReflectionSpin n) := by
  simp only [chiralAdjoint_transverseReflectionSpin, ← mul_assoc,
    (transverseReflectionSpin_commute_gamma_inl_zero n).eq]

/-- Conjugation of the vector insertion `γ⁰ /p` implements reflection of the vector argument. -/
theorem transverseReflectionSpin_congr_vectorSpinInsertion {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (p : Lorentz.Vector) :
    chiralAdjoint (transverseReflectionSpin n) * (vectorSpinInsertion p *
      transverseReflectionSpin n) =
      vectorSpinInsertion (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p) := by
  rw [vectorSpinInsertion_apply, transverseReflectionSpin_congr_gamma_inl_zero_mul n,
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
      rw [← mul_assoc, mul_mul_mul_of_mul_self_eq_one (transverseReflectionSpin_mul_self hn),
        mul_assoc S]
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
      mul_mul_mul_of_mul_self_eq_one (transverseReflectionSpin_mul_self hn),
      transverseReflectionSpin_mul_gammaMatrix_mul hn]
  rw [transverseReflectionSpin_congr_gamma_inl_zero_mul n,
    mul_mul_mul_of_mul_self_eq_one (transverseReflectionSpin_mul_self hn),
    hσ, transverseReflectionSpin_mul_gamma5_mul hn]
  simp only [mul_neg]

/-- The insertion `γ⁰ (c σ^{vw} γ⁵)` with `v` along a transverse axis `e_t`: congruence by the spin
representative gives minus the combination, with the coefficients of row `t` of the reflection
matrix, of the insertions with `v` along the transverse axes `e_k` and `w` replaced by its
reflection. -/
theorem transverseReflectionSpin_congr_sigmaMatrix_single_mul_gamma5
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (c : ℂ) (t : Fin 2) (w : Lorentz.Vector) :
    chiralAdjoint (transverseReflectionSpin n) *
        ((gamma (Sum.inl 0) * (c • sigmaMatrix
          (ofLightFront 0 0 (EuclideanSpace.single t 1)) w * gamma5)) *
            transverseReflectionSpin n) =
      ∑ k, -transverseIsometryMatrix ((ℝ ∙ n)ᗮ.reflection) t k • (gamma (Sum.inl 0) *
        (c • sigmaMatrix (ofLightFront 0 0 (EuclideanSpace.single k 1))
          (transverseIsometry ((ℝ ∙ n)ᗮ.reflection) w) * gamma5)) := by
  -- The reflected axis, expanded in the two axes.
  have he : ofLightFront 0 0 ((ℝ ∙ n)ᗮ.reflection (EuclideanSpace.single t 1)) =
      ∑ k, (ℝ ∙ n)ᗮ.reflection (EuclideanSpace.single t 1) k •
        ofLightFront 0 0 (EuclideanSpace.single k 1) := by
    apply ext_lightFront
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
    · ext k
      fin_cases k <;> simp [Fin.sum_univ_two]
  have hB (k : Fin 2) : transverseIsometryMatrix ((ℝ ∙ n)ᗮ.reflection) t k =
      ((ℝ ∙ n)ᗮ.reflection (EuclideanSpace.single t 1) k : ℝ) := by
    rw [← transverseIsometryMatrix_apply]
    exact congrFun₂ (transpose_transverseIsometryMatrix_reflection _) k t
  rw [transverseReflectionSpin_congr_sigmaMatrix_mul_gamma5 hn, transverseIsometry_ofLightFront, he]
  simp only [Fin.sum_univ_two, hB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ← Complex.coe_smul, _root_.smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

end EpsilonEridani.LightFront
