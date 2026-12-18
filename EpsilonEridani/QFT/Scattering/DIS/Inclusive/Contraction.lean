/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.CrossSection
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Contraction
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.PropertiesExtensions

/-!
# Inclusive cross section from the tensor contraction

The two parity-even and one parity-odd invariant coefficients give the full physical
leptonic–hadronic contraction. Both real parity-odd tensor models omit the factor i,
so the odd–odd contraction acquires a factor i² = -1. For massless leptons and nonzero p·q
and p·k the kinematic factor is (p·q)/y², up to the overall vector/axial-vector coupling.
The scaled identity also holds at p·q = 0, where both sides vanish.
This relates the tensor calculation to the exact target-mass bracket of Inclusive.CrossSection.
The coefficient of ε(·, ·, p, q) in the real hadronic tensor is F₃/(2 p·q).
The physical contraction of the real encodings is `minkowskiContract L W.flip`:
transposition preserves the symmetric part of `W` and negates its alternating part,
implementing the factor i² = -1 after the mixed contractions vanish.

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press
  (2004), ch. 3 for the tensor conventions and ch. 4 for the inclusive cross section.
* Particle Data Group, *Review of Particle Physics*, section "Structure functions", for the
  target-mass-exact bracket used in `Inclusive.CrossSection`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Inclusive

open Kinematics Tensors.Hadronic Tensors.Leptonic Tensors.Contraction
open Lorentz Lorentz.Vector LinearMap.BilinForm
open scoped Lorentz.Vector

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

variable (K : DisKinematics (Vector 3))

/-- The physical tensor contraction multiplied by y² equals the cross-section bracket multiplied
by p·q. Transposing the real hadronic form in `minkowskiContract` restores the factor
i² = -1 in the odd–odd contraction. The leptons are massless and the target has mass M.
For leptonic odd coefficient s, the bracket's sign parameter is -s. -/
theorem yInel_sq_mul_minkowskiContract_eq_minkowskiProduct_mul_crossSectionBracket
    (M s F1 F2 F3 : ℝ)
    (hk : η K.k K.k = 0) (hk' : η K.kPrime K.kPrime = 0) (hp : η K.p K.p = M ^ 2)
    (hpk : η K.p K.k ≠ 0) :
    K.yInel η ^ 2 *
      minkowskiContract (lMuNu η K + s • lMuNuOdd minkowskiVolumeForm K)
        (fromF1F2 η K F1 (F2 / η K.p K.q) +
          (F3 / (2 * η K.p K.q)) • aOfAlt minkowskiVolumeForm K).flip =
      η K.p K.q * crossSectionBracket M (-s) (K.xBj η) (K.Q2 η) (K.yInel η) F1 F2 F3 := by
  by_cases hpq : η K.p K.q = 0
  · simp [DisKinematics.yInel_def, hpq]
  have hs := isSymm_toBilinForm_minkowskiProduct (d := 3)
  have hkk : K.Q2 η = 2 * η K.k K.kPrime := by
    rw [DisKinematics.Q2_def, K.q_eq_sub,
      Kinematics.Bilin.apply_sub_self η hs, hk, hk']
    ring
  have hkq : η K.k K.q = -η K.k K.kPrime := by
    rw [K.q_eq_sub, sub_right, hk, zero_sub]
  have hk'q : η K.kPrime K.q = η K.k K.kPrime := by
    rw [K.q_eq_sub, sub_right, hk', hs.eq K.kPrime K.k, sub_zero]
  have hpk' : η K.p K.kPrime = η K.p K.k - η K.p K.q := by
    rw [K.q_eq_sub, sub_right]
    ring
  have hkk' : η K.k K.kPrime = K.Q2 η / 2 := by linarith
  -- Reduce each real tensor contraction to Q², p·k, p·q and the target mass.
  have hEven : minkowskiContract (lMuNu η K) (fromF1F2 η K F1 (F2 / η K.p K.q)) =
      K.Q2 η * F1 + (2 * η K.p K.k * (η K.p K.k - η K.p K.q) - K.Q2 η / 2 * M ^ 2) *
        (F2 / η K.p K.q) := by
    rw [minkowskiContract_lMuNu_fromF1F2 K _ _ hk hk', hkk', hpk', hp]
    ring
  have hOdd : minkowskiContract (lMuNuOdd minkowskiVolumeForm K) (aOfAlt minkowskiVolumeForm K) =
      -K.Q2 η * (2 * η K.p K.k - η K.p K.q) := by
    rw [minkowskiContract_lMuNuOdd_aOfAlt, hkq, hk'q, hs.eq K.k K.p, hs.eq K.kPrime K.p,
      hpk', hkk']
    ring
  rw [flip_add_smul_of_isSymm_of_isAlt
    (fromF1F2_isSymm η K isSymm_toBilinForm_minkowskiProduct F1 _)
    (isAlt_aOfAlt minkowskiVolumeForm K),
    sub_eq_add_neg (fromF1F2 η K F1 (F2 / η K.p K.q))
      ((F3 / (2 * η K.p K.q)) • aOfAlt minkowskiVolumeForm K),
    ← neg_smul (F3 / (2 * η K.p K.q)) (aOfAlt minkowskiVolumeForm K),
    minkowskiContract_add_smul_odd K _ _ _ _ (isAlt_lMuNuOdd minkowskiVolumeForm K)
      (isAlt_aOfAlt minkowskiVolumeForm K), hEven, hOdd]
  -- Express the result in Bjorken variables and cancel the kinematic denominators.
  rw [crossSectionBracket_def, Yminus_def, DisKinematics.yInel_def, DisKinematics.xBj_def]
  field_simp [hpq, hpk]
  ring

/-- The physical contraction for vector/axial-vector exchange has the same bracket, with
overall coupling cV² + cA² and leptonic odd coefficient 2 cV cA/(cV² + cA²).
The factor i² = -1 gives the opposite sign in the bracket parameter. -/
theorem yInel_sq_mul_minkowskiContract_lMuNuVA_eq_mul_minkowskiProduct_mul_crossSectionBracket
    (M cV cA F1 F2 F3 : ℝ)
    (hk : η K.k K.k = 0) (hk' : η K.kPrime K.kPrime = 0) (hp : η K.p K.p = M ^ 2)
    (hpk : η K.p K.k ≠ 0) :
    K.yInel η ^ 2 * minkowskiContract (lMuNuVA η minkowskiVolumeForm K cV cA)
        (fromF1F2 η K F1 (F2 / η K.p K.q) +
          (F3 / (2 * η K.p K.q)) • aOfAlt minkowskiVolumeForm K).flip =
      (cV ^ 2 + cA ^ 2) * (η K.p K.q *
        crossSectionBracket M (-(2 * cV * cA / (cV ^ 2 + cA ^ 2)))
          (K.xBj η) (K.Q2 η) (K.yInel η) F1 F2 F3) := by
  by_cases hc : cV ^ 2 + cA ^ 2 = 0
  · obtain ⟨hV, hA⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg cV) (sq_nonneg cA)).mp hc
    simp [sq_eq_zero_iff.mp hV, sq_eq_zero_iff.mp hA, lMuNuVA_def]
  have hL : lMuNuVA η minkowskiVolumeForm K cV cA =
      (cV ^ 2 + cA ^ 2) • (lMuNu η K +
        (2 * cV * cA / (cV ^ 2 + cA ^ 2)) • lMuNuOdd minkowskiVolumeForm K) := by
    ext v w
    rw [lMuNuVA_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hc]
  rw [hL, smul_left (B := minkowskiContract), ← mul_left_comm,
    yInel_sq_mul_minkowskiContract_eq_minkowskiProduct_mul_crossSectionBracket K _ _ _ _ _
      hk hk' hp hpk]

end EpsilonEridani.QFT.Scattering.DIS.Inclusive
