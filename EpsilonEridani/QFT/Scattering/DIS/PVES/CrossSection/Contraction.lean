/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.NeutralCurrent
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.LeptonicTrace
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Contraction

/-!
# Electroweak cross sections from the leptonic trace

The massless, helicity-projected Dirac trace has a real symmetric part and an imaginary
alternating part. Contracting it with the unpolarised hadronic tensor gives the inclusive
cross-section bracket, with each current contributing its own chiral coupling. This works
for two distinct current vertices as well as for the square of a single current.
The hadronic tensor uses the normalisation `F₂/(p·q)`, `F₃/(2 p·q)` of the inclusive tensor
contraction, using half the volume form contraction as the parity-odd basis in
`fromF1F2F3`. The mixed symmetric–alternating contractions vanish, and the two factors of `i`
in the alternating contraction account for the transpose in the real tensor convention.
For a definite beam helicity, a vector-current trace can have an alternating part. The
pure-photon contribution has a parity-even hadronic tensor (`F₃ = 0`). On summing over beam
helicities, the coefficient of the alternating contraction is proportional to the mixed
vector–axial coupling `c_V d_A + c_A d_V`.

The factor converting the Dirac trace contraction to the differential cross section is
`flux / (x Q²) * y² / (2 p·q)`. The two in the denominator comes from the fixed-helicity spin
trace. The flux and relative propagator factors are as in `CrossSection.neutralCurrent`.
The interference hadronic tensor includes both current orderings in this convention.

References: Devenish and Cooper-Sarkar, *Deep Inelastic Scattering* (2004), ch. 3–4;
H1 and ZEUS Collaborations, Eur. Phys. J. C **75** (2015) 580, section 2.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive Kinematics Tensors.Leptonic Tensors.Hadronic Tensors.Contraction
open Lorentz Lorentz.Vector LinearMap.BilinForm Complex
open scoped Lorentz.Vector

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

variable (K : DisKinematics (Vector 3))

/-- The real part of the full Lorentz contraction of the helicity-projected leptonic trace
with a hadronic tensor of invariant structure functions `F₁`, `F₂`, `F₃`.
Both indices of the hadronic tensor are raised with the inverse Minkowski metric. Its
imaginary part is
`i F₃ ε(·, ·, p, q)/(2 p·q)`. The real coupling pairs `c`, `d` specify the two lepton vertices. -/
def helicityLeptonicContraction (h : Bool) (c d : VectorAxialCouplings)
    (F1 F2 F3 : ℝ) : ℝ :=
  ∑ i : Fin 1 ⊕ Fin 3, ∑ j : Fin 1 ⊕ Fin 3,
    minkowskiMatrix i i * minkowskiMatrix j j *
      (helicityLeptonicTrace K h c d (basis i) (basis j) *
        ((fromF1F2 g K F1 (F2 / g K.p K.q) (basis i) (basis j) : ℂ) +
          I * ((F3 / (2 * g K.p K.q) *
            aOfAlt minkowskiVolumeForm K (basis i) (basis j) : ℝ) : ℂ))).re

/-- Component formula for the real part of the contraction, retaining the Dirac trace. -/
theorem helicityLeptonicContraction_def (h : Bool) (c d : VectorAxialCouplings)
    (F1 F2 F3 : ℝ) :
    helicityLeptonicContraction K h c d F1 F2 F3 =
      ∑ i : Fin 1 ⊕ Fin 3, ∑ j : Fin 1 ⊕ Fin 3,
        minkowskiMatrix i i * minkowskiMatrix j j *
          (helicityLeptonicTrace K h c d (basis i) (basis j) *
            ((fromF1F2 g K F1 (F2 / g K.p K.q) (basis i) (basis j) : ℂ) +
              I * ((F3 / (2 * g K.p K.q) *
                aOfAlt minkowskiVolumeForm K (basis i) (basis j) : ℝ) : ℂ))).re :=
  (rfl)

/-- The contraction of a leptonic tensor with parity-odd coefficient `s` against the transposed
hadronic tensor, split into its parity-even part and its parity-odd part: the mixed
symmetric–alternating contractions vanish, and the transpose reverses the sign of `F₃`. -/
private theorem minkowskiContract_lMuNu_add_smul_lMuNuOdd_fromF1F2F3_flip (s F1 F2 F3 : ℝ) :
    minkowskiContract (lMuNu g K + s • lMuNuOdd minkowskiVolumeForm K)
        (fromF1F2F3 g K ((2 : ℝ)⁻¹ • aOfAlt minkowskiVolumeForm K) F1 F2 F3).flip =
      minkowskiContract (lMuNu g K) (fromF1F2 g K F1 (F2 / g K.p K.q)) +
        s * (-F3 / g K.p K.q * 2⁻¹) *
          minkowskiContract (lMuNuOdd minkowskiVolumeForm K) (aOfAlt minkowskiVolumeForm K) := by
  rw [fromF1F2F3_flip isSymm_toBilinForm_minkowskiProduct
    ((isAlt_aOfAlt minkowskiVolumeForm K).smul _), fromF1F2F3_def, smul_smul,
    minkowskiContract_add_smul_odd K _ _ _ _ (isAlt_lMuNuOdd minkowskiVolumeForm K)
      (isAlt_aOfAlt minkowskiVolumeForm K)]

/-- The trace contraction in the real tensor convention. Transposing the hadronic form
incorporates the minus sign from multiplying the two imaginary parts. -/
theorem helicityLeptonicContraction_eq (h : Bool) (c d : VectorAxialCouplings)
    (F1 F2 F3 : ℝ) :
    helicityLeptonicContraction K h c d F1 F2 F3 =
      2 * c.helicityCoupling h * d.helicityCoupling h *
        minkowskiContract (lMuNu g K + (-helicitySign h) • lMuNuOdd minkowskiVolumeForm K)
          (fromF1F2F3 g K ((2 : ℝ)⁻¹ • aOfAlt minkowskiVolumeForm K) F1 F2 F3).flip := by
  rw [minkowskiContract_lMuNu_add_smul_lMuNuOdd_fromF1F2F3_flip]
  simp only [helicityLeptonicContraction_def, minkowskiContract_apply, mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [helicityLeptonicTrace_eq, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The contraction split into its parity-even and parity-odd parts, `2 c_λ d_λ (S + λ F₃ A)`,
where `S` and `A` depend neither on the helicity, nor on the couplings, nor on `F₃`. -/
theorem helicityLeptonicContraction_eq_mul_add (h : Bool) (c d : VectorAxialCouplings)
    (F1 F2 F3 : ℝ) :
    helicityLeptonicContraction K h c d F1 F2 F3 =
      2 * (c.helicityCoupling h * d.helicityCoupling h) *
        (minkowskiContract (lMuNu g K) (fromF1F2 g K F1 (F2 / g K.p K.q)) +
          helicitySign h * F3 * (minkowskiContract (lMuNuOdd minkowskiVolumeForm K)
            (aOfAlt minkowskiVolumeForm K) / (2 * g K.p K.q))) := by
  rw [helicityLeptonicContraction_eq, minkowskiContract_lMuNu_add_smul_lMuNuOdd_fromF1F2F3_flip]
  ring

/-- The contraction depends on the helicity and on the parity-odd structure function only through
the product `λ F₃`, and on the two vertices only through the product `c_λ d_λ` of their chiral
couplings. This holds at every kinematic point. -/
theorem helicityLeptonicContraction_congr {h h' : Bool} {c d c' d' : VectorAxialCouplings}
    {F3 F3' : ℝ} (hcd : c.helicityCoupling h * d.helicityCoupling h =
      c'.helicityCoupling h' * d'.helicityCoupling h')
    (hF : helicitySign h * F3 = helicitySign h' * F3') (F1 F2 : ℝ) :
    helicityLeptonicContraction K h c d F1 F2 F3 =
      helicityLeptonicContraction K h' c' d' F1 F2 F3' := by
  rw [helicityLeptonicContraction_eq_mul_add, helicityLeptonicContraction_eq_mul_add, hcd, hF]

/-- The contraction evaluated in the DIS invariants, for massless incident and outgoing
leptons and target mass `M`. The factor of the coupling product comes from the two vertices.
The identity remains valid when `p·q = 0`, since both sides then vanish. -/
theorem yInel_sq_mul_helicityLeptonicContraction (h : Bool)
    (c d : VectorAxialCouplings) (M F1 F2 F3 : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) :
    K.yInel g ^ 2 * helicityLeptonicContraction K h c d F1 F2 F3 =
      2 * c.helicityCoupling h * d.helicityCoupling h * (g K.p K.q *
        crossSectionBracket M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3) := by
  rw [helicityLeptonicContraction_eq, ← mul_left_comm,
    yInel_sq_mul_minkowskiContract_eq_minkowskiProduct_mul_crossSectionBracket
      K M (-helicitySign h) F1 F2 F3 hk hk' hp hpk, neg_neg]

/-- The contraction normalised by the factor `y² / (2 p·q)` of the inclusive cross section is the
coupling product `c_λ d_λ` times the inclusive bracket, for massless incident and outgoing leptons,
target mass `M` and `p·q ≠ 0`. -/
theorem yInel_sq_div_mul_helicityLeptonicContraction (h : Bool)
    (c d : VectorAxialCouplings) (M F1 F2 F3 : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) (hpq : g K.p K.q ≠ 0) :
    K.yInel g ^ 2 / (2 * g K.p K.q) * helicityLeptonicContraction K h c d F1 F2 F3 =
      c.helicityCoupling h * d.helicityCoupling h *
        crossSectionBracket M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3 := by
  rw [div_mul_eq_mul_div, yInel_sq_mul_helicityLeptonicContraction K h c d M F1 F2 F3 hk hk' hp hpk]
  field_simp

/-- The spin-summed contraction in terms of `F₂`, `F_L = F₂ - 2 x F₁`, and `x F₃`, with
exact target-mass kinematics. The parity-even coefficients are weighted by
`c_V d_V + c_A d_A`, while the parity-odd coefficient is weighted by `c_V d_A + c_A d_V`.
In particular, the latter coefficient vanishes for two vector vertices. -/
theorem yInel_sq_mul_helicityLeptonicContraction_true_add_false
    (c d : VectorAxialCouplings) (M F1 F2 F3 : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) :
    K.yInel g ^ 2 * (helicityLeptonicContraction K true c d F1 F2 F3 +
        helicityLeptonicContraction K false c d F1 F2 F3) =
      4 * g K.p K.q *
        ((c.gV * d.gV + c.gA * d.gA) *
          (Yplus (K.yInel g) * F2 - K.yInel g ^ 2 * Tensors.Longitudinal.FL (K.xBj g) F1 F2 -
            2 * M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g * F2) +
          (c.gV * d.gA + c.gA * d.gV) * Yminus (K.yInel g) * (K.xBj g * F3)) := by
  rw [mul_add, yInel_sq_mul_helicityLeptonicContraction K true c d M F1 F2 F3 hk hk' hp hpk,
    yInel_sq_mul_helicityLeptonicContraction K false c d M F1 F2 F3 hk hk' hp hpk]
  simp only [crossSectionBracket_eq_FL, VectorAxialCouplings.helicityCoupling_def,
    helicitySign_true, helicitySign_false]
  ring

/-- Normalising the contracted trace by the inclusive photon flux gives the differential
cross section for the current pair, with the appropriate product of lepton couplings.
When `p·q = 0`, both sides vanish under the totalised division convention. -/
theorem flux_mul_helicityLeptonicContraction_eq_mul_dSigmaDxDQ2 (h : Bool)
    (c d : VectorAxialCouplings)
    (flux M F1 F2 F3 : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) :
    flux / (K.xBj g * K.Q2 g) * (K.yInel g ^ 2 / (2 * g K.p K.q)) *
        helicityLeptonicContraction K h c d F1 F2 F3 =
      c.helicityCoupling h * d.helicityCoupling h *
        dSigmaDxDQ2 flux M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3 := by
  by_cases hpq : g K.p K.q = 0
  · simp [dSigmaDxDQ2_def, DisKinematics.xBj_def, hpq]
  rw [mul_assoc, yInel_sq_div_mul_helicityLeptonicContraction K h c d M F1 F2 F3 hk hk' hp hpk hpq,
    dSigmaDxDQ2_def]
  ring

/-- The full neutral-current cross section equals the sum of the Dirac trace contractions
for the photon, interference and `Z` terms. The photon has vertex `(q, 0)` and no odd
hadronic structure function. The interference tensor includes both current orderings. -/
theorem neutralCurrent_eq_helicityLeptonicContraction (h : Bool)
    (ℓ : VectorAxialCouplings) (flux M q η : ℝ) (H : NeutralCurrentStructureFunctions)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) :
    neutralCurrent flux M (K.xBj g) (K.Q2 g) (K.yInel g) q η ℓ H h =
      flux / (K.xBj g * K.Q2 g) * (K.yInel g ^ 2 / (2 * g K.p K.q)) *
        (helicityLeptonicContraction K h ⟨q, 0⟩ ⟨q, 0⟩ H.photonF1 H.photonF2 0 +
          η * helicityLeptonicContraction K h ⟨q, 0⟩ ℓ H.gammaZF1 H.gammaZF2 H.gammaZF3 +
          η ^ 2 * helicityLeptonicContraction K h ℓ ℓ H.zBosonF1 H.zBosonF2 H.zBosonF3) := by
  rw [neutralCurrent_eq_add, photonTerm_eq_sq_mul_dSigmaDxDQ2 (s := helicitySign h),
    gammaZTerm_def, zBosonTerm_def]
  -- Distribute the common flux before applying the trace evaluation to each current pair.
  simp only [mul_add, mul_left_comm _ η, mul_left_comm _ (η ^ 2),
    flux_mul_helicityLeptonicContraction_eq_mul_dSigmaDxDQ2 K h _ _ flux M _ _ _ hk hk' hp hpk,
    VectorAxialCouplings.helicityCoupling_def]
  ring

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
