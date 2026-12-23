/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.PhotonAbsorption

/-!
# Beam-axis spin differences in polarised deep-inelastic scattering

The photon asymmetries refer to spin along and perpendicular to the photon momentum.
In a lepton scattering experiment the natural spin axes are instead along the incident
lepton and perpendicular to it in the scattering plane. We contract the helicity-odd
leptonic tensor `Leptonic.lMuNuOdd` with the spin-dependent hadronic tensor in the
orthonormal photon polarisation frame. Current conservation removes the photon direction.
The differences below are in reduced units, with the common flux, coupling and helicity
normalisation divided out. The sign uses the two imaginary factors of the physical
odd-odd contraction and the orientation of `A1` and `A2`.

For an incident massless lepton with rest-frame components `(E,a,0,b)`, write
`c = κ E - ν b` and `d = Q a`. The two spin differences are proportional to
`c b A₁ + d a A₂` and `-c a A₁ + d b A₂`, respectively. The relative admixture
of `A₂` in the longitudinal difference lies between zero and `γ` for massless
incoming and outgoing leptons. This is the kinematic suppression of the transverse
asymmetry in a longitudinal measurement.

References: M. Anselmino, A. Efremov and E. Leader, Phys. Rept. 261 (1995) 1, §§2–3;
B. Lampe and E. Reya, Phys. Rept. 332 (2000) 1, §§2–3.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

open Kinematics Tensors.Hadronic Tensors.Leptonic
open LinearMap (applyₗ)
open Module (Basis)

namespace PhotonFrame

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {g : Bilin V} {K : DisKinematics V} (B : PhotonFrame g K)

local notation "ν" => B.energy
local notation "κ" => B.momentum
local notation "Q" => Real.sqrt (K.Q2 g)
local notation "L" => B.longitudinalPhoton
local notation "e" => B.basis
local notation "T" => lMuNuOdd B.basis.det K

/-- The reduced helicity-odd contraction on the three physical photon polarisations.
The longitudinal photon has norm metric sign `+1`, the two transverse photons `-1`.
The two omitted factors of `i` account for the overall minus sign of the odd-odd
contraction. The factor of two from the two orders of an antisymmetric pair is absorbed
in the common normalisation. -/
def spinDifference : Bilin V →ₗ[ℝ] ℝ :=
  (-T (e 1) (e 2)) • B.sigmaTTPrime +
    T L (e 2) • B.sigmaLTPrime +
    (T L (e 1) / 2) •
      (applyₗ (e 1) ∘ₗ applyₗ L - applyₗ L ∘ₗ applyₗ (e 1))

/-- Evaluation of the reduced helicity-odd contraction. -/
@[simp] theorem spinDifference_apply (W : Bilin V) :
    B.spinDifference W =
      -T (e 1) (e 2) * B.sigmaTTPrime W + T L (e 2) * B.sigmaLTPrime W +
        T L (e 1) * (W L (e 1) - W (e 1) L) / 2 := by
  simp [spinDifference]
  ring

/-- The reduced spin difference depends only on the antisymmetric part. -/
theorem spinDifference_eq_zero_of_isSymm {W : Bilin V} (hW : W.IsSymm) :
    B.spinDifference W = 0 := by
  rw [B.spinDifference_apply, B.sigmaTTPrime_eq_zero_of_isSymm hW,
    B.sigmaLTPrime_eq_zero_of_isSymm hW, hW.eq L (e 1)]
  ring

variable {E a b : ℝ} (hk : K.k = E • B.basis 0 + a • B.basis 1 + b • B.basis 3)

include hk in
/-- With the incident lepton in the first-third spatial plane, only the transverse
helicity and longitudinal-transverse interference entries of its helicity tensor contribute. -/
theorem spinDifference_eq_of_k_eq (W : Bilin V) :
    B.spinDifference W =
      (κ * E - ν * b) * B.sigmaTTPrime W + (Q * a) * B.sigmaLTPrime W := by
  have h₁ : T (e 1) (e 2) = ν * b - κ * E := by
    rw [lMuNuOdd_apply, K.kPrime_eq, hk, B.q_eq, Basis.det_apply, Matrix.det_fin_four]
    simp [Basis.toMatrix_apply]
    ring
  have h₂ : T L (e 2) = Q * a := by
    rw [lMuNuOdd_apply, K.kPrime_eq, hk, B.q_eq, B.longitudinalPhoton_def,
      Basis.det_apply, Matrix.det_fin_four]
    simp [Basis.toMatrix_apply]
    have hQ : Q ≠ 0 := (Real.sqrt_pos.mpr B.virtuality_pos).ne'
    field_simp [hQ]
    have hQ2 := Real.sq_sqrt B.virtuality_pos.le
    linear_combination a * (B.Q2_eq.symm.trans hQ2.symm)
  have h₃ : T L (e 1) = 0 := by
    rw [lMuNuOdd_apply, K.kPrime_eq, hk, B.q_eq, B.longitudinalPhoton_def,
      Basis.det_apply, Matrix.det_fin_four]
    simp [Basis.toMatrix_apply]
  rw [B.spinDifference_apply, h₁, h₂, h₃]
  ring

variable (g₁ g₂ : ℝ)

local notation "A" => fromG1G2LinearMap g B.basis.det K g₁ g₂

private theorem sigmaTTPrime_spin_one : B.sigmaTTPrime (A (e 1)) = 0 := by
  have hq : g (e 1) K.q = 0 := by
    rw [B.isSymm.eq]
    exact B.apply_q_basis_eq_zero (by decide) (by decide)
  rw [B.sigmaTTPrime_eq_of_isAlt (isAlt_fromG1G2LinearMap _ _ _ _ _ _),
    fromG1G2LinearMap_apply_of_apply_q_eq_zero _ _ _ _ _ hq]
  simp only [LinearMap.smul_apply, smul_eq_mul, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply]
  have hdet : B.basis.det ![e 1, e 2, K.q, e 1] = 0 :=
    B.basis.det.map_eq_zero_of_eq _ (i := 0) (j := 3) (by simp) (by decide)
  rw [hdet, mul_zero]

private theorem sigmaLTPrime_spin_three : B.sigmaLTPrime (A (e 3)) = 0 := by
  rw [B.sigmaLTPrime_eq_of_isAlt (isAlt_fromG1G2LinearMap _ _ _ _ _ _),
    fromG1G2LinearMap_apply, spinStructureTwoLinearMap_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    spinStructureOneLinearMap_apply, AlternatingMap.bilinMap_apply]
  rw [B.longitudinalPhoton_def, B.p_eq, B.q_eq]
  simp [Basis.det_apply, Matrix.det_fin_four, Basis.toMatrix_apply]

include hk in
/-- For spin in the scattering plane the two spin-dependent photon absorptions
are selected by the components along the photon and the transverse photon axis. -/
theorem spinDifference_fromG1G2LinearMap (u v : ℝ) :
    B.spinDifference (A (u • e 1 + v • e 3)) =
      (κ * E - ν * b) * v * (g₁ - K.gammaSq g * g₂) +
        (Q * a) * u * (K.gamma g * (g₁ + g₂)) := by
  rw [B.spinDifference_eq_of_k_eq hk]
  simp only [map_add, map_smul, smul_eq_mul, B.sigmaTTPrime_spin_one,
    B.sigmaLTPrime_spin_three, B.sigmaTTPrime_fromG1G2LinearMap,
    B.sigmaLTPrime_fromG1G2LinearMap]
  ring

section BeamAxes

include hk

private theorem beam_sq (hnull : g K.k K.k = 0) : E ^ 2 = a ^ 2 + b ^ 2 := by
  rw [hk] at hnull
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hnull
  norm_num [B.gram] at hnull
  nlinarith

private theorem beam_transfer (hnull : g K.k K.k = 0) (hnull' : g K.kPrime K.kPrime = 0) :
    κ * b = ν * E + K.Q2 g / 2 := by
  have hqq : g K.q K.q = -K.Q2 g := by rw [K.Q2_def]; ring
  rw [K.kPrime_eq, Bilin.apply_sub_self g B.isSymm, hnull, hqq, hk, B.q_eq] at hnull'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hnull'
  norm_num [B.gram] at hnull'
  linarith

/-- The beam energy in the target rest frame is `(p·k)/M`. -/
theorem p_dot_k_of_k_eq : g K.p K.k = B.mass * E := by
  rw [B.p_eq, hk]
  norm_num [B.gram]

/-- The beam-aligned spin of a massless lepton in photon-frame coordinates. -/
theorem longitudinalSpin_eq_of_k_eq (hE : E ≠ 0) :
    longitudinalSpin g K = (a / E) • e 1 + (b / E) • e 3 := by
  rw [longitudinalSpin_def, B.sqrt_M2_eq, B.p_dot_k_of_k_eq hk, B.p_eq, hk]
  simp only [smul_add, smul_smul]
  have hM := B.mass_pos.ne'
  field_simp
  module

/-- The lepton has positive momentum along the photon axis when both leptons are massless. -/
theorem beam_longitudinal_pos (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) : 0 < b := by
  have ht := B.beam_transfer hk hnull hnull'
  have h := add_pos (mul_pos B.energy_pos hE) (half_pos B.virtuality_pos)
  exact pos_of_mul_pos_right (ht.symm ▸ h) B.momentum_pos.le

/-- The transverse spin in the scattering plane, with positive first spatial component,
is obtained by projecting the first frame direction orthogonally to the beam. -/
theorem transverseSpin_eq_of_k_eq (hE : 0 < E) (hb : 0 < b) (hnull : g K.k K.k = 0) :
    transverseSpin g K (e 1) = (b / E) • e 1 - (a / E) • e 3 := by
  have hs := B.beam_sq hk hnull
  have hkn : g K.k (e 1) = -a := by rw [hk]; norm_num [B.gram]
  have hpn : g K.p (e 1) = 0 := by rw [B.p_eq]; norm_num [B.gram]
  have hc : transverseComponent g K (e 1) =
      (b / E) • ((b / E) • e 1 - (a / E) • e 3) := by
    rw [transverseComponent_def, B.p_dot_k_of_k_eq hk, B.M2_eq, hkn, hpn, B.p_eq, hk]
    simp only [smul_add, smul_sub, smul_smul]
    have hM := B.mass_pos.ne'
    have hE0 := hE.ne'
    match_scalars <;> field_simp <;> nlinarith [congrArg (B.mass * ·) hs]
  have hn : g ((b / E) • e 1 - (a / E) • e 3)
      ((b / E) • e 1 - (a / E) • e 3) = -1 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    norm_num [B.gram]
    field_simp
    nlinarith
  rw [transverseSpin_def, hc]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hn, smul_smul]
  rw [show -(b / E * (b / E * -1)) = (b / E) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hb hE), inv_mul_cancel₀ (div_pos hb hE).ne',
    one_smul]

/-- The longitudinal spin difference before dividing out the depolarisation normalisation. -/
theorem spinDifference_longitudinalSpin (hE : E ≠ 0) :
    B.spinDifference (A (longitudinalSpin g K)) =
      (κ * E - ν * b) * (b / E) * (g₁ - K.gammaSq g * g₂) +
        (Q * a) * (a / E) * (K.gamma g * (g₁ + g₂)) := by
  rw [B.longitudinalSpin_eq_of_k_eq hk hE, B.spinDifference_fromG1G2LinearMap hk]

/-- The transverse spin difference before dividing out the depolarisation normalisation. -/
theorem spinDifference_transverseSpin (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) :
    B.spinDifference (A (transverseSpin g K (e 1))) =
      -(κ * E - ν * b) * (a / E) * (g₁ - K.gammaSq g * g₂) +
        (Q * a) * (b / E) * (K.gamma g * (g₁ + g₂)) := by
  have hb := B.beam_longitudinal_pos hk hE hnull hnull'
  rw [B.transverseSpin_eq_of_k_eq hk hE hb hnull, sub_eq_add_neg, ← neg_smul,
    B.spinDifference_fromG1G2LinearMap hk]
  ring

/-- The denominator of the longitudinal admixture is strictly positive in physical
massless-lepton kinematics. -/
theorem longitudinalAdmixture_den_pos (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) : 0 < b * (κ * E - ν * b) := by
  have hb := B.beam_longitudinal_pos hk hE hnull hnull'
  have hs := B.beam_sq hk hnull
  have hκ : ν < κ := by
    have hQ := B.virtuality_pos
    rw [B.Q2_eq] at hQ
    nlinarith [B.energy_pos, B.momentum_pos]
  have hbE : b ≤ E := le_of_sq_le_sq (by nlinarith [sq_nonneg a]) hE.le
  have hc : 0 < κ * E - ν * b := by
    have h₁ := mul_lt_mul_of_pos_right hκ hE
    have h₂ := mul_le_mul_of_nonneg_left hbE B.energy_pos.le
    linarith
  exact mul_pos hb hc

/-- For massless leptons, the coefficient of `A₂` relative to `A₁` in the
longitudinal spin difference is nonnegative and at most `γ`. -/
theorem longitudinalAdmixture_le_gamma (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) :
    0 ≤ Q * a ^ 2 / (b * (κ * E - ν * b)) ∧
      Q * a ^ 2 / (b * (κ * E - ν * b)) ≤ K.gamma g := by
  have hden := B.longitudinalAdmixture_den_pos hk hE hnull hnull'
  have hs := B.beam_sq hk hnull
  have ht := B.beam_transfer hk hnull hnull'
  constructor
  · positivity
  rw [B.gamma_eq, div_le_div_iff₀ hden B.energy_pos]
  have hbound : ν * a ^ 2 ≤ b * (κ * E - ν * b) := by
    have h₁ := mul_le_mul_of_nonneg_right (show ν * E ≤ κ * b by
      linarith [B.virtuality_pos]) hE.le
    nlinarith [congrArg (ν * ·) hs]
  have h₂ := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg (K.Q2 g))
  nlinarith

/-- The measured longitudinal spin difference as a combination of the photon
asymmetries, with the transverse absorption and the beam depolarisation weights explicit. -/
theorem spinDifference_longitudinalSpin_eq_asymmetries {W : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0) (hE : 0 < E)
    (hnull : g K.k K.k = 0) (hnull' : g K.kPrime K.kPrime = 0) :
    let a₁ := B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    let a₂ := B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    B.spinDifference (A (longitudinalSpin g K)) =
      F1 * (b * (κ * E - ν * b) / E) *
        (a₁ + Q * a ^ 2 / (b * (κ * E - ν * b)) * a₂) := by
  dsimp only
  rw [B.spinDifference_longitudinalSpin hk g₁ g₂ hE.ne', B.A1_eq hW hF, B.A2_eq hW hF]
  have hden := (B.longitudinalAdmixture_den_pos hk hE hnull hnull').ne'
  rw [show (κ * E - ν * b) * (b / E) = (b * (κ * E - ν * b)) / E by ring]
  generalize hd : b * (κ * E - ν * b) = d at hden ⊢
  field_simp [hE.ne', hden]

/-- The measured transverse spin difference as the other linear combination of the photon
asymmetries. The transverse target points in the scattering plane toward positive `e₁`. -/
theorem spinDifference_transverseSpin_eq_asymmetries {W : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0) (hE : 0 < E)
    (hnull : g K.k K.k = 0) (hnull' : g K.kPrime K.kPrime = 0) :
    let a₁ := B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    let a₂ := B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    B.spinDifference (A (transverseSpin g K (e 1))) =
      F1 * (-(κ * E - ν * b) * (a / E) * a₁ + (Q * a) * (b / E) * a₂) := by
  dsimp only
  rw [B.spinDifference_transverseSpin hk g₁ g₂ hE hnull hnull', B.A1_eq hW hF, B.A2_eq hW hF]
  field_simp [hE.ne']

end BeamAxes

end PhotonFrame

section Example

open Kinematics.Witness (gFour eventFour)

/-- A scattering event with the same target and transfer as `eventFour`, but nonzero
lepton momentum transverse to the photon. Both leptons are massless. -/
private def obliqueEvent : DisKinematics (Fin 4 → ℝ) :=
  { eventFour with
    k := ![37 / 8, 3 / 2, 0, 35 / 8]
    kPrime := ![13 / 8, 3 / 2, 0, -5 / 8]
    hq := by ext i; fin_cases i <;> norm_num }

private def obliquePhotonFrame : PhotonFrame gFour obliqueEvent where
  basis := Pi.basisFun ℝ (Fin 4)
  gram := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Pi.basisFun_apply, Pi.single_apply]
  p_rest := by ext i; fin_cases i <;> norm_num [obliqueEvent, Pi.basisFun_apply, Pi.single_apply]
  q_axis := by ext i; fin_cases i <;> norm_num [obliqueEvent, Pi.basisFun_apply, Pi.single_apply]
  mass_coord_pos := by norm_num [obliqueEvent]
  energy_coord_pos := by norm_num [obliqueEvent]
  momentum_coord_pos := by norm_num [obliqueEvent]
  virtuality_pos := by norm_num [obliqueEvent, DisKinematics.Q2_def]

/-- With `g₁ = 1` and `g₂ = 0`, both reduced beam-spin differences are nonzero in
this event, including the transverse interference term. -/
example :
    let B := obliquePhotonFrame
    let A := fromG1G2LinearMap gFour B.basis.det obliqueEvent 1 0
    B.spinDifference (A (longitudinalSpin gFour obliqueEvent)) = 446 / 37 ∧
      B.spinDifference (A (transverseSpin gFour obliqueEvent (B.basis 1))) = 160 / 37 := by
  dsimp only
  have hk : obliqueEvent.k = (37 / 8 : ℝ) • obliquePhotonFrame.basis 0 +
      (3 / 2 : ℝ) • obliquePhotonFrame.basis 1 + (35 / 8 : ℝ) • obliquePhotonFrame.basis 3 := by
    ext i
    fin_cases i <;> norm_num [obliqueEvent, obliquePhotonFrame, Pi.basisFun_apply, Pi.single_apply]
  have hnull : gFour obliqueEvent.k obliqueEvent.k = 0 := by norm_num [obliqueEvent]
  have hnull' : gFour obliqueEvent.kPrime obliqueEvent.kPrime = 0 := by norm_num [obliqueEvent]
  rw [obliquePhotonFrame.spinDifference_longitudinalSpin hk 1 0 (by norm_num),
    obliquePhotonFrame.spinDifference_transverseSpin hk 1 0 (by norm_num) hnull hnull',
    obliquePhotonFrame.gamma_eq]
  norm_num [PhotonFrame.energy_def, PhotonFrame.momentum_def, obliquePhotonFrame, obliqueEvent,
    DisKinematics.Q2_def]

end Example

end EpsilonEridani.QFT.Scattering.DIS.Polarized
