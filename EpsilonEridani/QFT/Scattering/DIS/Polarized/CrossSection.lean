/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.PhotonAbsorption

/-!
# Beam-axis cross-section differences in polarised deep-inelastic scattering

The photon asymmetries refer to spin along and perpendicular to the photon momentum.
In a lepton scattering experiment the natural spin axes are instead along the incident
lepton and perpendicular to it in the scattering plane. We contract the helicity-odd
leptonic tensor `Leptonic.lMuNuOdd` with the spin-dependent hadronic tensor in the
orthonormal photon polarisation frame. Current conservation removes the photon direction.
The differences below are in reduced units, with the common flux, coupling and helicity
normalisation divided out. The sign uses the two imaginary factors of the physical
odd-odd contraction and the orientation of `A1` and `A2`.

For an incident massless lepton with rest-frame components `(E,a,0,b)`, write
`c = κ E - ν b` and `d = Q a`. The two cross-section differences are proportional to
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
def crossSectionDifference : Bilin V →ₗ[ℝ] ℝ :=
  (-T (e 1) (e 2)) • B.sigmaTTPrime +
    T L (e 2) • B.sigmaLTPrime +
    (T L (e 1) / 2) •
      (applyₗ (e 1) ∘ₗ applyₗ L - applyₗ L ∘ₗ applyₗ (e 1))

/-- Evaluation of the reduced helicity-odd contraction. -/
@[simp] theorem crossSectionDifference_apply (W : Bilin V) :
    B.crossSectionDifference W =
      -T (e 1) (e 2) * B.sigmaTTPrime W + T L (e 2) * B.sigmaLTPrime W +
        T L (e 1) * (W L (e 1) - W (e 1) L) / 2 := by
  simp [crossSectionDifference]
  ring

/-- The reduced cross-section difference depends only on the antisymmetric part. -/
theorem crossSectionDifference_eq_zero_of_isSymm {W : Bilin V} (hW : W.IsSymm) :
    B.crossSectionDifference W = 0 := by
  rw [B.crossSectionDifference_apply, B.sigmaTTPrime_eq_zero_of_isSymm hW,
    B.sigmaLTPrime_eq_zero_of_isSymm hW, hW.eq L (e 1)]
  ring

variable {E a b : ℝ} (hk : K.k = E • B.basis 0 + a • B.basis 1 + b • B.basis 3)

include hk in
/-- With the incident lepton in the first-third spatial plane, only the transverse
helicity and longitudinal-transverse interference entries of its helicity tensor contribute. -/
theorem crossSectionDifference_eq_of_k_eq (W : Bilin V) :
    B.crossSectionDifference W =
      (κ * E - ν * b) * B.sigmaTTPrime W + (Q * a) * B.sigmaLTPrime W := by
  have h₁ : T (e 1) (e 2) = ν * b - κ * E := by
    rw [lMuNuOdd_eq_bilinMap, AlternatingMap.bilinMap_apply, hk, B.q_eq,
      Basis.det_apply, Matrix.det_fin_four]
    simp [Basis.toMatrix_apply]
    ring
  have hplane (v : V) :
      B.basis.det ![L, v, K.q, e 0] = 0 ∧ B.basis.det ![L, v, K.q, e 3] = 0 := by
    constructor
    · simpa using B.det_longitudinalPhoton_q_smul_add_eq_zero v 1 0
    · simpa using B.det_longitudinalPhoton_q_smul_add_eq_zero v 0 1
  have h (v : V) : T L v = a * B.basis.det ![L, v, K.q, e 1] := by
    rw [lMuNuOdd_eq_bilinMap, hk]
    simp only [AlternatingMap.bilinMap_pair_add_snd, AlternatingMap.bilinMap_pair_smul_snd,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, AlternatingMap.bilinMap_apply,
      (hplane v).1, (hplane v).2, mul_zero, zero_add, add_zero]
  have h₂ : T L (e 2) = Q * a := by
    rw [h, B.det_longitudinalPhoton_basis_two_q_basis_one, mul_comm]
  have h₃ : T L (e 1) = 0 := by
    rw [h, B.basis.det.map_eq_zero_of_eq _ (i := 1) (j := 3) (by simp) (by decide), mul_zero]
  rw [B.crossSectionDifference_apply, h₁, h₂, h₃]
  ring

variable (g₁ g₂ : ℝ)

local notation "A" => fromG1G2LinearMap g B.basis.det K g₁ g₂

include hk in
/-- For spin in the scattering plane the two spin-dependent photon absorptions
are selected by the components along the photon and the transverse photon axis. -/
theorem crossSectionDifference_fromG1G2LinearMap (u v : ℝ) :
    B.crossSectionDifference (A (u • e 1 + v • e 3)) =
      (κ * E - ν * b) * v * (g₁ - K.gammaSq g * g₂) +
        (Q * a) * u * (K.gamma g * (g₁ + g₂)) := by
  rw [B.crossSectionDifference_eq_of_k_eq hk]
  simp only [map_add, map_smul, smul_eq_mul, B.sigmaTTPrime_fromG1G2LinearMap_basis_one,
    B.sigmaLTPrime_fromG1G2LinearMap_basis_three, B.sigmaTTPrime_fromG1G2LinearMap,
    B.sigmaLTPrime_fromG1G2LinearMap]
  ring

/-- The reduced depolarisation weight of `A₁` for beam-aligned target spin,
given the beam energy `E` and momentum component `b` along the photon axis. -/
def longitudinalDepolarisation (E b : ℝ) : ℝ := b * (κ * E - ν * b) / E

lemma longitudinalDepolarisation_def (E b : ℝ) :
    B.longitudinalDepolarisation E b = b * (κ * E - ν * b) / E := (rfl)

/-- The longitudinal depolarisation weight times the nonzero beam energy. -/
lemma longitudinalDepolarisation_mul_energy (E b : ℝ) (hE : E ≠ 0) :
    B.longitudinalDepolarisation E b * E = b * (κ * E - ν * b) := by
  rw [B.longitudinalDepolarisation_def, div_mul_cancel₀ _ hE]

/-- The relative weight `η` of `A₂` for beam-aligned target spin, with `a` the
transverse lepton momentum and `E, b` its energy and photon-axis momentum.
For nonzero beam energy, this is `Q a² / (b (κ E - ν b))`. -/
def longitudinalAdmixture (E a b : ℝ) : ℝ :=
  Q * a ^ 2 / (B.longitudinalDepolarisation E b * E)

lemma longitudinalAdmixture_def (E a b : ℝ) :
    B.longitudinalAdmixture E a b = Q * a ^ 2 / (B.longitudinalDepolarisation E b * E) := (rfl)

/-- The longitudinal admixture expressed directly in the beam coordinates. -/
lemma longitudinalAdmixture_eq (E a b : ℝ) (hE : E ≠ 0) :
    B.longitudinalAdmixture E a b = Q * a ^ 2 / (b * (κ * E - ν * b)) := by
  rw [B.longitudinalAdmixture_def, B.longitudinalDepolarisation_mul_energy E b hE]

/-- The reduced depolarisation weight of `A₁` for beam-transverse target spin. -/
def transverseDepolarisationA1 (E a b : ℝ) : ℝ := -(κ * E - ν * b) * (a / E)

lemma transverseDepolarisationA1_def (E a b : ℝ) :
    B.transverseDepolarisationA1 E a b = -(κ * E - ν * b) * (a / E) := (rfl)

/-- The reduced depolarisation weight of `A₂` for beam-transverse target spin. -/
def transverseDepolarisationA2 (E a b : ℝ) : ℝ :=
  Real.sqrt (κ ^ 2 - ν ^ 2) * a * (b / E)

lemma transverseDepolarisationA2_def (E a b : ℝ) :
    B.transverseDepolarisationA2 E a b = Real.sqrt (κ ^ 2 - ν ^ 2) * a * (b / E) := (rfl)

section BeamAxes

include hk

/-- A massless incoming lepton has energy squared equal to its spatial momentum squared. -/
theorem beam_sq_of_k_eq (hnull : g K.k K.k = 0) : E ^ 2 = a ^ 2 + b ^ 2 := by
  rw [hk] at hnull
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hnull
  norm_num [B.gram] at hnull
  linarith

/-- With both leptons massless, the longitudinal beam momentum is fixed by the
energy and virtuality of the photon and the incoming lepton energy. -/
theorem beam_transfer_of_k_eq (hnull : g K.k K.k = 0) (hnull' : g K.kPrime K.kPrime = 0) :
    κ * b = ν * E + K.Q2 g / 2 := by
  rw [K.kPrime_eq, Bilin.apply_sub_self g B.isSymm, hnull, q_sq_eq_neg_Q2,
    hk, B.q_eq] at hnull'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hnull'
  norm_num [B.gram] at hnull'
  linarith

/-- The beam energy in the target rest frame is `(p·k)/M`. -/
theorem p_dot_k_of_k_eq : g K.p K.k = B.mass * E := by
  rw [B.p_eq, hk]
  norm_num [B.gram]

/-- The target spin vector aligned with the incident lepton beam, written in
photon-frame coordinates. -/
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
  have ht := B.beam_transfer_of_k_eq hk hnull hnull'
  have h := add_pos (mul_pos B.energy_pos hE) (half_pos B.virtuality_pos)
  exact pos_of_mul_pos_right (ht.symm ▸ h) B.momentum_pos.le

/-- The transverse spin in the scattering plane, with positive first spatial component,
is obtained by projecting the first frame direction orthogonally to the beam. -/
theorem transverseSpin_eq_of_k_eq (hE : 0 < E) (hb : 0 < b) (hnull : g K.k K.k = 0) :
    transverseSpin g K (e 1) = (b / E) • e 1 - (a / E) • e 3 := by
  have hs := B.beam_sq_of_k_eq hk hnull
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
  have hnorm : -g (transverseComponent g K (e 1)) (transverseComponent g K (e 1)) =
      (b / E) ^ 2 := by
    rw [hc]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hn]
    ring
  rw [transverseSpin_def, hnorm, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hb hE), hc,
    smul_smul, inv_mul_cancel₀ (div_pos hb hE).ne', one_smul]

/-- The reduced longitudinal cross-section difference in terms of the spin structure functions. -/
theorem crossSectionDifference_longitudinalSpin (hE : E ≠ 0) :
    B.crossSectionDifference (A (longitudinalSpin g K)) =
      (κ * E - ν * b) * (b / E) * (g₁ - K.gammaSq g * g₂) +
        (Q * a) * (a / E) * (K.gamma g * (g₁ + g₂)) := by
  rw [B.longitudinalSpin_eq_of_k_eq hk hE, B.crossSectionDifference_fromG1G2LinearMap hk]

/-- The reduced transverse cross-section difference in terms of the spin structure functions. -/
theorem crossSectionDifference_transverseSpin (hE : 0 < E) (hb : 0 < b)
    (hnull : g K.k K.k = 0) :
    B.crossSectionDifference (A (transverseSpin g K (e 1))) =
      -(κ * E - ν * b) * (a / E) * (g₁ - K.gammaSq g * g₂) +
        (Q * a) * (b / E) * (K.gamma g * (g₁ + g₂)) := by
  rw [B.transverseSpin_eq_of_k_eq hk hE hb hnull, sub_eq_add_neg, ← neg_smul,
    B.crossSectionDifference_fromG1G2LinearMap hk]
  ring

/-- The denominator of the longitudinal admixture is strictly positive in physical
massless-lepton kinematics. -/
theorem longitudinalAdmixture_den_pos (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) : 0 < B.longitudinalDepolarisation E b * E := by
  rw [B.longitudinalDepolarisation_mul_energy E b hE.ne']
  have hb := B.beam_longitudinal_pos hk hE hnull hnull'
  have hs := B.beam_sq_of_k_eq hk hnull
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

/-- The longitudinal admixture is nonnegative in physical massless-lepton kinematics. -/
theorem longitudinalAdmixture_nonneg (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) : 0 ≤ B.longitudinalAdmixture E a b := by
  rw [B.longitudinalAdmixture_def]
  exact div_nonneg (by positivity) (B.longitudinalAdmixture_den_pos hk hE hnull hnull').le

/-- For massless leptons, the longitudinal admixture is at most `γ`. -/
theorem longitudinalAdmixture_le_gamma (hE : 0 < E) (hnull : g K.k K.k = 0)
    (hnull' : g K.kPrime K.kPrime = 0) :
    B.longitudinalAdmixture E a b ≤ K.gamma g := by
  have hden := B.longitudinalAdmixture_den_pos hk hE hnull hnull'
  rw [B.longitudinalDepolarisation_mul_energy E b hE.ne'] at hden
  rw [B.longitudinalAdmixture_eq E a b hE.ne']
  have hs := B.beam_sq_of_k_eq hk hnull
  have ht := B.beam_transfer_of_k_eq hk hnull hnull'
  rw [B.gamma_eq, div_le_div_iff₀ hden B.energy_pos]
  have hbound : ν * a ^ 2 ≤ b * (κ * E - ν * b) := by
    have h₁ := mul_le_mul_of_nonneg_right (show ν * E ≤ κ * b by
      linarith [B.virtuality_pos]) hE.le
    nlinarith [congrArg (ν * ·) hs]
  have h₂ := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg (K.Q2 g))
  nlinarith

/-- The measured longitudinal cross-section difference as a combination of the photon
asymmetries, with the transverse absorption and the beam depolarisation weights explicit. -/
theorem crossSectionDifference_longitudinalSpin_eq_asymmetries {W : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0) (hE : 0 < E)
    (hnull : g K.k K.k = 0) (hnull' : g K.kPrime K.kPrime = 0) :
    let a₁ := B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    let a₂ := B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    B.crossSectionDifference (A (longitudinalSpin g K)) =
      F1 * B.longitudinalDepolarisation E b * (a₁ + B.longitudinalAdmixture E a b * a₂) := by
  dsimp only
  rw [B.crossSectionDifference_longitudinalSpin hk g₁ g₂ hE.ne', B.A1_eq hW hF, B.A2_eq hW hF]
  have hden := (B.longitudinalAdmixture_den_pos hk hE hnull hnull').ne'
  rw [B.longitudinalDepolarisation_mul_energy E b hE.ne'] at hden
  rw [B.longitudinalAdmixture_eq E a b hE.ne', B.longitudinalDepolarisation_def]
  rw [show (κ * E - ν * b) * (b / E) = (b * (κ * E - ν * b)) / E by ring]
  generalize hd : b * (κ * E - ν * b) = d at hden ⊢
  field_simp [hE.ne', hden]

/-- The measured transverse cross-section difference as the other linear combination of
the photon asymmetries. The transverse target points toward positive `e₁` in the
scattering plane. -/
theorem crossSectionDifference_transverseSpin_eq_asymmetries {W : Bilin V} {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0) (hE : 0 < E)
    (hb : 0 < b) (hnull : g K.k K.k = 0) :
    let a₁ := B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    let a₂ := B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
      (B.sigmaT_add_ne_zero hW hF (isAlt_fromG1G2 _ _ _ _))
    B.crossSectionDifference (A (transverseSpin g K (e 1))) =
      F1 * (B.transverseDepolarisationA1 E a b * a₁ + B.transverseDepolarisationA2 E a b * a₂) := by
  dsimp only
  rw [B.crossSectionDifference_transverseSpin hk g₁ g₂ hE hb hnull, B.A1_eq hW hF,
    B.A2_eq hW hF, B.transverseDepolarisationA1_def, B.transverseDepolarisationA2_def, ← B.Q2_eq]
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

/-- With `g₁ = 1` and `g₂ = 0`, both reduced beam-axis cross-section differences are nonzero in
this event, including the transverse interference term. -/
example :
    let B := obliquePhotonFrame
    let A := fromG1G2LinearMap gFour B.basis.det obliqueEvent 1 0
    B.crossSectionDifference (A (longitudinalSpin gFour obliqueEvent)) = 446 / 37 ∧
      B.crossSectionDifference (A (transverseSpin gFour obliqueEvent (B.basis 1))) = 160 / 37 := by
  dsimp only
  have hk : obliqueEvent.k = (37 / 8 : ℝ) • obliquePhotonFrame.basis 0 +
      (3 / 2 : ℝ) • obliquePhotonFrame.basis 1 + (35 / 8 : ℝ) • obliquePhotonFrame.basis 3 := by
    ext i
    fin_cases i <;> norm_num [obliqueEvent, obliquePhotonFrame, Pi.basisFun_apply, Pi.single_apply]
  have hnull : gFour obliqueEvent.k obliqueEvent.k = 0 := by norm_num [obliqueEvent]
  have hnull' : gFour obliqueEvent.kPrime obliqueEvent.kPrime = 0 := by norm_num [obliqueEvent]
  have hb := obliquePhotonFrame.beam_longitudinal_pos hk (by norm_num) hnull hnull'
  rw [obliquePhotonFrame.crossSectionDifference_longitudinalSpin hk 1 0 (by norm_num),
    obliquePhotonFrame.crossSectionDifference_transverseSpin hk 1 0 (by norm_num) hb hnull,
    obliquePhotonFrame.gamma_eq]
  norm_num [PhotonFrame.energy_def, PhotonFrame.momentum_def, obliquePhotonFrame, obliqueEvent,
    DisKinematics.Q2_def]

end Example

end EpsilonEridani.QFT.Scattering.DIS.Polarized
