/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Phase space of semi-inclusive DIS

In `ℓ P → ℓ' P_h X`, the observed hadron has energy fraction
`z_h = (P · P_h) / (P · q)`. In the target rest frame its energy is `z_h ν`, where `ν = q⁰`.
With the photon along the positive third axis, the transverse momentum of the hadron is the
existing light-front `Lorentz.Vector.transversePart` of `P_h`.

The hadron mass shell fixes the magnitude of the longitudinal momentum at given `z_h` and
`P_hT`. Of its two possible signs, the forward choice maximizes the squared recoil mass
`(P + q - P_h)²`. This yields a necessary and sufficient transverse-momentum bound at any
specified recoil-mass threshold, with separate energy conditions for the observed hadron and
the recoil.

The invariant conventions follow Bacchetta et al., *Semi-inclusive deep inelastic scattering
at small transverse momentum*, JHEP **02** (2007) 093, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics

open Lorentz.Vector EpsilonEridani.LightFront
open scoped Lorentz.Vector Real InnerProductSpace

local notation "V" => Lorentz.Vector 3
local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- In the target rest frame, `z_h` is the hadron energy divided by the photon energy. -/
lemma hadronEnergyFraction_eq_timeComponent_div (K : DisKinematics V)
    (hp : K.p.spatialPart = 0) (hM : K.p.timeComponent ≠ 0) :
    K.hadronEnergyFraction η = K.pPrime.timeComponent / K.q.timeComponent := by
  simp only [hadronEnergyFraction_def, ContinuousLinearMap.toBilinForm_apply,
    minkowskiProduct_eq_timeComponent_mul_of_spatialPart_eq_zero _ _ hp, mul_div_mul_left _ _ hM]

/-- At a positive energy transfer in the target rest frame, the observed hadron and recoil
mass thresholds bound the SIDIS fraction from below and above, respectively. -/
theorem hadronEnergyFraction_mem_Icc (K : DisKinematics V)
    (hp : K.p.spatialPart = 0) (hM : K.p.timeComponent ≠ 0)
    (hν : 0 < K.q.timeComponent) {mH mX : ℝ}
    (hH : mH ^ 2 ≤ ⟪K.pPrime, K.pPrime⟫ₘ) (hE : 0 ≤ K.pPrime.timeComponent)
    (hX : mX ^ 2 ≤ ⟪K.p + K.q - K.pPrime, K.p + K.q - K.pPrime⟫ₘ)
    (hEX : 0 ≤ (K.p + K.q - K.pPrime).timeComponent) :
    K.hadronEnergyFraction η ∈
      Set.Icc (mH / K.q.timeComponent)
        (1 + (K.p.timeComponent - mX) / K.q.timeComponent) := by
  rw [hadronEnergyFraction_eq_timeComponent_div K hp hM, Set.mem_Icc]
  have hHadron := le_of_sq_le_sq (hH.trans (minkowskiProduct_self_le_timeComponent_sq _)) hE
  have hRecoil := le_of_sq_le_sq (hX.trans (minkowskiProduct_self_le_timeComponent_sq _)) hEX
  refine ⟨div_le_div_of_nonneg_right hHadron hν.le, ?_⟩
  rw [← div_self hν.ne', ← add_div]
  apply div_le_div_of_nonneg_right _ hν.le
  simp only [apply_sub, apply_add] at hRecoil
  linarith

/-- The squared recoil mass in the target rest frame for a photon with zero transverse momentum.
Its dependence on the observed hadron's longitudinal momentum is linear at fixed hadron energy
and invariant mass. -/
lemma minkowskiProduct_recoil_self_eq (K : DisKinematics V) (hp : K.p.spatialPart = 0)
    (hq : K.q.transversePart = 0) (pH : V) :
    ⟪K.p + K.q - pH, K.p + K.q - pH⟫ₘ =
      K.W2 η + ⟪pH, pH⟫ₘ - 2 * (K.p.timeComponent + K.q.timeComponent) * pH.timeComponent +
        2 * K.q (Sum.inr 2) * pH (Sum.inr 2) := by
  have hprod : ⟪K.p + K.q, pH⟫ₘ =
      (K.p.timeComponent + K.q.timeComponent) * pH.timeComponent -
        K.q (Sum.inr 2) * pH (Sum.inr 2) := by
    simp only [map_add, _root_.add_apply,
      minkowskiProduct_eq_timeComponent_mul_of_spatialPart_eq_zero _ _ hp,
      minkowskiProduct_eq_timeComponent_inr_two_transversePart K.q, hq, inner_zero_left, sub_zero]
    ring
  rw [minkowskiProduct_sub_self, DisKinematics.W2, ContinuousLinearMap.toBilinForm_apply, hprod]
  ring

/-- The exact transverse phase space at fixed `z_h` for an observed hadron of mass `mH`
and a squared recoil-mass threshold `mX²`. The target is at rest and the photon
points along the positive third axis. Write `E = z_h ν` and `W² = (P + q)²`. The recoil
threshold requires a longitudinal hadron momentum of at least
`(mX² - W² - mH² + 2 (M + ν) E) / (2 q³)`. Only its positive part reduces the maximum
`|P_hT|²` below the shell bound `E² - mH²`. -/
theorem exists_hadronMomentum_iff (K : DisKinematics V)
    (hp : K.p.spatialPart = 0) (hM : K.p.timeComponent ≠ 0)
    (hq : K.q.transversePart = 0) (hqz : 0 < K.q (Sum.inr 2))
    (hν : K.q.timeComponent ≠ 0) (z mH mX : ℝ) (PhT : E²) :
    let E := z * K.q.timeComponent
    let T := K.p.timeComponent + K.q.timeComponent
    let L := (mX ^ 2 - K.W2 η - mH ^ 2 + 2 * T * E) / (2 * K.q (Sum.inr 2))
    (∃ pH : V, ({ K with pPrime := pH } : DisKinematics V).hadronEnergyFraction η = z ∧
      pH.transversePart = PhT ∧ 0 ≤ pH.timeComponent ∧ ⟪pH, pH⟫ₘ = mH ^ 2 ∧
      0 ≤ (K.p + K.q - pH).timeComponent ∧
      mX ^ 2 ≤ ⟪K.p + K.q - pH, K.p + K.q - pH⟫ₘ) ↔
      0 ≤ E ∧ E ≤ T ∧ ‖PhT‖ ^ 2 + (max 0 L) ^ 2 ≤ E ^ 2 - mH ^ 2 := by
  dsimp only
  set E := z * K.q.timeComponent
  set T := K.p.timeComponent + K.q.timeComponent
  set L := (mX ^ 2 - K.W2 η - mH ^ 2 + 2 * T * E) / (2 * K.q (Sum.inr 2))
  have henergy (pH : V) :
      ({ K with pPrime := pH } : DisKinematics V).hadronEnergyFraction η = z ↔
        pH.timeComponent = E := by
    rw [hadronEnergyFraction_eq_timeComponent_div { K with pPrime := pH } hp hM, div_eq_iff hν]
  have hlong (pH : V) (hE : pH.timeComponent = E) (hm : ⟪pH, pH⟫ₘ = mH ^ 2) :
      mX ^ 2 ≤ ⟪K.p + K.q - pH, K.p + K.q - pH⟫ₘ ↔ L ≤ pH (Sum.inr 2) := by
    rw [minkowskiProduct_recoil_self_eq K hp hq pH, hm, hE,
      div_le_iff₀ (by positivity : 0 < 2 * K.q (Sum.inr 2))]
    dsimp only [T]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨pH, hz, hT, hE, hm, hEX, hX⟩
    have hz' := (henergy pH).mp hz
    have hm' := minkowskiProduct_self_eq_timeComponent_inr_two_transversePart pH
    rw [hz', hT, hm] at hm'
    have hL : L ≤ pH (Sum.inr 2) := (hlong pH hz' hm).mp hX
    -- The recoil condition bounds the signed momentum, and the shell uses its magnitude.
    have hmax : max 0 L ≤ |pH (Sum.inr 2)| :=
      max_le (abs_nonneg _) (hL.trans (le_abs_self _))
    exact ⟨hz' ▸ hE, by simpa only [apply_sub, apply_add, hz', T, sub_nonneg] using hEX,
      by nlinarith [pow_le_pow_left₀ (le_max_left 0 L) hmax 2, sq_abs (pH (Sum.inr 2))]⟩
  · rintro ⟨hE, hEX, hbound⟩
    -- Choose the forward solution of the hadron mass shell.
    let ℓ := √(E ^ 2 - mH ^ 2 - ‖PhT‖ ^ 2)
    have hℓ : ℓ ^ 2 = E ^ 2 - mH ^ 2 - ‖PhT‖ ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (max 0 L)])
    let pH := ofLightFront ((E + ℓ) / √2) ((E - ℓ) / √2) PhT
    have hp0 : pH.timeComponent = E := ofLightFront_add_sub_inl_zero E ℓ PhT
    have hp3 : pH (Sum.inr 2) = ℓ := ofLightFront_add_sub_inr_two E ℓ PhT
    have hpT : pH.transversePart = PhT := transversePart_ofLightFront _ _ _
    have hm : ⟪pH, pH⟫ₘ = mH ^ 2 := by
      rw [minkowskiProduct_self_eq_timeComponent_inr_two_transversePart, hp0, hp3, hpT, hℓ]
      ring
    refine ⟨pH, (henergy pH).2 hp0, hpT, hp0 ▸ hE, hm, ?_, (hlong pH hp0 hm).2 ?_⟩
    · simpa only [apply_sub, apply_add, hp0, T, sub_nonneg] using hEX
    · rw [hp3]
      apply (le_max_right 0 L).trans
      apply (sq_le_sq₀ (le_max_left 0 L) (Real.sqrt_nonneg _)).mp
      rw [hℓ]
      linarith

end EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics
