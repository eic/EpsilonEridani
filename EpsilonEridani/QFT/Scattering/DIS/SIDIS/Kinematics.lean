/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.RestFrame
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Rest-frame kinematic bounds for semi-inclusive DIS

In `ℓ P → ℓ' P_h X`, the observed hadron has energy fraction
`z_h = (P · P_h) / (P · q)`. In the target rest frame its energy is `z_h ν`, where `ν = q⁰`.
With the photon along the positive third axis, the transverse momentum of the hadron is the
existing light-front `Lorentz.Vector.transversePart` of `P_h`.

The hadron mass shell fixes the magnitude of the longitudinal momentum at given `z_h` and
`P_hT`. Of its two possible signs, the forward choice maximizes the squared recoil mass
`(P + q - P_h)²`. This yields a necessary and sufficient transverse-momentum bound at any
specified recoil-mass threshold, with separate energy conditions for the observed hadron and
the recoil. The bounds characterize these algebraic constraints for fixed initial kinematics.
For physical DIS, the target rest energy, energy transfer, and spacelike virtuality additionally
satisfy `M > 0`, `ν > 0`, and `Q² > 0`.

The invariant conventions follow Bacchetta et al., *Semi-inclusive deep inelastic scattering
at small transverse momentum*, JHEP **02** (2007) 093, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics

section

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The SIDIS energy fraction `z_h = (P · P_h) / (P · q)` of the observed hadron `pPrime`. -/
noncomputable def hadronEnergyFraction (g : Bilin V) (K : DisKinematics V) : ℝ :=
  g K.p K.pPrime / g K.p K.q

/-- The invariant expression for the SIDIS hadron energy fraction. -/
lemma hadronEnergyFraction_def (g : Bilin V) (K : DisKinematics V) :
    K.hadronEnergyFraction g = g K.p K.pPrime / g K.p K.q := (rfl)

/-- The SIDIS fraction multiplied by `P · q` recovers `P · P_h`. -/
lemma hadronEnergyFraction_mul_pq (g : Bilin V) (K : DisKinematics V) (hpq : g K.p K.q ≠ 0) :
    K.hadronEnergyFraction g * g K.p K.q = g K.p K.pPrime :=
  (div_mul_cancel₀ _ hpq)

/-- A nonzero SIDIS fraction requires a nonzero `P · q`. -/
lemma pq_ne_zero_of_hadronEnergyFraction_ne_zero (g : Bilin V) (K : DisKinematics V)
    (hz : K.hadronEnergyFraction g ≠ 0) : g K.p K.q ≠ 0 := by
  intro hpq
  exact hz (by simp [hadronEnergyFraction_def, hpq])

end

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
    minkowskiProduct_eq_timeComponent_spatialPart, hp, inner_zero_left, sub_zero,
    mul_div_mul_left _ _ hM]

/-- At a positive energy transfer in the target rest frame, the observed hadron and recoil
squared mass thresholds bound the SIDIS fraction from below and above, respectively. The
endpoints use `|mH|` and `|mX|`, the nonnegative square roots of those thresholds. This
algebraic bound uses only the nonvanishing of the target rest energy. -/
theorem hadronEnergyFraction_mem_Icc (K : DisKinematics V)
    (hp : K.p.spatialPart = 0) (hM : K.p.timeComponent ≠ 0)
    (hν : 0 < K.q.timeComponent) {mH mX : ℝ}
    (hH : mH ^ 2 ≤ ⟪K.pPrime, K.pPrime⟫ₘ) (hE : 0 ≤ K.pPrime.timeComponent)
    (hX : mX ^ 2 ≤ ⟪K.p + K.q - K.pPrime, K.p + K.q - K.pPrime⟫ₘ)
    (hEX : 0 ≤ (K.p + K.q - K.pPrime).timeComponent) :
    K.hadronEnergyFraction η ∈
      Set.Icc (|mH| / K.q.timeComponent)
        (1 + (K.p.timeComponent - |mX|) / K.q.timeComponent) := by
  rw [hadronEnergyFraction_eq_timeComponent_div K hp hM, Set.mem_Icc]
  rw [← sq_abs mH] at hH
  rw [← sq_abs mX] at hX
  have hHadron := le_of_sq_le_sq (hH.trans (minkowskiProduct_self_le_timeComponent_sq _)) hE
  have hRecoil := le_of_sq_le_sq (hX.trans (minkowskiProduct_self_le_timeComponent_sq _)) hEX
  refine ⟨div_le_div_of_nonneg_right hHadron hν.le, ?_⟩
  rw [← div_self hν.ne', ← add_div]
  apply div_le_div_of_nonneg_right _ hν.le
  rw [timeComponent_sub, timeComponent_add] at hRecoil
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
      minkowskiProduct_eq_timeComponent_inr_two_transversePart K.q, hq, inner_zero_left, sub_zero]
    rw [minkowskiProduct_eq_timeComponent_spatialPart K.p, hp, inner_zero_left, sub_zero]
    ring
  rw [minkowskiProduct_sub_self, DisKinematics.W2, ContinuousLinearMap.toBilinForm_apply, hprod]
  ring

/-- The exact transverse-momentum bound from the hadron mass shell and recoil constraints
at fixed `z_h`, with squared mass `mH²` and squared recoil-mass threshold `mX²`.
The target is at rest and the photon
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
    exact ⟨hz' ▸ hE,
      by simpa only [timeComponent_sub, timeComponent_add, hz', T, sub_nonneg] using hEX,
      by linarith [pow_le_pow_left₀ (le_max_left 0 L) hmax 2, sq_abs (pH (Sum.inr 2))]⟩
  · rintro ⟨hE, hEX, hbound⟩
    -- Choose the forward solution of the hadron mass shell.
    let ℓ := √(E ^ 2 - mH ^ 2 - ‖PhT‖ ^ 2)
    have hℓ : ℓ ^ 2 = E ^ 2 - mH ^ 2 - ‖PhT‖ ^ 2 :=
      Real.sq_sqrt (by linarith [sq_nonneg (max 0 L)])
    let pH := ofLightFront ((E + ℓ) / √2) ((E - ℓ) / √2) PhT
    have hp0 : pH.timeComponent = E := ofLightFront_add_sub_inl E ℓ PhT 0
    have hp3 : pH (Sum.inr 2) = ℓ := ofLightFront_add_sub_inr_two E ℓ PhT
    have hpT : pH.transversePart = PhT := transversePart_ofLightFront _ _ _
    have hm : ⟪pH, pH⟫ₘ = mH ^ 2 := by
      rw [minkowskiProduct_self_eq_timeComponent_inr_two_transversePart, hp0, hp3, hpT, hℓ]
      ring
    refine ⟨pH, (henergy pH).2 hp0, hpT, hp0 ▸ hE, hm, ?_, (hlong pH hp0 hm).2 ?_⟩
    · simpa only [timeComponent_sub, timeComponent_add, hp0, T, sub_nonneg] using hEX
    · rw [hp3]
      apply (le_max_right 0 L).trans
      apply (sq_le_sq₀ (le_max_left 0 L) (Real.sqrt_nonneg _)).mp
      rw [hℓ]
      linarith

/-- The same mass-shell and recoil bound at fixed fraction `z` and virtuality `Q²`, for
energy transfer `ν` and target rest energy `M`. The photon longitudinal momentum is
`√(ν² + Q²)` and the recoil bound uses the hadronic invariant mass `M² + 2 M ν - Q²`. -/
theorem exists_hadronMomentum_iff_of_Q2 (K : DisKinematics V)
    (hp : K.p.spatialPart = 0) (hM : K.p.timeComponent ≠ 0)
    (hq : K.q.transversePart = 0) (hqz : 0 < K.q (Sum.inr 2))
    (hν : K.q.timeComponent ≠ 0) (z mH mX : ℝ) (PhT : E²) :
    let M := K.p.timeComponent
    let ν := K.q.timeComponent
    let E := z * ν
    let T := M + ν
    let L := (mX ^ 2 - (M ^ 2 + 2 * M * ν - K.Q2 η) - mH ^ 2 + 2 * T * E) /
      (2 * √(ν ^ 2 + K.Q2 η))
    (∃ pH : V, ({ K with pPrime := pH } : DisKinematics V).hadronEnergyFraction η = z ∧
      pH.transversePart = PhT ∧ 0 ≤ pH.timeComponent ∧ ⟪pH, pH⟫ₘ = mH ^ 2 ∧
      0 ≤ (K.p + K.q - pH).timeComponent ∧
      mX ^ 2 ≤ ⟪K.p + K.q - pH, K.p + K.q - pH⟫ₘ) ↔
      0 ≤ E ∧ E ≤ T ∧ ‖PhT‖ ^ 2 + (max 0 L) ^ 2 ≤ E ^ 2 - mH ^ 2 := by
  have hW : K.W2 η = K.p.timeComponent ^ 2 +
      2 * K.p.timeComponent * K.q.timeComponent - K.Q2 η := by
    rw [W2_eq_with_Q2 _ _ isSymm_toBilinForm_minkowskiProduct, pow_two]
    simp only [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_eq_timeComponent_spatialPart, hp, inner_zero_left, sub_zero, mul_assoc]
  simpa only [hW, K.q_inr_two_eq_sqrt hq hqz.le] using
    K.exists_hadronMomentum_iff hp hM hq hqz hν z mH mX PhT

end EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics
