/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.SIDIS.Kinematics

/-!
# The three transverse momenta in semi-inclusive DIS

Take a frame in which the target and virtual photon are longitudinal, with the current
jet moving predominantly along the positive third axis. Write `k` for the incoming
parton momentum and `k + q` for the struck parton momentum after absorption of the photon.
The three momenta entering the tree-level transverse convolution are:

* `k_T`: the transverse part of `k` in the photon-target frame.
* `P_hT`: the transverse part of the observed hadron momentum `P_h` in that frame.
* `K_T`: the fragmentation momentum in the convolution convention,
  `z_f • relativeTransverse (k + q) P_h`, where the light-cone fragmentation fraction
  is `z_f = P_h⁺/(k + q)⁺`. This is the scaled momentum of the fragmenting parton
  relative to the observed hadron.

Here `relativeTransverse` is the light-front construction from
`EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront`. Momentum conservation
at the photon-parton vertex gives the exact relation `P_hT = z_f (k + q)_T - K_T` for
nonzero hadron and fragmenting-parton plus components. In the longitudinal-photon frame
this becomes `P_hT = z_f k_T - K_T` and gives
`k_T - K_T / z_f - P_hT / z_f = 0`, the delta-function argument of the transverse
convolution.

The invariant measured fraction `z_h = (P · P_h)/(P · q)` is in general different from
`z_f`. We compute their difference and bound the error in using `z_h` in the transverse
momentum relation. For a common hard scale `Q`, small plus components of the target and
incoming parton of size `O(|P_hT|)`, bounded minus components in units of `Q`, bounded
fragmentation fraction, and `0 < Q² ≤ 2 P · q`, the absolute error is bounded by a
constant times `(|P_hT|/Q) |k_T|`. These component bounds are explicit hypotheses of
the estimate. The kinematic relation is for a single struck parton with momentum `k + q`.

## Reference

A. Bacchetta et al., *Semi-inclusive deep inelastic scattering at small transverse
momentum*, JHEP 02 (2007) 093, §§2–3, in particular the distinction between transverse
momenta in the photon-target and fragmentation frames.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics

open Lorentz.Vector
open scoped Lorentz.Vector Real

local notation "V" => Lorentz.Vector 3
local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- The light-cone fraction of the struck parton's plus momentum carried by the observed
hadron, in coordinates with the current jet moving along the positive longitudinal axis.
The fraction is physically defined for nonzero struck-parton plus momentum. -/
def fragmentationFraction (K : DisKinematics V) (ki : V) : ℝ :=
  K.pPrime.plusComponent / (ki + K.q).plusComponent

lemma fragmentationFraction_def (K : DisKinematics V) (ki : V) :
    K.fragmentationFraction ki = K.pPrime.plusComponent / (ki + K.q).plusComponent := (rfl)

/-- Nonzero hadron and struck-parton plus components give a nonzero fragmentation fraction. -/
@[simp]
lemma fragmentationFraction_ne_zero (K : DisKinematics V) (ki : V)
    (hk : ki.plusComponent + K.q.plusComponent ≠ 0) (hh : K.pPrime.plusComponent ≠ 0) :
    K.fragmentationFraction ki ≠ 0 := by
  rw [fragmentationFraction_def, plusComponent_add]
  exact div_ne_zero hh hk

/-- Multiplying the fragmentation fraction by the struck parton's plus momentum gives
the observed hadron's plus momentum. -/
@[simp]
lemma fragmentationFraction_mul_plusComponent (K : DisKinematics V) (ki : V)
    (hk : ki.plusComponent + K.q.plusComponent ≠ 0) :
    K.fragmentationFraction ki * (ki.plusComponent + K.q.plusComponent) =
      K.pPrime.plusComponent := by
  rw [fragmentationFraction_def, plusComponent_add, div_mul_cancel₀ _ hk]

/-- The fragmentation transverse momentum `K_T` in the convolution convention:
the struck parton's transverse momentum relative to the observed hadron, scaled by the
light-cone fragmentation fraction. Its frame interpretation requires nonzero plus
components of both momenta. -/
def fragmentationTransverseMomentum (K : DisKinematics V) (ki : V) :
    EuclideanSpace ℝ (Fin 2) :=
  K.fragmentationFraction ki • (ki + K.q).relativeTransverse K.pPrime

lemma fragmentationTransverseMomentum_def (K : DisKinematics V) (ki : V) :
    K.fragmentationTransverseMomentum ki =
      K.fragmentationFraction ki • (ki + K.q).relativeTransverse K.pPrime := (rfl)

/-- The fragmentation hadron recoil is minus the relative transverse momentum of the
fragmenting parton multiplied by the light-cone fragmentation fraction. -/
@[simp]
theorem relativeTransverse_pPrime_eq_neg_fragmentationTransverseMomentum
    (K : DisKinematics V) (ki : V)
    (hk : ki.plusComponent + K.q.plusComponent ≠ 0) (hh : K.pPrime.plusComponent ≠ 0) :
    K.pPrime.relativeTransverse (ki + K.q) = -K.fragmentationTransverseMomentum ki := by
  have hk' : (ki + K.q).plusComponent ≠ 0 := by simpa only [plusComponent_add] using hk
  rw [LightFront.relativeTransverse_eq_neg_smul_relativeTransverse hh hk',
    fragmentationTransverseMomentum_def, fragmentationFraction_def, _root_.neg_smul]

/-- At the photon-parton vertex, the exact transverse momentum relation is
`P_hT = z_f (k + q)_T - K_T` in the convolution convention. -/
theorem transversePart_pPrime_eq (K : DisKinematics V) (ki : V)
    (hk : (ki + K.q).plusComponent ≠ 0)
    (hh : K.pPrime.plusComponent ≠ 0) :
    K.pPrime.transversePart =
      K.fragmentationFraction ki • (ki + K.q).transversePart -
        K.fragmentationTransverseMomentum ki := by
  have hk' : ki.plusComponent + K.q.plusComponent ≠ 0 := by
    simpa only [plusComponent_add] using hk
  rw [sub_eq_add_neg,
    ← K.relativeTransverse_pPrime_eq_neg_fragmentationTransverseMomentum ki hk' hh,
    relativeTransverse_def, ← K.fragmentationFraction_def]
  abel

/-- The same transverse momentum relation using the transverse momentum of the fragmenting
parton relative to the hadron. The fragmentation fraction multiplies the difference of the
fragmenting parton's transverse momenta in the two frames. -/
theorem transversePart_pPrime_eq_smul_sub_relativeTransverse (K : DisKinematics V) (ki : V)
    (hk : (ki + K.q).plusComponent ≠ 0) (hh : K.pPrime.plusComponent ≠ 0) :
    K.pPrime.transversePart =
      K.fragmentationFraction ki •
        ((ki + K.q).transversePart - (ki + K.q).relativeTransverse K.pPrime) := by
  rw [K.transversePart_pPrime_eq ki hk hh, fragmentationTransverseMomentum_def,
    _root_.smul_sub]

/-- For a longitudinal photon the exact relation reduces to `P_hT = z_f k_T - K_T`. -/
theorem transversePart_pPrime_eq_of_transversePart_q_eq_zero (K : DisKinematics V) (ki : V)
    (hq : K.q.transversePart = 0) (hk : (ki + K.q).plusComponent ≠ 0)
    (hh : K.pPrime.plusComponent ≠ 0) :
    K.pPrime.transversePart =
      K.fragmentationFraction ki • ki.transversePart -
        K.fragmentationTransverseMomentum ki := by
  simpa only [transversePart_add, hq, add_zero] using K.transversePart_pPrime_eq ki hk hh

/-- For a longitudinal photon, the exact relation factors out the fragmentation fraction
from the difference between the incoming and relative fragmenting-parton transverse momenta. -/
theorem transversePart_pPrime_eq_smul_sub_relativeTransverse_of_transversePart_q_eq_zero
    (K : DisKinematics V) (ki : V)
    (hq : K.q.transversePart = 0) (hk : (ki + K.q).plusComponent ≠ 0)
    (hh : K.pPrime.plusComponent ≠ 0) :
    K.pPrime.transversePart =
      K.fragmentationFraction ki •
        (ki.transversePart - (ki + K.q).relativeTransverse K.pPrime) := by
  simpa only [transversePart_add, hq, add_zero] using
    K.transversePart_pPrime_eq_smul_sub_relativeTransverse ki hk hh

/-- In a frame with longitudinal target, the difference between the measured and
fragmentation fractions is fixed by the small plus components of the target and incoming
parton and the minus components of the photon and produced hadron. -/
theorem hadronEnergyFraction_sub_fragmentationFraction (K : DisKinematics V) (ki : V)
    (hP : K.p.transversePart = 0) (hpq : ⟪K.p, K.q⟫ₘ ≠ 0)
    (hk : (ki + K.q).plusComponent ≠ 0) :
    K.hadronEnergyFraction η - K.fragmentationFraction ki =
      (K.p.minusComponent * (K.fragmentationFraction ki * ki.plusComponent) +
        K.p.plusComponent *
          (K.pPrime.minusComponent - K.fragmentationFraction ki * K.q.minusComponent)) /
        ⟪K.p, K.q⟫ₘ := by
  have hh := K.fragmentationFraction_mul_plusComponent ki
    (by simpa only [plusComponent_add] using hk)
  rw [mul_add] at hh
  have hmul := K.hadronEnergyFraction_mul_pq η hpq
  simp only [ContinuousLinearMap.toBilinForm_apply] at hmul
  rw [eq_div_iff hpq, sub_mul, hmul]
  simp only [minkowskiProduct_eq_lightFront, hP, inner_zero_left, sub_zero]
  rw [← hh]
  ring

/-- The norm of the transverse momentum error made by using the measured fraction in place
of the light-cone fragmentation fraction. -/
theorem norm_transversePart_pPrime_sub_eq (K : DisKinematics V) (ki : V)
    (hk : (ki + K.q).plusComponent ≠ 0) (hh : K.pPrime.plusComponent ≠ 0) :
    ‖K.pPrime.transversePart -
      (K.hadronEnergyFraction η • (ki + K.q).transversePart -
        K.fragmentationTransverseMomentum ki)‖ =
      |K.hadronEnergyFraction η - K.fragmentationFraction ki| * ‖(ki + K.q).transversePart‖ := by
  have heq : K.pPrime.transversePart -
      (K.hadronEnergyFraction η • (ki + K.q).transversePart -
        K.fragmentationTransverseMomentum ki) =
      (K.fragmentationFraction ki - K.hadronEnergyFraction η) • (ki + K.q).transversePart := by
    rw [K.transversePart_pPrime_eq ki hk hh, sub_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_sub_comm]

/-- In the longitudinal-photon frame, the norm of the transverse momentum error is the absolute
difference between the measured and fragmentation fractions times the incoming transverse norm. -/
theorem norm_transversePart_pPrime_sub_eq_of_transversePart_q_eq_zero (K : DisKinematics V) (ki : V)
    (hq : K.q.transversePart = 0) (hk : (ki + K.q).plusComponent ≠ 0)
    (hh : K.pPrime.plusComponent ≠ 0) :
    ‖K.pPrime.transversePart -
      (K.hadronEnergyFraction η • ki.transversePart -
        K.fragmentationTransverseMomentum ki)‖ =
      |K.hadronEnergyFraction η - K.fragmentationFraction ki| * ‖ki.transversePart‖ := by
  simpa only [transversePart_add, hq, add_zero] using K.norm_transversePart_pPrime_sub_eq ki hk hh

/-- A bound on the difference of the two fractions in a longitudinal target frame.
The hypothesis `Q² ≤ 2 P · q` ensures a hard denominator. For a common
small momentum scale `t`, both small plus components are at most `C t`, the three minus
components are at most `C Q` in magnitude, and the light-cone fraction is bounded
in magnitude by `Z`. The bound is dimensionless and linear in `t/Q`. -/
theorem abs_hadronEnergyFraction_sub_fragmentationFraction_le_of_sq_le
    (K : DisKinematics V) (ki : V)
    (hP : K.p.transversePart = 0) (hk : (ki + K.q).plusComponent ≠ 0)
    {Q C Z t : ℝ} (hQ : 0 < Q) (hden : Q ^ 2 ≤ 2 * ⟪K.p, K.q⟫ₘ)
    (hPplus : |K.p.plusComponent| ≤ C * t)
    (hkplus : |ki.plusComponent| ≤ C * t)
    (hPminus : |K.p.minusComponent| ≤ C * Q)
    (hhminus : |K.pPrime.minusComponent| ≤ C * Q)
    (hqminus : |K.q.minusComponent| ≤ C * Q)
    (hz : |K.fragmentationFraction ki| ≤ Z) :
    |K.hadronEnergyFraction η - K.fragmentationFraction ki| ≤
      2 * C ^ 2 * (1 + 2 * Z) * (t / Q) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hPminus) hQ
  have hZ : 0 ≤ Z := (abs_nonneg _).trans hz
  have hCt : 0 ≤ C * t := (abs_nonneg _).trans hPplus
  have hpq : 0 < ⟪K.p, K.q⟫ₘ := by nlinarith
  rw [K.hadronEnergyFraction_sub_fragmentationFraction ki hP hpq.ne' hk,
    abs_div, abs_of_pos hpq]
  have hn : |K.p.minusComponent * (K.fragmentationFraction ki * ki.plusComponent) +
      K.p.plusComponent *
        (K.pPrime.minusComponent - K.fragmentationFraction ki * K.q.minusComponent)| ≤
      C ^ 2 * (1 + 2 * Z) * t * Q := by
    calc
      _ ≤ |K.p.minusComponent| * (|K.fragmentationFraction ki| * |ki.plusComponent|) +
          |K.p.plusComponent| *
            (|K.pPrime.minusComponent| + |K.fragmentationFraction ki| * |K.q.minusComponent|) := by
        apply (abs_add_le ..).trans
        simp only [abs_mul]
        gcongr
        rw [← abs_mul, sub_eq_add_neg]
        simpa only [abs_neg] using
          abs_add_le K.pPrime.minusComponent (-(K.fragmentationFraction ki * K.q.minusComponent))
      _ ≤ C * Q * (Z * (C * t)) + C * t * (C * Q + Z * (C * Q)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (C ^ 2 * (1 + 2 * Z) * t * Q) / ⟪K.p, K.q⟫ₘ :=
      div_le_div_of_nonneg_right hn hpq.le
    _ ≤ (C ^ 2 * (1 + 2 * Z) * t * Q) / (Q ^ 2 / 2) := by
      apply div_le_div_of_nonneg_left ((abs_nonneg _).trans hn) (by positivity)
      linarith
    _ = _ := by field_simp

/-- The fraction-error bound at the DIS hard scale, with `Q² = -q²` and the
Bjorken bound `Q² ≤ 2 P · q`. -/
theorem abs_hadronEnergyFraction_sub_fragmentationFraction_le (K : DisKinematics V) (ki : V)
    (hP : K.p.transversePart = 0) (hk : (ki + K.q).plusComponent ≠ 0)
    {Q C Z t : ℝ} (hQ : 0 < Q)
    (hQ2 : K.Q2 η = Q ^ 2) (hBj : K.Q2 η ≤ 2 * ⟪K.p, K.q⟫ₘ)
    (hPplus : |K.p.plusComponent| ≤ C * t)
    (hkplus : |ki.plusComponent| ≤ C * t)
    (hPminus : |K.p.minusComponent| ≤ C * Q)
    (hhminus : |K.pPrime.minusComponent| ≤ C * Q)
    (hqminus : |K.q.minusComponent| ≤ C * Q)
    (hz : |K.fragmentationFraction ki| ≤ Z) :
    |K.hadronEnergyFraction η - K.fragmentationFraction ki| ≤
      2 * C ^ 2 * (1 + 2 * Z) * (t / Q) :=
  K.abs_hadronEnergyFraction_sub_fragmentationFraction_le_of_sq_le ki hP hk hQ
    (hQ2 ▸ hBj) hPplus hkplus hPminus hhminus hqminus hz

/-- The leading-power three-transverse-momenta relation in the photon-target frame,
`P_hT = z_h k_T - K_T` up to an explicit error bounded by
`2 C² (1 + 2 Z) (|P_hT|/Q) |k_T|`. The component bounds express the kinematic
power counting and the hard-scale denominator is the Bjorken bound. -/
theorem norm_transversePart_pPrime_sub_le (K : DisKinematics V) (ki : V)
    (hP : K.p.transversePart = 0) (hq : K.q.transversePart = 0)
    (hk : (ki + K.q).plusComponent ≠ 0) (hh : K.pPrime.plusComponent ≠ 0)
    {Q C Z : ℝ} (hQ : 0 < Q)
    (hQ2 : K.Q2 η = Q ^ 2) (hBj : K.Q2 η ≤ 2 * ⟪K.p, K.q⟫ₘ)
    (hPplus : |K.p.plusComponent| ≤ C * ‖K.pPrime.transversePart‖)
    (hkplus : |ki.plusComponent| ≤ C * ‖K.pPrime.transversePart‖)
    (hPminus : |K.p.minusComponent| ≤ C * Q)
    (hhminus : |K.pPrime.minusComponent| ≤ C * Q)
    (hqminus : |K.q.minusComponent| ≤ C * Q)
    (hz : |K.fragmentationFraction ki| ≤ Z) :
    ‖K.pPrime.transversePart -
      (K.hadronEnergyFraction η • ki.transversePart -
        K.fragmentationTransverseMomentum ki)‖ ≤
      2 * C ^ 2 * (1 + 2 * Z) * (‖K.pPrime.transversePart‖ / Q) * ‖ki.transversePart‖ := by
  rw [K.norm_transversePart_pPrime_sub_eq_of_transversePart_q_eq_zero ki hq hk hh]
  exact mul_le_mul_of_nonneg_right
    (K.abs_hadronEnergyFraction_sub_fragmentationFraction_le ki hP hk hQ hQ2 hBj
      hPplus hkplus hPminus hhminus hqminus hz) (norm_nonneg _)

end EpsilonEridani.QFT.Scattering.DIS.Kinematics.DisKinematics
