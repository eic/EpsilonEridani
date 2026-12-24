/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.LabFormulas
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Radiative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The double-angle reconstruction method

The double-angle method reconstructs the invariants of inclusive lepton–hadron scattering from two
angles alone: the polar angle `θ` of the scattered lepton and the inclusive hadronic angle `γ` of
the hadronic final state, both measured in the collider frame from the hadron-beam direction.
With `t = tan (θ / 2)` and `c = tan (γ / 2)` it returns

  `y_DA = c / (t + c)`,  `Q²_DA = 4 E_e² / (t (t + c))`,  `x_DA = E_e / (E_p t c)`,

for the lepton and hadron beam energies `E_e` and `E_p`. Unlike the methods of
`Kinematics.AccessMethods`, it is not a function of measured momenta alone: angles and beam
energies refer to a frame, which is carried as explicit data, a `BeamConfiguration`
(`Kinematics.BeamConfiguration`).

Both angles are light-cone angles `lightConeAngle b.frame` in the collider frame: on the hadronic
final state this is the inclusive hadronic angle of Bentvelsen, Engelen and Kooijman, and on a
light-like momentum with nonnegative light-cone components (positive energy) it is the polar
angle (`cos_lightConeAngle_eq_cosAngle_nPlus`), which is how the double-angle method measures the
scattered lepton.

## Main definitions

* `BeamConfiguration.doubleAngleMethod`: the double-angle reconstruction from `θ` and `γ`.

## Main statements

* `BeamConfiguration.doubleAngleMethod_lightConeAngle_eq_electronMethod`: without radiation, for
  a massless scattered lepton, the double-angle method returns the invariants of the electron
  method, which are the true ones.
  In terms of a radiative event without a photon this is
  `BeamConfiguration.doubleAngleMethod_lightConeAngle_eq_trueInvariants_of_photon_eq_zero`.
* `BeamConfiguration.hasDerivAt_doubleAngleMethod_x_lightConeAngle_add_smul` and its analogues for
  `Q²` and `y`: when the scattered lepton and the hadrons move along lines, the double-angle method
  varies as `dx_DA = -x_DA (τ + κ)`, `dQ²_DA = -Q²_DA ((2 - y_DA) τ + y_DA κ)` and
  `dy_DA = y_DA (1 - y_DA) (κ - τ)`, with `τ` and `κ` the logarithmic derivatives
  `logDerivTanHalfLightConeAngle` of `t` and `c`.
* After exactly collinear initial-state emission leaving the fraction `z` of the lepton momentum,
  the double-angle method is exact for the beam configuration of the hard scattering, whose lepton
  energy is `z E_e`:
  `BeamConfiguration.doubleAngleMethod_withLeptonEnergy_eq_trueInvariants_of_collinear_initialState`
  and, in shift form,
  `BeamConfiguration.shiftXQ2_doubleAngleMethod_withLeptonEnergy_eq_zero_of_collinear_initialState`.
* `BeamConfiguration.doubleAngleMethod_of_collinear_initialState`: with the nominal beam
  configuration it returns `(x / z, Q² / z², y)` in terms of the true invariants, so that `y` is
  exact while `x` and `Q²` are rescaled by `1 / z` and `1 / z²`; for `z ≠ 1` and `x ≠ 0` the
  Bjorken variable is wrong
  (`BeamConfiguration.doubleAngleMethod_x_ne_trueInvariants_x_of_collinear_initialState`), so the
  `(x, Q²)` shift does not vanish
  (`BeamConfiguration.shiftXQ2_doubleAngleMethod_ne_zero_of_collinear_initialState`).

## References

* S. Bentvelsen, J. Engelen and P. Kooijman, *Reconstruction of (x, Q²) and extraction of
  structure functions in neutral current scattering at HERA*, Proceedings of the Workshop
  Physics at HERA, vol. 1 (1992) 23, for the double-angle method and the hadronic angle `γ`.
* U. Bassler and G. Bernardi, *On the kinematic reconstruction of deep inelastic scattering at
  HERA: the Σ method*, Nucl. Instrum. Meth. A **361** (1995) 197, arXiv:hep-ex/9412004, for the
  sensitivity of the reconstruction methods to initial-state radiation.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace BeamConfiguration

variable {g : Bilin V} (b : BeamConfiguration g)

/-! ### The double-angle method -/

/-- The double-angle method of Bentvelsen, Engelen and Kooijman, from the polar angle `θ` of the
scattered lepton and the hadronic angle `γ`, with `t = tan (θ / 2)` and `c = tan (γ / 2)`:
`x = E_e / (E_p t c)`, `Q² = 4 E_e² / (t (t + c))` and `y = c / (t + c)`. For `0 < θ, γ < π`
these are the familiar `Q² = 4 E_e² sin γ (1 + cos θ) / (sin γ + sin θ - sin (θ + γ))` and its
companions written in half-angle tangents. Only the beam energies of the configuration enter; its
frame is the one in which the angles are measured (`lightConeAngle`). -/
def doubleAngleMethod (θ γ : ℝ) : ReconstructedInvariants where
  x := b.leptonEnergy / (b.hadronEnergy * (Real.tan (θ / 2) * Real.tan (γ / 2)))
  Q2 := 4 * b.leptonEnergy ^ 2 / (Real.tan (θ / 2) * (Real.tan (θ / 2) + Real.tan (γ / 2)))
  y := Real.tan (γ / 2) / (Real.tan (θ / 2) + Real.tan (γ / 2))

@[simp] theorem doubleAngleMethod_x (θ γ : ℝ) :
    (b.doubleAngleMethod θ γ).x =
      b.leptonEnergy / (b.hadronEnergy * (Real.tan (θ / 2) * Real.tan (γ / 2))) := (rfl)

@[simp] theorem doubleAngleMethod_Q2 (θ γ : ℝ) :
    (b.doubleAngleMethod θ γ).Q2 =
      4 * b.leptonEnergy ^ 2 / (Real.tan (θ / 2) * (Real.tan (θ / 2) + Real.tan (γ / 2))) := (rfl)

@[simp] theorem doubleAngleMethod_y (θ γ : ℝ) :
    (b.doubleAngleMethod θ γ).y = Real.tan (γ / 2) / (Real.tan (θ / 2) + Real.tan (γ / 2)) := (rfl)

/-- The double-angle Bjorken variable is `Q²_DA / (2 (p·k) y_DA)`, with `2 p·k = 4 E_e E_p`, as for
the other reconstruction methods. -/
theorem doubleAngleMethod_x_eq_Q2_div (θ γ : ℝ)
    (hθγ : Real.tan (θ / 2) + Real.tan (γ / 2) ≠ 0) :
    (b.doubleAngleMethod θ γ).x = (b.doubleAngleMethod θ γ).Q2 /
      (2 * g b.hadronBeam b.leptonBeam * (b.doubleAngleMethod θ γ).y) := by
  rw [doubleAngleMethod_x, doubleAngleMethod_Q2, doubleAngleMethod_y, apply_hadronBeam_leptonBeam]
  rcases eq_or_ne b.leptonEnergy 0 with hE | hE
  · simp [hE]
  rcases eq_or_ne b.hadronEnergy 0 with hp | hp
  · simp [hp]
  rcases eq_or_ne (Real.tan (θ / 2)) 0 with ht | ht
  · simp [ht]
  rcases eq_or_ne (Real.tan (γ / 2)) 0 with hc | hc
  · simp [hc]
  field_simp
  ring

/-- Without radiation, the double-angle method returns the invariants of the electron method,
which are the true invariants: for a massless scattered lepton `k'` with `p_T² > 0` and a hadronic
final state `p_X` balancing the beams, `k + p = k' + p_X`, the double-angle method applied to the
light-cone angles of `k'` and `p_X` is the electron method. For `k'` of positive energy the first
is its polar angle (`cos_lightConeAngle_of_massless`), and the second is the hadronic angle. -/
theorem doubleAngleMethod_lightConeAngle_eq_electronMethod (hg : g.IsSymm) {kPrime pX : V}
    (hcons : b.leptonBeam + b.hadronBeam = kPrime + pX) (hk' : g kPrime kPrime = 0)
    (hT : 0 < transverseMomentumSq b.frame kPrime) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) :
    b.doubleAngleMethod (lightConeAngle b.frame kPrime) (lightConeAngle b.frame pX) =
      electronMethod g b.leptonBeam b.hadronBeam kPrime := by
  have hpX : pX = b.leptonBeam + b.hadronBeam - kPrime := by rw [hcons]; abel
  -- The scattered lepton in light-cone components `u = k'⁺`, `w = k'⁻`, with `p_T = s`.
  set u := b.frame.plus kPrime
  set w := b.frame.minus kPrime
  set s := √(transverseMomentumSq b.frame kPrime)
  have hs : s ^ 2 = 2 * u * w := by
    rw [Real.sq_sqrt hT.le, transverseMomentumSq_of_massless _ hg.isRefl hk']
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  have hw : w ≠ 0 := by
    intro h
    apply hs0
    rw [← sq_eq_zero_iff, hs, h, mul_zero]
  -- The hadronic final state has the transverse momentum of `k'` and `E - p_z = √2 (√2 E_e - w)`.
  have hmX : b.frame.minus pX = √2 * b.leptonEnergy - w := by
    rw [hpX, map_sub, map_add, minus_leptonBeam, minus_hadronBeam_eq_zero, add_zero]
  have ht : Real.tan (lightConeAngle b.frame kPrime / 2) = √2 * w / s :=
    tan_lightConeAngle_div_two b.frame kPrime
  have hc : Real.tan (lightConeAngle b.frame pX / 2) = √2 * (√2 * b.leptonEnergy - w) / s := by
    rw [tan_lightConeAngle_div_two, b.transverseMomentumSq_eq_of_leptonBeam_add_hadronBeam_eq hcons,
      hmX]
  -- The electron-method contractions.
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hQ : (electronMethod g b.leptonBeam b.hadronBeam kPrime).Q2 =
      2 * √2 * b.leptonEnergy * u := by
    rw [b.electronMethod_Q2_leptonBeam hg, hk', sub_zero]
    ring
  have hpq : g b.hadronBeam (b.leptonBeam - kPrime) =
      √2 * b.hadronEnergy * (√2 * b.leptonEnergy - w) := by
    rw [map_sub, apply_hadronBeam_leptonBeam, apply_hadronBeam]
    linear_combination (-(b.leptonEnergy * b.hadronEnergy)) * h2
  ext
  · rw [doubleAngleMethod_x, ht, hc, electronMethod_x, ← electronMethod_Q2, hQ, hpq]
    rcases eq_or_ne (√2 * b.leptonEnergy - w) 0 with hd | hd
    · simp [hd]
    field_simp
    rw [hs, h2]
    ring
  · rw [doubleAngleMethod_Q2, ht, hc, hQ]
    field_simp
    linear_combination (4 * b.leptonEnergy) * hs -
      (2 * b.leptonEnergy * u * w * (√2 ^ 2 + 2)) * h2
  · rw [doubleAngleMethod_y, ht, hc, b.electronMethod_y_leptonBeam_hadronBeam hEe hEp]
    field_simp
    linear_combination b.leptonEnergy * w * h2

/-- At a radiative event without a photon whose beams are those of `b`, the double-angle method
returns the true invariants, whichever line is taken to radiate: for a symmetric `g`, a massless
scattered lepton with `p_T² > 0` and nonzero beam energies, it agrees with the electron method
(`doubleAngleMethod_lightConeAngle_eq_electronMethod`), which is exact without radiation. -/
theorem doubleAngleMethod_lightConeAngle_eq_trueInvariants_of_photon_eq_zero (hg : g.IsSymm)
    {e : RadiativeEvent V} (l : EmissionLine) (h0 : e.photon = 0)
    (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam) (hk' : g e.kPrime e.kPrime = 0)
    (hT : 0 < transverseMomentumSq b.frame e.kPrime) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) :
    b.doubleAngleMethod (lightConeAngle b.frame e.kPrime) (lightConeAngle b.frame e.pX) =
      (e.trueInvariants g l).toReconstructedInvariants := by
  rw [b.doubleAngleMethod_lightConeAngle_eq_electronMethod hg
    (by rw [← hk, ← hp, e.conservation, h0, add_zero]) hk' hT hEe hEp, ← hk, ← hp,
    e.electronMethod_eq_trueInvariants_of_photon_eq_zero g l h0]

/-! ### Variation along lines -/

section Angles

variable {kPrime pX : V} (dkPrime dpX : V)

/-- The first-order variation of the double-angle Bjorken variable `x_DA = E_e / (E_p t c)` when
the momenta whose angles it reads move along lines, `k' + s dk'` and `p_X + s dp_X`:
`dx_DA = -x_DA (τ + κ)`, with `τ` and `κ` the logarithmic derivatives
`logDerivTanHalfLightConeAngle` of the half-angle tangents `t = tan (θ / 2)` of `k'` and
`c = tan (γ / 2)` of `p_X`. The hypotheses are `E - p_z ≠ 0` and `p_T² > 0` for both. -/
theorem hasDerivAt_doubleAngleMethod_x_lightConeAngle_add_smul
    (hk : b.frame.minus kPrime ≠ 0) (hX : b.frame.minus pX ≠ 0)
    (hTk : 0 < transverseMomentumSq b.frame kPrime) (hTX : 0 < transverseMomentumSq b.frame pX) :
    HasDerivAt (fun s : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (kPrime + s • dkPrime))
        (lightConeAngle b.frame (pX + s • dpX))).x)
      (-(b.doubleAngleMethod (lightConeAngle b.frame kPrime) (lightConeAngle b.frame pX)).x *
        (logDerivTanHalfLightConeAngle b.frame kPrime dkPrime +
          logDerivTanHalfLightConeAngle b.frame pX dpX)) 0 := by
  have h1 := hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul dkPrime hk hTk
  have h2 := hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul dpX hX hTX
  have ht := tan_lightConeAngle_div_two_ne_zero b.frame hk hTk
  have hc := tan_lightConeAngle_div_two_ne_zero b.frame hX hTX
  have hfun : (fun s : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (kPrime + s • dkPrime))
      (lightConeAngle b.frame (pX + s • dpX))).x) = fun s => b.leptonEnergy / b.hadronEnergy *
        (Real.tan (lightConeAngle b.frame (kPrime + s • dkPrime) / 2) *
          Real.tan (lightConeAngle b.frame (pX + s • dpX) / 2))⁻¹ := by
    funext s
    rw [doubleAngleMethod_x, div_mul_eq_div_div, div_eq_mul_inv]
  rw [hfun]
  refine (((h1.fun_mul h2).inv (by simpa using mul_ne_zero ht hc)).const_mul _).congr_deriv ?_
  simp only [zero_smul, add_zero, doubleAngleMethod_x]
  generalize Real.tan (lightConeAngle b.frame kPrime / 2) = T1 at *
  generalize Real.tan (lightConeAngle b.frame pX / 2) = T2 at *
  field_simp

/-- The first-order variation of the double-angle virtuality `Q²_DA = 4 E_e² / (t (t + c))` when
the momenta whose angles it reads move along lines, `k' + s dk'` and `p_X + s dp_X`:
`dQ²_DA = -Q²_DA ((2 - y_DA) τ + y_DA κ)`, with `τ` and `κ` the logarithmic derivatives
`logDerivTanHalfLightConeAngle` of the half-angle tangents `t = tan (θ / 2)` of `k'` and
`c = tan (γ / 2)` of `p_X`. The hypotheses are `E - p_z > 0` and `p_T² > 0` for both. -/
theorem hasDerivAt_doubleAngleMethod_Q2_lightConeAngle_add_smul
    (hk : 0 < b.frame.minus kPrime) (hX : 0 < b.frame.minus pX)
    (hTk : 0 < transverseMomentumSq b.frame kPrime) (hTX : 0 < transverseMomentumSq b.frame pX) :
    HasDerivAt (fun s : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (kPrime + s • dkPrime))
        (lightConeAngle b.frame (pX + s • dpX))).Q2)
      (-(b.doubleAngleMethod (lightConeAngle b.frame kPrime) (lightConeAngle b.frame pX)).Q2 *
        ((2 - (b.doubleAngleMethod (lightConeAngle b.frame kPrime)
            (lightConeAngle b.frame pX)).y) * logDerivTanHalfLightConeAngle b.frame kPrime dkPrime +
          (b.doubleAngleMethod (lightConeAngle b.frame kPrime) (lightConeAngle b.frame pX)).y *
            logDerivTanHalfLightConeAngle b.frame pX dpX)) 0 := by
  have h1 := hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul dkPrime hk.ne' hTk
  have h2 := hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul dpX hX.ne' hTX
  have ht := tan_lightConeAngle_div_two_pos b.frame hk hTk
  have hc := tan_lightConeAngle_div_two_pos b.frame hX hTX
  have hfun : (fun s : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (kPrime + s • dkPrime))
      (lightConeAngle b.frame (pX + s • dpX))).Q2) = fun s => 4 * b.leptonEnergy ^ 2 *
        (Real.tan (lightConeAngle b.frame (kPrime + s • dkPrime) / 2) *
          (Real.tan (lightConeAngle b.frame (kPrime + s • dkPrime) / 2) +
            Real.tan (lightConeAngle b.frame (pX + s • dpX) / 2)))⁻¹ := by
    funext s
    rw [doubleAngleMethod_Q2, div_eq_mul_inv]
  rw [hfun]
  refine (((h1.fun_mul (h1.fun_add h2)).inv
    (by simp only [zero_smul, add_zero]; positivity)).const_mul _).congr_deriv ?_
  simp only [zero_smul, add_zero, doubleAngleMethod_Q2, doubleAngleMethod_y]
  generalize Real.tan (lightConeAngle b.frame kPrime / 2) = T1 at *
  generalize Real.tan (lightConeAngle b.frame pX / 2) = T2 at *
  field_simp
  ring

/-- The first-order variation of the double-angle inelasticity `y_DA = c / (t + c)` when the
momenta whose angles it reads move along lines, `k' + s dk'` and `p_X + s dp_X`:
`dy_DA = y_DA (1 - y_DA) (κ - τ)`, with `τ` and `κ` the logarithmic derivatives
`logDerivTanHalfLightConeAngle` of the half-angle tangents `t = tan (θ / 2)` of `k'` and
`c = tan (γ / 2)` of `p_X`. The hypotheses are `E - p_z > 0` and `p_T² > 0` for both. -/
theorem hasDerivAt_doubleAngleMethod_y_lightConeAngle_add_smul
    (hk : 0 < b.frame.minus kPrime) (hX : 0 < b.frame.minus pX)
    (hTk : 0 < transverseMomentumSq b.frame kPrime) (hTX : 0 < transverseMomentumSq b.frame pX) :
    HasDerivAt (fun s : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (kPrime + s • dkPrime))
        (lightConeAngle b.frame (pX + s • dpX))).y)
      ((b.doubleAngleMethod (lightConeAngle b.frame kPrime) (lightConeAngle b.frame pX)).y *
        (1 - (b.doubleAngleMethod (lightConeAngle b.frame kPrime) (lightConeAngle b.frame pX)).y) *
        (logDerivTanHalfLightConeAngle b.frame pX dpX -
          logDerivTanHalfLightConeAngle b.frame kPrime dkPrime)) 0 := by
  have h1 := hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul dkPrime hk.ne' hTk
  have h2 := hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul dpX hX.ne' hTX
  have ht := tan_lightConeAngle_div_two_pos b.frame hk hTk
  have hc := tan_lightConeAngle_div_two_pos b.frame hX hTX
  simp only [doubleAngleMethod_y]
  refine (h2.fun_div (h1.fun_add h2)
    (by simp only [zero_smul, add_zero]; positivity)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  generalize Real.tan (lightConeAngle b.frame kPrime / 2) = T1 at *
  generalize Real.tan (lightConeAngle b.frame pX / 2) = T2 at *
  field_simp
  ring

end Angles

/-! ### Initial-state radiation -/

section InitialState

variable {z : ℝ}

/-- After exactly collinear initial-state emission leaving the fraction `z` of the lepton
momentum, the double-angle method is exact for the beam configuration of the hard scattering,
`b.withLeptonEnergy (z * b.leptonEnergy)`, whose lepton energy is `z E_e`: the radiated photon
leaves the measured angles unchanged and acts only through the energy of the lepton entering the
hard scattering. Here the leptons are massless, the measured angles are those of the collider
frame, and the scattered lepton has `p_T² > 0`. -/
theorem doubleAngleMethod_withLeptonEnergy_eq_trueInvariants_of_collinear_initialState
    (hg : g.IsSymm) {e : RadiativeEvent V} (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hT : 0 < transverseMomentumSq b.frame e.kPrime) (hz : z ≠ 0) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) :
    (b.withLeptonEnergy (z * b.leptonEnergy)).doubleAngleMethod
        (lightConeAngle b.frame e.kPrime) (lightConeAngle b.frame e.pX) =
      (e.trueInvariants g .initialState).toReconstructedInvariants := by
  set b' := b.withLeptonEnergy (z * b.leptonEnergy)
  have hk'' : b'.leptonBeam = e.leptonIn .initialState := by
    rw [RadiativeEvent.leptonIn_of_collinear_initialState hcol, hk,
      leptonBeam_withLeptonEnergy_mul]
  have hp' : b'.hadronBeam = e.p := by rw [hadronBeam_withLeptonEnergy, hp]
  -- The angles are measured in the frame, which `b'` shares with `b`.
  have hT' : 0 < transverseMomentumSq b'.frame e.kPrime := by rwa [withLeptonEnergy_frame]
  have h := b'.doubleAngleMethod_lightConeAngle_eq_electronMethod hg (kPrime := e.kPrime)
    (pX := e.pX) (by
      rw [hk'', hp', add_comm, RadiativeEvent.p_add_leptonIn_initialState_eq_pX_add_kPrime,
        add_comm]) hk' hT' (by rw [withLeptonEnergy_leptonEnergy]; exact mul_ne_zero hz hEe)
      (by rwa [withLeptonEnergy_hadronEnergy])
  rw [withLeptonEnergy_frame] at h
  rw [h, hk'', hp', RadiativeEvent.trueInvariants_toReconstructedInvariants_eq_xBj_Q2_yInel,
    ← electronMethod_eq_xBj_Q2_yInel, RadiativeEvent.hardKinematics_k,
    RadiativeEvent.hardKinematics_p, RadiativeEvent.hardKinematics_kPrime,
    RadiativeEvent.leptonOut_initialState]

/-- The shift form of
`doubleAngleMethod_withLeptonEnergy_eq_trueInvariants_of_collinear_initialState`: with the beam
configuration of the hard scattering, the double-angle method recovers `x` and `Q²` exactly after
collinear initial-state emission. -/
theorem shiftXQ2_doubleAngleMethod_withLeptonEnergy_eq_zero_of_collinear_initialState
    (hg : g.IsSymm) {e : RadiativeEvent V} (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hT : 0 < transverseMomentumSq b.frame e.kPrime) (hz : z ≠ 0) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) :
    ((b.withLeptonEnergy (z * b.leptonEnergy)).doubleAngleMethod
        (lightConeAngle b.frame e.kPrime) (lightConeAngle b.frame e.pX)).shiftXQ2
      (e.trueInvariants g .initialState) = 0 := by
  rw [b.doubleAngleMethod_withLeptonEnergy_eq_trueInvariants_of_collinear_initialState hg hk hp hk'
    hcol hT hz hEe hEp, TrueInvariants.shiftXQ2_toReconstructedInvariants]

/-- After exactly collinear initial-state emission leaving the fraction `z` of the lepton
momentum, the double-angle method with the nominal beam configuration returns `(x / z, Q² / z², y)`
in terms of the true invariants: it recovers the true inelasticity, while its Bjorken variable and
virtuality are those of a hard scattering at the nominal lepton energy `E_e` instead of `z E_e`.
The hypotheses are those of
`doubleAngleMethod_withLeptonEnergy_eq_trueInvariants_of_collinear_initialState`. -/
theorem doubleAngleMethod_of_collinear_initialState (hg : g.IsSymm) {e : RadiativeEvent V}
    (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam) (hk' : g e.kPrime e.kPrime = 0)
    (hcol : e.photon = (1 - z) • e.k) (hT : 0 < transverseMomentumSq b.frame e.kPrime)
    (hz : z ≠ 0) (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    b.doubleAngleMethod (lightConeAngle b.frame e.kPrime) (lightConeAngle b.frame e.pX) =
      ⟨(e.trueInvariants g .initialState).x / z, (e.trueInvariants g .initialState).Q2 / z ^ 2,
        (e.trueInvariants g .initialState).y⟩ := by
  have h := b.doubleAngleMethod_withLeptonEnergy_eq_trueInvariants_of_collinear_initialState hg hk
    hp hk' hcol hT hz hEe hEp
  rw [← TrueInvariants.toReconstructedInvariants_x, ← TrueInvariants.toReconstructedInvariants_Q2,
    ← TrueInvariants.toReconstructedInvariants_y, ← h]
  ext <;> simp only [doubleAngleMethod_x, doubleAngleMethod_Q2, doubleAngleMethod_y,
    withLeptonEnergy_leptonEnergy, withLeptonEnergy_hadronEnergy] <;>
    field_simp

/-- After exactly collinear initial-state emission leaving the fraction `z ≠ 1` of the lepton
momentum, the double-angle Bjorken variable at the nominal beam configuration differs from a
nonvanishing true one, under the hypotheses of `doubleAngleMethod_of_collinear_initialState`. -/
theorem doubleAngleMethod_x_ne_trueInvariants_x_of_collinear_initialState (hg : g.IsSymm)
    {e : RadiativeEvent V} (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hT : 0 < transverseMomentumSq b.frame e.kPrime) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    (b.doubleAngleMethod (lightConeAngle b.frame e.kPrime) (lightConeAngle b.frame e.pX)).x ≠
      (e.trueInvariants g .initialState).x := by
  rw [b.doubleAngleMethod_of_collinear_initialState hg hk hp hk' hcol hT hz hEe hEp, Ne,
    div_eq_iff hz]
  intro h
  exact hz1 (mul_left_cancel₀ hx (by rw [mul_one]; exact h) |>.symm)

/-- The shift form of `doubleAngleMethod_x_ne_trueInvariants_x_of_collinear_initialState`: with
the nominal beam configuration, the `(x, Q²)` shift of the double-angle method after collinear
initial-state emission with `z ≠ 1` does not vanish when the true `x` does not. -/
theorem shiftXQ2_doubleAngleMethod_ne_zero_of_collinear_initialState (hg : g.IsSymm)
    {e : RadiativeEvent V} (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hT : 0 < transverseMomentumSq b.frame e.kPrime) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    (b.doubleAngleMethod (lightConeAngle b.frame e.kPrime) (lightConeAngle b.frame e.pX)).shiftXQ2
      (e.trueInvariants g .initialState) ≠ 0 := fun h =>
  b.doubleAngleMethod_x_ne_trueInvariants_x_of_collinear_initialState hg hk hp hk' hcol hT hz hz1
    hEe hEp hx (ReconstructedInvariants.shiftXQ2_eq_zero_iff.1 h).1

end InitialState

end BeamConfiguration

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
