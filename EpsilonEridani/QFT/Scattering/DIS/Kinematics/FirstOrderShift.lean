/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.Bilinear
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.DoubleAngle
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Radiative
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The first-order shift of the reconstructed invariants

Without a photon every covariant reconstruction method returns the true invariants
(`RadiativeEvent.electronMethod_eq_trueInvariants_of_photon_eq_zero` and its analogues), so the
shift of a method vanishes on Born events. This module computes the first term of its expansion
about a Born event: the derivative of the shift along a line of radiative events through it.

Radiative events form a linear family, since the conservation law `k + p = k' + ℓ + p_X` is
linear, so a Born event `e` (with `e.photon = 0`) and a second event `δ` give the line of events
`e.addSMul δ t = e + t δ`, along which the photon momentum `t δ.photon` grows from zero while the
other momenta recoil as `δ` prescribes. Along every such line the shift of each covariant method
is differentiable at the Born event wherever `p·q ≠ 0`, and `p·k ≠ 0` where the inelasticity
enters, and its derivative depends on `δ` only through the photon direction `δ.photon`: the recoil
of the beams, the scattered lepton and the hadrons drops out at first order. In terms of the
Born momentum transfer `q = p_X - p`, the target momentum `p`, the incoming lepton `k`, the Born
invariants `x` and `y`, and `ℓ = δ.photon`, the first-order shifts are as follows, with
`q·ℓ + ℓ·q` written for `g q ℓ + g ℓ q` (that is `2 q·ℓ` for a symmetric form).

* the electron method: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x`, `-(q·ℓ + ℓ·q)` in `Q²`, and
  `(1 - y) p·ℓ / p·k` in `y` after initial-state and `p·ℓ / p·k` after final-state emission;
* the hadronic method, which is exact in `x` and `Q²`: `-y p·ℓ / p·k` in `y` after initial-state
  and `0` after final-state emission;
* the Sigma method: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x`, `-(q·ℓ + ℓ·q)` in `Q²`, and `0`
  in `y` after initial-state and `y p·ℓ / p·k` after final-state emission;
* the mixed method: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x`, `-(q·ℓ + ℓ·q)` in `Q²`, and `-y p·ℓ / p·k`
  in `y` after initial-state and `0` after final-state emission.

The double-angle method is not a contraction of momenta: it reads the polar angle `θ` of the
scattered lepton and the hadronic angle `γ` in the collider frame of a `BeamConfiguration`, through
their half-angle tangents `t = tan (θ / 2)` and `c = tan (γ / 2)`. Its variation is therefore
written with the logarithmic derivatives `τ` of `t` along `δ.kPrime` and `κ` of `c` along `δ.pX`
(`logDerivTanHalfLightConeAngle`): `dx_DA = -x (τ + κ)`, `dQ²_DA = -Q² ((2 - y) τ + y κ)` and
`dy_DA = y (1 - y) (κ - τ)`. At a Born event with the configuration's beams and a massless
scattered lepton the double-angle method returns the true invariants, and its first-order shift is
this variation minus that of the true invariants. Since the method reads two angles against a fixed
beam configuration instead of contracting the momenta of the event, this shift involves the recoil
`δ.kPrime`, `δ.pX`, `δ.p` and not only `δ.photon`.

The shifts in `x` and `Q²` do not depend on which line radiates, because the true `x` and `Q²` are
those of the momentum transfer `p_X - p` whichever line radiates; only the true `y` does. For an
initial-state photon along the incoming lepton, `ℓ = k`, and massless leptons,
`q·ℓ + ℓ·q = -Q²`, so the Sigma entry in `x` vanishes, the first-order trace of the exactness
`RadiativeEvent.shiftXY_sigmaMethod_eq_zero_of_collinear_initialState`, while the electron entry
is `x (1 - 1/y)`, the derivative in the emitted fraction `1 - z` at `z = 1` of
`x_e = x y / (1 - z (1 - y))` (`RadiativeEvent.electronMethod_x_of_collinear_initialState`).

## Main statements

* `ReconstructedInvariants.hasDerivAt_ofTransfer_x_add_smul` and its analogues for `Q²` and
  `y`: the first-order variation of the invariants of a momentum transfer moved along lines.
* `RadiativeEvent.hasDerivAt_trueInvariants_x_addSMul` and its analogues for `Q²` and `y`: the
  first-order variation of the true invariants along a line of events.
* `RadiativeEvent.hasDerivAt_shiftXQ2_electronMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_electronMethod_addSMul_initialState`,
  `RadiativeEvent.hasDerivAt_shiftXY_electronMethod_addSMul_finalState`: the first-order shift of
  the electron method.
* `RadiativeEvent.hasDerivAt_shiftXQ2_hadronicMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_hadronicMethod_addSMul_initialState` and
  `RadiativeEvent.hasDerivAt_shiftXY_hadronicMethod_addSMul_finalState`: the first-order shift of
  the hadronic method, which is exact in `(x, Q²)` for any emission
  (`RadiativeEvent.shiftXQ2_hadronicMethod_eq_zero`) and exact for final-state emission
  (`RadiativeEvent.hadronicMethod_eq_trueInvariants_finalState`).
* `RadiativeEvent.hasDerivAt_shiftXQ2_sigmaMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_sigmaMethod_addSMul_initialState`,
  `RadiativeEvent.hasDerivAt_shiftXY_sigmaMethod_addSMul_finalState`: the first-order shift of the
  Sigma method.
* `RadiativeEvent.hasDerivAt_shiftXQ2_mixedMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_mixedMethod_addSMul_initialState`,
  `RadiativeEvent.hasDerivAt_shiftXY_mixedMethod_addSMul_finalState`: the first-order shift of the
  mixed method.
* `hasDerivAt_tan_lightConeAngle_div_two_add_smul` and
  `logDeriv_tan_lightConeAngle_div_two_add_smul`: the first-order variation of the half-angle
  tangent of the light-cone angle along a line.
* `BeamConfiguration.hasDerivAt_doubleAngleMethod_x_lightConeAngle_add_smul` and its analogues for
  `Q²` and `y`: the first-order variation of the double-angle method when the scattered lepton and
  the hadrons move along lines.
* `BeamConfiguration.hasDerivAt_shiftXQ2_doubleAngleMethod_addSMul` and
  `BeamConfiguration.hasDerivAt_shiftXY_doubleAngleMethod_addSMul`: the first-order shift of the
  double-angle method.

## References

* A. Kwiatkowski, H. Spiesberger and H.-J. Möhring, *HERACLES: an event generator for ep
  interactions at HERA energies including radiative processes*, Comput. Phys. Commun. **69**
  (1992) 155, for the shifted kinematics of the radiative event.
* U. Bassler and G. Bernardi, *On the kinematic reconstruction of deep inelastic scattering at
  HERA: the Σ method*, Nucl. Instrum. Meth. A **361** (1995) 197, arXiv:hep-ex/9412004, for the
  sensitivity of the reconstruction methods to radiation.
* S. Bentvelsen, J. Engelen and P. Kooijman, *Reconstruction of (x, Q²) and extraction of
  structure functions in neutral current scattering at HERA*, Proceedings of the Workshop
  Physics at HERA, vol. 1 (1992) 23, for the double-angle method.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### The invariants of a momentum transfer along lines -/

namespace ReconstructedInvariants

variable (g : Bilin V) (k p q dk dp dq : V)

/-- The first-order variation of the virtuality of a momentum transfer moved along a line:
`d(-q²) = -(q·dq + dq·q)`. -/
theorem hasDerivAt_ofTransfer_Q2_add_smul :
    HasDerivAt (fun t : ℝ => (ofTransfer g (k + t • dk) (p + t • dp) (q + t • dq)).Q2)
      (-(g q dq + g dq q)) 0 := by
  simp only [ofTransfer_Q2]
  simpa using (g.hasDerivAt_apply_add_smul_add_smul q dq q dq 0).fun_neg

/-- The first-order variation of the inelasticity of a momentum transfer moved along a line,
`dy = (d(p·q) - y d(p·k)) / (p·k)`. -/
theorem hasDerivAt_ofTransfer_y_add_smul (hpk : g p k ≠ 0) :
    HasDerivAt (fun t : ℝ => (ofTransfer g (k + t • dk) (p + t • dp) (q + t • dq)).y)
      ((g p dq + g dp q - (ofTransfer g k p q).y * (g p dk + g dp k)) / g p k) 0 := by
  have hq := g.hasDerivAt_apply_add_smul_add_smul p dp q dq 0
  have hk := g.hasDerivAt_apply_add_smul_add_smul p dp k dk 0
  simp only [zero_smul, add_zero] at hq hk
  simp only [ofTransfer_y]
  refine (hq.fun_div hk ?_).congr_deriv ?_
  · simpa using hpk
  · simp only [zero_smul, add_zero]
    field_simp

/-- The first-order variation of the Bjorken variable of a momentum transfer moved along a line,
`dx = (dQ² - 2 x d(p·q)) / (2 p·q)`. -/
theorem hasDerivAt_ofTransfer_x_add_smul (hpq : g p q ≠ 0) :
    HasDerivAt (fun t : ℝ => (ofTransfer g (k + t • dk) (p + t • dp) (q + t • dq)).x)
      ((-(g q dq + g dq q) - 2 * (ofTransfer g k p q).x * (g p dq + g dp q)) / (2 * g p q)) 0 := by
  have hQ := hasDerivAt_ofTransfer_Q2_add_smul g k p q dk dp dq
  have hP := (g.hasDerivAt_apply_add_smul_add_smul p dp q dq 0).const_mul 2
  simp only [ofTransfer_Q2] at hQ
  simp only [zero_smul, add_zero] at hP
  simp only [ofTransfer_x]
  refine (hQ.fun_div hP ?_).congr_deriv ?_
  · simpa using hpq
  · simp only [zero_smul, add_zero]
    field_simp

end ReconstructedInvariants

/-! ### The light-cone angle along lines -/

section LightConeAngle

open LinearMap.BilinForm (LightConeBasis)

variable {g : Bilin V} (L : LightConeBasis g)

/-- The first-order variation of the squared transverse momentum along a line:
`d(p_T²) = -(v_T·dv_T + dv_T·v_T)`. -/
theorem hasDerivAt_transverseMomentumSq_add_smul (v dv : V) :
    HasDerivAt (fun t : ℝ => transverseMomentumSq L (v + t • dv))
      (-(g (L.transverseProj v) (L.transverseProj dv) +
        g (L.transverseProj dv) (L.transverseProj v))) 0 := by
  have h : ∀ t : ℝ, L.transverseProj (v + t • dv) = L.transverseProj v + t • L.transverseProj dv :=
    fun t => by rw [map_add, map_smul]
  simp only [transverseMomentumSq_def, h]
  simpa using (g.hasDerivAt_apply_add_smul_add_smul (L.transverseProj v) (L.transverseProj dv)
    (L.transverseProj v) (L.transverseProj dv) 0).fun_neg

/-- The logarithmic derivative of the half-angle tangent `tan (γ / 2) = √2 v⁻ / p_T` of the
light-cone angle of `v`, as a linear function of the direction `dv`:
`dv⁻ / v⁻ - d(p_T²) / (2 p_T²)`, with `d(p_T²) = -(v_T·dv_T + dv_T·v_T)`. For `v⁻ ≠ 0` and
`p_T² > 0` it is the logarithmic derivative of `t ↦ tan (γ (v + t dv) / 2)` at `t = 0`
(`logDeriv_tan_lightConeAngle_div_two_add_smul`). -/
noncomputable def logDerivTanHalfLightConeAngle (v : V) : V →ₗ[ℝ] ℝ where
  toFun dv := L.minus dv / L.minus v + (g (L.transverseProj v) (L.transverseProj dv) +
    g (L.transverseProj dv) (L.transverseProj v)) / (2 * transverseMomentumSq L v)
  map_add' dv dw := by
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' c dv := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem logDerivTanHalfLightConeAngle_apply (v dv : V) :
    logDerivTanHalfLightConeAngle L v dv =
      L.minus dv / L.minus v + (g (L.transverseProj v) (L.transverseProj dv) +
        g (L.transverseProj dv) (L.transverseProj v)) / (2 * transverseMomentumSq L v) := (rfl)

variable {L} {v : V} (dv : V)

/-- The first-order variation of the half-angle tangent `tan (γ / 2) = √2 v⁻ / p_T` of the
light-cone angle along a line, for `p_T² > 0`: `√2 (dv⁻ - v⁻ d(p_T²) / (2 p_T²)) / p_T`. -/
theorem hasDerivAt_tan_lightConeAngle_div_two_add_smul (hT : 0 < transverseMomentumSq L v) :
    HasDerivAt (fun t : ℝ => Real.tan (lightConeAngle L (v + t • dv) / 2))
      (√2 * (L.minus dv + L.minus v * (g (L.transverseProj v) (L.transverseProj dv) +
        g (L.transverseProj dv) (L.transverseProj v)) / (2 * transverseMomentumSq L v)) /
          √(transverseMomentumSq L v)) 0 := by
  simp only [tan_lightConeAngle_div_two, map_add, map_smul, smul_eq_mul]
  have hm : HasDerivAt (fun t : ℝ => √2 * (L.minus v + t * L.minus dv)) (√2 * L.minus dv) 0 := by
    simpa using
      (((hasDerivAt_id (0 : ℝ)).mul_const (L.minus dv)).const_add (L.minus v)).const_mul √2
  have hs := (hasDerivAt_transverseMomentumSq_add_smul L v dv).sqrt (by simpa using hT.ne')
  have h2 : √(transverseMomentumSq L v) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  refine (hm.fun_div hs (by simpa using h2)).congr_deriv ?_
  simp only [zero_mul, add_zero, zero_smul]
  have h1 : √(transverseMomentumSq L v) ^ 2 = transverseMomentumSq L v := Real.sq_sqrt hT.le
  field_simp
  rw [h1]
  ring

/-- `logDerivTanHalfLightConeAngle` is the logarithmic derivative of the half-angle tangent of the
light-cone angle along a line, for `v⁻ ≠ 0` and `p_T² > 0`. -/
theorem logDeriv_tan_lightConeAngle_div_two_add_smul (hm : L.minus v ≠ 0)
    (hT : 0 < transverseMomentumSq L v) :
    logDeriv (fun t : ℝ => Real.tan (lightConeAngle L (v + t • dv) / 2)) 0 =
      logDerivTanHalfLightConeAngle L v dv := by
  rw [logDeriv_apply, (hasDerivAt_tan_lightConeAngle_div_two_add_smul dv hT).deriv, zero_smul,
    add_zero, tan_lightConeAngle_div_two, logDerivTanHalfLightConeAngle_apply]
  have h2 : √(transverseMomentumSq L v) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  field_simp

/-- `hasDerivAt_tan_lightConeAngle_div_two_add_smul` with the derivative written as the tangent
times its logarithmic derivative. -/
private theorem hasDerivAt_tan_lightConeAngle_div_two_add_smul_mul (hm : L.minus v ≠ 0)
    (hT : 0 < transverseMomentumSq L v) :
    HasDerivAt (fun t : ℝ => Real.tan (lightConeAngle L (v + t • dv) / 2))
      (Real.tan (lightConeAngle L v / 2) * logDerivTanHalfLightConeAngle L v dv) 0 := by
  refine (hasDerivAt_tan_lightConeAngle_div_two_add_smul dv hT).congr_deriv ?_
  rw [tan_lightConeAngle_div_two, logDerivTanHalfLightConeAngle_apply]
  have h2 : √(transverseMomentumSq L v) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  field_simp

end LightConeAngle

namespace RadiativeEvent

variable (e δ : RadiativeEvent V)

/-! ### The first-order shifts -/

section FirstOrder

variable (g : Bilin V) {e}

open ReconstructedInvariants

/-- Along a line, the electron method is the invariants of a momentum transfer moved along a
line. -/
private theorem electronMethod_addSMul (h0 : e.photon = 0) (t : ℝ) :
    electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p (e.addSMul δ t).kPrime =
      ofTransfer g (e.k + t • δ.k) (e.p + t • δ.p)
        (e.pX - e.p + t • (δ.pX - δ.p + δ.photon)) := by
  rw [electronMethod_eq_ofTransfer, addSMul_k_sub_kPrime e δ, h0, add_zero, addSMul_k, addSMul_p]

/-! #### The true invariants along a line -/

/-- The first-order variation of the true Bjorken variable along a line of events through `e`,
`dx = (dQ² - 2 x d(p·q)) / (2 p·q)` for the true momentum transfer `q = p_X - p` moved along
`δ.pX - δ.p`. -/
theorem hasDerivAt_trueInvariants_x_addSMul (l : EmissionLine) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).x)
      ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x * (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p))) 0 := by
  simp only [trueInvariants_x_addSMul]
  rw [← hadronicMethod_x_eq_trueInvariants_x _ g l, hadronicMethod_eq_ofTransfer]
  exact hasDerivAt_ofTransfer_x_add_smul g _ _ _ _ _ _ hpq

/-- The first-order variation of the true virtuality along a line of events through `e`,
`dQ² = -(q·dq + dq·q)` for the true momentum transfer `q = p_X - p` moved along
`dq = δ.pX - δ.p`. -/
theorem hasDerivAt_trueInvariants_Q2_addSMul (l : EmissionLine) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).Q2)
      (-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p))) 0 := by
  simp only [trueInvariants_Q2_addSMul]
  exact hasDerivAt_ofTransfer_Q2_add_smul g _ _ _ _ _ _

/-- The first-order variation of the true inelasticity along a line of events through `e`,
`dy = (d(p·q) - y d(p·k_hard)) / (p·k_hard)` for the true momentum transfer `q = p_X - p` moved
along `δ.pX - δ.p` and the lepton `k_hard = leptonIn l` entering the hard scattering moved along
`δ.leptonIn l`. -/
theorem hasDerivAt_trueInvariants_y_addSMul (l : EmissionLine)
    (hpk : g e.p (e.leptonIn l) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).y)
      ((g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p) -
          (e.trueInvariants g l).y * (g e.p (δ.leptonIn l) + g δ.p (e.leptonIn l))) /
        g e.p (e.leptonIn l)) 0 := by
  simp only [trueInvariants_y_addSMul]
  rw [trueInvariants_y_eq_ofTransfer_y]
  exact hasDerivAt_ofTransfer_y_add_smul g _ _ _ _ _ _ hpk

/-- `hasDerivAt_trueInvariants_y_addSMul` at a Born event, where the lepton entering the hard
scattering is the beam lepton `k`. -/
private theorem hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero (l : EmissionLine)
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).y)
      ((g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p) -
          (e.trueInvariants g l).y * (g e.p (δ.leptonIn l) + g δ.p e.k)) /
        g e.p e.k) 0 := by
  have h := hasDerivAt_trueInvariants_y_addSMul δ g l (by rwa [leptonIn_of_photon_eq_zero l h0])
  rwa [leptonIn_of_photon_eq_zero l h0] at h

/-! #### The reconstruction methods -/

private theorem hasDerivAt_electronMethod_x_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).x)
      ((-(g (e.pX - e.p) (δ.pX - δ.p + δ.photon) + g (δ.pX - δ.p + δ.photon) (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x *
            (g e.p (δ.pX - δ.p + δ.photon) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p))) 0 := by
  rw [← hadronicMethod_x_eq_trueInvariants_x _ g l, hadronicMethod_eq_ofTransfer]
  simp only [electronMethod_addSMul δ g h0]
  exact hasDerivAt_ofTransfer_x_add_smul g _ _ _ _ _ _ hpq

private theorem hasDerivAt_electronMethod_Q2_addSMul (h0 : e.photon = 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).Q2)
      (-(g (e.pX - e.p) (δ.pX - δ.p + δ.photon) + g (δ.pX - δ.p + δ.photon) (e.pX - e.p))) 0 := by
  simp only [electronMethod_addSMul δ g h0]
  exact hasDerivAt_ofTransfer_Q2_add_smul g _ _ _ _ _ _

private theorem hasDerivAt_electronMethod_y_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).y)
      ((g e.p (δ.pX - δ.p + δ.photon) + g δ.p (e.pX - e.p) -
          (e.trueInvariants g l).y * (g e.p δ.k + g δ.p e.k)) / g e.p e.k) 0 := by
  rw [trueInvariants_y_eq_ofTransfer_y, leptonIn_of_photon_eq_zero l h0]
  simp only [electronMethod_addSMul δ g h0]
  exact hasDerivAt_ofTransfer_y_add_smul g _ _ _ _ _ _ hpk

/-- The Bjorken variable `x_Σ = Q²_e / (2 (p·k) y_Σ)` of the Sigma method along a line, whose
inelasticity `y_Σ` is the true one for initial-state emission. -/
private theorem hasDerivAt_sigmaMethod_x_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x)
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)) -
        (e.trueInvariants g l).x * g e.p δ.photon / g e.p e.k +
        ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x *
            (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)))) 0 := by
  rw [← hadronicMethod_x_eq_trueInvariants_x _ g l, hadronicMethod_eq_ofTransfer]
  have hQ := hasDerivAt_electronMethod_Q2_addSMul δ g h0
  have hK := (g.hasDerivAt_apply_add_smul_add_smul e.p δ.p e.k δ.k 0).const_mul 2
  have hY := hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk
  simp only [zero_smul, add_zero] at hK
  have hfun : (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x) = fun t =>
      (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p (e.addSMul δ t).kPrime).Q2 /
        (2 * g (e.p + t • δ.p) (e.k + t • δ.k) *
          ((e.addSMul δ t).trueInvariants g .initialState).y) := by
    funext t
    rw [sigmaMethod_x_eq_Q2_div, sigmaMethod_Q2, sigmaMethod_y_eq_trueInvariants_y_initialState,
      addSMul_p, addSMul_k]
  have hy0 : (e.trueInvariants g .initialState).y = g e.p (e.pX - e.p) / g e.p e.k := by
    rw [trueInvariants_y_eq_ofTransfer_y, leptonIn_of_photon_eq_zero .initialState h0,
      ofTransfer_y]
  rw [hfun]
  refine (hQ.fun_div (hK.fun_mul hY) ?_).congr_deriv ?_
  · simp only [zero_smul, add_zero, addSMul_zero, hy0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpk) (div_ne_zero hpq hpk)
  · simp only [zero_smul, add_zero, addSMul_zero, hy0, leptonIn_initialState, ofTransfer_x,
      electronMethod_Q2_eq_trueInvariants_Q2_of_photon_eq_zero g l h0,
      trueInvariants_Q2_eq_neg_apply_pX_sub_p]
    set q := e.pX - e.p
    set dq := δ.pX - δ.p
    simp only [map_add, map_sub, LinearMap.add_apply]
    field_simp
    ring

/-- The Bjorken variable `x_m = Q²_e / (2 p·q_h)` of the mixed method along a line. -/
private theorem hasDerivAt_mixedMethod_x_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x)
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)) +
        ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x *
            (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)))) 0 := by
  rw [← hadronicMethod_x_eq_trueInvariants_x _ g l, hadronicMethod_eq_ofTransfer]
  have hQ := hasDerivAt_electronMethod_Q2_addSMul δ g h0
  have hP := (g.hasDerivAt_apply_add_smul_add_smul e.p δ.p (e.pX - e.p) (δ.pX - δ.p) 0).const_mul 2
  simp only [zero_smul, add_zero] at hP
  have hfun : (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x) = fun t =>
      (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p (e.addSMul δ t).kPrime).Q2 /
        (2 * g (e.p + t • δ.p) (e.pX - e.p + t • (δ.pX - δ.p))) := by
    funext t
    rw [mixedMethod_x, addSMul_pX_sub_p, addSMul_p]
  rw [hfun]
  refine (hQ.fun_div hP ?_).congr_deriv ?_
  · simpa using hpq
  · simp only [zero_smul, add_zero, addSMul_zero, ofTransfer_x,
      electronMethod_Q2_eq_trueInvariants_Q2_of_photon_eq_zero g l h0,
      trueInvariants_Q2_eq_neg_apply_pX_sub_p]
    set q := e.pX - e.p
    set dq := δ.pX - δ.p
    simp only [map_add, LinearMap.add_apply]
    field_simp
    ring

/-! #### The shifts of the components

The method and the truth move with the same hadronic transfer `δ.pX - δ.p`, and, in `y`, with
the same target recoil `δ.p`, so the recoil cancels from the derivative of each shifted component
and only the photon direction `ℓ = δ.photon` survives. At the Born event the coefficients of the
method and of the truth are both written through the true invariants of the Born event. -/

/-- The first-order shift of the electron method in `Q²`: `-(q·ℓ + ℓ·q)`. -/
private theorem hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).Q2 - ((e.addSMul δ t).trueInvariants g l).Q2)
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  refine ((hasDerivAt_electronMethod_Q2_addSMul δ g h0).fun_sub
    (hasDerivAt_trueInvariants_Q2_addSMul (e := e) δ g l)).congr_deriv ?_
  simp only [map_add, LinearMap.add_apply]
  ring

/-- The first-order shift of the electron method in `x`: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)`. -/
private theorem hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).x - ((e.addSMul δ t).trueInvariants g l).x)
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p))) 0 := by
  refine ((hasDerivAt_electronMethod_x_addSMul δ g l h0 hpq).fun_sub
    (hasDerivAt_trueInvariants_x_addSMul δ g l hpq)).congr_deriv ?_
  simp only [map_add, LinearMap.add_apply]
  ring

/-- The first-order shift of the electron method in `y` after initial-state emission:
`(1 - y) p·ℓ / p·k`. -/
private theorem hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_initialState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).y - ((e.addSMul δ t).trueInvariants g .initialState).y)
      ((1 - (e.trueInvariants g .initialState).y) * g e.p δ.photon / g e.p e.k) 0 := by
  refine ((hasDerivAt_electronMethod_y_addSMul δ g .initialState h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk)).congr_deriv ?_
  simp only [leptonIn_initialState, map_add, map_sub]
  ring

/-- The first-order shift of the electron method in `y` after final-state emission:
`p·ℓ / p·k`. -/
private theorem hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_finalState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).y - ((e.addSMul δ t).trueInvariants g .finalState).y)
      (g e.p δ.photon / g e.p e.k) 0 := by
  refine ((hasDerivAt_electronMethod_y_addSMul δ g .finalState h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .finalState h0 hpk)).congr_deriv ?_
  simp only [leptonIn_finalState, map_add]
  ring

/-- The first-order shift of the hadronic method in `y` after initial-state emission:
`-y p·ℓ / p·k`. -/
private theorem hasDerivAt_hadronicMethod_y_sub_trueInvariants_y_addSMul_initialState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).pX).y - ((e.addSMul δ t).trueInvariants g .initialState).y)
      (-((e.trueInvariants g .initialState).y * g e.p δ.photon / g e.p e.k)) 0 := by
  simp only [hadronicMethod_eq_trueInvariants_finalState _ g,
    TrueInvariants.toReconstructedInvariants_y]
  refine ((hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .finalState h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk)).congr_deriv ?_
  rw [trueInvariants_eq_of_photon_eq_zero g .initialState h0]
  simp only [leptonIn_initialState, leptonIn_finalState, map_sub]
  ring

/-- The first-order shift of the Sigma method in `x`: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k`. -/
private theorem hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g l).x)
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
        (e.trueInvariants g l).x * g e.p δ.photon / g e.p e.k) 0 := by
  refine ((hasDerivAt_sigmaMethod_x_addSMul δ g l h0 hpq hpk).fun_sub
    (hasDerivAt_trueInvariants_x_addSMul δ g l hpq)).congr_deriv (by ring)

/-- The first-order shift of the Sigma method in `y` after final-state emission: `y p·ℓ / p·k`,
since `y_Σ` is the true inelasticity of initial-state emission. -/
private theorem hasDerivAt_sigmaMethod_y_sub_trueInvariants_y_addSMul_finalState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).y -
          ((e.addSMul δ t).trueInvariants g .finalState).y)
      ((e.trueInvariants g .finalState).y * g e.p δ.photon / g e.p e.k) 0 := by
  simp only [sigmaMethod_y_eq_trueInvariants_y_initialState]
  refine ((hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .finalState h0 hpk)).congr_deriv ?_
  rw [trueInvariants_eq_of_photon_eq_zero g .initialState h0]
  simp only [leptonIn_initialState, leptonIn_finalState, map_sub]
  ring

/-- The first-order shift of the mixed method in `x`: `-(q·ℓ + ℓ·q) / (2 p·q)`. -/
private theorem hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g l).x)
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p))) 0 := by
  refine ((hasDerivAt_mixedMethod_x_addSMul δ g l h0 hpq).fun_sub
    (hasDerivAt_trueInvariants_x_addSMul δ g l hpq)).congr_deriv (by ring)

/-! #### The first-order shifts -/

/-- The first-order `(x, Q²)` shift of the electron method along a line of events through a Born
event: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x` and `-(q·ℓ + ℓ·q)` in `Q²`, for the Born
momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon direction
`ℓ = δ.photon`, whichever line radiates. -/
theorem hasDerivAt_shiftXQ2_electronMethod_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).shiftXQ2 ((e.addSMul δ t).trueInvariants g l))
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p)),
        -(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2]
  exact (hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul δ g l h0 hpq).prodMk
    (hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul δ g l h0)

/-- The first-order `(x, y)` shift of the electron method along a line of events through a Born
event, for initial-state emission: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x` and
`(1 - y) p·ℓ / p·k` in `y`, for the Born momentum transfer `q = p_X - p`, the Born invariants `x`
and `y` and the photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_electronMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).shiftXY ((e.addSMul δ t).trueInvariants g .initialState))
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g .initialState).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p)),
        (1 - (e.trueInvariants g .initialState).y) * g e.p δ.photon / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul δ g .initialState h0 hpq).prodMk
    (hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_initialState δ g h0 hpk)

/-- The first-order `(x, y)` shift of the electron method along a line of events through a Born
event, for final-state emission: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x` and `p·ℓ / p·k` in
`y`, for the Born momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon
direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_electronMethod_addSMul_finalState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).shiftXY ((e.addSMul δ t).trueInvariants g .finalState))
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g .finalState).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p)),
        g e.p δ.photon / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul δ g .finalState h0 hpq).prodMk
    (hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_finalState δ g h0 hpk)

/-- The first-order `(x, Q²)` shift of the hadronic method along a line of events vanishes
identically: the hadronic method is exact in `(x, Q²)` for any emission
(`shiftXQ2_hadronicMethod_eq_zero`), so its `(x, Q²)` shift is constant, zero, along any line,
through a Born event or not. -/
theorem hasDerivAt_shiftXQ2_hadronicMethod_addSMul (l : EmissionLine) :
    HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).pX).shiftXQ2 ((e.addSMul δ t).trueInvariants g l))
      (0, 0) 0 := by
  have hx : HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g l).x) 0 0 := by
    simp only [hadronicMethod_x_eq_trueInvariants_x _ g l, sub_self]
    exact hasDerivAt_const 0 0
  have hQ2 : HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).pX).Q2 - ((e.addSMul δ t).trueInvariants g l).Q2) 0 0 := by
    simp only [hadronicMethod_Q2_eq_trueInvariants_Q2 _ g l, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXQ2]
  exact hx.prodMk hQ2

/-- The first-order `(x, y)` shift of the hadronic method along a line of events through a Born
event, for initial-state emission: `0` in `x` and `-y p·ℓ / p·k` in `y`, for the Born
inelasticity `y` and the photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_hadronicMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).pX).shiftXY ((e.addSMul δ t).trueInvariants g .initialState))
      (0, -((e.trueInvariants g .initialState).y * g e.p δ.photon / g e.p e.k)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g .initialState).x) 0 0 := by
    simp only [hadronicMethod_x_eq_trueInvariants_x _ g .initialState, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact hx.prodMk (hasDerivAt_hadronicMethod_y_sub_trueInvariants_y_addSMul_initialState δ g h0 hpk)

/-- The first-order `(x, y)` shift of the hadronic method along a line of events vanishes
identically for final-state emission: the hadronic method is exact for final-state emission
(`hadronicMethod_eq_trueInvariants_finalState`), so its `(x, y)` shift is constant, zero, along
any line, through a Born event or not. -/
theorem hasDerivAt_shiftXY_hadronicMethod_addSMul_finalState :
    HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).pX).shiftXY ((e.addSMul δ t).trueInvariants g .finalState))
      (0, 0) 0 := by
  have hx : HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g .finalState).x) 0 0 := by
    simp only [hadronicMethod_x_eq_trueInvariants_x _ g .finalState, sub_self]
    exact hasDerivAt_const 0 0
  have hy : HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).pX).y - ((e.addSMul δ t).trueInvariants g .finalState).y) 0 0 := by
    simp only [hadronicMethod_eq_trueInvariants_finalState _ g,
      TrueInvariants.toReconstructedInvariants_y, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact hx.prodMk hy

/-- The first-order `(x, Q²)` shift of the Sigma method along a line of events through a Born
event: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x` and `-(q·ℓ + ℓ·q)` in `Q²`, for the Born
momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon direction
`ℓ = δ.photon`, whichever line radiates. -/
theorem hasDerivAt_shiftXQ2_sigmaMethod_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXQ2
          ((e.addSMul δ t).trueInvariants g l))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
          (e.trueInvariants g l).x * g e.p δ.photon / g e.p e.k,
        -(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2, sigmaMethod_Q2]
  exact (hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul δ g l h0 hpq hpk).prodMk
    (hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul δ g l h0)

/-- The first-order `(x, y)` shift of the Sigma method along a line of events through a Born
event, for initial-state emission: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x` and `0` in `y`,
for the Born momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon
direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_sigmaMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .initialState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
          (e.trueInvariants g .initialState).x * g e.p δ.photon / g e.p e.k, 0) 0 := by
  have hy : HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).y -
        ((e.addSMul δ t).trueInvariants g .initialState).y) 0 0 := by
    simp only [sigmaMethod_y_eq_trueInvariants_y_initialState, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul δ g .initialState h0 hpq hpk).prodMk
    hy

/-- The first-order `(x, y)` shift of the Sigma method along a line of events through a Born
event, for final-state emission: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x` and `y p·ℓ / p·k`
in `y`, for the Born momentum transfer `q = p_X - p`, the Born invariants `x` and `y` and the
photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_sigmaMethod_addSMul_finalState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .finalState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
          (e.trueInvariants g .finalState).x * g e.p δ.photon / g e.p e.k,
        (e.trueInvariants g .finalState).y * g e.p δ.photon / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul δ g .finalState h0 hpq hpk).prodMk
    (hasDerivAt_sigmaMethod_y_sub_trueInvariants_y_addSMul_finalState δ g h0 hpk)

/-- The first-order `(x, Q²)` shift of the mixed method along a line of events through a Born
event: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x` and `-(q·ℓ + ℓ·q)` in `Q²`, for the Born momentum
transfer `q = p_X - p` and the photon direction `ℓ = δ.photon`, whichever line radiates. -/
theorem hasDerivAt_shiftXQ2_mixedMethod_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXQ2
          ((e.addSMul δ t).trueInvariants g l))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)),
        -(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2, mixedMethod_Q2]
  exact (hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul δ g l h0 hpq).prodMk
    (hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul δ g l h0)

/-- The first-order `(x, y)` shift of the mixed method along a line of events through a Born
event, for initial-state emission: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x` and `-y p·ℓ / p·k` in `y`, for
the Born momentum transfer `q = p_X - p`, the Born inelasticity `y` and the photon direction
`ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_mixedMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .initialState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)),
        -((e.trueInvariants g .initialState).y * g e.p δ.photon / g e.p e.k)) 0 := by
  simp only [ReconstructedInvariants.shiftXY, mixedMethod_y]
  exact (hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul δ g .initialState h0 hpq).prodMk
    (hasDerivAt_hadronicMethod_y_sub_trueInvariants_y_addSMul_initialState δ g h0 hpk)

/-- The first-order `(x, y)` shift of the mixed method along a line of events through a Born
event, for final-state emission: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x` and `0` in `y`, for the Born
momentum transfer `q = p_X - p` and the photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_mixedMethod_addSMul_finalState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .finalState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)), 0) 0 := by
  have hy : HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).y -
        ((e.addSMul δ t).trueInvariants g .finalState).y) 0 0 := by
    simp only [mixedMethod_y, hadronicMethod_eq_trueInvariants_finalState _ g,
      TrueInvariants.toReconstructedInvariants_y, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul δ g .finalState h0 hpq).prodMk hy

end FirstOrder

end RadiativeEvent

/-! ### The double-angle method -/

namespace BeamConfiguration

variable {g : Bilin V} (b : BeamConfiguration g)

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

/-! #### The first-order shift of the double-angle method -/

section Shift

variable {e : RadiativeEvent V} (δ : RadiativeEvent V) (l : EmissionLine)

open RadiativeEvent

/-- At a Born event with the beams of `b`, the hadrons balance the transverse momentum of `k'`. -/
private theorem transverseMomentumSq_pX_pos_of_photon_eq_zero (h0 : e.photon = 0)
    (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hT : 0 < transverseMomentumSq b.frame e.kPrime) :
    0 < transverseMomentumSq b.frame e.pX := by
  rwa [b.transverseMomentumSq_eq_of_leptonBeam_add_hadronBeam_eq
    (by rw [← hk, ← hp, e.conservation, h0, add_zero])]

private theorem hasDerivAt_doubleAngleMethod_x_sub_trueInvariants_x_addSMul (hg : g.IsSymm)
    (h0 : e.photon = 0) (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hmk : 0 < b.frame.minus e.kPrime)
    (hmX : 0 < b.frame.minus e.pX) (hT : 0 < transverseMomentumSq b.frame e.kPrime)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    HasDerivAt (fun t : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (e.addSMul δ t).kPrime)
        (lightConeAngle b.frame (e.addSMul δ t).pX)).x - ((e.addSMul δ t).trueInvariants g l).x)
      (-(e.trueInvariants g l).x * (logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime +
          logDerivTanHalfLightConeAngle b.frame e.pX δ.pX) +
        (g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p) +
          2 * (e.trueInvariants g l).x * (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p))) 0 := by
  -- At the Born event `p = √2 E_p n₊`, so `p·q = √2 E_p (E - p_z)` of the hadrons.
  have hpq : g e.p (e.pX - e.p) ≠ 0 := by
    rw [hp, map_sub, apply_hadronBeam, apply_hadronBeam_hadronBeam_eq_zero, sub_zero]
    exact mul_ne_zero (mul_ne_zero (by positivity) hEp) hmX.ne'
  have hDA := b.hasDerivAt_doubleAngleMethod_x_lightConeAngle_add_smul δ.kPrime δ.pX hmk.ne'
    hmX.ne' hT (b.transverseMomentumSq_pX_pos_of_photon_eq_zero h0 hk hp hT)
  rw [b.doubleAngleMethod_lightConeAngle_eq_trueInvariants_of_photon_eq_zero hg l h0 hk hp hk' hT
    hEe hEp,
    TrueInvariants.toReconstructedInvariants_x] at hDA
  simp only [addSMul_kPrime, addSMul_pX]
  refine (hDA.fun_sub (hasDerivAt_trueInvariants_x_addSMul δ g l hpq)).congr_deriv ?_
  ring

private theorem hasDerivAt_doubleAngleMethod_Q2_sub_trueInvariants_Q2_addSMul (hg : g.IsSymm)
    (h0 : e.photon = 0) (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hmk : 0 < b.frame.minus e.kPrime)
    (hmX : 0 < b.frame.minus e.pX) (hT : 0 < transverseMomentumSq b.frame e.kPrime)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    HasDerivAt (fun t : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (e.addSMul δ t).kPrime)
        (lightConeAngle b.frame (e.addSMul δ t).pX)).Q2 - ((e.addSMul δ t).trueInvariants g l).Q2)
      (-(e.trueInvariants g l).Q2 * ((2 - (e.trueInvariants g l).y) *
          logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime +
          (e.trueInvariants g l).y * logDerivTanHalfLightConeAngle b.frame e.pX δ.pX) +
        (g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p))) 0 := by
  have hDA := b.hasDerivAt_doubleAngleMethod_Q2_lightConeAngle_add_smul δ.kPrime δ.pX hmk hmX hT
    (b.transverseMomentumSq_pX_pos_of_photon_eq_zero h0 hk hp hT)
  rw [b.doubleAngleMethod_lightConeAngle_eq_trueInvariants_of_photon_eq_zero hg l h0 hk hp hk' hT
    hEe hEp,
    TrueInvariants.toReconstructedInvariants_Q2, TrueInvariants.toReconstructedInvariants_y] at hDA
  simp only [addSMul_kPrime, addSMul_pX]
  refine (hDA.fun_sub (hasDerivAt_trueInvariants_Q2_addSMul δ g l)).congr_deriv ?_
  ring

private theorem hasDerivAt_doubleAngleMethod_y_sub_trueInvariants_y_addSMul (hg : g.IsSymm)
    (h0 : e.photon = 0) (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hmk : 0 < b.frame.minus e.kPrime)
    (hmX : 0 < b.frame.minus e.pX) (hT : 0 < transverseMomentumSq b.frame e.kPrime)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    HasDerivAt (fun t : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (e.addSMul δ t).kPrime)
        (lightConeAngle b.frame (e.addSMul δ t).pX)).y - ((e.addSMul δ t).trueInvariants g l).y)
      ((e.trueInvariants g l).y * (1 - (e.trueInvariants g l).y) *
          (logDerivTanHalfLightConeAngle b.frame e.pX δ.pX -
            logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime) -
        (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p) -
          (e.trueInvariants g l).y * (g e.p (δ.leptonIn l) + g δ.p e.k)) / g e.p e.k) 0 := by
  have hpk : g e.p e.k ≠ 0 := by
    rw [hk, hp, apply_hadronBeam_leptonBeam]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hEe) hEp
  have hDA := b.hasDerivAt_doubleAngleMethod_y_lightConeAngle_add_smul δ.kPrime δ.pX hmk hmX hT
    (b.transverseMomentumSq_pX_pos_of_photon_eq_zero h0 hk hp hT)
  rw [b.doubleAngleMethod_lightConeAngle_eq_trueInvariants_of_photon_eq_zero hg l h0 hk hp hk' hT
    hEe hEp,
    TrueInvariants.toReconstructedInvariants_y] at hDA
  have hY := hasDerivAt_trueInvariants_y_addSMul δ g l (by rwa [leptonIn_of_photon_eq_zero l h0])
  rw [leptonIn_of_photon_eq_zero l h0] at hY
  simp only [addSMul_kPrime, addSMul_pX]
  exact hDA.fun_sub hY

/-- The first-order `(x, Q²)` shift of the double-angle method along a line of events `e + t δ`
through a Born event `e` whose beams are those of `b`, whichever line radiates. In terms of the
Born momentum transfer `q = p_X - p`, its variation `dq = δ.pX - δ.p`, the Born invariants
`x`, `Q²`, `y`, and the logarithmic derivatives `τ` and `κ`
(`logDerivTanHalfLightConeAngle`) of the half-angle tangents of the scattered lepton along
`δ.kPrime` and of the hadrons along `δ.pX`, it is
`-x (τ + κ) + (q·dq + dq·q + 2 x (p·dq + δ.p·q)) / (2 p·q)` in `x` and
`-Q² ((2 - y) τ + y κ) + (q·dq + dq·q)` in `Q²`: the variation of the double-angle method minus
that of the true invariants. Unlike the shifts of the covariant methods, it involves the recoil
`δ.kPrime`, `δ.pX`, `δ.p` and not only the photon direction `δ.photon`. The hypotheses are a
symmetric `g`, a massless scattered lepton, nonzero beam energies, and `E - p_z > 0` for the
scattered lepton and the hadrons, with `p_T² > 0` for the scattered lepton, in the collider
frame. -/
theorem hasDerivAt_shiftXQ2_doubleAngleMethod_addSMul (hg : g.IsSymm)
    (h0 : e.photon = 0) (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hmk : 0 < b.frame.minus e.kPrime)
    (hmX : 0 < b.frame.minus e.pX) (hT : 0 < transverseMomentumSq b.frame e.kPrime)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    HasDerivAt (fun t : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (e.addSMul δ t).kPrime)
        (lightConeAngle b.frame (e.addSMul δ t).pX)).shiftXQ2 ((e.addSMul δ t).trueInvariants g l))
      (-(e.trueInvariants g l).x * (logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime +
          logDerivTanHalfLightConeAngle b.frame e.pX δ.pX) +
        (g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p) +
          2 * (e.trueInvariants g l).x * (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p)),
      -(e.trueInvariants g l).Q2 * ((2 - (e.trueInvariants g l).y) *
          logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime +
          (e.trueInvariants g l).y * logDerivTanHalfLightConeAngle b.frame e.pX δ.pX) +
        (g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2]
  exact (b.hasDerivAt_doubleAngleMethod_x_sub_trueInvariants_x_addSMul δ l hg h0 hk hp hk' hmk hmX
    hT hEe hEp).prodMk (b.hasDerivAt_doubleAngleMethod_Q2_sub_trueInvariants_Q2_addSMul δ l hg h0
      hk hp hk' hmk hmX hT hEe hEp)

/-- The first-order `(x, y)` shift of the double-angle method along a line of events `e + t δ`
through a Born event `e` whose beams are those of `b`, for emission from the line `l`. In the
notation of `hasDerivAt_shiftXQ2_doubleAngleMethod_addSMul`, with `k` the beam lepton and
`δ.leptonIn l` the variation of the lepton entering the hard scattering, it is
`-x (τ + κ) + (q·dq + dq·q + 2 x (p·dq + δ.p·q)) / (2 p·q)` in `x` and
`y (1 - y) (κ - τ) - (p·dq + δ.p·q - y (p·δ.leptonIn l + δ.p·k)) / p·k` in `y`, under the
hypotheses of `hasDerivAt_shiftXQ2_doubleAngleMethod_addSMul`. -/
theorem hasDerivAt_shiftXY_doubleAngleMethod_addSMul (hg : g.IsSymm)
    (h0 : e.photon = 0) (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hmk : 0 < b.frame.minus e.kPrime)
    (hmX : 0 < b.frame.minus e.pX) (hT : 0 < transverseMomentumSq b.frame e.kPrime)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    HasDerivAt (fun t : ℝ => (b.doubleAngleMethod (lightConeAngle b.frame (e.addSMul δ t).kPrime)
        (lightConeAngle b.frame (e.addSMul δ t).pX)).shiftXY ((e.addSMul δ t).trueInvariants g l))
      (-(e.trueInvariants g l).x * (logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime +
          logDerivTanHalfLightConeAngle b.frame e.pX δ.pX) +
        (g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p) +
          2 * (e.trueInvariants g l).x * (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p)),
      (e.trueInvariants g l).y * (1 - (e.trueInvariants g l).y) *
          (logDerivTanHalfLightConeAngle b.frame e.pX δ.pX -
            logDerivTanHalfLightConeAngle b.frame e.kPrime δ.kPrime) -
        (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p) -
          (e.trueInvariants g l).y * (g e.p (δ.leptonIn l) + g δ.p e.k)) / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (b.hasDerivAt_doubleAngleMethod_x_sub_trueInvariants_x_addSMul δ l hg h0 hk hp hk' hmk hmX
    hT hEe hEp).prodMk (b.hasDerivAt_doubleAngleMethod_y_sub_trueInvariants_y_addSMul δ l hg h0
      hk hp hk' hmk hmX hT hEe hEp)

end Shift

end BeamConfiguration

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
