/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Radiative
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The double-angle reconstruction method

The double-angle method reconstructs the invariants of inclusive lepton–hadron scattering from two
angles alone: the polar angle `θ` of the scattered lepton and the inclusive hadronic angle `γ` of
the hadronic final state, both measured in the collider frame from the hadron-beam direction.
With `t = tan (θ / 2)` and `c = tan (γ / 2)` it returns

  `y_DA = c / (t + c)`,  `Q²_DA = 4 E_e² / (t (t + c))`,  `x_DA = E_e / (E_p t c)`,

for the lepton and hadron beam energies `E_e` and `E_p`. Unlike the methods of
`Kinematics.AccessMethods`, it is not a function of measured momenta alone: angles and beam
energies refer to a frame, which is carried here as explicit data, a `BeamConfiguration`.

A `BeamConfiguration` is a light-cone basis `(n₊, n₋)` of the collider frame, `n₊` along the
hadron beam, together with the two beam energies. Relative to it a momentum `v` has
`E - p_z = √2 v⁻` and `E + p_z = √2 v⁺`, and transverse momentum squared
`p_T² = -v_T · v_T`. The massless beams are `p = √2 E_p n₊` and `k = √2 E_e n₋`, so that
`2 p·k = 4 E_e E_p`. The inclusive hadronic angle of Bentvelsen, Engelen and Kooijman is the
angle `γ` with `tan (γ / 2) = (E - p_z) / p_T`, that is the polar angle of the massless momentum
with the same `E - p_z` and `p_T`. It is unchanged by adding a multiple of the hadron beam, so the
unmeasured beam remnant does not affect it, and for a light-like momentum it is the polar angle
itself (`BeamConfiguration.cos_hadronicAngle_of_isotropic`), which is how the double-angle method
measures the scattered lepton.

## Main definitions

* `BeamConfiguration g`: the collider frame of a lepton–hadron collider and its beam energies.
* `BeamConfiguration.leptonBeam`, `BeamConfiguration.hadronBeam`: the massless beam momenta.
* `BeamConfiguration.transverseMomentumSq`: the squared transverse momentum `p_T²`.
* `BeamConfiguration.hadronicAngle`: the inclusive hadronic angle `γ` of a momentum.
* `BeamConfiguration.doubleAngleMethod`: the double-angle reconstruction from `θ` and `γ`.

## Main statements

* `BeamConfiguration.cos_hadronicAngle`: `cos γ = (p_T² - (E - p_z)²) / (p_T² + (E - p_z)²)`, the
  defining formula of Bentvelsen, Engelen and Kooijman.
* `BeamConfiguration.doubleAngleMethod_hadronicAngle_eq_electronMethod`: without radiation, for a
  massless scattered lepton, the double-angle method returns the invariants of the electron
  method, which are the true ones.
* `BeamConfiguration.doubleAngleMethod_eq_trueInvariants_of_collinear_initialState`: after exactly
  collinear initial-state emission leaving the fraction `z` of the lepton momentum, the
  double-angle method is exact for the beam configuration of the hard scattering, whose lepton
  energy is `z E_e`.
* `BeamConfiguration.doubleAngleMethod_of_collinear_initialState`: with the nominal beam
  configuration it returns `(x / z, Q² / z², y)` in terms of the true invariants, so that `y` is
  exact while `x` and `Q²` are not
  (`BeamConfiguration.doubleAngleMethod_x_ne_trueInvariants_x_of_collinear_initialState`).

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

open LinearMap.BilinForm (LightConeBasis)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The beam configuration of a lepton–hadron collider: the light-cone basis `(n₊, n₋)` of the
collider frame, with `n₊` along the hadron beam and `n₋` along the lepton beam, and the two beam
energies in that frame. -/
@[ext] structure BeamConfiguration (g : Bilin V) where
  /-- The light-cone basis of the collider frame, `n± = (e₀ ± e_z) / √2` with the hadron beam
  along `+z`. -/
  frame : LightConeBasis g
  /-- The lepton beam energy `E_e`. -/
  leptonEnergy : ℝ
  /-- The hadron beam energy `E_p`. -/
  hadronEnergy : ℝ

namespace BeamConfiguration

variable {g : Bilin V} (b : BeamConfiguration g)

/-! ### The beams -/

/-- The massless lepton beam `k = √2 E_e n₋`, of energy `E_e` along `-z`. -/
def leptonBeam : V := (√2 * b.leptonEnergy) • b.frame.nMinus

/-- The massless hadron beam `p = √2 E_p n₊`, of energy `E_p` along `+z`. -/
def hadronBeam : V := (√2 * b.hadronEnergy) • b.frame.nPlus

theorem leptonBeam_def : b.leptonBeam = (√2 * b.leptonEnergy) • b.frame.nMinus := (rfl)

theorem hadronBeam_def : b.hadronBeam = (√2 * b.hadronEnergy) • b.frame.nPlus := (rfl)

@[simp] theorem plus_leptonBeam : b.frame.plus b.leptonBeam = 0 := by
  simp [leptonBeam_def]

@[simp] theorem minus_leptonBeam : b.frame.minus b.leptonBeam = √2 * b.leptonEnergy := by
  simp [leptonBeam_def]

@[simp] theorem plus_hadronBeam : b.frame.plus b.hadronBeam = √2 * b.hadronEnergy := by
  simp [hadronBeam_def]

@[simp] theorem minus_hadronBeam : b.frame.minus b.hadronBeam = 0 := by
  simp [hadronBeam_def]

@[simp] theorem transverseProj_leptonBeam : b.frame.transverseProj b.leptonBeam = 0 := by
  simp [leptonBeam_def, LightConeBasis.transverseProj_nMinus_eq_zero]

@[simp] theorem transverseProj_hadronBeam : b.frame.transverseProj b.hadronBeam = 0 := by
  simp [hadronBeam_def, LightConeBasis.transverseProj_nPlus_eq_zero]

/-- The lepton beam is massless. -/
@[simp] theorem apply_leptonBeam_leptonBeam : g b.leptonBeam b.leptonBeam = 0 := by
  simp [leptonBeam_def]

/-- The hadron beam is massless. -/
@[simp] theorem apply_hadronBeam_hadronBeam : g b.hadronBeam b.hadronBeam = 0 := by
  simp [hadronBeam_def]

/-- In the collider frame `2 p·k = 4 E_e E_p`, the squared centre-of-mass energy of massless
beams. -/
@[simp] theorem apply_hadronBeam_leptonBeam :
    g b.hadronBeam b.leptonBeam = 2 * b.leptonEnergy * b.hadronEnergy := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [hadronBeam_def, leptonBeam_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
    LightConeBasis.nPlus_nMinus_eq_one]
  linear_combination b.leptonEnergy * b.hadronEnergy * h

/-! ### Transverse momentum and the hadronic angle -/

/-- The squared transverse momentum `p_T² = -v_T · v_T` of a momentum `v` in the collider frame,
for the mostly-minus metric. -/
def transverseMomentumSq (v : V) : ℝ :=
  -g (b.frame.transverseProj v) (b.frame.transverseProj v)

theorem transverseMomentumSq_def (v : V) :
    b.transverseMomentumSq v = -g (b.frame.transverseProj v) (b.frame.transverseProj v) := (rfl)

/-- For a reflexive form, `p_T² = (E + p_z)(E - p_z) - v² = 2 v⁺ v⁻ - v²`. -/
theorem transverseMomentumSq_eq (hg : g.IsRefl) (v : V) :
    b.transverseMomentumSq v = 2 * b.frame.plus v * b.frame.minus v - g v v := by
  rw [transverseMomentumSq_def, b.frame.bilinForm_eq_plus_mul_minus_add hg v v]
  ring

/-- The inclusive hadronic angle `γ` of a momentum `v` in the collider frame:
`tan (γ / 2) = (E - p_z) / p_T` (`tan_hadronicAngle_div_two`), that is
`cos γ = (p_T² - (E - p_z)²) / (p_T² + (E - p_z)²)` (`cos_hadronicAngle`), with `γ ∈ [0, π]` for
`E - p_z ≥ 0` (`hadronicAngle_mem_Icc`). It is twice the argument of `p_T + i (E - p_z)`, and is
the polar angle, from the hadron-beam direction, of the massless momentum with the same `E - p_z`
and `p_T`; for a light-like momentum it is its own polar angle
(`cos_hadronicAngle_of_isotropic`). -/
def hadronicAngle (v : V) : ℝ :=
  2 * Complex.arg ⟨√(b.transverseMomentumSq v), √2 * b.frame.minus v⟩

theorem hadronicAngle_def (v : V) :
    b.hadronicAngle v = 2 * Complex.arg ⟨√(b.transverseMomentumSq v), √2 * b.frame.minus v⟩ :=
  (rfl)

/-- The half-angle tangent of the hadronic angle is `(E - p_z) / p_T`. -/
theorem tan_hadronicAngle_div_two (v : V) :
    Real.tan (b.hadronicAngle v / 2) = √2 * b.frame.minus v / √(b.transverseMomentumSq v) := by
  rw [hadronicAngle_def, mul_div_cancel_left₀ _ two_ne_zero, Complex.tan_arg]

/-- The hadronic angle is unchanged by adding a multiple of the hadron beam, which carries neither
transverse momentum nor `E - p_z`: the beam remnant, lost along `+z`, does not affect it. -/
@[simp] theorem hadronicAngle_add_smul_hadronBeam (v : V) (c : ℝ) :
    b.hadronicAngle (v + c • b.hadronBeam) = b.hadronicAngle v := by
  simp [hadronicAngle_def, transverseMomentumSq_def]

/-- The hadronic angle of a momentum with `E - p_z ≥ 0` lies in `[0, π]`. -/
theorem hadronicAngle_mem_Icc {v : V} (hv : 0 ≤ b.frame.minus v) :
    b.hadronicAngle v ∈ Set.Icc 0 Real.pi := by
  rw [hadronicAngle_def]
  have h0 : 0 ≤ Complex.arg ⟨√(b.transverseMomentumSq v), √2 * b.frame.minus v⟩ :=
    Complex.arg_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg 2) hv)
  have h1 : Complex.arg ⟨√(b.transverseMomentumSq v), √2 * b.frame.minus v⟩ ≤ Real.pi / 2 :=
    Complex.arg_le_pi_div_two_iff.2 (Or.inl (Real.sqrt_nonneg _))
  constructor <;> linarith

/-- The hadronic angle of Bentvelsen, Engelen and Kooijman:
`cos γ = (p_T² - (E - p_z)²) / (p_T² + (E - p_z)²)`, with `(E - p_z)² = 2 (v⁻)²`, for a momentum
with `p_T² ≥ 0` that does not vanish in both `p_T` and `E - p_z`. -/
theorem cos_hadronicAngle {v : V} (hT : 0 ≤ b.transverseMomentumSq v)
    (hv : b.transverseMomentumSq v ≠ 0 ∨ b.frame.minus v ≠ 0) :
    Real.cos (b.hadronicAngle v) =
      (b.transverseMomentumSq v - 2 * b.frame.minus v ^ 2) /
        (b.transverseMomentumSq v + 2 * b.frame.minus v ^ 2) := by
  set T := b.transverseMomentumSq v
  set m := b.frame.minus v
  set w : ℂ := ⟨√T, √2 * m⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hT2 : √T ^ 2 = T := Real.sq_sqrt hT
  have hD : T + 2 * m ^ 2 ≠ 0 := by
    rcases hv with h | h
    · positivity
    · positivity
  have hw : w ≠ 0 := by
    intro h
    have hre : √T = 0 := congrArg Complex.re h
    have him : √2 * m = 0 := congrArg Complex.im h
    apply hD
    have hm : m = 0 := (mul_eq_zero.1 him).resolve_left (by positivity)
    rw [← hT2, hre, hm]
    ring
  have hn : ‖w‖ ^ 2 = T + 2 * m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w]
    linear_combination hT2 + m ^ 2 * h2
  rw [hadronicAngle_def, Real.cos_two_mul, Complex.cos_arg hw, div_pow, hn]
  simp only [w]
  rw [hT2]
  field_simp
  ring

/-- For a light-like momentum with nonnegative light-cone components, not both zero, the
hadronic angle is the polar angle from the hadron-beam direction:
`cos γ = (v⁺ - v⁻) / (v⁺ + v⁻) = p_z / E`. -/
theorem cos_hadronicAngle_of_isotropic (hg : g.IsRefl) {v : V} (hv : g v v = 0)
    (hplus : 0 ≤ b.frame.plus v) (hminus : 0 ≤ b.frame.minus v)
    (hpos : 0 < b.frame.plus v + b.frame.minus v) :
    Real.cos (b.hadronicAngle v) =
      (b.frame.plus v - b.frame.minus v) / (b.frame.plus v + b.frame.minus v) := by
  have hT : b.transverseMomentumSq v = 2 * b.frame.plus v * b.frame.minus v := by
    rw [b.transverseMomentumSq_eq hg, hv, sub_zero]
  rcases hminus.eq_or_lt with h | h
  · rw [hadronicAngle_def, hT, ← h]
    simp only [mul_zero, Real.sqrt_zero]
    have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [h0, Complex.arg_zero, mul_zero, Real.cos_zero, sub_zero, add_zero,
      div_self (by rw [← h, add_zero] at hpos; exact hpos.ne')]
  · rw [b.cos_hadronicAngle (by rw [hT]; positivity) (Or.inr h.ne'), hT]
    have : b.frame.plus v + b.frame.minus v ≠ 0 := hpos.ne'
    field_simp

/-! ### The double-angle method -/

/-- The double-angle method of Bentvelsen, Engelen and Kooijman, from the polar angle `θ` of the
scattered lepton and the hadronic angle `γ`, with `t = tan (θ / 2)` and `c = tan (γ / 2)`:
`x = E_e / (E_p t c)`, `Q² = 4 E_e² / (t (t + c))` and `y = c / (t + c)`. For `0 < θ, γ < π`
these are the familiar `Q² = 4 E_e² sin γ (1 + cos θ) / (sin γ + sin θ - sin (θ + γ))` and its
companions written in half-angle tangents. Only the beam energies of the configuration enter; its
frame is the one in which the angles are measured (`hadronicAngle`). -/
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
polar angle of `k'` (`cos_hadronicAngle_of_isotropic`) and the hadronic angle of `p_X` is the
electron method. -/
theorem doubleAngleMethod_hadronicAngle_eq_electronMethod (hg : g.IsSymm) {kPrime pX : V}
    (hcons : b.leptonBeam + b.hadronBeam = kPrime + pX) (hk' : g kPrime kPrime = 0)
    (hT : 0 < b.transverseMomentumSq kPrime) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) :
    b.doubleAngleMethod (b.hadronicAngle kPrime) (b.hadronicAngle pX) =
      electronMethod g b.leptonBeam b.hadronBeam kPrime := by
  have hpX : pX = b.leptonBeam + b.hadronBeam - kPrime := by rw [hcons]; abel
  -- The scattered lepton in light-cone components `u = k'⁺`, `w = k'⁻`, with `p_T = s`.
  set u := b.frame.plus kPrime
  set w := b.frame.minus kPrime
  set s := √(b.transverseMomentumSq kPrime)
  have hs : s ^ 2 = 2 * u * w := by
    rw [Real.sq_sqrt hT.le, b.transverseMomentumSq_eq hg.isRefl, hk', sub_zero]
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  have hw : w ≠ 0 := by
    intro h
    apply hs0
    rw [← sq_eq_zero_iff, hs, h, mul_zero]
  -- The hadronic final state has the transverse momentum of `k'` and `E - p_z = √2 (√2 E_e - w)`.
  have hTX : b.transverseMomentumSq pX = b.transverseMomentumSq kPrime := by
    simp [hpX, transverseMomentumSq_def]
  have hmX : b.frame.minus pX = √2 * b.leptonEnergy - w := by
    rw [hpX, map_sub, map_add, minus_leptonBeam, minus_hadronBeam, add_zero]
  have ht : Real.tan (b.hadronicAngle kPrime / 2) = √2 * w / s :=
    b.tan_hadronicAngle_div_two kPrime
  have hc : Real.tan (b.hadronicAngle pX / 2) = √2 * (√2 * b.leptonEnergy - w) / s := by
    rw [b.tan_hadronicAngle_div_two, hTX, hmX]
  -- The electron-method contractions.
  have hkk' : g b.leptonBeam kPrime = √2 * b.leptonEnergy * u := by
    rw [leptonBeam_def, map_smul, LinearMap.smul_apply, smul_eq_mul, ← LightConeBasis.plus_apply]
  have hk'k : g kPrime b.leptonBeam = √2 * b.leptonEnergy * u := by rw [← hg.eq, hkk']
  have hpk' : g b.hadronBeam kPrime = √2 * b.hadronEnergy * w := by
    rw [hadronBeam_def, map_smul, LinearMap.smul_apply, smul_eq_mul, ← LightConeBasis.minus_apply]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hQ : (electronMethod g b.leptonBeam b.hadronBeam kPrime).Q2 =
      2 * √2 * b.leptonEnergy * u := by
    rw [electronMethod_Q2]
    simp only [map_sub, LinearMap.sub_apply, apply_leptonBeam_leptonBeam, hk', hkk', hk'k]
    ring
  have hpq : g b.hadronBeam (b.leptonBeam - kPrime) =
      √2 * b.hadronEnergy * (√2 * b.leptonEnergy - w) := by
    rw [map_sub, apply_hadronBeam_leptonBeam, hpk']
    linear_combination (-(b.leptonEnergy * b.hadronEnergy)) * h2
  have hpk : g b.hadronBeam b.leptonBeam = 2 * b.leptonEnergy * b.hadronEnergy :=
    b.apply_hadronBeam_leptonBeam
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
  · rw [doubleAngleMethod_y, ht, hc, electronMethod_y, hpq, hpk]
    field_simp
    linear_combination (-(b.leptonEnergy * (√2 * b.leptonEnergy - w))) * h2

/-! ### Initial-state radiation -/

section InitialState

variable {z : ℝ}

/-- After exactly collinear initial-state emission leaving the fraction `z` of the lepton
momentum, the double-angle method is exact for the beam configuration of the hard scattering,
whose lepton energy is `z E_e`: the radiated photon leaves the measured angles unchanged and acts
only through the energy of the lepton entering the hard scattering. Here the leptons are massless,
the measured angles are those of the collider frame, and the scattered lepton has `p_T² > 0`. -/
theorem doubleAngleMethod_eq_trueInvariants_of_collinear_initialState (hg : g.IsSymm)
    {e : RadiativeEvent V} (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hT : 0 < b.transverseMomentumSq e.kPrime) (hz : z ≠ 0) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) :
    ({ b with leptonEnergy := z * b.leptonEnergy } : BeamConfiguration g).doubleAngleMethod
        (b.hadronicAngle e.kPrime) (b.hadronicAngle e.pX) =
      (e.trueInvariants g .initialState).toReconstructedInvariants := by
  set b' : BeamConfiguration g := { b with leptonEnergy := z * b.leptonEnergy }
  have hk'' : b'.leptonBeam = e.leptonIn .initialState := by
    rw [RadiativeEvent.leptonIn_of_collinear_initialState hcol, hk, leptonBeam_def,
      leptonBeam_def, smul_smul]
    simp only [b']
    ring_nf
  have hp' : b'.hadronBeam = e.p := by rw [hp, hadronBeam_def, hadronBeam_def]
  have h := b'.doubleAngleMethod_hadronicAngle_eq_electronMethod hg (kPrime := e.kPrime)
    (pX := e.pX) (by
      rw [hk'', hp', add_comm, RadiativeEvent.p_add_leptonIn_initialState_eq_pX_add_kPrime,
        add_comm]) hk' hT (mul_ne_zero hz hEe) hEp
  -- The angles are measured in the frame, which `b'` shares with `b`.
  have hθ : b'.hadronicAngle e.kPrime = b.hadronicAngle e.kPrime := by
    rw [hadronicAngle_def, hadronicAngle_def, transverseMomentumSq_def, transverseMomentumSq_def]
  have hγ : b'.hadronicAngle e.pX = b.hadronicAngle e.pX := by
    rw [hadronicAngle_def, hadronicAngle_def, transverseMomentumSq_def, transverseMomentumSq_def]
  rw [hθ, hγ] at h
  rw [h, hk'', hp', RadiativeEvent.trueInvariants_toReconstructedInvariants_eq_xBj_Q2_yInel,
    ← electronMethod_eq_xBj_Q2_yInel, RadiativeEvent.hardKinematics_k,
    RadiativeEvent.hardKinematics_p, RadiativeEvent.hardKinematics_kPrime,
    RadiativeEvent.leptonOut_initialState]

/-- After exactly collinear initial-state emission leaving the fraction `z` of the lepton
momentum, the double-angle method with the nominal beam configuration returns `(x / z, Q² / z², y)`
in terms of the true invariants: it recovers the true inelasticity, while its Bjorken variable and
virtuality are those of a hard scattering at the nominal lepton energy `E_e` instead of `z E_e`.
The hypotheses are those of `doubleAngleMethod_eq_trueInvariants_of_collinear_initialState`. -/
theorem doubleAngleMethod_of_collinear_initialState (hg : g.IsSymm) {e : RadiativeEvent V}
    (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam) (hk' : g e.kPrime e.kPrime = 0)
    (hcol : e.photon = (1 - z) • e.k) (hT : 0 < b.transverseMomentumSq e.kPrime) (hz : z ≠ 0)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    b.doubleAngleMethod (b.hadronicAngle e.kPrime) (b.hadronicAngle e.pX) =
      ⟨(e.trueInvariants g .initialState).x / z, (e.trueInvariants g .initialState).Q2 / z ^ 2,
        (e.trueInvariants g .initialState).y⟩ := by
  have h := b.doubleAngleMethod_eq_trueInvariants_of_collinear_initialState hg hk hp hk' hcol hT
    hz hEe hEp
  rw [← TrueInvariants.toReconstructedInvariants_x, ← TrueInvariants.toReconstructedInvariants_Q2,
    ← TrueInvariants.toReconstructedInvariants_y, ← h]
  ext <;> simp only [doubleAngleMethod_x, doubleAngleMethod_Q2, doubleAngleMethod_y] <;>
    field_simp

/-- After exactly collinear initial-state emission leaving the fraction `z ≠ 1` of the lepton
momentum, the double-angle Bjorken variable at the nominal beam configuration differs from a
nonvanishing true one, under the hypotheses of `doubleAngleMethod_of_collinear_initialState`. -/
theorem doubleAngleMethod_x_ne_trueInvariants_x_of_collinear_initialState (hg : g.IsSymm)
    {e : RadiativeEvent V} (hk : e.k = b.leptonBeam) (hp : e.p = b.hadronBeam)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hT : 0 < b.transverseMomentumSq e.kPrime) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    (b.doubleAngleMethod (b.hadronicAngle e.kPrime) (b.hadronicAngle e.pX)).x ≠
      (e.trueInvariants g .initialState).x := by
  rw [b.doubleAngleMethod_of_collinear_initialState hg hk hp hk' hcol hT hz hEe hEp, Ne,
    div_eq_iff hz]
  intro h
  exact hz1 (mul_left_cancel₀ hx (by rw [mul_one]; exact h) |>.symm)

end InitialState

end BeamConfiguration

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
