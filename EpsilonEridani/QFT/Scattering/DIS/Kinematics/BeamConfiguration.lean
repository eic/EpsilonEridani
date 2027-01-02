/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import EpsilonEridani.QFT.Jets.Frame.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The collider frame of a lepton–hadron collider

Reconstruction methods that use angles or beam energies, rather than measured momenta alone, refer
to a frame. This module carries that frame as data: a light-cone basis `(n₊, n₋)` of the collider
frame, `n₊` along the hadron beam, and, in a `BeamConfiguration`, the two beam energies.

Relative to a light-cone basis a momentum `v` has `E - p_z = √2 v⁻` and `E + p_z = √2 v⁺`, and
transverse momentum squared `p_T² = -v_T · v_T`. The energy `E = (v⁺ + v⁻) / √2` is that of the
frame `lightConeFrame` with frame vector `n₊ + n₋`. The massless beams are `p = √2 E_p n₊` and
`k = √2 E_e n₋`, of energies `E_p` and `E_e` in that frame
(`BeamConfiguration.energy_lightConeFrame_hadronBeam`), so that `2 p·k = 4 E_e E_p`.

The light-cone angle `γ` of a momentum is defined by `tan (γ / 2) = (E - p_z) / p_T`: it is the
polar angle, from the `n₊` direction, of the massless momentum with the same `E - p_z` and `p_T`.
Evaluated on the hadronic final state it is the inclusive hadronic angle of Bentvelsen, Engelen
and Kooijman. It is unchanged by adding a multiple of `n₊`, so the unmeasured beam remnant does
not affect it, and for a light-like momentum with nonnegative light-cone components, not both
zero (that is, of positive energy), it is the polar angle itself, the opening angle with `n₊` in
`lightConeFrame` (`cos_lightConeAngle_eq_cosAngle_nPlus`).

## Main definitions

* `transverseMomentumSq L v`: the squared transverse momentum `p_T²` relative to `L`.
* `lightConeAngle L v`: the light-cone angle `γ` of a momentum relative to `L`.
* `lightConeFrame L`: the frame of a light-cone basis, with frame vector `n₊ + n₋`.
* `BeamConfiguration g`: the collider frame of a lepton–hadron collider and its beam energies.
* `BeamConfiguration.leptonBeam`, `BeamConfiguration.hadronBeam`: the massless beam momenta.
* `logDerivTanHalfLightConeAngle L v`: the logarithmic derivative of `tan (γ / 2)` at `v`, as a
  linear function of the direction.

## Main statements

* `cos_lightConeAngle`: `cos γ = (p_T² - (E - p_z)²) / (p_T² + (E - p_z)²)`, the defining formula
  of Bentvelsen, Engelen and Kooijman.
* `cos_lightConeAngle_eq_cosAngle_nPlus`: for a light-like momentum with nonnegative light-cone
  components, `cos γ` is the cosine of its opening angle with `n₊` in `lightConeFrame`.
* `energy_lightConeFrame_mul_one_sub_cos_lightConeAngle`,
  `energy_lightConeFrame_mul_one_add_cos_lightConeAngle`: for such a momentum of energy `E` and
  polar angle `θ`, `E (1 - cos θ) = √2 v⁻ = E - p_z` and `E (1 + cos θ) = √2 v⁺ = E + p_z`.
* `BeamConfiguration.transverseMomentumSq_eq_of_leptonBeam_add_hadronBeam_eq`: transverse balance,
  the final state `k + p - k'` has the transverse momentum of `k'`.
* `hasDerivAt_tan_lightConeAngle_div_two_add_smul` and
  `hasDerivAt_tan_lightConeAngle_div_two_add_smul'`: the first-order variation of the half-angle
  tangent `tan (γ / 2)` of the light-cone angle along a line, the second written with its
  logarithmic derivative `logDerivTanHalfLightConeAngle`, which
  `logDeriv_tan_lightConeAngle_div_two_add_smul` identifies with Mathlib's `logDeriv`.

## References

* S. Bentvelsen, J. Engelen and P. Kooijman, *Reconstruction of (x, Q²) and extraction of
  structure functions in neutral current scattering at HERA*, Proceedings of the Workshop
  Physics at HERA, vol. 1 (1992) 23, for the hadronic angle `γ`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

open LinearMap.BilinForm (LightConeBasis)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

/-! ### Transverse momentum -/

section LightCone

variable (L : LightConeBasis g)

/-- The squared transverse momentum `p_T² = -v_T · v_T` of a momentum `v` relative to the
light-cone basis `L`, for the mostly-minus metric. -/
def transverseMomentumSq (v : V) : ℝ :=
  -g (L.transverseProj v) (L.transverseProj v)

theorem transverseMomentumSq_def (v : V) :
    transverseMomentumSq L v = -g (L.transverseProj v) (L.transverseProj v) := (rfl)

/-- For a reflexive form, `p_T² = (E + p_z)(E - p_z) - v² = 2 v⁺ v⁻ - v²`. -/
theorem transverseMomentumSq_eq (hg : g.IsRefl) (v : V) :
    transverseMomentumSq L v = 2 * L.plus v * L.minus v - g v v := by
  rw [transverseMomentumSq_def, L.bilinForm_eq_plus_mul_minus_add hg v v]
  ring

/-- For a reflexive form, a light-like momentum has `p_T² = 2 v⁺ v⁻`. -/
theorem transverseMomentumSq_of_massless (hg : g.IsRefl) {v : V} (hv : g v v = 0) :
    transverseMomentumSq L v = 2 * L.plus v * L.minus v := by
  rw [transverseMomentumSq_eq L hg, hv, sub_zero]

/-- Adding a multiple of `n₊` does not change the transverse momentum. -/
@[simp] theorem transverseMomentumSq_add_smul_nPlus (v : V) (c : ℝ) :
    transverseMomentumSq L (v + c • L.nPlus) = transverseMomentumSq L v := by
  simp [transverseMomentumSq_def, LightConeBasis.transverseProj_nPlus_eq_zero]

/-- Adding a multiple of `n₋` does not change the transverse momentum. -/
@[simp] theorem transverseMomentumSq_add_smul_nMinus (v : V) (c : ℝ) :
    transverseMomentumSq L (v + c • L.nMinus) = transverseMomentumSq L v := by
  simp [transverseMomentumSq_def, LightConeBasis.transverseProj_nMinus_eq_zero]

/-! ### The light-cone angle -/

/-- The light-cone angle `γ` of a momentum `v` relative to `L`: `tan (γ / 2) = (E - p_z) / p_T`
(`tan_lightConeAngle_div_two`), that is `cos γ = (p_T² - (E - p_z)²) / (p_T² + (E - p_z)²)` for
`p_T² ≥ 0` with `p_T` and `E - p_z` not both zero (`cos_lightConeAngle`), with `γ ∈ [0, π]` for
`E - p_z ≥ 0` (`lightConeAngle_mem_Icc`). It is twice the argument of `p_T + i (E - p_z)`, and is
the polar angle, from the `n₊` direction, of the massless momentum with the same `E - p_z` and
`p_T`; for a light-like momentum with nonnegative light-cone components, not both zero, it is its
own polar angle (`cos_lightConeAngle_of_massless`). Evaluated on the hadronic final state it is the
inclusive hadronic angle `γ_h` of Bentvelsen, Engelen and Kooijman.

The argument fixes the boundary values: `p_T = 0` gives `γ = π` for `E - p_z > 0` and `γ = 0` for
`E - p_z = 0` (`lightConeAngle_eq_zero_of_minus_eq_zero`). Since `√` vanishes on negative reals,
for `p_T² < 0` (possible here, as `g` carries no signature hypothesis) the value `γ ∈ {-π, 0, π}`
is a junk value, to which the characterisation by `cos γ` does not apply. -/
def lightConeAngle (v : V) : ℝ :=
  2 * Complex.arg ⟨√(transverseMomentumSq L v), √2 * L.minus v⟩

theorem lightConeAngle_def (v : V) :
    lightConeAngle L v = 2 * Complex.arg ⟨√(transverseMomentumSq L v), √2 * L.minus v⟩ :=
  (rfl)

/-- The half-angle tangent of the light-cone angle is `(E - p_z) / p_T`. -/
theorem tan_lightConeAngle_div_two (v : V) :
    Real.tan (lightConeAngle L v / 2) = √2 * L.minus v / √(transverseMomentumSq L v) := by
  rw [lightConeAngle_def, mul_div_cancel_left₀ _ two_ne_zero, Complex.tan_arg]

/-- The half-angle tangent of the light-cone angle is nonzero for `E - p_z ≠ 0` and `p_T² > 0`. -/
theorem tan_lightConeAngle_div_two_ne_zero {v : V} (hm : L.minus v ≠ 0)
    (hT : 0 < transverseMomentumSq L v) : Real.tan (lightConeAngle L v / 2) ≠ 0 := by
  rw [tan_lightConeAngle_div_two]
  exact div_ne_zero (mul_ne_zero (by positivity) hm) (Real.sqrt_pos.2 hT).ne'

/-- The half-angle tangent of the light-cone angle is positive for `E - p_z > 0` and
`p_T² > 0`. -/
theorem tan_lightConeAngle_div_two_pos {v : V} (hm : 0 < L.minus v)
    (hT : 0 < transverseMomentumSq L v) : 0 < Real.tan (lightConeAngle L v / 2) := by
  rw [tan_lightConeAngle_div_two]
  exact div_pos (mul_pos (by positivity) hm) (Real.sqrt_pos.2 hT)

/-- The light-cone angle is unchanged by adding a multiple of `n₊`, which carries neither
transverse momentum nor `E - p_z`: the beam remnant, lost along `n₊`, does not affect it. -/
@[simp] theorem lightConeAngle_add_smul_nPlus (v : V) (c : ℝ) :
    lightConeAngle L (v + c • L.nPlus) = lightConeAngle L v := by
  simp [lightConeAngle_def]

/-- A momentum with `E - p_z = 0` has light-cone angle `0`. -/
theorem lightConeAngle_eq_zero_of_minus_eq_zero {v : V} (h : L.minus v = 0) :
    lightConeAngle L v = 0 := by
  have h0 : (⟨√(transverseMomentumSq L v), 0⟩ : ℂ) = (√(transverseMomentumSq L v) : ℝ) :=
    Complex.ext (by simp) (by simp)
  rw [lightConeAngle_def, h, mul_zero, h0, Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _),
    mul_zero]

/-- The light-cone angle of a momentum with `E - p_z ≥ 0` lies in `[0, π]`. -/
theorem lightConeAngle_mem_Icc {v : V} (hv : 0 ≤ L.minus v) :
    lightConeAngle L v ∈ Set.Icc 0 Real.pi := by
  rw [lightConeAngle_def]
  have h0 : 0 ≤ Complex.arg ⟨√(transverseMomentumSq L v), √2 * L.minus v⟩ :=
    Complex.arg_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg 2) hv)
  have h1 : Complex.arg ⟨√(transverseMomentumSq L v), √2 * L.minus v⟩ ≤ Real.pi / 2 :=
    Complex.arg_le_pi_div_two_iff.2 (Or.inl (Real.sqrt_nonneg _))
  constructor <;> linarith

/-- The light-cone angle in the form of Bentvelsen, Engelen and Kooijman:
`cos γ = (p_T² - (E - p_z)²) / (p_T² + (E - p_z)²)`, with `(E - p_z)² = 2 (v⁻)²`, for a momentum
with `p_T² ≥ 0` that does not vanish in both `p_T` and `E - p_z`. -/
theorem cos_lightConeAngle {v : V} (hT : 0 ≤ transverseMomentumSq L v)
    (hv : transverseMomentumSq L v ≠ 0 ∨ L.minus v ≠ 0) :
    Real.cos (lightConeAngle L v) =
      (transverseMomentumSq L v - 2 * L.minus v ^ 2) /
        (transverseMomentumSq L v + 2 * L.minus v ^ 2) := by
  set T := transverseMomentumSq L v
  set m := L.minus v
  set w : ℂ := ⟨√T, √2 * m⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hT2 : √T ^ 2 = T := Real.sq_sqrt hT
  have hD : T + 2 * m ^ 2 ≠ 0 := by
    rcases hv with h | h
    · positivity
    · positivity
  have hw : w ≠ 0 := by
    intro h
    rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im] at h
    obtain ⟨hre, him⟩ := h
    simp only [w] at hre him
    apply hD
    have hm : m = 0 := (mul_eq_zero.1 him).resolve_left (by positivity)
    rw [← hT2, hre, hm]
    ring
  have hn : ‖w‖ ^ 2 = T + 2 * m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w]
    linear_combination hT2 + m ^ 2 * h2
  rw [lightConeAngle_def, Real.cos_two_mul, Complex.cos_arg hw, div_pow, hn]
  simp only [w]
  rw [hT2]
  field_simp
  ring

/-- For a light-like momentum with nonnegative light-cone components, not both zero, the
light-cone angle is the polar angle from the `n₊` direction:
`cos γ = (v⁺ - v⁻) / (v⁺ + v⁻) = p_z / E`. -/
theorem cos_lightConeAngle_of_massless (hg : g.IsRefl) {v : V} (hv : g v v = 0)
    (hplus : 0 ≤ L.plus v) (hminus : 0 ≤ L.minus v) (hpos : 0 < L.plus v + L.minus v) :
    Real.cos (lightConeAngle L v) = (L.plus v - L.minus v) / (L.plus v + L.minus v) := by
  have hT := transverseMomentumSq_of_massless L hg hv
  rcases hminus.eq_or_lt with h | h
  · rw [lightConeAngle_eq_zero_of_minus_eq_zero L h.symm, Real.cos_zero, ← h, sub_zero, add_zero,
      div_self (by rw [← h, add_zero] at hpos; exact hpos.ne')]
  · rw [cos_lightConeAngle L (by rw [hT]; positivity) (Or.inr h.ne'), hT]
    have : L.plus v + L.minus v ≠ 0 := hpos.ne'
    field_simp

/-! ### The frame of a light-cone basis -/

/-- The frame of the light-cone basis `L`, with frame vector `n₊ + n₋` of norm `g n n = 2`, in
which `v` has energy `E = (v⁺ + v⁻) / √2` (`energy_lightConeFrame`). -/
def lightConeFrame : Jets.Frame g where
  n := L.nPlus + L.nMinus
  timelike := by simp

@[simp] theorem lightConeFrame_n : (lightConeFrame L).n = L.nPlus + L.nMinus := (rfl)

/-- The energy in the frame of a light-cone basis, `E = (v⁺ + v⁻) / √2`. -/
theorem energy_lightConeFrame (hg : g.IsSymm) (v : V) :
    (lightConeFrame L).energy v = (L.plus v + L.minus v) / √2 := by
  rw [Jets.Frame.energy_apply, lightConeFrame_n]
  simp only [map_add, LinearMap.add_apply, LightConeBasis.nPlus_nPlus_eq_zero,
    LightConeBasis.nPlus_nMinus_eq_one, LightConeBasis.nMinus_nPlus_eq_one,
    LightConeBasis.nMinus_nMinus_eq_zero]
  rw [hg.eq v L.nPlus, hg.eq v L.nMinus, ← LightConeBasis.plus_apply, ← LightConeBasis.minus_apply]
  norm_num
  ring

/-- For a light-like momentum of positive energy, the cosine of its opening angle with `n₊` in the
frame of a light-cone basis is `(v⁺ - v⁻) / (v⁺ + v⁻)`. -/
theorem cosAngle_lightConeFrame_nPlus_of_massless (hg : g.IsSymm) {v : V} (hv : g v v = 0)
    (hpos : 0 < L.plus v + L.minus v) :
    (lightConeFrame L).cosAngle v L.nPlus = (L.plus v - L.minus v) / (L.plus v + L.minus v) := by
  set F := lightConeFrame L
  have hv' : 0 < F.energy v := by rw [energy_lightConeFrame L hg]; positivity
  have hn : F.energy L.nPlus = 1 / √2 := by simp [F, energy_lightConeFrame L hg]
  have h := F.one_sub_cosAngle_of_massless hg hv L.nPlus_nPlus_eq_zero (by rw [hn]; positivity)
  rw [hn, energy_lightConeFrame L hg, hg.eq v L.nPlus, ← LightConeBasis.minus_apply] at h
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp at h ⊢
  linear_combination -h - L.minus v * h22

/-- For a light-like momentum with nonnegative light-cone components, not both zero, the
light-cone angle is the polar angle: its cosine is that of the opening angle with `n₊` in the
frame of the light-cone basis. -/
theorem cos_lightConeAngle_eq_cosAngle_nPlus (hg : g.IsSymm) {v : V} (hv : g v v = 0)
    (hplus : 0 ≤ L.plus v) (hminus : 0 ≤ L.minus v) (hpos : 0 < L.plus v + L.minus v) :
    Real.cos (lightConeAngle L v) = (lightConeFrame L).cosAngle v L.nPlus := by
  rw [cos_lightConeAngle_of_massless L hg.isRefl hv hplus hminus hpos,
    cosAngle_lightConeFrame_nPlus_of_massless L hg hv hpos]

/-- For a light-like momentum with nonnegative light-cone components, of energy `E` and polar angle
`θ` in the frame of the light-cone basis, `E cos θ = (v⁺ - v⁻) / √2`, which is `p_z`. -/
theorem energy_lightConeFrame_mul_cos_lightConeAngle (hg : g.IsSymm) {v : V} (hv : g v v = 0)
    (hplus : 0 ≤ L.plus v) (hminus : 0 ≤ L.minus v) :
    (lightConeFrame L).energy v * Real.cos (lightConeAngle L v) =
      (L.plus v - L.minus v) / √2 := by
  rw [energy_lightConeFrame L hg]
  rcases (add_nonneg hplus hminus).eq_or_lt with h0 | hpos
  · have hp : L.plus v = 0 := by linarith
    have hm : L.minus v = 0 := by linarith
    simp [hp, hm]
  rw [cos_lightConeAngle_of_massless L hg.isRefl hv hplus hminus hpos]
  field_simp

/-- For a light-like momentum with nonnegative light-cone components, of energy `E` and polar angle
`θ` in the frame of the light-cone basis, `E (1 - cos θ) = √2 v⁻`, which is `E - p_z`. -/
theorem energy_lightConeFrame_mul_one_sub_cos_lightConeAngle (hg : g.IsSymm) {v : V}
    (hv : g v v = 0) (hplus : 0 ≤ L.plus v) (hminus : 0 ≤ L.minus v) :
    (lightConeFrame L).energy v * (1 - Real.cos (lightConeAngle L v)) = √2 * L.minus v := by
  rw [mul_one_sub, energy_lightConeFrame_mul_cos_lightConeAngle L hg hv hplus hminus,
    energy_lightConeFrame L hg]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  linear_combination (-L.minus v) * h2

/-- For a light-like momentum with nonnegative light-cone components, of energy `E` and polar angle
`θ` in the frame of the light-cone basis, `E (1 + cos θ) = √2 v⁺`, which is `E + p_z`. -/
theorem energy_lightConeFrame_mul_one_add_cos_lightConeAngle (hg : g.IsSymm) {v : V}
    (hv : g v v = 0) (hplus : 0 ≤ L.plus v) (hminus : 0 ≤ L.minus v) :
    (lightConeFrame L).energy v * (1 + Real.cos (lightConeAngle L v)) = √2 * L.plus v := by
  rw [mul_one_add, energy_lightConeFrame_mul_cos_lightConeAngle L hg hv hplus hminus,
    energy_lightConeFrame L hg]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  linear_combination (-L.plus v) * h2

/-! ### The light-cone angle along lines -/

section LightConeAngle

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

/-- A variation along `n₊` changes neither `v⁻` nor `v_T`, so it does not move the half-angle
tangent: its logarithmic derivative vanishes. -/
@[simp] theorem logDerivTanHalfLightConeAngle_nPlus_eq_zero (v : V) :
    logDerivTanHalfLightConeAngle L v L.nPlus = 0 := by
  simp [logDerivTanHalfLightConeAngle_apply, LightConeBasis.minus_nPlus_eq_zero,
    LightConeBasis.transverseProj_nPlus_eq_zero]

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
theorem hasDerivAt_tan_lightConeAngle_div_two_add_smul' (hm : L.minus v ≠ 0)
    (hT : 0 < transverseMomentumSq L v) :
    HasDerivAt (fun t : ℝ => Real.tan (lightConeAngle L (v + t • dv) / 2))
      (Real.tan (lightConeAngle L v / 2) * logDerivTanHalfLightConeAngle L v dv) 0 := by
  refine (hasDerivAt_tan_lightConeAngle_div_two_add_smul dv hT).congr_deriv ?_
  rw [tan_lightConeAngle_div_two, logDerivTanHalfLightConeAngle_apply]
  have h2 : √(transverseMomentumSq L v) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  field_simp

end LightConeAngle

end LightCone

/-! ### The beam configuration -/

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

variable (b : BeamConfiguration g)

/-- The beam configuration with the same frame and hadron beam and the lepton energy replaced by
`E`, such as the configuration of the hard scattering after initial-state radiation. -/
def withLeptonEnergy (E : ℝ) : BeamConfiguration g :=
  { b with leptonEnergy := E }

@[simp] theorem withLeptonEnergy_frame (E : ℝ) : (b.withLeptonEnergy E).frame = b.frame := (rfl)

@[simp] theorem withLeptonEnergy_leptonEnergy (E : ℝ) :
    (b.withLeptonEnergy E).leptonEnergy = E := (rfl)

@[simp] theorem withLeptonEnergy_hadronEnergy (E : ℝ) :
    (b.withLeptonEnergy E).hadronEnergy = b.hadronEnergy := (rfl)

/-! ### The beams -/

/-- The massless lepton beam `k = √2 E_e n₋`, of energy `E_e` along `-z`. -/
def leptonBeam : V := (√2 * b.leptonEnergy) • b.frame.nMinus

/-- The massless hadron beam `p = √2 E_p n₊`, of energy `E_p` along `+z`. -/
def hadronBeam : V := (√2 * b.hadronEnergy) • b.frame.nPlus

theorem leptonBeam_def : b.leptonBeam = (√2 * b.leptonEnergy) • b.frame.nMinus := (rfl)

theorem hadronBeam_def : b.hadronBeam = (√2 * b.hadronEnergy) • b.frame.nPlus := (rfl)

@[simp] theorem leptonBeam_withLeptonEnergy (E : ℝ) :
    (b.withLeptonEnergy E).leptonBeam = (√2 * E) • b.frame.nMinus := (rfl)

/-- Rescaling the lepton energy by `z` rescales the lepton beam by `z`. -/
theorem leptonBeam_withLeptonEnergy_mul (z : ℝ) :
    (b.withLeptonEnergy (z * b.leptonEnergy)).leptonBeam = z • b.leptonBeam := by
  rw [leptonBeam_withLeptonEnergy, leptonBeam_def, smul_smul]
  ring_nf

@[simp] theorem hadronBeam_withLeptonEnergy (E : ℝ) :
    (b.withLeptonEnergy E).hadronBeam = b.hadronBeam := (rfl)

@[simp] theorem plus_leptonBeam_eq_zero : b.frame.plus b.leptonBeam = 0 := by
  simp [leptonBeam_def]

@[simp] theorem minus_leptonBeam : b.frame.minus b.leptonBeam = √2 * b.leptonEnergy := by
  simp [leptonBeam_def]

@[simp] theorem plus_hadronBeam : b.frame.plus b.hadronBeam = √2 * b.hadronEnergy := by
  simp [hadronBeam_def]

@[simp] theorem minus_hadronBeam_eq_zero : b.frame.minus b.hadronBeam = 0 := by
  simp [hadronBeam_def]

@[simp] theorem transverseProj_leptonBeam_eq_zero : b.frame.transverseProj b.leptonBeam = 0 := by
  simp [leptonBeam_def, LightConeBasis.transverseProj_nMinus_eq_zero]

@[simp] theorem transverseProj_hadronBeam_eq_zero : b.frame.transverseProj b.hadronBeam = 0 := by
  simp [hadronBeam_def, LightConeBasis.transverseProj_nPlus_eq_zero]

/-- The lepton beam is massless. -/
@[simp] theorem apply_leptonBeam_leptonBeam_eq_zero : g b.leptonBeam b.leptonBeam = 0 := by
  simp [leptonBeam_def]

/-- The hadron beam is massless. -/
@[simp] theorem apply_hadronBeam_hadronBeam_eq_zero : g b.hadronBeam b.hadronBeam = 0 := by
  simp [hadronBeam_def]

/-- Contracting with the lepton beam picks out the plus component, `k·v = √2 E_e v⁺`. -/
theorem apply_leptonBeam (v : V) : g b.leptonBeam v = √2 * b.leptonEnergy * b.frame.plus v := by
  rw [leptonBeam_def, map_smul, LinearMap.smul_apply, smul_eq_mul, ← LightConeBasis.plus_apply]

/-- Contracting with the hadron beam picks out the minus component, `p·v = √2 E_p v⁻`. -/
theorem apply_hadronBeam (v : V) : g b.hadronBeam v = √2 * b.hadronEnergy * b.frame.minus v := by
  rw [hadronBeam_def, map_smul, LinearMap.smul_apply, smul_eq_mul, ← LightConeBasis.minus_apply]

/-- In the collider frame `2 p·k = 4 E_e E_p`, the squared centre-of-mass energy of massless
beams. -/
@[simp] theorem apply_hadronBeam_leptonBeam :
    g b.hadronBeam b.leptonBeam = 2 * b.leptonEnergy * b.hadronEnergy := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [apply_hadronBeam, minus_leptonBeam]
  linear_combination b.leptonEnergy * b.hadronEnergy * h

/-- The lepton beam has energy `E_e` in the collider frame. -/
@[simp] theorem energy_lightConeFrame_leptonBeam (hg : g.IsSymm) :
    (lightConeFrame b.frame).energy b.leptonBeam = b.leptonEnergy := by
  rw [energy_lightConeFrame _ hg, plus_leptonBeam_eq_zero, minus_leptonBeam, zero_add,
    mul_div_cancel_left₀ _ (by positivity)]

/-- The hadron beam has energy `E_p` in the collider frame. -/
@[simp] theorem energy_lightConeFrame_hadronBeam (hg : g.IsSymm) :
    (lightConeFrame b.frame).energy b.hadronBeam = b.hadronEnergy := by
  rw [energy_lightConeFrame _ hg, plus_hadronBeam, minus_hadronBeam_eq_zero, add_zero,
    mul_div_cancel_left₀ _ (by positivity)]

/-! ### Transverse momentum and the light-cone angle of the beams -/

@[simp] theorem transverseMomentumSq_leptonBeam_eq_zero :
    transverseMomentumSq b.frame b.leptonBeam = 0 := by
  simp [transverseMomentumSq_def]

@[simp] theorem transverseMomentumSq_hadronBeam_eq_zero :
    transverseMomentumSq b.frame b.hadronBeam = 0 := by
  simp [transverseMomentumSq_def]

/-- Adding a multiple of the hadron beam does not change the transverse momentum. -/
@[simp] theorem transverseMomentumSq_add_smul_hadronBeam (v : V) (c : ℝ) :
    transverseMomentumSq b.frame (v + c • b.hadronBeam) = transverseMomentumSq b.frame v := by
  rw [hadronBeam_def, smul_smul, transverseMomentumSq_add_smul_nPlus]

/-- Transverse balance: if the beams `k + p` go over into `k' + p_X`, then `p_X` has the transverse
momentum of `k'`. -/
theorem transverseMomentumSq_eq_of_leptonBeam_add_hadronBeam_eq {kPrime pX : V}
    (h : b.leptonBeam + b.hadronBeam = kPrime + pX) :
    transverseMomentumSq b.frame pX = transverseMomentumSq b.frame kPrime := by
  have hpX : pX = b.leptonBeam + b.hadronBeam - kPrime := by rw [h]; abel
  simp [hpX, transverseMomentumSq_def]

/-- The light-cone angle is unchanged by adding a multiple of the hadron beam: the beam remnant
does not affect the hadronic angle. -/
@[simp] theorem lightConeAngle_add_smul_hadronBeam (v : V) (c : ℝ) :
    lightConeAngle b.frame (v + c • b.hadronBeam) = lightConeAngle b.frame v := by
  rw [hadronBeam_def, smul_smul, lightConeAngle_add_smul_nPlus]

/-- A variation along the hadron beam does not move the half-angle tangent of the light-cone
angle: its logarithmic derivative vanishes. -/
@[simp] theorem logDerivTanHalfLightConeAngle_hadronBeam_eq_zero (v : V) :
    logDerivTanHalfLightConeAngle b.frame v b.hadronBeam = 0 := by
  simp [hadronBeam_def]

/-- The hadron beam points along `+z`, at angle `0`. -/
@[simp] theorem lightConeAngle_hadronBeam_eq_zero : lightConeAngle b.frame b.hadronBeam = 0 :=
  lightConeAngle_eq_zero_of_minus_eq_zero _ b.minus_hadronBeam_eq_zero

/-- A lepton beam of positive energy points along `-z`, at angle `π`. -/
theorem lightConeAngle_leptonBeam_eq_pi (h : 0 < b.leptonEnergy) :
    lightConeAngle b.frame b.leptonBeam = Real.pi := by
  rw [lightConeAngle_def, transverseMomentumSq_leptonBeam_eq_zero, minus_leptonBeam,
    Real.sqrt_zero, Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by positivity⟩]
  ring

end BeamConfiguration

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
