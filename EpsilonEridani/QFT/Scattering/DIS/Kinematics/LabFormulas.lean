/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.AccessMethods
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.BeamConfiguration

/-!
# The reconstruction methods in the collider frame

The electron, hadronic, Sigma and mixed methods of `Kinematics.AccessMethods` are defined
covariantly, by contracting measured momenta with the target momentum `p` and the incoming lepton
momentum `k`. In practice they are quoted as expressions in the beam energies and in the energies,
longitudinal momenta and polar angles of the final state in the collider frame. This module proves
that the covariant definitions reduce to those expressions when `k` and `p` are the massless beams
`BeamConfiguration.leptonBeam` and `BeamConfiguration.hadronBeam` of a beam configuration `b`, with
the hadron beam along `+z`.

In the collider frame a momentum `v` has `E - p_z = √2 v⁻` and `E + p_z = √2 v⁺` in terms of its
light-cone components, and transverse momentum squared `transverseMomentumSq b.frame v`; a massless
momentum with `0 ≤ v⁺` and `0 ≤ v⁻`, of energy `E` and polar angle `θ` (`lightConeAngle`), has
`E (1 ∓ cos θ) = E ∓ p_z` (`energy_lightConeFrame_mul_one_sub_cos_lightConeAngle`). The angle forms
below assume these two inequalities for the scattered lepton. For a massless momentum in the
Minkowski metric they follow from `0 ≤ E`, since `2 v⁺ v⁻ = p_T² ≥ 0`; the bilinear form `g` is not
assumed to have that signature here. Since `v ↦ v⁻` is linear, `√2 p_X⁻` for a hadronic final state
`p_X = ∑_h p_h` is the sum `∑_h (E_h - p_{z,h})` over the hadrons.

## Main statements

* `BeamConfiguration.ofTransfer_y_leptonBeam_hadronBeam`: the inelasticity of any momentum
  transfer `q` is `y = (E_q - p_{z,q}) / (2 E_e)`; the electron and hadronic methods are of this
  form.
* `BeamConfiguration.electronMethod_Q2_leptonBeam`,
  `BeamConfiguration.electronMethod_y_leptonBeam_hadronBeam`: for any scattered lepton `k'`,
  `Q²_e = 2 E_e (E' + p'_z) - k'²`, whatever the target, and `y_e = 1 - (E' - p'_z) / (2 E_e)`.
* `BeamConfiguration.electronMethod_leptonBeam_hadronBeam_of_massless`: for a massless scattered
  lepton of energy `E'` and polar angle `θ`,
  `Q²_e = 2 E_e E' (1 + cos θ)`, `y_e = 1 - E' (1 - cos θ) / (2 E_e)` and
  `x_e = E_e E' (1 + cos θ) / (E_p (2 E_e - E' (1 - cos θ)))`.
* `BeamConfiguration.hadronicMethod_y_leptonBeam_hadronBeam` and
  `BeamConfiguration.hadronicMethod_y_leptonBeam_hadronBeam_sum`: the hadronic-method inelasticity
  is the Jacquet–Blondel expression `y_h = ∑_h (E_h - p_{z,h}) / (2 E_e)`, for any hadronic final
  state and `E_p ≠ 0`.
* `BeamConfiguration.hadronicMethod_Q2_leptonBeam_hadronBeam_of_add_eq`: without radiation and for
  a massless scattered lepton, wherever `y_h ≠ 1`, the hadronic-method virtuality `-(p_X - p)²` is
  the Jacquet–Blondel virtuality `p²_{T,h} / (1 - y_h)`.
* `BeamConfiguration.sigmaMethod_y_hadronBeam` and
  `BeamConfiguration.sigmaMethod_y_hadronBeam_of_massless`: the Sigma-method inelasticity is the
  expression `y_Σ = Σ / (Σ + E' (1 - cos θ))` of Bassler and Bernardi, with
  `Σ = ∑_h (E_h - p_{z,h})`. The Sigma method takes its virtuality from the electron method
  (`sigmaMethod_Q2`), whose collider-frame form is the one above.
* `BeamConfiguration.sigmaMethod_x_leptonBeam_hadronBeam` and
  `BeamConfiguration.sigmaMethod_x_leptonBeam_hadronBeam_of_massless`: for a massless scattered
  lepton the Sigma-method Bjorken variable is `x_Σ = E' (1 + cos θ) / (2 E_p y_Σ)`, in which the
  lepton beam energy does not appear.
* `BeamConfiguration.mixedMethod_x_leptonBeam_hadronBeam`: for any scattered lepton, the
  mixed-method Bjorken variable is `x_mix = (E_e (E' + p'_z) - k'² / 2) / (E_p Σ)`, with `Σ` as
  above.
* `BeamConfiguration.mixedMethod_x_leptonBeam_hadronBeam_of_massless`: for a massless scattered
  lepton with `0 ≤ k'⁺` and `0 ≤ k'⁻`, `x_mix = E_e E' (1 + cos θ) / (E_p Σ)`. The mixed method
  takes `Q²` from the electron method (`mixedMethod_Q2`) and `y` from the hadronic method
  (`mixedMethod_y`), whose collider-frame forms are the ones above; that of `y` needs `E_p ≠ 0`,
  which the forms of `x_mix` do not.

## References

* F. Jacquet and A. Blondel, in *Proceedings of the Study of an ep Facility for Europe*,
  ed. U. Amaldi, DESY 79/48 (1979) 391, for the hadronic method.
* J. Blümlein and M. Klein, in *Proceedings of the Snowmass Workshop "The Physics of the Next
  Decade"*, ed. R. Craven (1990) 549, for the mixed method.
* S. Bentvelsen, J. Engelen and P. Kooijman, *Reconstruction of (x, Q²) and extraction of
  structure functions in neutral current scattering at HERA*, Proceedings of the Workshop
  Physics at HERA, vol. 1 (1992) 23, for the electron and hadronic methods in the collider frame,
  and for the mixed method.
* U. Bassler and G. Bernardi, *On the kinematic reconstruction of deep inelastic scattering at
  HERA: the Σ method*, Nucl. Instrum. Meth. A **361** (1995) 197, arXiv:hep-ex/9412004, for the
  Sigma method.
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

/-- In the collider frame, the inelasticity of a momentum transfer `q` is
`y = (E_q - p_{z,q}) / (2 E_e)`, with `E_q - p_{z,q} = √2 q⁻`. The electron and hadronic methods
are both of this form. -/
theorem ofTransfer_y_leptonBeam_hadronBeam (hEp : b.hadronEnergy ≠ 0) (q : V) :
    (ReconstructedInvariants.ofTransfer g b.leptonBeam b.hadronBeam q).y =
      √2 * b.frame.minus q / (2 * b.leptonEnergy) := by
  rw [ReconstructedInvariants.ofTransfer_y, apply_hadronBeam, apply_hadronBeam_leptonBeam,
    ← mul_div_mul_right (√2 * b.frame.minus q) _ hEp]
  ring

/-! ### The electron method -/

/-- In the collider frame, the electron-method virtuality is `Q²_e = 2 E_e (E' + p'_z) - k'²`, with
`E' + p'_z = √2 k'⁺` for the scattered lepton `k'`; it does not depend on the target `p`. -/
theorem electronMethod_Q2_leptonBeam (hg : g.IsSymm) (p kPrime : V) :
    (electronMethod g b.leptonBeam p kPrime).Q2 =
      2 * b.leptonEnergy * (√2 * b.frame.plus kPrime) - g kPrime kPrime := by
  rw [electronMethod_Q2]
  simp only [map_sub, LinearMap.sub_apply, hg.eq kPrime, apply_leptonBeam, plus_leptonBeam_eq_zero]
  ring

/-- In the collider frame, the electron-method inelasticity is `y_e = 1 - (E' - p'_z) / (2 E_e)`,
with `E' - p'_z = √2 k'⁻` for the scattered lepton `k'`. -/
theorem electronMethod_y_leptonBeam_hadronBeam (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) (kPrime : V) :
    (electronMethod g b.leptonBeam b.hadronBeam kPrime).y =
      1 - √2 * b.frame.minus kPrime / (2 * b.leptonEnergy) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [electronMethod_eq_ofTransfer, b.ofTransfer_y_leptonBeam_hadronBeam hEp, map_sub,
    minus_leptonBeam]
  field_simp
  linear_combination b.leptonEnergy * h2

/-- The electron method in the collider frame, for a massless scattered lepton `k'` of energy `E'`
and polar angle `θ` from the hadron beam: `Q²_e = 2 E_e E' (1 + cos θ)`,
`y_e = 1 - E' (1 - cos θ) / (2 E_e)` and
`x_e = E_e E' (1 + cos θ) / (E_p (2 E_e - E' (1 - cos θ)))`.
The hypotheses `0 ≤ k'⁺` and `0 ≤ k'⁻` follow from nonnegative energy in the Minkowski metric. -/
theorem electronMethod_leptonBeam_hadronBeam_of_massless (hg : g.IsSymm) {kPrime : V}
    (hk' : g kPrime kPrime = 0) (hplus : 0 ≤ b.frame.plus kPrime)
    (hminus : 0 ≤ b.frame.minus kPrime) (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) :
    electronMethod g b.leptonBeam b.hadronBeam kPrime =
      ⟨b.leptonEnergy * (lightConeFrame b.frame).energy kPrime *
          (1 + Real.cos (lightConeAngle b.frame kPrime)) /
        (b.hadronEnergy * (2 * b.leptonEnergy - (lightConeFrame b.frame).energy kPrime *
          (1 - Real.cos (lightConeAngle b.frame kPrime)))),
        2 * b.leptonEnergy * (lightConeFrame b.frame).energy kPrime *
          (1 + Real.cos (lightConeAngle b.frame kPrime)),
        1 - (lightConeFrame b.frame).energy kPrime *
          (1 - Real.cos (lightConeAngle b.frame kPrime)) / (2 * b.leptonEnergy)⟩ := by
  have hsub := energy_lightConeFrame_mul_one_sub_cos_lightConeAngle b.frame hg hk' hplus hminus
  have hadd := energy_lightConeFrame_mul_one_add_cos_lightConeAngle b.frame hg hk' hplus hminus
  have hQ : (electronMethod g b.leptonBeam b.hadronBeam kPrime).Q2 =
      2 * b.leptonEnergy * (lightConeFrame b.frame).energy kPrime *
        (1 + Real.cos (lightConeAngle b.frame kPrime)) := by
    rw [b.electronMethod_Q2_leptonBeam hg, hk', sub_zero]
    linear_combination (-(2 * b.leptonEnergy)) * hadd
  have hy : (electronMethod g b.leptonBeam b.hadronBeam kPrime).y =
      1 - (lightConeFrame b.frame).energy kPrime *
        (1 - Real.cos (lightConeAngle b.frame kPrime)) / (2 * b.leptonEnergy) := by
    rw [b.electronMethod_y_leptonBeam_hadronBeam hEe hEp, hsub]
  have hpk : g b.hadronBeam b.leptonBeam ≠ 0 := by
    rw [apply_hadronBeam_leptonBeam]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hEe) hEp
  ext
  · rw [electronMethod_x_eq_Q2_div g _ _ _ hpk, hQ, hy, apply_hadronBeam_leptonBeam]
    field_simp
  · exact hQ
  · exact hy

/-! ### The hadronic method of Jacquet and Blondel -/

/-- The Jacquet–Blondel inelasticity: in the collider frame, the hadronic-method inelasticity is
`y_h = (E_h - p_{z,h}) / (2 E_e)`, with `E_h - p_{z,h} = √2 p_X⁻` for the hadronic final state
`p_X`. Neither momentum conservation nor any mass-shell condition on `p_X` is needed. -/
theorem hadronicMethod_y_leptonBeam_hadronBeam (hEp : b.hadronEnergy ≠ 0) (pX : V) :
    (hadronicMethod g b.leptonBeam b.hadronBeam pX).y =
      √2 * b.frame.minus pX / (2 * b.leptonEnergy) := by
  rw [hadronicMethod_eq_ofTransfer, b.ofTransfer_y_leptonBeam_hadronBeam hEp, map_sub,
    minus_hadronBeam_eq_zero, sub_zero]

/-- The Jacquet–Blondel inelasticity summed over the hadrons: for a hadronic final state
`p_X = ∑_h p_h`, `y_h = ∑_h (E_h - p_{z,h}) / (2 E_e)`. -/
theorem hadronicMethod_y_leptonBeam_hadronBeam_sum (hEp : b.hadronEnergy ≠ 0) {ι : Type*}
    (s : Finset ι) (hadrons : ι → V) :
    (hadronicMethod g b.leptonBeam b.hadronBeam (∑ h ∈ s, hadrons h)).y =
      (∑ h ∈ s, √2 * b.frame.minus (hadrons h)) / (2 * b.leptonEnergy) := by
  rw [b.hadronicMethod_y_leptonBeam_hadronBeam hEp, map_sum, Finset.mul_sum]

/-- The Jacquet–Blondel virtuality: without radiation, `k + p = k' + p_X` with a massless scattered
lepton `k'`, the hadronic-method virtuality `-(p_X - p)²` is `p²_{T,h} / (1 - y_h)`, built from the
transverse momentum and the inelasticity of the hadronic final state alone, wherever
`y_h ≠ 1`. -/
theorem hadronicMethod_Q2_leptonBeam_hadronBeam_of_add_eq (hg : g.IsSymm) {kPrime pX : V}
    (hcons : b.leptonBeam + b.hadronBeam = kPrime + pX) (hk' : g kPrime kPrime = 0)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0)
    (hy : (hadronicMethod g b.leptonBeam b.hadronBeam pX).y ≠ 1) :
    (hadronicMethod g b.leptonBeam b.hadronBeam pX).Q2 =
      transverseMomentumSq b.frame pX /
        (1 - (hadronicMethod g b.leptonBeam b.hadronBeam pX).y) := by
  -- Without radiation the hadronic transfer `p_X - p` is the leptonic one `k - k'`.
  have hq : hadronicMethod g b.leptonBeam b.hadronBeam pX =
      electronMethod g b.leptonBeam b.hadronBeam kPrime := by
    rw [hadronicMethod_eq_ofTransfer, electronMethod_eq_ofTransfer]
    congr 1
    rw [sub_eq_sub_iff_add_eq_add, hcons, add_comm]
  rw [hq] at hy ⊢
  have hy' : 1 - (electronMethod g b.leptonBeam b.hadronBeam kPrime).y =
      √2 * b.frame.minus kPrime / (2 * b.leptonEnergy) := by
    rw [b.electronMethod_y_leptonBeam_hadronBeam hEe hEp, sub_sub_cancel]
  have hw : b.frame.minus kPrime ≠ 0 := by
    intro h
    apply hy
    rw [b.electronMethod_y_leptonBeam_hadronBeam hEe hEp, h, mul_zero, zero_div, sub_zero]
  rw [hy', b.electronMethod_Q2_leptonBeam hg, hk', sub_zero,
    b.transverseMomentumSq_eq_of_leptonBeam_add_hadronBeam_eq hcons,
    transverseMomentumSq_of_massless _ hg.isRefl hk']
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  linear_combination b.frame.plus kPrime * h2

/-! ### The Sigma method of Bassler and Bernardi -/

/-- In the collider frame, the Sigma-method inelasticity is
`y_Σ = (E_h - p_{z,h}) / ((E_h - p_{z,h}) + (E' - p'_z))`, with `E_h - p_{z,h} = √2 p_X⁻` and
`E' - p'_z = √2 k'⁻`; it depends neither on the incoming lepton momentum nor on the lepton beam
energy. -/
theorem sigmaMethod_y_hadronBeam (hEp : b.hadronEnergy ≠ 0) (k kPrime pX : V) :
    (sigmaMethod g k b.hadronBeam kPrime pX).y =
      √2 * b.frame.minus pX / (√2 * b.frame.minus pX + √2 * b.frame.minus kPrime) := by
  simp only [sigmaMethod_y, apply_hadronBeam, map_sub, minus_hadronBeam_eq_zero]
  rw [← mul_div_mul_right (√2 * b.frame.minus pX) _ hEp]
  ring

/-- The Sigma-method inelasticity of Bassler and Bernardi in the collider frame, for a massless
scattered lepton `k'` of energy `E'` and polar angle `θ` from the hadron beam:
`y_Σ = Σ / (Σ + E' (1 - cos θ))`, with `Σ = E_h - p_{z,h} = √2 p_X⁻`. The hypotheses `0 ≤ k'⁺` and
`0 ≤ k'⁻` follow from nonnegative energy in the Minkowski metric. -/
theorem sigmaMethod_y_hadronBeam_of_massless (hg : g.IsSymm) (hEp : b.hadronEnergy ≠ 0)
    (k pX : V) {kPrime : V} (hk' : g kPrime kPrime = 0) (hplus : 0 ≤ b.frame.plus kPrime)
    (hminus : 0 ≤ b.frame.minus kPrime) :
    (sigmaMethod g k b.hadronBeam kPrime pX).y =
      √2 * b.frame.minus pX / (√2 * b.frame.minus pX + (lightConeFrame b.frame).energy kPrime *
        (1 - Real.cos (lightConeAngle b.frame kPrime))) := by
  rw [b.sigmaMethod_y_hadronBeam hEp,
    energy_lightConeFrame_mul_one_sub_cos_lightConeAngle b.frame hg hk' hplus hminus]

/-- In the collider frame, for a massless scattered lepton `k'`, the Sigma-method Bjorken variable
is `x_Σ = (E' + p'_z) / (2 E_p y_Σ)`, with `E' + p'_z = √2 k'⁺` and `y_Σ` the inelasticity of
`sigmaMethod_y_hadronBeam`. The lepton beam energy cancels between `Q²_e = 2 E_e (E' + p'_z)` and
`2 p·k = 4 E_e E_p`, so `x_Σ`, like `y_Σ`, does not depend on it. -/
theorem sigmaMethod_x_leptonBeam_hadronBeam (hg : g.IsSymm) (hEe : b.leptonEnergy ≠ 0)
    (hEp : b.hadronEnergy ≠ 0) (pX : V) {kPrime : V} (hk' : g kPrime kPrime = 0) :
    (sigmaMethod g b.leptonBeam b.hadronBeam kPrime pX).x =
      √2 * b.frame.plus kPrime / (2 * b.hadronEnergy *
        (√2 * b.frame.minus pX / (√2 * b.frame.minus pX + √2 * b.frame.minus kPrime))) := by
  rw [sigmaMethod_x_eq_Q2_div, sigmaMethod_Q2, b.electronMethod_Q2_leptonBeam hg, hk', sub_zero,
    b.sigmaMethod_y_hadronBeam hEp, apply_hadronBeam_leptonBeam,
    ← mul_div_mul_left (√2 * b.frame.plus kPrime) _ (mul_ne_zero two_ne_zero hEe)]
  ring

/-- The Sigma-method Bjorken variable in the collider frame, for a massless scattered lepton `k'`
of energy `E'` and polar angle `θ` from the hadron beam: `x_Σ = E' (1 + cos θ) / (2 E_p y_Σ)`, with
`y_Σ = Σ / (Σ + E' (1 - cos θ))` and `Σ = E_h - p_{z,h} = √2 p_X⁻`
(`sigmaMethod_y_hadronBeam_of_massless`). The lepton beam energy does not appear. The hypotheses
`0 ≤ k'⁺` and `0 ≤ k'⁻` follow from nonnegative energy in the Minkowski metric. -/
theorem sigmaMethod_x_leptonBeam_hadronBeam_of_massless (hg : g.IsSymm)
    (hEe : b.leptonEnergy ≠ 0) (hEp : b.hadronEnergy ≠ 0) (pX : V) {kPrime : V}
    (hk' : g kPrime kPrime = 0) (hplus : 0 ≤ b.frame.plus kPrime)
    (hminus : 0 ≤ b.frame.minus kPrime) :
    (sigmaMethod g b.leptonBeam b.hadronBeam kPrime pX).x =
      (lightConeFrame b.frame).energy kPrime * (1 + Real.cos (lightConeAngle b.frame kPrime)) /
        (2 * b.hadronEnergy * (√2 * b.frame.minus pX / (√2 * b.frame.minus pX +
          (lightConeFrame b.frame).energy kPrime *
            (1 - Real.cos (lightConeAngle b.frame kPrime))))) := by
  rw [b.sigmaMethod_x_leptonBeam_hadronBeam hg hEe hEp pX hk',
    energy_lightConeFrame_mul_one_sub_cos_lightConeAngle b.frame hg hk' hplus hminus,
    energy_lightConeFrame_mul_one_add_cos_lightConeAngle b.frame hg hk' hplus hminus]

/-! ### The mixed method -/

/-- In the collider frame, for any scattered lepton `k'`, the mixed-method Bjorken variable is
`x_mix = (E_e (E' + p'_z) - k'² / 2) / (E_p (E_h - p_{z,h}))`, with `E' + p'_z = √2 k'⁺` and
`E_h - p_{z,h} = √2 p_X⁻`. Neither beam energy need be nonzero, since the definition
`x_mix = Q²_e / (2 p·(p_X - p))` does not involve `p·k`. -/
theorem mixedMethod_x_leptonBeam_hadronBeam (hg : g.IsSymm) (kPrime pX : V) :
    (mixedMethod g b.leptonBeam b.hadronBeam kPrime pX).x =
      (b.leptonEnergy * (√2 * b.frame.plus kPrime) - g kPrime kPrime / 2) /
        (b.hadronEnergy * (√2 * b.frame.minus pX)) := by
  simp only [mixedMethod_x, b.electronMethod_Q2_leptonBeam hg, apply_hadronBeam, map_sub,
    minus_hadronBeam_eq_zero]
  ring

/-- The mixed-method Bjorken variable in the collider frame, for a massless scattered lepton `k'`
of energy `E'` and polar angle `θ` from the hadron beam: `x_mix = E_e E' (1 + cos θ) / (E_p Σ)`,
with `Σ = E_h - p_{z,h} = √2 p_X⁻`. The hypotheses `0 ≤ k'⁺` and `0 ≤ k'⁻` follow from nonnegative
energy in the Minkowski metric. -/
theorem mixedMethod_x_leptonBeam_hadronBeam_of_massless (hg : g.IsSymm) (pX : V) {kPrime : V}
    (hk' : g kPrime kPrime = 0) (hplus : 0 ≤ b.frame.plus kPrime)
    (hminus : 0 ≤ b.frame.minus kPrime) :
    (mixedMethod g b.leptonBeam b.hadronBeam kPrime pX).x =
      b.leptonEnergy * ((lightConeFrame b.frame).energy kPrime *
          (1 + Real.cos (lightConeAngle b.frame kPrime))) /
        (b.hadronEnergy * (√2 * b.frame.minus pX)) := by
  rw [b.mixedMethod_x_leptonBeam_hadronBeam hg, hk', zero_div, sub_zero,
    energy_lightConeFrame_mul_one_add_cos_lightConeAngle b.frame hg hk' hplus hminus]

end BeamConfiguration

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
