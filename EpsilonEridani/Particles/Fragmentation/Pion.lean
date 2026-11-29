/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Fragmentation.Symmetries
public import EpsilonEridani.Particles.Meson.Pion

/-!
# The favoured and unfavoured fragmentation into the pion triplet

The pion triplet `Meson.Pion`, with its valence content `Meson.Pion.valence`, is worked out as an
instance of the favoured and unfavoured combinations and of the charge-conjugation and isospin
relations of `EpsilonEridani.Particles.Fragmentation.Symmetries`. Each combination of a charged
pion is a single fragmentation function, and the two relations together give the familiar
`D_u^{π⁺} = D_{dbar}^{π⁺}` and `D_d^{π⁺} = D_{ubar}^{π⁺}`, derived rather than assumed. The
neutral pion has no net valence flavour, so its two combinations are not separated.

## Main statements

* `Fragmentation.favored_pion_plus_down_eq_favored_pion_plus_up`: `D_u^{π⁺} = D_{dbar}^{π⁺}`.
* `Fragmentation.unfavored_pion_plus_down_eq_unfavored_pion_plus_up`: `D_d^{π⁺} = D_{ubar}^{π⁺}`.
* `Fragmentation.exists_chargeConjRelation_and_flavorSymmetryRelation_favored_ne_unfavored`: the two
  relations of the pion triplet do not identify the favoured with the unfavoured combination.

## References

* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016) 136,
  `arXiv:1607.02521`, §2.3.
* D. de Florian, R. Sassot and M. Stratmann, *Global analysis of fragmentation functions for pions
  and kaons and their uncertainties*, Phys. Rev. D 75 (2007) 114010, §II.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

open Parton Meson

/-- The favoured combination of the positive pion at the up flavour is the fragmentation of the
up quark. -/
@[simp]
theorem favored_pion_plus_up (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    favored Pion.valence D .plus .up z Q2 = D .plus (.quark .up) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp) z Q2

/-- The favoured combination of the positive pion at the down flavour is the fragmentation of
the down antiquark. -/
@[simp]
theorem favored_pion_plus_down (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    favored Pion.valence D .plus .down z Q2 = D .plus (.antiquark .down) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp) z Q2

/-- The unfavoured combination of the positive pion at the up flavour is the fragmentation of
the up antiquark. -/
@[simp]
theorem unfavored_pion_plus_up (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    unfavored Pion.valence D .plus .up z Q2 = D .plus (.antiquark .up) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp) z Q2

/-- The unfavoured combination of the positive pion at the down flavour is the fragmentation of
the down quark. -/
@[simp]
theorem unfavored_pion_plus_down (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    unfavored Pion.valence D .plus .down z Q2 = D .plus (.quark .down) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp) z Q2

/-- The favoured combination of the negative pion at the up flavour is the fragmentation of the
up antiquark. -/
@[simp]
theorem favored_pion_minus_up (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    favored Pion.valence D .minus .up z Q2 = D .minus (.antiquark .up) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp) z Q2

/-- The favoured combination of the negative pion at the down flavour is the fragmentation of
the down quark. -/
@[simp]
theorem favored_pion_minus_down (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    favored Pion.valence D .minus .down z Q2 = D .minus (.quark .down) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp) z Q2

/-- The unfavoured combination of the negative pion at the up flavour is the fragmentation of
the up quark. -/
@[simp]
theorem unfavored_pion_minus_up (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    unfavored Pion.valence D .minus .up z Q2 = D .minus (.quark .up) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp) z Q2

/-- The unfavoured combination of the negative pion at the down flavour is the fragmentation of
the down antiquark. -/
@[simp]
theorem unfavored_pion_minus_down (D : Frag Pion (Species UpDownFlavor)) (z Q2 : ℝ) :
    unfavored Pion.valence D .minus .down z Q2 = D .minus (.antiquark .down) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp) z Q2

/-- The valence content of the flavour-neutral pion is encoded as all four up and down species (the
quark and the antiquark of each of the two flavours), so each flavour has both its quark and its
antiquark as valence constituents and the favoured combination is the total fragmentation of the
flavour. This is a consequence of that encoding, not a physical favoured fragmentation function:
the two combinations are not separated for the neutral pion, as `not_isNetValenceFlavor_pion_zero`
records. -/
@[simp]
theorem favored_pion_zero (D : Frag Pion (Species UpDownFlavor)) (i : UpDownFlavor) (z Q2 : ℝ) :
    favored Pion.valence D .zero i z Q2
      = D .zero (.quark i) z Q2 + D .zero (.antiquark i) z Q2 :=
  favored_eq_add_of_quark_mem_of_antiquark_mem (by cases i <;> simp) (by cases i <;> simp) z Q2

/-- The valence content of the flavour-neutral pion is encoded as all four up and down species (the
quark and the antiquark of each of the two flavours), so its unfavoured combinations vanish. This
is a consequence of that encoding, not a physical statement that the unfavoured fragmentation into
the neutral pion vanishes: the two combinations are not separated for the neutral pion, as
`not_isNetValenceFlavor_pion_zero` records. -/
@[simp]
theorem unfavored_pion_zero (D : Frag Pion (Species UpDownFlavor)) (i : UpDownFlavor) (z Q2 : ℝ) :
    unfavored Pion.valence D .zero i z Q2 = 0 :=
  unfavored_eq_zero_of_quark_mem_of_antiquark_mem (by cases i <;> simp) (by cases i <;> simp) z Q2

/-- The two favoured combinations of the positive pion agree: `D_u^{π⁺} = D_{dbar}^{π⁺}`. This is
the relation that reduces the independent pion fragmentation functions to one favoured and one
unfavoured function, and it is a consequence of charge conjugation together with isospin, not a
separate assumption. -/
theorem favored_pion_plus_down_eq_favored_pion_plus_up
    {D : Frag Pion (Species UpDownFlavor)} (hCC : ChargeConjRelation Pion.chargeConj D)
    (hI : FlavorSymmetryRelation Pion.chargeConj UpDownFlavor.swap D) (z Q2 : ℝ) :
    favored Pion.valence D .plus .down z Q2 = favored Pion.valence D .plus .up z Q2 := by
  rw [favored_pion_plus_down, favored_pion_plus_up]
  have h1 := Invariant.apply_eq_apply Pion.chargeConj_involutive.surjective hCC hI .plus
    (Species.quark .down) z Q2
  -- `h1 : D_{π⁺}^{swap d} = D_{π⁺}^{conj d}`, that is `D_u^{π⁺} = D_{dbar}^{π⁺}`.
  rw [Species.map_quark, UpDownFlavor.swap_down, Species.conj_quark] at h1
  exact h1.symm

/-- The two unfavoured combinations of the positive pion agree: `D_d^{π⁺} = D_{ubar}^{π⁺}`. -/
theorem unfavored_pion_plus_down_eq_unfavored_pion_plus_up
    {D : Frag Pion (Species UpDownFlavor)} (hCC : ChargeConjRelation Pion.chargeConj D)
    (hI : FlavorSymmetryRelation Pion.chargeConj UpDownFlavor.swap D) (z Q2 : ℝ) :
    unfavored Pion.valence D .plus .down z Q2 = unfavored Pion.valence D .plus .up z Q2 := by
  rw [unfavored_pion_plus_down, unfavored_pion_plus_up]
  have h1 := Invariant.apply_eq_apply Pion.chargeConj_involutive.surjective hCC hI .plus
    (Species.quark .up) z Q2
  -- `h1 : D_{π⁺}^{swap u} = D_{π⁺}^{conj u}`, that is `D_d^{π⁺} = D_{ubar}^{π⁺}`.
  rw [Species.map_quark, UpDownFlavor.swap_up, Species.conj_quark] at h1
  exact h1

/-- The two relations of the pion triplet are satisfied together by a family whose favoured and
unfavoured combinations differ, so the two relations do not identify the favoured with the
unfavoured combination. -/
theorem exists_chargeConjRelation_and_flavorSymmetryRelation_favored_ne_unfavored :
    ∃ D : Frag Pion (Species UpDownFlavor), Assumptions D ∧ ChargeConjRelation Pion.chargeConj D ∧
      FlavorSymmetryRelation Pion.chargeConj UpDownFlavor.swap D ∧
      favored Pion.valence D .plus .up ≠ unfavored Pion.valence D .plus .up :=
  ⟨valenceStepFrag Pion.valence, assumptions_valenceStepFrag _,
    invariant_valenceStepFrag _ valenceInvariant_pion_chargeConj,
    invariant_valenceStepFrag _ valenceInvariant_pion_swap,
    favored_valenceStepFrag_ne_unfavored (isNetValenceFlavor_pion_plus .up)⟩

end Fragmentation
end Particles
end EpsilonEridani
