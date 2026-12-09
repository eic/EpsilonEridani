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

The pion triplet `Meson.Pion`, with its valence content `Meson.Pion.valence u d` over any
quark-flavour type with up and down flavours `u ≠ d` and the isospin reflection `Equiv.swap u d`,
is worked out as an instance of the favoured and unfavoured combinations and of the
charge-conjugation and isospin-reflection invariances of
`EpsilonEridani.Particles.Fragmentation.Symmetries`. Each combination of a charged pion at the up
and at the down flavour is a single fragmentation function, and the two invariances together give
the familiar `D_u^{π⁺} = D_{dbar}^{π⁺}` and `D_d^{π⁺} = D_{ubar}^{π⁺}`, derived rather than
assumed. The neutral pion has no net valence flavour, so its two combinations are not separated.
The isospin reflection `Equiv.swap u d` is charge symmetry, a single element of isospin `SU(2)`;
the isospin relation tying the neutral pion to the charged ones is not covered here.

## Main statements

* `Fragmentation.favored_pion_plus_down_eq_favored_pion_plus_up`: `D_u^{π⁺} = D_{dbar}^{π⁺}`.
* `Fragmentation.unfavored_pion_plus_down_eq_unfavored_pion_plus_up`: `D_d^{π⁺} = D_{ubar}^{π⁺}`.
* `Fragmentation.exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_favored_ne_unfavored`:
  the two invariances of the pion triplet do not identify the favoured with the unfavoured
  combination.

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

variable {Flavor : Type} [DecidableEq Flavor] {u d : Flavor}

/-- The favoured combination of the positive pion at the up flavour is the fragmentation of the
up quark. -/
@[simp]
theorem favored_pion_plus_up (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    favored (Pion.valence u d) D .plus u z Q2 = D .plus (.quark u) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hud]) z Q2

/-- The favoured combination of the positive pion at the down flavour is the fragmentation of
the down antiquark. -/
@[simp]
theorem favored_pion_plus_down (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    favored (Pion.valence u d) D .plus d z Q2 = D .plus (.antiquark d) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hud.symm]) z Q2

/-- The unfavoured combination of the positive pion at the up flavour is the fragmentation of
the up antiquark. -/
@[simp]
theorem unfavored_pion_plus_up (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Pion.valence u d) D .plus u z Q2 = D .plus (.antiquark u) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hud]) z Q2

/-- The unfavoured combination of the positive pion at the down flavour is the fragmentation of
the down quark. -/
@[simp]
theorem unfavored_pion_plus_down (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Pion.valence u d) D .plus d z Q2 = D .plus (.quark d) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hud.symm]) z Q2

/-- The favoured combination of the negative pion at the up flavour is the fragmentation of the
up antiquark. -/
@[simp]
theorem favored_pion_minus_up (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    favored (Pion.valence u d) D .minus u z Q2 = D .minus (.antiquark u) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hud]) z Q2

/-- The favoured combination of the negative pion at the down flavour is the fragmentation of
the down quark. -/
@[simp]
theorem favored_pion_minus_down (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    favored (Pion.valence u d) D .minus d z Q2 = D .minus (.quark d) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hud.symm]) z Q2

/-- The unfavoured combination of the negative pion at the up flavour is the fragmentation of the
up quark. -/
@[simp]
theorem unfavored_pion_minus_up (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Pion.valence u d) D .minus u z Q2 = D .minus (.quark u) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hud]) z Q2

/-- The unfavoured combination of the negative pion at the down flavour is the fragmentation of
the down antiquark. -/
@[simp]
theorem unfavored_pion_minus_down (hud : u ≠ d) (D : Frag Pion (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Pion.valence u d) D .minus d z Q2 = D .minus (.antiquark d) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hud.symm]) z Q2

/-- The valence content of the flavour-neutral pion is encoded as all four up and down species (the
quark and the antiquark of each of the two flavours), so each of the up and the down flavour has
both its quark and its antiquark as valence constituents and the favoured combination is the total
fragmentation of the flavour. This is a consequence of that encoding, not a physical favoured
fragmentation function: the two combinations are not separated for the neutral pion, as
`not_isNetValenceFlavor_pion_neutral` records. -/
theorem favored_pion_neutral (D : Frag Pion (Species Flavor)) {i : Flavor} (hi : i = u ∨ i = d)
    (z Q2 : ℝ) :
    favored (Pion.valence u d) D .neutral i z Q2
      = D .neutral (.quark i) z Q2 + D .neutral (.antiquark i) z Q2 :=
  favored_eq_add_of_quark_mem_of_antiquark_mem (by rcases hi with rfl | rfl <;> simp)
    (by rcases hi with rfl | rfl <;> simp) z Q2

/-- The valence content of the flavour-neutral pion is encoded as all four up and down species (the
quark and the antiquark of each of the two flavours), so its unfavoured combinations at the up and
the down flavour vanish. This is a consequence of that encoding, not a physical statement that the
unfavoured fragmentation into the neutral pion vanishes: the two combinations are not separated
for the neutral pion, as `not_isNetValenceFlavor_pion_neutral` records. -/
theorem unfavored_pion_neutral (D : Frag Pion (Species Flavor)) {i : Flavor} (hi : i = u ∨ i = d)
    (z Q2 : ℝ) :
    unfavored (Pion.valence u d) D .neutral i z Q2 = 0 :=
  unfavored_eq_zero_of_quark_mem_of_antiquark_mem (by rcases hi with rfl | rfl <;> simp)
    (by rcases hi with rfl | rfl <;> simp) z Q2

/-- The two favoured combinations of the positive pion agree: `D_u^{π⁺} = D_{dbar}^{π⁺}`. Together
with `unfavored_pion_plus_down_eq_unfavored_pion_plus_up` it leaves one favoured and one unfavoured
up/down function of `π⁺`. It is a consequence of charge-conjugation invariance together with
invariance under the isospin reflection, not a separate assumption. -/
theorem favored_pion_plus_down_eq_favored_pion_plus_up (hud : u ≠ d)
    {D : Frag Pion (Species Flavor)} (hCC : IsChargeConjInvariant Pion.chargeConj D)
    (hFS : IsFlavorSymmetryInvariant Pion.chargeConj (Equiv.swap u d) D) (z Q2 : ℝ) :
    favored (Pion.valence u d) D .plus d z Q2 = favored (Pion.valence u d) D .plus u z Q2 := by
  rw [favored_pion_plus_down hud, favored_pion_plus_up hud]
  have h1 := Invariant.apply_eq_apply Pion.chargeConj_involutive.surjective hCC hFS .plus
    (Species.quark d) z Q2
  -- `h1 : D_{π⁺}^{swap d} = D_{π⁺}^{conj d}`, that is `D_u^{π⁺} = D_{dbar}^{π⁺}`.
  rw [Species.map_quark, Equiv.swap_apply_right, Species.conj_quark] at h1
  exact h1.symm

/-- The two unfavoured combinations of the positive pion agree: `D_d^{π⁺} = D_{ubar}^{π⁺}`. -/
theorem unfavored_pion_plus_down_eq_unfavored_pion_plus_up (hud : u ≠ d)
    {D : Frag Pion (Species Flavor)} (hCC : IsChargeConjInvariant Pion.chargeConj D)
    (hFS : IsFlavorSymmetryInvariant Pion.chargeConj (Equiv.swap u d) D) (z Q2 : ℝ) :
    unfavored (Pion.valence u d) D .plus d z Q2 = unfavored (Pion.valence u d) D .plus u z Q2 := by
  rw [unfavored_pion_plus_down hud, unfavored_pion_plus_up hud]
  have h1 := Invariant.apply_eq_apply Pion.chargeConj_involutive.surjective hCC hFS .plus
    (Species.quark u) z Q2
  -- `h1 : D_{π⁺}^{swap u} = D_{π⁺}^{conj u}`, that is `D_d^{π⁺} = D_{ubar}^{π⁺}`.
  rw [Species.map_quark, Equiv.swap_apply_left, Species.conj_quark] at h1
  exact h1

/-- The two invariances of the pion triplet hold together for a family whose favoured and
unfavoured combinations differ, so the two invariances do not identify the favoured with the
unfavoured combination. -/
theorem exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_favored_ne_unfavored
    (hud : u ≠ d) :
    ∃ D : Frag Pion (Species Flavor), Assumptions D ∧ IsChargeConjInvariant Pion.chargeConj D ∧
      IsFlavorSymmetryInvariant Pion.chargeConj (Equiv.swap u d) D ∧
      favored (Pion.valence u d) D .plus u ≠ unfavored (Pion.valence u d) D .plus u :=
  ⟨valenceStepFrag (Pion.valence u d), assumptions_valenceStepFrag _,
    invariant_valenceStepFrag _ (valenceInvariant_pion_chargeConj u d),
    invariant_valenceStepFrag _ (valenceInvariant_pion_swap u d),
    favored_valenceStepFrag_ne_unfavored (isNetValenceFlavor_pion_plus hud (.inl rfl))⟩

end Fragmentation
end Particles
end EpsilonEridani
