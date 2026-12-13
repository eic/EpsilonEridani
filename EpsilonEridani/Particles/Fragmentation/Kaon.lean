/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Fragmentation.Symmetries
public import EpsilonEridani.Particles.Meson.Kaon

/-!
# The favoured and unfavoured fragmentation into the kaon quartet

The kaon quartet `Meson.Kaon`, with its valence content `Meson.Kaon.valence u d s` over any
quark-flavour type with up, down and strange flavours, is worked out as an instance of the
favoured and unfavoured combinations and of the charge-conjugation and isospin-reflection
invariances of `EpsilonEridani.Particles.Fragmentation.Symmetries`.

Each kaon has two net valence flavours, its non-strange flavour and the strange flavour, so it
has a favoured and an unfavoured combination at each of them. The isospin reflection relates the two
members of an isospin doublet, `D_d^{K⁰} = D_u^{K⁺}` and `D_{sbar}^{K⁰} = D_{sbar}^{K⁺}`, and
charge conjugation relates the two doublets. Together they reduce the sixteen combinations of the
quartet at its net valence flavours to the four combinations of `K⁺`: the non-strange and the
strange favoured `D_u^{K⁺}` and `D_{sbar}^{K⁺}`, and the non-strange and the strange unfavoured
`D_{ubar}^{K⁺}` and `D_s^{K⁺}`.

Unlike for the pion triplet (`EpsilonEridani.Particles.Fragmentation.Pion`), charge conjugation and
the isospin reflection act on the quartet by different involutions, so `Invariant.apply_eq_apply`
does not relate two fragmentation functions into the same kaon. In particular the two invariances
do not identify the non-strange with the strange favoured combination, nor the non-strange with
the strange unfavoured one: an explicit family satisfying both invariances separates them
(`exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_kaon_up_ne_strange`). Identifying
them is the flavour-`SU(3)` assumption made in some fits, not a consequence of isospin and charge
conjugation.

## Main statements

* `Fragmentation.favored_kaon_nonstrangeFlavor_eq_favored_kaon_plus_up` and
  `Fragmentation.favored_kaon_strange_eq_favored_kaon_plus_strange`: under the two invariances the
  favoured combination of every kaon at its non-strange flavour is `D_u^{K⁺}`, and at the strange
  flavour it is `D_{sbar}^{K⁺}`.
* `Fragmentation.unfavored_kaon_nonstrangeFlavor_eq_unfavored_kaon_plus_up` and
  `Fragmentation.unfavored_kaon_strange_eq_unfavored_kaon_plus_strange`: the same for the
  unfavoured combinations, `D_{ubar}^{K⁺}` and `D_s^{K⁺}`.
* `Fragmentation.exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_kaon_up_ne_strange`:
  the two invariances do not identify the non-strange with the strange combinations.

## References

* D. de Florian, R. Sassot and M. Stratmann, *Global analysis of fragmentation functions for pions
  and kaons and their uncertainties*, Phys. Rev. D 75 (2007) 114010, §II.
* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016) 136,
  `arXiv:1607.02521`, §2.3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

open Parton Meson

variable {Flavor : Type} [DecidableEq Flavor] {u d s : Flavor}

/-! ### The combinations of the four kaons -/

/-- The favoured combination of the positive kaon at the up flavour is the fragmentation of
the up quark. -/
@[simp]
theorem favored_kaon_plus_up (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .plus u z Q2 = D .plus (.quark u) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hus]) z Q2

/-- The unfavoured combination of the positive kaon at the up flavour is the fragmentation of
the up antiquark. -/
@[simp]
theorem unfavored_kaon_plus_up (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .plus u z Q2 = D .plus (.antiquark u) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hus]) z Q2

/-- The favoured combination of the positive kaon at the strange flavour is the fragmentation of
the strange antiquark. -/
@[simp]
theorem favored_kaon_plus_strange (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .plus s z Q2 = D .plus (.antiquark s) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hus.symm]) z Q2

/-- The unfavoured combination of the positive kaon at the strange flavour is the fragmentation of
the strange quark. -/
@[simp]
theorem unfavored_kaon_plus_strange (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .plus s z Q2 = D .plus (.quark s) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hus.symm]) z Q2

/-- The favoured combination of the neutral kaon at the down flavour is the fragmentation of
the down quark. -/
@[simp]
theorem favored_kaon_neutral_down (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .neutral d z Q2 = D .neutral (.quark d) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hds]) z Q2

/-- The unfavoured combination of the neutral kaon at the down flavour is the fragmentation of
the down antiquark. -/
@[simp]
theorem unfavored_kaon_neutral_down (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .neutral d z Q2 = D .neutral (.antiquark d) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hds]) z Q2

/-- The favoured combination of the neutral kaon at the strange flavour is the fragmentation of
the strange antiquark. -/
@[simp]
theorem favored_kaon_neutral_strange (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .neutral s z Q2 = D .neutral (.antiquark s) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hds.symm]) z Q2

/-- The unfavoured combination of the neutral kaon at the strange flavour is the fragmentation of
the strange quark. -/
@[simp]
theorem unfavored_kaon_neutral_strange (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .neutral s z Q2 = D .neutral (.quark s) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hds.symm]) z Q2

/-- The favoured combination of the neutral antikaon at the down flavour is the fragmentation of
the down antiquark. -/
@[simp]
theorem favored_kaon_antineutral_down (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .antineutral d z Q2 = D .antineutral (.antiquark d) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hds]) z Q2

/-- The unfavoured combination of the neutral antikaon at the down flavour is the fragmentation of
the down quark. -/
@[simp]
theorem unfavored_kaon_antineutral_down (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .antineutral d z Q2 = D .antineutral (.quark d) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hds]) z Q2

/-- The favoured combination of the neutral antikaon at the strange flavour is the fragmentation of
the strange quark. -/
@[simp]
theorem favored_kaon_antineutral_strange (hds : d ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .antineutral s z Q2 = D .antineutral (.quark s) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hds.symm]) z Q2

/-- The unfavoured combination of the neutral antikaon at the strange flavour is the fragmentation
of the strange antiquark. -/
@[simp]
theorem unfavored_kaon_antineutral_strange (hds : d ≠ s) (D : Frag Kaon (Species Flavor))
    (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .antineutral s z Q2 = D .antineutral (.antiquark s) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hds.symm]) z Q2

/-- The favoured combination of the negative kaon at the up flavour is the fragmentation of
the up antiquark. -/
@[simp]
theorem favored_kaon_minus_up (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .minus u z Q2 = D .minus (.antiquark u) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hus]) z Q2

/-- The unfavoured combination of the negative kaon at the up flavour is the fragmentation of
the up quark. -/
@[simp]
theorem unfavored_kaon_minus_up (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .minus u z Q2 = D .minus (.quark u) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hus]) z Q2

/-- The favoured combination of the negative kaon at the strange flavour is the fragmentation of
the strange quark. -/
@[simp]
theorem favored_kaon_minus_strange (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .minus s z Q2 = D .minus (.quark s) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hus.symm]) z Q2

/-- The unfavoured combination of the negative kaon at the strange flavour is the fragmentation of
the strange antiquark. -/
@[simp]
theorem unfavored_kaon_minus_strange (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .minus s z Q2 = D .minus (.antiquark s) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hus.symm]) z Q2

/-! ### The isospin and charge-conjugation relations -/

section Relations

variable {D : Frag Kaon (Species Flavor)}

/-- Under charge-conjugation invariance, a kaon and its antiparticle have the same favoured
combination at every flavour. -/
theorem favored_kaon_chargeConj (hCC : IsChargeConjInvariant Kaon.chargeConj D) (k : Kaon)
    (i : Flavor) :
    favored (Kaon.valence u d s) D (Kaon.chargeConj k) i = favored (Kaon.valence u d s) D k i :=
  funext₂ <| favored_conj_of_isChargeConjInvariant (valenceInvariant_kaon_chargeConj u d s) hCC k i

/-- Under charge-conjugation invariance, a kaon and its antiparticle have the same unfavoured
combination at every flavour. -/
theorem unfavored_kaon_chargeConj (hCC : IsChargeConjInvariant Kaon.chargeConj D) (k : Kaon)
    (i : Flavor) :
    unfavored (Kaon.valence u d s) D (Kaon.chargeConj k) i
      = unfavored (Kaon.valence u d s) D k i :=
  funext₂ <|
    unfavored_conj_of_isChargeConjInvariant (valenceInvariant_kaon_chargeConj u d s) hCC k i

/-- Under isospin-reflection invariance, the favoured combination of the isospin-reflected kaon at
the flavour exchanged by `Equiv.swap u d` is that of the kaon at the flavour. -/
theorem favored_kaon_isospinConj (hus : u ≠ s) (hds : d ≠ s)
    (hFS : IsFlavorSymmetryInvariant Kaon.isospinConj (Equiv.swap u d) D) (k : Kaon) (i : Flavor) :
    favored (Kaon.valence u d s) D (Kaon.isospinConj k) (Equiv.swap u d i)
      = favored (Kaon.valence u d s) D k i :=
  funext₂ <|
    favored_map_of_isFlavorSymmetryInvariant (valenceInvariant_kaon_isospinConj hus hds) hFS k i

/-- Under isospin-reflection invariance, the unfavoured combination of the isospin-reflected kaon
at the flavour exchanged by `Equiv.swap u d` is that of the kaon at the flavour. -/
theorem unfavored_kaon_isospinConj (hus : u ≠ s) (hds : d ≠ s)
    (hFS : IsFlavorSymmetryInvariant Kaon.isospinConj (Equiv.swap u d) D) (k : Kaon) (i : Flavor) :
    unfavored (Kaon.valence u d s) D (Kaon.isospinConj k) (Equiv.swap u d i)
      = unfavored (Kaon.valence u d s) D k i :=
  funext₂ <|
    unfavored_map_of_isFlavorSymmetryInvariant (valenceInvariant_kaon_isospinConj hus hds) hFS k i

variable (hus : u ≠ s) (hds : d ≠ s)
  (hCC : IsChargeConjInvariant Kaon.chargeConj D)
  (hFS : IsFlavorSymmetryInvariant Kaon.isospinConj (Equiv.swap u d) D)
include hus hds hCC hFS

/-- Under charge-conjugation and isospin-reflection invariance, the favoured combination of every
kaon at its non-strange flavour is that of the positive kaon at the up flavour, `D_u^{K⁺}`:
`D_d^{K⁰} = D_{dbar}^{Kbar⁰} = D_{ubar}^{K⁻} = D_u^{K⁺}`. -/
theorem favored_kaon_nonstrangeFlavor_eq_favored_kaon_plus_up (k : Kaon) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D k (Kaon.nonstrangeFlavor u d k) z Q2
      = favored (Kaon.valence u d s) D .plus u z Q2 :=
  congrFun₂ (Kaon.apply_nonstrangeFlavor_eq_apply_plus_up (favored_kaon_chargeConj hCC)
    (favored_kaon_isospinConj hus hds hFS) k) z Q2

/-- Under charge-conjugation and isospin-reflection invariance, the favoured combination of every
kaon at the strange flavour is that of the positive kaon, `D_{sbar}^{K⁺}`:
`D_{sbar}^{K⁰} = D_s^{Kbar⁰} = D_s^{K⁻} = D_{sbar}^{K⁺}`. -/
theorem favored_kaon_strange_eq_favored_kaon_plus_strange (k : Kaon) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D k s z Q2 = favored (Kaon.valence u d s) D .plus s z Q2 :=
  congrFun₂ (Kaon.apply_eq_apply_plus_of_ne_of_ne hus hds (favored_kaon_chargeConj hCC)
    (favored_kaon_isospinConj hus hds hFS) k) z Q2

/-- Under charge-conjugation and isospin-reflection invariance, the unfavoured combination of every
kaon at its non-strange flavour is that of the positive kaon at the up flavour, `D_{ubar}^{K⁺}`:
`D_{dbar}^{K⁰} = D_d^{Kbar⁰} = D_u^{K⁻} = D_{ubar}^{K⁺}`. -/
theorem unfavored_kaon_nonstrangeFlavor_eq_unfavored_kaon_plus_up (k : Kaon) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D k (Kaon.nonstrangeFlavor u d k) z Q2
      = unfavored (Kaon.valence u d s) D .plus u z Q2 :=
  congrFun₂ (Kaon.apply_nonstrangeFlavor_eq_apply_plus_up (unfavored_kaon_chargeConj hCC)
    (unfavored_kaon_isospinConj hus hds hFS) k) z Q2

/-- Under charge-conjugation and isospin-reflection invariance, the unfavoured combination of every
kaon at the strange flavour is that of the positive kaon, `D_s^{K⁺}`:
`D_s^{K⁰} = D_{sbar}^{Kbar⁰} = D_{sbar}^{K⁻} = D_s^{K⁺}`. -/
theorem unfavored_kaon_strange_eq_unfavored_kaon_plus_strange (k : Kaon) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D k s z Q2 = unfavored (Kaon.valence u d s) D .plus s z Q2 :=
  congrFun₂ (Kaon.apply_eq_apply_plus_of_ne_of_ne hus hds (unfavored_kaon_chargeConj hCC)
    (unfavored_kaon_isospinConj hus hds hFS) k) z Q2

end Relations

/-! ### The non-strange and the strange combinations are not identified -/

/-- Charge-conjugation and isospin-reflection invariance hold together for a family whose
non-strange and strange combinations differ, both the favoured (`D_u^{K⁺} ≠ D_{sbar}^{K⁺}`) and the
unfavoured (`D_{ubar}^{K⁺} ≠ D_s^{K⁺}`) ones; the witness is `flavorStepFrag` at the strange
flavour. So the two invariances do not identify the non-strange with the strange combinations, and
the flavour-`SU(3)` identification of the two is a further assumption. -/
theorem exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_kaon_up_ne_strange
    (hus : u ≠ s) (hds : d ≠ s) :
    ∃ D : Frag Kaon (Species Flavor), Assumptions D ∧ IsChargeConjInvariant Kaon.chargeConj D ∧
      IsFlavorSymmetryInvariant Kaon.isospinConj (Equiv.swap u d) D ∧
      favored (Kaon.valence u d s) D .plus u ≠ favored (Kaon.valence u d s) D .plus s ∧
      unfavored (Kaon.valence u d s) D .plus u ≠ unfavored (Kaon.valence u d s) D .plus s := by
  have hs : Equiv.swap u d s = s := Equiv.swap_apply_of_ne_of_ne hus.symm hds.symm
  have hu := isNetValenceFlavor_kaon_nonstrangeFlavor hus hds .plus
  rw [Kaon.nonstrangeFlavor_plus] at hu
  have hsv := isNetValenceFlavor_kaon_strange hus hds .plus
  have hz₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨flavorStepFrag (Kaon.valence u d s) s, assumptions_flavorStepFrag _ _,
    invariant_flavorStepFrag _ (valenceInvariant_kaon_chargeConj u d s) fun p => ?_,
    invariant_flavorStepFrag _ (valenceInvariant_kaon_isospinConj hus hds) fun p => ?_, ?_, ?_⟩
  · cases p <;> simp
  · cases p <;> simp [Equiv.swap_apply_eq_iff, hs]
  -- At `z = 0` the non-strange combinations are `1` and the strange ones `0`.
  · refine fun heq => absurd (congr_fun (congr_fun heq 0) 0) ?_
    rw [favored_flavorStepFrag_of_ne hu hus hz₀, favored_flavorStepFrag_self hsv hz₀]
    norm_num
  · refine fun heq => absurd (congr_fun (congr_fun heq 0) 0) ?_
    rw [unfavored_flavorStepFrag_of_ne hu hus hz₀, unfavored_flavorStepFrag_self hsv hz₀]
    norm_num

end Fragmentation
end Particles
end EpsilonEridani
