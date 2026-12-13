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

Each kaon has two net valence flavours, its light flavour and the strange flavour, so it has a
favoured and an unfavoured combination at each of them. The isospin reflection relates the two
members of an isospin doublet, `D_d^{K⁰} = D_u^{K⁺}` and `D_{sbar}^{K⁰} = D_{sbar}^{K⁺}`, and
charge conjugation relates the two doublets. Together they reduce the sixteen combinations of the
quartet at its net valence flavours to the four combinations of `K⁺`: the light and the strange
favoured `D_u^{K⁺}` and `D_{sbar}^{K⁺}`, and the light and the strange unfavoured `D_{ubar}^{K⁺}`
and `D_s^{K⁺}`.

Unlike for the pion triplet (`EpsilonEridani.Particles.Fragmentation.Pion`), charge conjugation and
the isospin reflection act on the quartet by different involutions, so `Invariant.apply_eq_apply`
does not relate two fragmentation functions into the same kaon. In particular the two invariances
do not identify the light with the strange favoured combination, nor the light with the strange
unfavoured one: an explicit family satisfying both invariances separates them
(`exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_kaon_up_ne_strange`). Identifying
them is the flavour-`SU(3)` assumption made in some fits, not a consequence of isospin and charge
conjugation.

## Main statements

* `Fragmentation.favored_kaon_lightFlavor` and `Fragmentation.favored_kaon_strange`: under the two
  invariances the favoured combination of every kaon at its light flavour is `D_u^{K⁺}`, and at the
  strange flavour it is `D_{sbar}^{K⁺}`.
* `Fragmentation.unfavored_kaon_lightFlavor` and `Fragmentation.unfavored_kaon_strange`: the same
  for the unfavoured combinations, `D_{ubar}^{K⁺}` and `D_s^{K⁺}`.
* `Fragmentation.exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_kaon_up_ne_strange`:
  the two invariances do not identify the light with the strange combinations.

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

/-! ### The combinations of the positive kaon -/

/-- The favoured combination of the positive kaon at the up flavour is the fragmentation of the up
quark. -/
@[simp]
theorem favored_kaon_plus_up (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .plus u z Q2 = D .plus (.quark u) z Q2 :=
  favored_eq_of_quark_mem (by simp) (by simp [hus]) z Q2

/-- The favoured combination of the positive kaon at the strange flavour is the fragmentation of
the strange antiquark. -/
@[simp]
theorem favored_kaon_plus_strange (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D .plus s z Q2 = D .plus (.antiquark s) z Q2 :=
  favored_eq_of_antiquark_mem (by simp) (by simp [hus.symm]) z Q2

/-- The unfavoured combination of the positive kaon at the up flavour is the fragmentation of the
up antiquark. -/
@[simp]
theorem unfavored_kaon_plus_up (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .plus u z Q2 = D .plus (.antiquark u) z Q2 :=
  unfavored_eq_of_quark_mem (by simp) (by simp [hus]) z Q2

/-- The unfavoured combination of the positive kaon at the strange flavour is the fragmentation of
the strange quark. -/
@[simp]
theorem unfavored_kaon_plus_strange (hus : u ≠ s) (D : Frag Kaon (Species Flavor)) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D .plus s z Q2 = D .plus (.quark s) z Q2 :=
  unfavored_eq_of_antiquark_mem (by simp) (by simp [hus.symm]) z Q2

/-! ### The isospin and charge-conjugation relations -/

section Relations

variable (hus : u ≠ s) (hds : d ≠ s) {D : Frag Kaon (Species Flavor)}
  (hCC : IsChargeConjInvariant Kaon.chargeConj D)
  (hFS : IsFlavorSymmetryInvariant Kaon.isospinConj (Equiv.swap u d) D)
include hus hds hCC hFS

/-- Under charge-conjugation and isospin-reflection invariance, the favoured combination of every
kaon at its light flavour is that of the positive kaon at the up flavour, `D_u^{K⁺}`:
`D_d^{K⁰} = D_{dbar}^{Kbar⁰} = D_{ubar}^{K⁻} = D_u^{K⁺}`. -/
theorem favored_kaon_lightFlavor (k : Kaon) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D k (Kaon.lightFlavor u d k) z Q2
      = favored (Kaon.valence u d s) D .plus u z Q2 :=
  congrFun₂ (Kaon.apply_lightFlavor_eq_apply_plus_up (F := favored (Kaon.valence u d s) D)
    (fun k i => funext₂ <| favored_conj_of_isChargeConjInvariant
      (valenceInvariant_kaon_chargeConj u d s) hCC k i)
    (fun k i => funext₂ <| favored_map_of_isFlavorSymmetryInvariant
      (valenceInvariant_kaon_isospinConj hus hds) hFS k i) k) z Q2

/-- Under charge-conjugation and isospin-reflection invariance, the favoured combination of every
kaon at the strange flavour is that of the positive kaon, `D_{sbar}^{K⁺}`:
`D_{sbar}^{K⁰} = D_s^{Kbar⁰} = D_s^{K⁻} = D_{sbar}^{K⁺}`. -/
theorem favored_kaon_strange (k : Kaon) (z Q2 : ℝ) :
    favored (Kaon.valence u d s) D k s z Q2 = favored (Kaon.valence u d s) D .plus s z Q2 :=
  congrFun₂ (Kaon.apply_eq_apply_plus_of_ne_of_ne (F := favored (Kaon.valence u d s) D) hus hds
    (fun k i => funext₂ <| favored_conj_of_isChargeConjInvariant
      (valenceInvariant_kaon_chargeConj u d s) hCC k i)
    (fun k i => funext₂ <| favored_map_of_isFlavorSymmetryInvariant
      (valenceInvariant_kaon_isospinConj hus hds) hFS k i) k) z Q2

/-- Under charge-conjugation and isospin-reflection invariance, the unfavoured combination of every
kaon at its light flavour is that of the positive kaon at the up flavour, `D_{ubar}^{K⁺}`:
`D_{dbar}^{K⁰} = D_d^{Kbar⁰} = D_u^{K⁻} = D_{ubar}^{K⁺}`. -/
theorem unfavored_kaon_lightFlavor (k : Kaon) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D k (Kaon.lightFlavor u d k) z Q2
      = unfavored (Kaon.valence u d s) D .plus u z Q2 :=
  congrFun₂ (Kaon.apply_lightFlavor_eq_apply_plus_up (F := unfavored (Kaon.valence u d s) D)
    (fun k i => funext₂ <| unfavored_conj_of_isChargeConjInvariant
      (valenceInvariant_kaon_chargeConj u d s) hCC k i)
    (fun k i => funext₂ <| unfavored_map_of_isFlavorSymmetryInvariant
      (valenceInvariant_kaon_isospinConj hus hds) hFS k i) k) z Q2

/-- Under charge-conjugation and isospin-reflection invariance, the unfavoured combination of every
kaon at the strange flavour is that of the positive kaon, `D_s^{K⁺}`:
`D_s^{K⁰} = D_{sbar}^{Kbar⁰} = D_{sbar}^{K⁻} = D_s^{K⁺}`. -/
theorem unfavored_kaon_strange (k : Kaon) (z Q2 : ℝ) :
    unfavored (Kaon.valence u d s) D k s z Q2 = unfavored (Kaon.valence u d s) D .plus s z Q2 :=
  congrFun₂ (Kaon.apply_eq_apply_plus_of_ne_of_ne (F := unfavored (Kaon.valence u d s) D) hus hds
    (fun k i => funext₂ <| unfavored_conj_of_isChargeConjInvariant
      (valenceInvariant_kaon_chargeConj u d s) hCC k i)
    (fun k i => funext₂ <| unfavored_map_of_isFlavorSymmetryInvariant
      (valenceInvariant_kaon_isospinConj hus hds) hFS k i) k) z Q2

end Relations

/-! ### The light and the strange combinations are not identified -/

/-- A family that is `2 z` on the strange valence species of a hadron, `0` on its strange
non-valence species, and `1` on every other species, cut off outside the unit interval. It is
the witness that separates the light from the strange combinations of the kaon quartet. -/
private def strangeStepFrag {Hadron : Type} (valence : Hadron → Finset (Species Flavor))
    (s : Flavor) : Frag Hadron (Species Flavor) :=
  indicatorUnitInterval fun h p z _ =>
    if p ∈ Species.flavorPair s then (if p ∈ valence h then 2 * z else 0) else 1

private theorem assumptions_strangeStepFrag {Hadron : Type}
    (valence : Hadron → Finset (Species Flavor)) (s : Flavor) :
    Assumptions (strangeStepFrag valence s) := by
  refine assumptions_indicatorUnitInterval fun h p z Q2 hz₀ _ => ?_
  split_ifs <;> positivity

/-- `strangeStepFrag` is invariant under a symmetry compatible with the valence assignment that
carries the strange species onto themselves. -/
private theorem invariant_strangeStepFrag {Hadron : Type}
    {valence : Hadron → Finset (Species Flavor)} {τ : Hadron → Hadron}
    {σ : Species Flavor → Species Flavor} (hv : ValenceInvariant valence τ σ)
    (hσ : ∀ p, σ p ∈ Species.flavorPair s ↔ p ∈ Species.flavorPair s) :
    Invariant τ σ (strangeStepFrag valence s) := by
  rw [invariant_def, strangeStepFrag, comap_indicatorUnitInterval]
  congr 1
  funext h p z _
  simp only [comap_apply, hv.mem_iff, hσ]

/-- Charge-conjugation and isospin-reflection invariance hold together for a family whose light
and strange combinations differ, both the favoured (`D_u^{K⁺} ≠ D_{sbar}^{K⁺}`) and the unfavoured
(`D_{ubar}^{K⁺} ≠ D_s^{K⁺}`) ones. So the two invariances leave four independent combinations of
the kaon quartet at its net valence flavours, and the flavour-`SU(3)` identification of the light
with the strange combinations is a further assumption. -/
theorem exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_kaon_up_ne_strange
    (hus : u ≠ s) (hds : d ≠ s) :
    ∃ D : Frag Kaon (Species Flavor), Assumptions D ∧ IsChargeConjInvariant Kaon.chargeConj D ∧
      IsFlavorSymmetryInvariant Kaon.isospinConj (Equiv.swap u d) D ∧
      favored (Kaon.valence u d s) D .plus u ≠ favored (Kaon.valence u d s) D .plus s ∧
      unfavored (Kaon.valence u d s) D .plus u ≠ unfavored (Kaon.valence u d s) D .plus s := by
  have hs : Equiv.swap u d s = s := Equiv.swap_apply_of_ne_of_ne hus.symm hds.symm
  refine ⟨strangeStepFrag (Kaon.valence u d s) s, assumptions_strangeStepFrag _ _,
    invariant_strangeStepFrag (valenceInvariant_kaon_chargeConj u d s) fun p => ?_,
    invariant_strangeStepFrag (valenceInvariant_kaon_isospinConj hus hds) fun p => ?_,
    fun heq => ?_, fun heq => ?_⟩
  · cases p <;> simp
  · cases p <;> simp [Equiv.swap_apply_eq_iff, hs]
  -- At `z = 0` the light combinations are `1` and the strange ones `0`.
  · have h₀ := congr_fun (congr_fun heq 0) 0
    simp [strangeStepFrag, hus] at h₀
  · have h₀ := congr_fun (congr_fun heq 0) 0
    simp [strangeStepFrag, hus] at h₀

end Fragmentation
end Particles
end EpsilonEridani
