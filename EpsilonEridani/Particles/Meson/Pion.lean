/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.Basic
public import EpsilonEridani.Particles.Parton.ValenceContent

/-!
# The pion triplet and its valence content

The pion triplet `Pion` is `π⁺ = u dbar`, `π⁻ = d ubar` and the flavour-neutral `π⁰`, with its
antiparticle map `Pion.chargeConj` and its valence content `Pion.valence u d`.

The valence content is stated over any quark-flavour type `Flavor`, with the up and the down
flavour `u d : Flavor` as parameters, the convention of `PDF.isospinConj`: the isospin reflection
is `Equiv.swap u d`, which exchanges the two and fixes every other flavour. At `LightFlavor` it is
the valence content of the charged pions `piPlus` and `piMinus` (`Pion.valence_plus_eq_piPlus`,
`Pion.valence_minus_eq_piMinus`). A flavour other than `u` and `d` occurs in no pion, so it is a
net valence flavour of none of them. The hadron type `Pion` labels the three pions, including the
neutral pion, which is not a `PseudoscalarMeson` with a single valence quark and antiquark.

## Main definitions

* `EpsilonEridani.Particles.Meson.Pion`: the pion triplet.
* `EpsilonEridani.Particles.Meson.Pion.chargeConj`: the antiparticle of a pion.
* `EpsilonEridani.Particles.Meson.Pion.valence`: the valence content of the pions.

## Main statements

* `isNetValenceFlavor_pion_plus`, `isNetValenceFlavor_pion_minus` and
  `not_isNetValenceFlavor_pion_zero`: the up and the down flavour are net valence flavours of each
  charged pion, and no flavour is a net valence flavour of the neutral pion.
* `valenceInvariant_pion_chargeConj` and `valenceInvariant_pion_swap`: the valence content of the
  pion triplet is compatible with charge conjugation and with the isospin reflection.
-/

public section

namespace EpsilonEridani.Particles.Meson

open Parton

/-- The pion triplet. -/
inductive Pion where
  /-- The positive pion `u dbar`. -/
  | plus
  /-- The neutral pion. -/
  | zero
  /-- The negative pion `d ubar`. -/
  | minus
  deriving DecidableEq

namespace Pion

/-- The antiparticle of a pion: the charged pions are exchanged and the neutral pion is its own
antiparticle. -/
def chargeConj : Pion → Pion
  | plus => minus
  | zero => zero
  | minus => plus

@[simp]
theorem chargeConj_plus : chargeConj plus = minus :=
  (rfl)

@[simp]
theorem chargeConj_zero : chargeConj zero = zero :=
  (rfl)

@[simp]
theorem chargeConj_minus : chargeConj minus = plus :=
  (rfl)

@[simp]
theorem chargeConj_chargeConj (h : Pion) : chargeConj (chargeConj h) = h := by
  cases h <;> rfl

/-- Taking the antiparticle of a pion twice returns the pion. -/
theorem chargeConj_involutive : Function.Involutive chargeConj :=
  chargeConj_chargeConj

variable {Flavor : Type} [DecidableEq Flavor]

/-- The valence content of the pions, with `u` and `d` the up and the down flavour: `π⁺ = u dbar`
and `π⁻ = d ubar`, while the neutral pion, a superposition of `u ubar` and `d dbar`, has all four
up and down species (the quark and the antiquark of each of the two flavours) as valence
constituents. -/
def valence (u d : Flavor) : Pion → Finset (Species Flavor)
  | plus => {.quark u, .antiquark d}
  | zero => {.quark u, .antiquark u, .quark d, .antiquark d}
  | minus => {.quark d, .antiquark u}

@[simp]
theorem valence_plus (u d : Flavor) : valence u d plus = {.quark u, .antiquark d} :=
  (rfl)

@[simp]
theorem valence_zero (u d : Flavor) :
    valence u d zero = {.quark u, .antiquark u, .quark d, .antiquark d} :=
  (rfl)

@[simp]
theorem valence_minus (u d : Flavor) : valence u d minus = {.quark d, .antiquark u} :=
  (rfl)

/-- Over the light flavours, the valence content of the positive pion is the valence quark and the
valence antiquark of `piPlus`. -/
theorem valence_plus_eq_piPlus :
    valence LightFlavor.u LightFlavor.d plus =
      {.quark piPlus.valenceQuark, .antiquark piPlus.valenceAntiquark} := by
  rw [valence_plus, piPlus_valenceQuark, piPlus_valenceAntiquark]

/-- Over the light flavours, the valence content of the negative pion is the valence quark and the
valence antiquark of `piMinus`. -/
theorem valence_minus_eq_piMinus :
    valence LightFlavor.u LightFlavor.d minus =
      {.quark piMinus.valenceQuark, .antiquark piMinus.valenceAntiquark} := by
  rw [valence_minus, piMinus_eq_chargeConj_piPlus, PseudoscalarMeson.chargeConj_valenceQuark,
    PseudoscalarMeson.chargeConj_valenceAntiquark, piPlus_valenceQuark, piPlus_valenceAntiquark]

end Pion

variable {Flavor : Type} [DecidableEq Flavor] {u d : Flavor}

/-- The up and the down flavour are net valence flavours of the positive pion: the up quark and
the down antiquark are its valence constituents, and the up antiquark and the down quark are not. -/
theorem isNetValenceFlavor_pion_plus (hud : u ≠ d) {i : Flavor} (hi : i = u ∨ i = d) :
    IsNetValenceFlavor (Pion.valence u d) .plus i := by
  rcases hi with rfl | rfl
  · exact isNetValenceFlavor_of_quark_mem (by simp) (by simp [hud])
  · exact isNetValenceFlavor_of_antiquark_mem (by simp) (by simp [hud.symm])

/-- The up and the down flavour are net valence flavours of the negative pion: the down quark and
the up antiquark are its valence constituents, and the down antiquark and the up quark are not. -/
theorem isNetValenceFlavor_pion_minus (hud : u ≠ d) {i : Flavor} (hi : i = u ∨ i = d) :
    IsNetValenceFlavor (Pion.valence u d) .minus i := by
  rcases hi with rfl | rfl
  · exact isNetValenceFlavor_of_antiquark_mem (by simp) (by simp [hud])
  · exact isNetValenceFlavor_of_quark_mem (by simp) (by simp [hud.symm])

/-- No flavour is a net valence flavour of the neutral pion: for the up and the down flavour both
the quark and the antiquark are valence constituents, so a flavour-neutral hadron does not
distinguish them, and any other flavour has neither. -/
theorem not_isNetValenceFlavor_pion_zero (i : Flavor) :
    ¬ IsNetValenceFlavor (Pion.valence u d) .zero i := by
  rw [isNetValenceFlavor_iff]
  rintro (⟨hq, hq'⟩ | ⟨hq', hq⟩) <;> simp_all

/-- The valence content of the pion triplet is compatible with charge conjugation: the valence
constituents of the antiparticle are the antiparticles of the valence constituents. -/
theorem valenceInvariant_pion_chargeConj (u d : Flavor) :
    ValenceInvariant (Pion.valence u d) Pion.chargeConj Species.conj := by
  rw [valenceInvariant_iff]
  intro h s
  cases h
  all_goals
    simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      Species.conj_involutive.eq_iff, Species.conj_quark, Species.conj_antiquark]
    tauto

/-- The valence content of the pion triplet is compatible with the isospin reflection
`Equiv.swap u d`, which acts on the triplet as the antiparticle map. -/
theorem valenceInvariant_pion_swap (u d : Flavor) :
    ValenceInvariant (Pion.valence u d) Pion.chargeConj (Species.map (Equiv.swap u d)) := by
  rw [valenceInvariant_iff]
  intro h s
  cases h with
  | plus => simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive (Equiv.swap_apply_self u d)).eq_iff, Species.map_quark,
      Species.map_antiquark, Equiv.swap_apply_left, Equiv.swap_apply_right]
  | zero =>
    -- The isospin reflection permutes the four species of the neutral pion.
    simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive (Equiv.swap_apply_self u d)).eq_iff, Species.map_quark,
      Species.map_antiquark, Equiv.swap_apply_left, Equiv.swap_apply_right]
    tauto
  | minus => simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive (Equiv.swap_apply_self u d)).eq_iff, Species.map_quark,
      Species.map_antiquark, Equiv.swap_apply_left, Equiv.swap_apply_right]

end EpsilonEridani.Particles.Meson
