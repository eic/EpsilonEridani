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
antiparticle map `Pion.chargeConj` and its valence content `Pion.valence`.

The pion triplet is indexed by the two-flavour type `UpDownFlavor` rather than by the three light
flavours `LightFlavor`, because the pions form an isospin multiplet of the up and the down
flavour: the isospin reflection `UpDownFlavor.swap` is an involution exchanging the two, and every
flavour of `UpDownFlavor` is a net valence flavour of each charged pion, which fails for the
strange flavour of `LightFlavor`. The hadron type `Pion` labels the three pions, including the
neutral pion, which is not a `PseudoscalarMeson` with a single valence quark and antiquark.

## Main definitions

* `EpsilonEridani.Particles.Meson.Pion`: the pion triplet.
* `EpsilonEridani.Particles.Meson.Pion.chargeConj`: the antiparticle of a pion.
* `EpsilonEridani.Particles.Meson.Pion.valence`: the valence content of the pions.

## Main statements

* `isNetValenceFlavor_pion_plus`, `isNetValenceFlavor_pion_minus` and
  `not_isNetValenceFlavor_pion_zero`: both flavours are net valence flavours of each charged pion
  and neither is a net valence flavour of the neutral pion.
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

instance : Fintype Pion where
  elems := {plus, zero, minus}
  complete h := by cases h <;> simp

/-- The sum of a function over the pion triplet is the sum of its values on the three pions. -/
@[simp]
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Pion → M) :
    ∑ h, f h = f plus + f zero + f minus := by
  rw [← Finset.eq_univ_of_forall (s := {plus, zero, minus}) fun h => by cases h <;> simp]
  simp [Finset.sum_insert, add_assoc]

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

/-- The valence content of the pions: `π⁺ = u dbar` and `π⁻ = d ubar`, while the neutral pion, a
superposition of `u ubar` and `d dbar`, has all four up and down species (the quark and the
antiquark of each of the two flavours) as valence constituents. -/
def valence : Pion → Finset (Species UpDownFlavor)
  | plus => {.quark .up, .antiquark .down}
  | zero => {.quark .up, .antiquark .up, .quark .down, .antiquark .down}
  | minus => {.quark .down, .antiquark .up}

@[simp]
theorem valence_plus : valence plus = {.quark .up, .antiquark .down} :=
  (rfl)

@[simp]
theorem valence_zero :
    valence zero = {.quark .up, .antiquark .up, .quark .down, .antiquark .down} :=
  (rfl)

@[simp]
theorem valence_minus : valence minus = {.quark .down, .antiquark .up} :=
  (rfl)

end Pion

/-- Both flavours are net valence flavours of the positive pion: the up quark and the down
antiquark are its valence constituents, and the up antiquark and the down quark are not. -/
theorem isNetValenceFlavor_pion_plus (i : UpDownFlavor) :
    IsNetValenceFlavor Pion.valence .plus i := by
  cases i
  · exact isNetValenceFlavor_of_quark_mem (by simp) (by simp)
  · exact isNetValenceFlavor_of_antiquark_mem (by simp) (by simp)

/-- Both flavours are net valence flavours of the negative pion: the down quark and the up
antiquark are its valence constituents, and the down antiquark and the up quark are not. -/
theorem isNetValenceFlavor_pion_minus (i : UpDownFlavor) :
    IsNetValenceFlavor Pion.valence .minus i := by
  cases i
  · exact isNetValenceFlavor_of_antiquark_mem (by simp) (by simp)
  · exact isNetValenceFlavor_of_quark_mem (by simp) (by simp)

/-- No flavour is a net valence flavour of the neutral pion: for each flavour both the quark and
the antiquark are valence constituents, so a flavour-neutral hadron does not distinguish them. -/
theorem not_isNetValenceFlavor_pion_zero (i : UpDownFlavor) :
    ¬ IsNetValenceFlavor Pion.valence .zero i := by
  rw [isNetValenceFlavor_iff]
  rintro (⟨-, hq'⟩ | ⟨-, hq⟩)
  · exact hq' (by cases i <;> simp)
  · exact hq (by cases i <;> simp)

/-- The valence content of the pion triplet is compatible with charge conjugation: the valence
constituents of the antiparticle are the antiparticles of the valence constituents. -/
theorem valenceInvariant_pion_chargeConj :
    ValenceInvariant Pion.valence Pion.chargeConj Species.conj := by
  rw [valenceInvariant_iff]
  intro h s
  cases h
  all_goals
    simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      Species.conj_involutive.eq_iff, Species.conj_quark, Species.conj_antiquark]
    tauto

/-- The valence content of the pion triplet is compatible with the isospin reflection, which acts
on the triplet as the antiparticle map. -/
theorem valenceInvariant_pion_swap :
    ValenceInvariant Pion.valence Pion.chargeConj (Species.map UpDownFlavor.swap) := by
  rw [valenceInvariant_iff]
  intro h s
  cases h with
  | plus => simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive UpDownFlavor.swap_involutive).eq_iff, Species.map_quark,
      Species.map_antiquark, UpDownFlavor.swap_up, UpDownFlavor.swap_down]
  | zero =>
    -- The isospin reflection permutes the four species of the neutral pion.
    simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive UpDownFlavor.swap_involutive).eq_iff, Species.map_quark,
      Species.map_antiquark, UpDownFlavor.swap_up, UpDownFlavor.swap_down]
    tauto
  | minus => simp only [Pion.chargeConj, Pion.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive UpDownFlavor.swap_involutive).eq_iff, Species.map_quark,
      Species.map_antiquark, UpDownFlavor.swap_up, UpDownFlavor.swap_down]

end EpsilonEridani.Particles.Meson
