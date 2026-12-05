/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.Species

/-!
# The valence content of a hadron multiplet

The valence content of a family of hadrons is a map `valence` sending a hadron `h` to the finite
set of parton species that are valence constituents of `h`. The valence assignment is explicit
data, so whatever is read off it is not a convention.

A flavour for which exactly one of the quark and the antiquark is a valence constituent, so that
the valence content carries a net quark or a net antiquark of that flavour, is a
`IsNetValenceFlavor`. This holds for each flavour that occurs in a flavoured meson, and fails both
for a flavour whose quark and antiquark both occur, as in a flavour-neutral hadron, and for a
flavour that does not occur at all.

A valence assignment is a `ValenceInvariant` of a map `τ` of the hadrons and a map `σ` of the
species when `σ s` is a valence constituent of `τ h` exactly when `s` is one of `h`. This is the
compatibility of the valence content with a symmetry, such as charge conjugation or isospin. The
pion triplet is worked out as an instance in the module `EpsilonEridani.Particles.Meson.Pion`.

## Main definitions

* `EpsilonEridani.Particles.Parton.IsNetValenceFlavor`: exactly one of the quark and the antiquark
  of a flavour is a valence constituent of a hadron.
* `EpsilonEridani.Particles.Parton.ValenceInvariant`: the valence content is compatible with a map
  of the hadrons and a map of the species.

## Main statements

* `isNetValenceFlavor_iff`: a net valence flavour has its quark and not its antiquark, or its
  antiquark and not its quark, among the valence constituents.
* `IsNetValenceFlavor.image_conj_inter_valence_eq_sdiff`: at a net valence flavour, conjugation
  carries the valence species of that flavour in a hadron to its non-valence species.
* `ValenceInvariant.image_inter_valence` and `ValenceInvariant.image_sdiff_valence`: a compatible
  map of the species carries the valence and the non-valence species of a hadron within a set to
  those of its image within the image set.
-/

public section

namespace EpsilonEridani
namespace Particles
namespace Parton

variable {Hadron Flavor : Type}

/-- The flavour `i` is a *net valence flavour* of the hadron `h` for the valence content `valence`
when exactly one of the quark and the antiquark of flavour `i` is a valence constituent of `h`, so
that the valence content carries a net quark or a net antiquark of that flavour. This holds for each
flavour that occurs in a flavoured meson; it fails for a flavour whose quark and antiquark both
occur, as in a flavour-neutral hadron, and for a flavour that does not occur at all. -/
def IsNetValenceFlavor (valence : Hadron → Finset (Species Flavor)) (h : Hadron) (i : Flavor) :
    Prop :=
  Xor (Species.quark i ∈ valence h) (Species.antiquark i ∈ valence h)

section IsNetValenceFlavor

variable {valence : Hadron → Finset (Species Flavor)} {h : Hadron} {i : Flavor}

/-- A net valence flavour has its quark and not its antiquark, or its antiquark and not its quark,
among the valence constituents. -/
theorem isNetValenceFlavor_iff : IsNetValenceFlavor valence h i ↔
    (Species.quark i ∈ valence h ∧ Species.antiquark i ∉ valence h) ∨
      (Species.antiquark i ∈ valence h ∧ Species.quark i ∉ valence h) :=
  Iff.rfl

/-- A flavour whose quark, and not whose antiquark, is a valence constituent is a net valence
flavour. -/
theorem isNetValenceFlavor_of_quark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∉ valence h) : IsNetValenceFlavor valence h i :=
  Or.inl ⟨hq, hq'⟩

/-- A flavour whose antiquark, and not whose quark, is a valence constituent is a net valence
flavour. -/
theorem isNetValenceFlavor_of_antiquark_mem (hq' : Species.antiquark i ∈ valence h)
    (hq : Species.quark i ∉ valence h) : IsNetValenceFlavor valence h i :=
  Or.inr ⟨hq', hq⟩

/-- At a net valence flavour, conjugation carries the valence species of that flavour in a hadron
to the non-valence species of that flavour in the same hadron. -/
theorem IsNetValenceFlavor.image_conj_inter_valence_eq_sdiff [DecidableEq Flavor]
    (hi : IsNetValenceFlavor valence h i) :
    (Species.flavorPair i ∩ valence h).image Species.conj = Species.flavorPair i \ valence h := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [Species.flavorPair_inter_of_quark_mem hq hq', Species.flavorPair_sdiff_of_quark_mem hq hq',
      Finset.image_singleton, Species.conj_quark]
  · rw [Species.flavorPair_inter_of_antiquark_mem hq' hq,
      Species.flavorPair_sdiff_of_antiquark_mem hq' hq, Finset.image_singleton,
      Species.conj_antiquark]

end IsNetValenceFlavor

/-- The valence content `valence` is *invariant* under a map `τ` of the hadrons and a map `σ` of the
species when `σ s` is a valence constituent of `τ h` exactly when `s` is a valence constituent of
`h`. This is the compatibility of the valence content with a symmetry `(τ, σ)` of the hadrons and
the partons, such as charge conjugation or a relabelling of the quark flavours. -/
def ValenceInvariant (valence : Hadron → Finset (Species Flavor)) (τ : Hadron → Hadron)
    (σ : Species Flavor → Species Flavor) : Prop :=
  ∀ h s, σ s ∈ valence (τ h) ↔ s ∈ valence h

section ValenceInvariant

variable {valence : Hadron → Finset (Species Flavor)} {τ : Hadron → Hadron}
  {σ : Species Flavor → Species Flavor}

theorem valenceInvariant_iff : ValenceInvariant valence τ σ ↔
    ∀ h s, σ s ∈ valence (τ h) ↔ s ∈ valence h :=
  Iff.rfl

theorem ValenceInvariant.mem_iff (hv : ValenceInvariant valence τ σ) (h : Hadron)
    (s : Species Flavor) : σ s ∈ valence (τ h) ↔ s ∈ valence h :=
  hv h s

/-- A compatible map of the species carries the valence constituents of a hadron lying in a set `t`
to the valence constituents of the image hadron lying in the image of `t`. -/
theorem ValenceInvariant.image_inter_valence [DecidableEq Flavor]
    (hv : ValenceInvariant valence τ σ) (t : Finset (Species Flavor)) (h : Hadron) :
    (t ∩ valence h).image σ = t.image σ ∩ valence (τ h) := by
  ext s
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha, hah⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (hv.mem_iff h a).2 hah⟩
  · rintro ⟨⟨a, ha, rfl⟩, hah⟩
    exact ⟨a, ⟨ha, (hv.mem_iff h a).1 hah⟩, rfl⟩

/-- A compatible map of the species carries the non-valence species of a hadron lying in a set `t`
to the non-valence species of the image hadron lying in the image of `t`. -/
theorem ValenceInvariant.image_sdiff_valence [DecidableEq Flavor]
    (hv : ValenceInvariant valence τ σ) (t : Finset (Species Flavor)) (h : Hadron) :
    (t \ valence h).image σ = t.image σ \ valence (τ h) := by
  ext s
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨ha, hah⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, mt (hv.mem_iff h a).1 hah⟩
  · rintro ⟨⟨a, ha, rfl⟩, hah⟩
    exact ⟨a, ⟨ha, mt (hv.mem_iff h a).2 hah⟩, rfl⟩

end ValenceInvariant

end Parton
end Particles
end EpsilonEridani
