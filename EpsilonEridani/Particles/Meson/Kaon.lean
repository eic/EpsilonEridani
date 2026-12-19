/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.Basic
public import EpsilonEridani.Particles.Parton.ValenceContent

/-!
# The kaon quartet and its valence content

The kaon quartet `Kaon` is `K⁺ = u sbar`, `K⁰ = d sbar`, `Kbar⁰ = s dbar` and `K⁻ = s ubar`: the
two isospin doublets `(K⁺, K⁰)` and `(Kbar⁰, K⁻)`, exchanged by charge conjugation. It carries the
antiparticle map `Kaon.chargeConj`, which exchanges `K⁺ ↔ K⁻` and `K⁰ ↔ Kbar⁰`, the isospin
reflection `Kaon.isospinConj`, which exchanges `K⁺ ↔ K⁰` and `Kbar⁰ ↔ K⁻`, and the valence
content `Kaon.valence u d s`.

Unlike the pion triplet `EpsilonEridani.Particles.Meson.Pion`, on which charge conjugation and
the isospin reflection act by the same involution, the two act on the kaon quartet by different
involutions: the isospin reflection stays inside a doublet and charge conjugation exchanges the
two doublets.

The valence content is stated over any quark-flavour type `Flavor`, with the up, the down and the
strange flavour `u d s : Flavor` as parameters, and the isospin reflection is `Equiv.swap u d`, the
convention of `PDF.isospinConj`. Each kaon has two net valence flavours, its non-strange flavour
`Kaon.nonstrangeFlavor u d` and the strange flavour (`isNetValenceFlavor_kaon_iff`). At
`LightFlavor` the valence content of `K⁺` and `K⁻` is that of `kPlus` and `kMinus`
(`Kaon.valence_plus_eq_kPlus`, `Kaon.valence_minus_eq_kMinus`).

## Main definitions

* `EpsilonEridani.Particles.Meson.Kaon`: the kaon quartet.
* `EpsilonEridani.Particles.Meson.Kaon.chargeConj`: the antiparticle of a kaon.
* `EpsilonEridani.Particles.Meson.Kaon.isospinConj`: the action of the isospin reflection on
  the quartet.
* `EpsilonEridani.Particles.Meson.Kaon.valence`: the valence content of the kaons.
* `EpsilonEridani.Particles.Meson.Kaon.nonstrangeFlavor`: the non-strange (up or down) valence
  flavour of a kaon.

## Main statements

* `Kaon.sum_univ`: a sum over the kaon quartet is the sum of its values on the four kaons.
* `Kaon.apply_nonstrangeFlavor_eq_apply_plus_up` and `Kaon.apply_eq_apply_plus_of_ne_of_ne`: a
  function of a kaon and a flavour invariant under charge conjugation and the isospin reflection is
  determined, at the non-strange flavour and at the strange flavour, by its values on the positive
  kaon.
* `isNetValenceFlavor_kaon_iff`: the net valence flavours of a kaon are its non-strange flavour and
  the strange flavour.
* `valenceInvariant_kaon_chargeConj` and `valenceInvariant_kaon_isospinConj`: the valence
  content of the kaon quartet is compatible with charge conjugation and with the isospin
  reflection.

## References

* Particle Data Group, *Review of Particle Physics*, the quark-model review (§15) for the quark
  content of the kaons.
* D. de Florian, R. Sassot and M. Stratmann, *Global analysis of fragmentation functions for pions
  and kaons and their uncertainties*, Phys. Rev. D 75 (2007) 114010, §II.
-/

public section

namespace EpsilonEridani.Particles.Meson

open Parton

/-- The kaon quartet. -/
inductive Kaon where
  /-- The positive kaon `u sbar`. -/
  | plus
  /-- The neutral kaon `d sbar`. -/
  | neutral
  /-- The neutral antikaon `s dbar`. -/
  | antineutral
  /-- The negative kaon `s ubar`. -/
  | minus
  deriving DecidableEq

namespace Kaon

instance : Fintype Kaon where
  elems := {plus, neutral, antineutral, minus}
  complete h := by cases h <;> simp

/-- The sum of a function over the kaon quartet is the sum of its values on `plus`, `neutral`,
`antineutral` and `minus`, so that sums over `Kaon` can be evaluated kaon by kaon. -/
@[simp]
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Kaon → M) :
    ∑ k, f k = f plus + f neutral + f antineutral + f minus := by
  rw [← Finset.eq_univ_of_forall (s := {plus, neutral, antineutral, minus}) fun k => by
    cases k <;> simp]
  simp [Finset.sum_insert, add_assoc]

/-! ### Charge conjugation and the isospin reflection -/

/-- The antiparticle of a kaon: `K⁺ ↔ K⁻` and `K⁰ ↔ Kbar⁰`. -/
def chargeConj : Kaon → Kaon
  | plus => minus
  | neutral => antineutral
  | antineutral => neutral
  | minus => plus

@[simp]
theorem chargeConj_plus : chargeConj plus = minus :=
  (rfl)

@[simp]
theorem chargeConj_neutral : chargeConj neutral = antineutral :=
  (rfl)

@[simp]
theorem chargeConj_antineutral : chargeConj antineutral = neutral :=
  (rfl)

@[simp]
theorem chargeConj_minus : chargeConj minus = plus :=
  (rfl)

@[simp]
theorem chargeConj_chargeConj (k : Kaon) : chargeConj (chargeConj k) = k := by
  cases k <;> rfl

/-- Taking the antiparticle of a kaon twice returns the kaon. -/
theorem chargeConj_involutive : Function.Involutive chargeConj :=
  chargeConj_chargeConj

/-- The action of the isospin reflection (charge symmetry), the exchange of the up and the down
flavour, on the kaon quartet: it exchanges the members of each isospin doublet, `K⁺ ↔ K⁰` and
`Kbar⁰ ↔ K⁻`. -/
def isospinConj : Kaon → Kaon
  | plus => neutral
  | neutral => plus
  | antineutral => minus
  | minus => antineutral

@[simp]
theorem isospinConj_plus : isospinConj plus = neutral :=
  (rfl)

@[simp]
theorem isospinConj_neutral : isospinConj neutral = plus :=
  (rfl)

@[simp]
theorem isospinConj_antineutral : isospinConj antineutral = minus :=
  (rfl)

@[simp]
theorem isospinConj_minus : isospinConj minus = antineutral :=
  (rfl)

@[simp]
theorem isospinConj_isospinConj (k : Kaon) : isospinConj (isospinConj k) = k := by
  cases k <;> rfl

/-- Applying the isospin reflection to a kaon twice returns the kaon. -/
theorem isospinConj_involutive : Function.Involutive isospinConj :=
  isospinConj_isospinConj

/-- Charge conjugation and the isospin reflection commute on the kaon quartet; their composite
exchanges `K⁺ ↔ Kbar⁰` and `K⁰ ↔ K⁻`. -/
theorem chargeConj_isospinConj (k : Kaon) :
    chargeConj (isospinConj k) = isospinConj (chargeConj k) := by
  cases k <;> rfl

/-! ### The valence content -/

variable {Flavor : Type}

/-- The non-strange valence flavour of a kaon: the up flavour for the charged kaons and the down
flavour for the neutral ones. -/
def nonstrangeFlavor (u d : Flavor) : Kaon → Flavor
  | plus => u
  | neutral => d
  | antineutral => d
  | minus => u

@[simp]
theorem nonstrangeFlavor_plus (u d : Flavor) : nonstrangeFlavor u d plus = u :=
  (rfl)

@[simp]
theorem nonstrangeFlavor_neutral (u d : Flavor) : nonstrangeFlavor u d neutral = d :=
  (rfl)

@[simp]
theorem nonstrangeFlavor_antineutral (u d : Flavor) : nonstrangeFlavor u d antineutral = d :=
  (rfl)

@[simp]
theorem nonstrangeFlavor_minus (u d : Flavor) : nonstrangeFlavor u d minus = u :=
  (rfl)

/-- A kaon and its antiparticle have the same non-strange flavour. -/
@[simp]
theorem nonstrangeFlavor_chargeConj (u d : Flavor) (k : Kaon) :
    nonstrangeFlavor u d (chargeConj k) = nonstrangeFlavor u d k := by
  cases k <;> rfl

/-- The isospin reflection of a kaon exchanges its non-strange flavour by `Equiv.swap u d`. -/
@[simp]
theorem nonstrangeFlavor_isospinConj [DecidableEq Flavor] (u d : Flavor) (k : Kaon) :
    nonstrangeFlavor u d (isospinConj k) = Equiv.swap u d (nonstrangeFlavor u d k) := by
  cases k <;> simp

/-- A function of a kaon and a flavour that is unchanged by charge conjugation of the kaon, and by
the isospin reflection of the kaon together with the exchange `Equiv.swap u d` of the flavour,
takes the same value at every kaon and its non-strange flavour as at the positive kaon and the up
flavour. -/
theorem apply_nonstrangeFlavor_eq_apply_plus_up [DecidableEq Flavor] {α : Type*} {u d : Flavor}
    {F : Kaon → Flavor → α}
    (hC : ∀ k i, F (chargeConj k) i = F k i)
    (hI : ∀ k i, F (isospinConj k) (Equiv.swap u d i) = F k i) (k : Kaon) :
    F k (nonstrangeFlavor u d k) = F plus u := by
  have h₀ : F neutral d = F plus u := by simpa using hI plus u
  cases k
  · rw [nonstrangeFlavor_plus]
  · rw [nonstrangeFlavor_neutral, h₀]
  · rw [nonstrangeFlavor_antineutral, ← chargeConj_neutral, hC, h₀]
  · rw [nonstrangeFlavor_minus, ← chargeConj_plus, hC]

/-- A function of a kaon and a flavour that is unchanged by charge conjugation of the kaon, and by
the isospin reflection of the kaon together with the exchange `Equiv.swap u d` of the flavour,
takes the same value at every kaon and a flavour `s` other than `u` and `d` as at the positive
kaon and `s`. -/
theorem apply_eq_apply_plus_of_ne_of_ne [DecidableEq Flavor] {α : Type*} {u d : Flavor}
    {F : Kaon → Flavor → α} {s : Flavor} (hus : u ≠ s) (hds : d ≠ s)
    (hC : ∀ k i, F (chargeConj k) i = F k i)
    (hI : ∀ k i, F (isospinConj k) (Equiv.swap u d i) = F k i) (k : Kaon) :
    F k s = F plus s := by
  have h₀ : F neutral s = F plus s := by
    simpa [Equiv.swap_apply_of_ne_of_ne hus.symm hds.symm] using hI plus s
  cases k
  · rfl
  · exact h₀
  · rw [← chargeConj_neutral, hC, h₀]
  · rw [← chargeConj_plus, hC]

variable [DecidableEq Flavor]

/-- The valence content of the kaons, with `u`, `d` and `s` the up, the down and the strange
flavour: `K⁺ = u sbar`, `K⁰ = d sbar`, `Kbar⁰ = s dbar` and `K⁻ = s ubar`. -/
def valence (u d s : Flavor) : Kaon → Finset (Species Flavor)
  | plus => {.quark u, .antiquark s}
  | neutral => {.quark d, .antiquark s}
  | antineutral => {.quark s, .antiquark d}
  | minus => {.quark s, .antiquark u}

@[simp]
theorem valence_plus (u d s : Flavor) : valence u d s plus = {.quark u, .antiquark s} :=
  (rfl)

@[simp]
theorem valence_neutral (u d s : Flavor) : valence u d s neutral = {.quark d, .antiquark s} :=
  (rfl)

@[simp]
theorem valence_antineutral (u d s : Flavor) :
    valence u d s antineutral = {.quark s, .antiquark d} :=
  (rfl)

@[simp]
theorem valence_minus (u d s : Flavor) : valence u d s minus = {.quark s, .antiquark u} :=
  (rfl)

/-- Over the light flavours, the valence content of the positive kaon is the valence quark and the
valence antiquark of `kPlus`. -/
theorem valence_plus_eq_kPlus :
    valence LightFlavor.u LightFlavor.d LightFlavor.s plus =
      {.quark kPlus.valenceQuark, .antiquark kPlus.valenceAntiquark} := by
  rw [valence_plus, kPlus_valenceQuark, kPlus_valenceAntiquark]

/-- Over the light flavours, the valence content of the negative kaon is the valence quark and the
valence antiquark of `kMinus`. -/
theorem valence_minus_eq_kMinus :
    valence LightFlavor.u LightFlavor.d LightFlavor.s minus =
      {.quark kMinus.valenceQuark, .antiquark kMinus.valenceAntiquark} := by
  simp

end Kaon

variable {Flavor : Type} [DecidableEq Flavor] {u d s : Flavor}

/-- The net valence flavours of a kaon are its non-strange flavour and the strange flavour: for each
of the two, exactly one of the quark and the antiquark is a valence constituent, and every other
flavour occurs in neither form. -/
theorem isNetValenceFlavor_kaon_iff (hus : u ≠ s) (hds : d ≠ s) {k : Kaon} {i : Flavor} :
    IsNetValenceFlavor (Kaon.valence u d s) k i ↔ i = Kaon.nonstrangeFlavor u d k ∨ i = s := by
  rw [isNetValenceFlavor_iff]
  cases k <;> simp <;> grind

/-- The non-strange flavour of a kaon is a net valence flavour of it. -/
theorem isNetValenceFlavor_kaon_nonstrangeFlavor (hus : u ≠ s) (hds : d ≠ s) (k : Kaon) :
    IsNetValenceFlavor (Kaon.valence u d s) k (Kaon.nonstrangeFlavor u d k) :=
  (isNetValenceFlavor_kaon_iff hus hds).2 (.inl rfl)

/-- The strange flavour is a net valence flavour of every kaon. -/
theorem isNetValenceFlavor_kaon_strange (hus : u ≠ s) (hds : d ≠ s) (k : Kaon) :
    IsNetValenceFlavor (Kaon.valence u d s) k s :=
  (isNetValenceFlavor_kaon_iff hus hds).2 (.inr rfl)

/-- The valence content of the kaon quartet is compatible with charge conjugation: the valence
constituents of the antiparticle are the antiparticles of the valence constituents. -/
theorem valenceInvariant_kaon_chargeConj (u d s : Flavor) :
    ValenceInvariant (Kaon.valence u d s) Kaon.chargeConj Species.conj := by
  rw [valenceInvariant_iff]
  intro k p
  cases k
  all_goals
    simp only [Kaon.chargeConj, Kaon.valence, Finset.mem_insert, Finset.mem_singleton,
      Species.conj_involutive.eq_iff, Species.conj_quark, Species.conj_antiquark]
    tauto

/-- The valence content of the kaon quartet is compatible with the isospin reflection (charge
symmetry) `Equiv.swap u d`, which fixes the strange flavour and acts on the quartet as
`Kaon.isospinConj`. -/
theorem valenceInvariant_kaon_isospinConj (hus : u ≠ s) (hds : d ≠ s) :
    ValenceInvariant (Kaon.valence u d s) Kaon.isospinConj (Species.map (Equiv.swap u d)) := by
  have hs : Equiv.swap u d s = s := Equiv.swap_apply_of_ne_of_ne hus.symm hds.symm
  rw [valenceInvariant_iff]
  intro k p
  cases k <;>
    simp only [Kaon.isospinConj, Kaon.valence, Finset.mem_insert, Finset.mem_singleton,
      (Species.map_involutive (Equiv.swap_apply_self u d)).eq_iff, Species.map_quark,
      Species.map_antiquark, Equiv.swap_apply_left, Equiv.swap_apply_right, hs]

end EpsilonEridani.Particles.Meson
