/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fintype.BigOperators

/-!
# Parton species and their charge conjugation

For a hadron whose quarks come in the flavours of a type `Flavor`, the parton species are the
quark and the antiquark of each flavour and the gluon. This file names that index type,
`Species Flavor`, so that the quark, antiquark and gluon distributions of a hadron (collinear
densities, TMDs, fragmentation functions) are indexed by one type, and a species sum such as the
momentum sum rule `∑ₛ ∫₀¹ x fₛ(x) dx = 1` runs over all of them, the gluon included.

Charge conjugation exchanges the quark and the antiquark of each flavour and fixes the gluon
(`Species.conj`); it is an involution. A relabelling of the quark flavours acts on the species by
renaming the flavour of a quark and of an antiquark and fixing the gluon (`Species.map`); the
isospin reflection exchanging the up and the down flavour acts on a hadron's distributions this
way.

The two species of one flavour, its quark and its antiquark, form `Species.flavorPair`.

## Main definitions

* `EpsilonEridani.Particles.Parton.Species Flavor`: a quark or antiquark of a flavour, or the gluon.
* `EpsilonEridani.Particles.Parton.Species.equivSum`: `Species Flavor ≃ (Flavor ⊕ Flavor) ⊕ Unit`.
* `EpsilonEridani.Particles.Parton.Species.conj`: charge conjugation of species.
* `EpsilonEridani.Particles.Parton.Species.map`: the action of a relabelling of the quark flavours.
* `EpsilonEridani.Particles.Parton.Species.flavorPair`: the quark and the antiquark of a flavour.

## Main statements

* `Species.card`: there are `2 * Fintype.card Flavor + 1` species.
* `Species.sum_univ`: a sum over all species is the quark sum, the antiquark sum and the gluon term.
* `Species.conj_involutive`: charge conjugation is an involution.
* `Species.conj_map`: charge conjugation commutes with every flavour relabelling.
* `Species.image_conj_flavorPair`: charge conjugation permutes the two species of a flavour.
* `Species.image_map_flavorPair`: a flavour relabelling carries the two species of a flavour to
  those of the relabelled flavour.
* `Species.flavorPair_inter_of_quark_mem`, `Species.flavorPair_sdiff_of_quark_mem` and their
  antiquark analogues: the species of a flavour inside and outside a set containing exactly one of
  them.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 6.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton

/-- A parton species over the quark-flavour type `Flavor`: the quark of a flavour, the antiquark
of a flavour, or the gluon. -/
inductive Species (Flavor : Type) where
  /-- The quark of flavour `i`. -/
  | quark (i : Flavor)
  /-- The antiquark of flavour `i`. -/
  | antiquark (i : Flavor)
  /-- The gluon. -/
  | gluon
  deriving DecidableEq

namespace Species

variable {Flavor : Type}

/-- The species over `Flavor` are equivalent to `(Flavor ⊕ Flavor) ⊕ Unit`: the quark of flavour
`i` goes to `.inl (.inl i)`, the antiquark of flavour `i` to `.inl (.inr i)`, and the gluon to
`.inr ()`. It carries the `Fintype` instance on species and `sum_univ`. -/
def equivSum : Species Flavor ≃ (Flavor ⊕ Flavor) ⊕ Unit where
  toFun
    | quark i => .inl (.inl i)
    | antiquark i => .inl (.inr i)
    | gluon => .inr ()
  invFun
    | .inl (.inl i) => quark i
    | .inl (.inr i) => antiquark i
    | .inr _ => gluon
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with (i | i) | _ <;> rfl

@[simp]
theorem equivSum_quark (i : Flavor) : equivSum (quark i) = .inl (.inl i) := (rfl)

@[simp]
theorem equivSum_antiquark (i : Flavor) : equivSum (antiquark i) = .inl (.inr i) := (rfl)

@[simp]
theorem equivSum_gluon : equivSum (gluon : Species Flavor) = .inr () := (rfl)

@[simp]
theorem equivSum_symm_inl_inl (i : Flavor) : equivSum.symm (.inl (.inl i)) = quark i := (rfl)

@[simp]
theorem equivSum_symm_inl_inr (i : Flavor) : equivSum.symm (.inl (.inr i)) = antiquark i := (rfl)

@[simp]
theorem equivSum_symm_inr (u : Unit) : (equivSum.symm (.inr u) : Species Flavor) = gluon := (rfl)

instance [Fintype Flavor] : Fintype (Species Flavor) := Fintype.ofEquiv _ equivSum.symm

/-- There are two species, a quark and an antiquark, for each flavour, and the gluon. -/
@[simp]
theorem card [Fintype Flavor] :
    Fintype.card (Species Flavor) = 2 * Fintype.card Flavor + 1 := by
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, two_mul]

/-- A sum over all parton species is the sum over the quarks, the sum over the antiquarks, and
the gluon term. -/
theorem sum_univ [Fintype Flavor] {M : Type*} [AddCommMonoid M] (g : Species Flavor → M) :
    ∑ s, g s = ∑ i, g (quark i) + ∑ i, g (antiquark i) + g gluon := by
  rw [← equivSum.symm.sum_comp]
  simp [Fintype.sum_sum_type, one_nsmul]

/-- Charge conjugation of parton species: the quark and the antiquark of each flavour are
exchanged, and the gluon is its own antiparticle. -/
def conj : Species Flavor → Species Flavor
  | quark i => antiquark i
  | antiquark i => quark i
  | gluon => gluon

@[simp]
theorem conj_quark (i : Flavor) : (quark i).conj = antiquark i := (rfl)

@[simp]
theorem conj_antiquark (i : Flavor) : (antiquark i).conj = quark i := (rfl)

@[simp]
theorem conj_gluon : (gluon : Species Flavor).conj = gluon := (rfl)

@[simp]
theorem conj_conj (s : Species Flavor) : s.conj.conj = s := by
  cases s <;> simp

theorem conj_involutive : Function.Involutive (conj : Species Flavor → Species Flavor) :=
  conj_conj

variable {Flavor' : Type}

/-- The action of a relabelling `ρ` of the quark flavours on the parton species: it renames the
flavour of a quark and of an antiquark and fixes the gluon. A flavour symmetry of a hadron
multiplet, such as the isospin reflection exchanging the up and the down flavour, acts on the
species this way. -/
def map (ρ : Flavor → Flavor') : Species Flavor → Species Flavor'
  | quark i => quark (ρ i)
  | antiquark i => antiquark (ρ i)
  | gluon => gluon

@[simp]
theorem map_quark (ρ : Flavor → Flavor') (i : Flavor) : map ρ (quark i) = quark (ρ i) := (rfl)

@[simp]
theorem map_antiquark (ρ : Flavor → Flavor') (i : Flavor) :
    map ρ (antiquark i) = antiquark (ρ i) := (rfl)

@[simp]
theorem map_gluon (ρ : Flavor → Flavor') : map ρ (gluon : Species Flavor) = gluon := (rfl)

@[simp]
theorem map_id : map (id : Flavor → Flavor) = id := by
  funext s
  cases s <;> rfl

@[simp]
theorem map_map {Flavor'' : Type} (ρ : Flavor → Flavor') (ρ' : Flavor' → Flavor'')
    (s : Species Flavor) : map ρ' (map ρ s) = map (ρ' ∘ ρ) s := by
  cases s <;> rfl

/-- Charge conjugation commutes with every relabelling of the quark flavours: both act on the
quark/antiquark label and on the flavour label separately. -/
@[simp]
theorem conj_map (ρ : Flavor → Flavor') (s : Species Flavor) : (map ρ s).conj = map ρ s.conj := by
  cases s <;> rfl

theorem map_involutive {ρ : Flavor → Flavor} (hρ : Function.Involutive ρ) :
    Function.Involutive (map ρ) := by
  intro s
  cases s <;> simp [hρ _]

theorem map_injective {ρ : Flavor → Flavor'} (hρ : Function.Injective ρ) :
    Function.Injective (map ρ) := by
  intro s t hst
  cases s <;> cases t <;> simp_all [hρ.eq_iff]

theorem map_surjective {ρ : Flavor → Flavor'} (hρ : Function.Surjective ρ) :
    Function.Surjective (map ρ) := by
  rintro (i | i | _)
  · obtain ⟨j, rfl⟩ := hρ i
    exact ⟨quark j, rfl⟩
  · obtain ⟨j, rfl⟩ := hρ i
    exact ⟨antiquark j, rfl⟩
  · exact ⟨gluon, rfl⟩

/-- The two species of a quark flavour: its quark and its antiquark. The gluon belongs to no
flavour, so it lies in no `flavorPair`. -/
def flavorPair [DecidableEq Flavor] (i : Flavor) : Finset (Species Flavor) :=
  {quark i, antiquark i}

theorem flavorPair_def [DecidableEq Flavor] (i : Flavor) :
    flavorPair i = {quark i, antiquark i} :=
  (rfl)

@[simp]
theorem mem_flavorPair [DecidableEq Flavor] {i : Flavor} {s : Species Flavor} :
    s ∈ flavorPair i ↔ s = quark i ∨ s = antiquark i := by
  simp [flavorPair]

/-- Charge conjugation exchanges the two species of a flavour, so it fixes the pair. -/
@[simp]
theorem image_conj_flavorPair [DecidableEq Flavor] (i : Flavor) :
    (flavorPair i).image conj = flavorPair i := by
  rw [flavorPair_def, Finset.image_insert, Finset.image_singleton, conj_quark, conj_antiquark,
    Finset.pair_comm]

/-- A relabelling of the quark flavours carries the two species of a flavour to the two species
of the relabelled flavour. -/
@[simp]
theorem image_map_flavorPair [DecidableEq Flavor] [DecidableEq Flavor'] (ρ : Flavor → Flavor')
    (i : Flavor) : (flavorPair i).image (map ρ) = flavorPair (ρ i) := by
  rw [flavorPair_def, flavorPair_def, Finset.image_insert, Finset.image_singleton, map_quark,
    map_antiquark]

/-- The two species of a flavour are distinct, so the pair has two elements. -/
@[simp]
theorem card_flavorPair [DecidableEq Flavor] (i : Flavor) : (flavorPair i).card = 2 :=
  Finset.card_pair (by simp)

/-- A map of the species carrying the two species of a flavour onto the two species of a flavour
is injective on them. -/
theorem injOn_of_image_flavorPair [DecidableEq Flavor] [DecidableEq Flavor']
    {σ : Species Flavor → Species Flavor'} {i : Flavor} {j : Flavor'}
    (hσ : (flavorPair i).image σ = flavorPair j) :
    Set.InjOn σ (flavorPair i : Set (Species Flavor)) :=
  Finset.injOn_of_card_image_eq (by rw [hσ, card_flavorPair, card_flavorPair])

/-- The two species of a flavour lie in a set exactly when its quark and its antiquark do. -/
theorem flavorPair_subset_iff [DecidableEq Flavor] {i : Flavor} {t : Finset (Species Flavor)} :
    flavorPair i ⊆ t ↔ quark i ∈ t ∧ antiquark i ∈ t := by
  rw [flavorPair_def, Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- The two species of a flavour are disjoint from a set exactly when its quark and its antiquark
both lie outside it. -/
theorem disjoint_flavorPair_iff [DecidableEq Flavor] {i : Flavor} {t : Finset (Species Flavor)} :
    Disjoint (flavorPair i) t ↔ quark i ∉ t ∧ antiquark i ∉ t := by
  rw [flavorPair_def, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]

section Inter

variable [DecidableEq Flavor] {i : Flavor} {t : Finset (Species Flavor)}

/-- When the quark of a flavour lies in a set and the antiquark does not, the quark is the only
species of the flavour in the set. -/
theorem flavorPair_inter_of_quark_mem (hq : quark i ∈ t) (hq' : antiquark i ∉ t) :
    flavorPair i ∩ t = {quark i} := by
  ext s
  simp only [Finset.mem_inter, mem_flavorPair, Finset.mem_singleton]
  grind

/-- When the quark of a flavour lies in a set and the antiquark does not, the antiquark is the only
species of the flavour outside the set. -/
theorem flavorPair_sdiff_of_quark_mem (hq : quark i ∈ t) (hq' : antiquark i ∉ t) :
    flavorPair i \ t = {antiquark i} := by
  ext s
  simp only [Finset.mem_sdiff, mem_flavorPair, Finset.mem_singleton]
  grind

/-- When the antiquark of a flavour lies in a set and the quark does not, the antiquark is the only
species of the flavour in the set. -/
theorem flavorPair_inter_of_antiquark_mem (hq' : antiquark i ∈ t) (hq : quark i ∉ t) :
    flavorPair i ∩ t = {antiquark i} := by
  ext s
  simp only [Finset.mem_inter, mem_flavorPair, Finset.mem_singleton]
  grind

/-- When the antiquark of a flavour lies in a set and the quark does not, the quark is the only
species of the flavour outside the set. -/
theorem flavorPair_sdiff_of_antiquark_mem (hq' : antiquark i ∈ t) (hq : quark i ∉ t) :
    flavorPair i \ t = {quark i} := by
  ext s
  simp only [Finset.mem_sdiff, mem_flavorPair, Finset.mem_singleton]
  grind

end Inter

/-- A sum over the two species of a flavour. -/
theorem sum_flavorPair [DecidableEq Flavor] {M : Type*} [AddCommMonoid M]
    (f : Species Flavor → M) (i : Flavor) :
    ∑ s ∈ flavorPair i, f s = f (quark i) + f (antiquark i) :=
  Finset.sum_pair (by simp)

end Species

end Parton
end Particles
end EpsilonEridani
