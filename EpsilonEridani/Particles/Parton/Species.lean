/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Parton species and their charge conjugation

For a hadron whose quarks come in the flavours of a type `Flavor`, the parton species are the
quark and the antiquark of each flavour and the gluon. This file names that index type,
`Species Flavor`, so that the quark, antiquark and gluon distributions of a hadron (collinear
densities, TMDs, fragmentation functions) are indexed by one type, and a species sum such as the
momentum sum rule `∑ₛ ∫₀¹ x fₛ(x) dx = 1` runs over all of them, the gluon included.

Charge conjugation exchanges the quark and the antiquark of each flavour and fixes the gluon
(`Species.conj`); it is an involution. A map of flavours induces a map of species
(`Species.map`), which relabels the flavour of each quark and antiquark and fixes the gluon; it
commutes with charge conjugation, and the flavour exchanges of isospin and SU(3) symmetry act on
the species through it.

The two species of one flavour, its quark and its antiquark, form `Species.flavorPair`.

## Main definitions

* `EpsilonEridani.Particles.Parton.Species Flavor`: a quark or antiquark of a flavour, or the gluon.
* `EpsilonEridani.Particles.Parton.Species.equivSum`: `Species Flavor ≃ (Flavor ⊕ Flavor) ⊕ Unit`.
* `EpsilonEridani.Particles.Parton.Species.conj`: charge conjugation of species.
* `EpsilonEridani.Particles.Parton.Species.map`: the species map induced by a map of flavours.
* `EpsilonEridani.Particles.Parton.Species.flavorPair`: the quark and the antiquark of a flavour.
* `EpsilonEridani.Particles.Parton.Species.netFlavor`: the signed count of the quarks of each
  flavour, `1` for a quark, `-1` for an antiquark and `0` for the gluon.
* `EpsilonEridani.Particles.Parton.Species.IsCollinearSplitting`: the splittings `q → q g`,
  `qbar → qbar g`, `g → g g` and `g → q qbar` of one species into two.

## Main statements

* `Species.card`: there are `2 * Fintype.card Flavor + 1` species.
* `Species.sum_univ`: a sum over all species is the quark sum, the antiquark sum and the gluon term.
* `Species.conj_involutive`: charge conjugation is an involution.
* `Species.conj_map`: relabelling the flavours commutes with charge conjugation.
* `Species.map_injective`: an injective flavour relabelling acts injectively on the species.
* `Species.quark_mem_range_map_iff`, `Species.antiquark_mem_range_map_iff`: a quark or antiquark
  is in the range of the species map exactly when its flavour is in the range of the flavour map.
  `Species.gluon_mem_range_map`: the gluon always is.
* `Species.image_conj_flavorPair`: charge conjugation permutes the two species of a flavour.
* `Species.image_map_flavorPair`: a flavour relabelling carries the two species of a flavour to
  those of the relabelled flavour.
* `Species.flavorPair_inter_of_quark_mem`, `Species.flavorPair_sdiff_of_quark_mem` and their
  antiquark analogues: the species of a flavour inside and outside a set containing exactly one of
  them.
* `Species.netFlavor_eq_zero_iff`: the gluon is the only species without net flavour.
* `Species.netFlavor_injective`: a species is determined by its net flavour.
* `Species.isCollinearSplitting_iff`: the collinear splittings are exactly the splittings of one
  species into two that conserve the net flavour.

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

/-- The quark, antiquark and gluon labels carry the discrete σ-algebra. -/
instance : MeasurableSpace (Species Flavor) := ⊤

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

/-! ### Relabelling the flavours -/

/-- The species map induced by a map of flavours: the quark and the antiquark of flavour `i` go to
the quark and the antiquark of flavour `σ i`, and the gluon is fixed. -/
def map {Flavor' : Type} (σ : Flavor → Flavor') : Species Flavor → Species Flavor'
  | quark i => quark (σ i)
  | antiquark i => antiquark (σ i)
  | gluon => gluon

section Map

variable {Flavor' Flavor'' : Type}

@[simp]
theorem map_quark (σ : Flavor → Flavor') (i : Flavor) : (quark i).map σ = quark (σ i) := (rfl)

@[simp]
theorem map_antiquark (σ : Flavor → Flavor') (i : Flavor) :
    (antiquark i).map σ = antiquark (σ i) := (rfl)

@[simp]
theorem map_gluon (σ : Flavor → Flavor') : (gluon : Species Flavor).map σ = gluon := (rfl)

@[simp]
theorem map_id (s : Species Flavor) : s.map id = s := by
  cases s <;> rfl

@[simp]
theorem map_map (σ : Flavor → Flavor') (τ : Flavor' → Flavor'') (s : Species Flavor) :
    (s.map σ).map τ = s.map (τ ∘ σ) := by
  cases s <;> rfl

/-- Relabelling the flavours commutes with charge conjugation. -/
@[simp]
theorem conj_map (σ : Flavor → Flavor') (s : Species Flavor) : (s.map σ).conj = s.conj.map σ := by
  cases s <;> rfl

/-- The species map of an involution of the flavours is an involution. -/
theorem map_involutive {σ : Flavor → Flavor} (hσ : Function.Involutive σ) :
    Function.Involutive (map σ) := fun s => by
  rw [map_map, hσ.comp_self, map_id]

/-- An injective relabelling of the quark flavours acts injectively on the species. -/
theorem map_injective {σ : Flavor → Flavor'} (hσ : Function.Injective σ) :
    Function.Injective (map σ) := by
  intro s t hst
  cases s <;> cases t <;> simp_all [hσ.eq_iff]

-- The three lemmas below are `simp↓` so that they fire before `Set.mem_range` unfolds the
-- membership.

/-- The quark of a flavour is in the range of the species map exactly when the flavour is in the
range of the flavour map. -/
@[simp↓]
theorem quark_mem_range_map_iff {σ : Flavor → Flavor'} {h : Flavor'} :
    quark h ∈ Set.range (map σ) ↔ h ∈ Set.range σ :=
  ⟨fun ⟨t, ht⟩ => by
    cases t with
    | quark i => exact ⟨i, quark.inj ht⟩
    | antiquark | gluon => exact absurd ht (by simp),
    fun ⟨i, hi⟩ => ⟨quark i, by rw [map_quark, hi]⟩⟩

/-- The antiquark of a flavour is in the range of the species map exactly when the flavour is in
the range of the flavour map. -/
@[simp↓]
theorem antiquark_mem_range_map_iff {σ : Flavor → Flavor'} {h : Flavor'} :
    antiquark h ∈ Set.range (map σ) ↔ h ∈ Set.range σ := by
  -- Conjugation commutes with the species map, so it preserves the range.
  have hc : Function.Semiconj (map σ) conj conj := fun s => (conj_map σ s).symm
  exact Iff.trans ⟨fun hs => by simpa only [conj_antiquark] using hc.mapsTo_range hs,
    fun hs => by simpa only [conj_quark] using hc.mapsTo_range hs⟩ quark_mem_range_map_iff

/-- The gluon is in the range of every species map. -/
@[simp↓]
theorem gluon_mem_range_map (σ : Flavor → Flavor') : gluon ∈ Set.range (map σ) :=
  ⟨gluon, map_gluon σ⟩

end Map

variable {Flavor' : Type}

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
  simp [flavorPair_def, Finset.pair_comm]

/-- A relabelling of the quark flavours carries the two species of a flavour to the two species
of the relabelled flavour. -/
@[simp]
theorem image_map_flavorPair [DecidableEq Flavor] [DecidableEq Flavor'] (ρ : Flavor → Flavor')
    (i : Flavor) : (flavorPair i).image (map ρ) = flavorPair (ρ i) := by
  simp [flavorPair_def]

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

/-! ### Net flavour -/

section NetFlavor

variable [DecidableEq Flavor]

/-- The net flavour of a parton species, the number of quarks minus the number of antiquarks of
each flavour: `1` in flavour `i` for the quark of flavour `i`, `-1` for its antiquark, and `0` for
the gluon. -/
def netFlavor : Species Flavor → Flavor → ℤ
  | quark i => Pi.single i 1
  | antiquark i => -Pi.single i 1
  | gluon => 0

@[simp]
theorem netFlavor_quark (i : Flavor) : (quark i).netFlavor = Pi.single i 1 := (rfl)

@[simp]
theorem netFlavor_antiquark (i : Flavor) : (antiquark i).netFlavor = -Pi.single i 1 := (rfl)

@[simp]
theorem netFlavor_gluon : (gluon : Species Flavor).netFlavor = 0 := (rfl)

/-- Charge conjugation reverses the net flavour. -/
@[simp]
theorem netFlavor_conj (s : Species Flavor) : s.conj.netFlavor = -s.netFlavor := by
  cases s <;> simp

/-- The gluon is the only parton species without net flavour. -/
@[simp]
theorem netFlavor_eq_zero_iff {s : Species Flavor} : s.netFlavor = 0 ↔ s = gluon := by
  cases s <;> simp

/-- A parton species is determined by its net flavour. -/
theorem netFlavor_injective : Function.Injective (netFlavor : Species Flavor → Flavor → ℤ) := by
  intro s t h
  have key (l : Flavor) := congrFun h l
  rcases s with i | i | _ <;> rcases t with j | j | _ <;>
    simp only [netFlavor_quark, netFlavor_antiquark, netFlavor_gluon, Pi.neg_apply,
      Pi.zero_apply, Pi.single_apply] at key <;>
    (try have hi := key i) <;> (try have hj := key j) <;> grind

/-- An injective relabelling of the flavours carries the net flavour along: the relabelled species
has in flavour `σ i` the net flavour of the original one in flavour `i`. -/
@[simp]
theorem netFlavor_map_apply [DecidableEq Flavor'] {σ : Flavor → Flavor'}
    (hσ : Function.Injective σ) (s : Species Flavor) (i : Flavor) :
    (s.map σ).netFlavor (σ i) = s.netFlavor i := by
  cases s <;> simp [Pi.single_apply, hσ.eq_iff]

end NetFlavor

/-! ### Collinear splittings -/

/-- `IsCollinearSplitting a b c` holds if a parton of species `a` splits into partons of species
`b` and `c` at a vertex of quantum chromodynamics. -/
inductive IsCollinearSplitting : Species Flavor → Species Flavor → Species Flavor → Prop
  /-- A quark emits a gluon. -/
  | quark (i : Flavor) : IsCollinearSplitting (.quark i) (.quark i) .gluon
  /-- An antiquark emits a gluon. -/
  | antiquark (i : Flavor) : IsCollinearSplitting (.antiquark i) (.antiquark i) .gluon
  /-- A gluon splits into two gluons. -/
  | gluon : IsCollinearSplitting .gluon .gluon .gluon
  /-- A gluon splits into a quark and an antiquark of the same flavour. -/
  | quarkPair (i : Flavor) : IsCollinearSplitting .gluon (.quark i) (.antiquark i)
  /-- The two products may be listed in either order. -/
  | swap {a b c : Species Flavor} : IsCollinearSplitting a b c → IsCollinearSplitting a c b

/-- A relabelling of the flavours, injective or not, carries collinear splittings to collinear
splittings. -/
theorem IsCollinearSplitting.map {a b c : Species Flavor} (h : IsCollinearSplitting a b c)
    (σ : Flavor → Flavor') : IsCollinearSplitting (a.map σ) (b.map σ) (c.map σ) := by
  induction h with
  | quark i => exact .quark (σ i)
  | antiquark i => exact .antiquark (σ i)
  | gluon => exact .gluon
  | quarkPair i => exact .quarkPair (σ i)
  | swap _ ih => exact ih.swap

/-- The charge conjugate of a collinear splitting is a collinear splitting. -/
theorem IsCollinearSplitting.conj {a b c : Species Flavor} (h : IsCollinearSplitting a b c) :
    IsCollinearSplitting a.conj b.conj c.conj := by
  induction h with
  | quark i => exact .antiquark i
  | antiquark i => exact .quark i
  | gluon => exact .gluon
  | quarkPair i => exact (IsCollinearSplitting.quarkPair i).swap
  | swap _ ih => exact ih.swap

/-- Charge conjugation preserves and reflects the collinear splittings. -/
@[simp]
theorem isCollinearSplitting_conj_iff {a b c : Species Flavor} :
    IsCollinearSplitting a.conj b.conj c.conj ↔ IsCollinearSplitting a b c :=
  ⟨fun h => by simpa using h.conj, IsCollinearSplitting.conj⟩

/-- A collinear splitting conserves the net flavour. -/
theorem IsCollinearSplitting.netFlavor_add [DecidableEq Flavor] {a b c : Species Flavor}
    (h : IsCollinearSplitting a b c) : b.netFlavor + c.netFlavor = a.netFlavor := by
  induction h with
  | swap _ ih => rw [add_comm, ih]
  | _ => simp

/-- The splittings of quantum chromodynamics are exactly the splittings of one parton species into
two that conserve the net flavour. -/
theorem isCollinearSplitting_iff [DecidableEq Flavor] {a b c : Species Flavor} :
    IsCollinearSplitting a b c ↔ b.netFlavor + c.netFlavor = a.netFlavor := by
  refine ⟨IsCollinearSplitting.netFlavor_add, fun h => ?_⟩
  have key (l : Flavor) := congrFun h l
  rcases a with i | i | _ <;> rcases b with j | j | _ <;> rcases c with k | k | _ <;>
    simp only [netFlavor_quark, netFlavor_antiquark, netFlavor_gluon,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.single_apply] at key <;>
    (try have hi := key i) <;> (try have hj := key j) <;> (try have hk := key k) <;>
    grind [IsCollinearSplitting.quark, IsCollinearSplitting.antiquark, IsCollinearSplitting.gluon,
      IsCollinearSplitting.quarkPair, IsCollinearSplitting.swap]

end Species

end Parton
end Particles
end EpsilonEridani
