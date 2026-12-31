/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Fragmentation.Basic
public import EpsilonEridani.Particles.Parton.SingletDecomposition
public import EpsilonEridani.Particles.Parton.ValenceContent

/-!
# Charge conjugation, flavour symmetry, and the favoured and unfavoured combinations

The fragmentation functions of one hadron multiplet are not independent: the discrete symmetries
relate the fragmentation of a parton into a hadron to the fragmentation of another parton into
another hadron of the same multiplet. This file states those relations and uses them to split the
fragmentation functions of a flavour into the two combinations that are quoted in practice.

The favoured and unfavoured combinations are read off a valence assignment
`valence : Hadron → Finset (Species Flavor)`, which is supplied as data, and they are determined by
the assignment supplied. Relating them across a hadron and its antiparticle, or across the hadrons
and the flavours exchanged by a flavour symmetry, uses the invariance of the family itself
(`IsChargeConjInvariant` or `IsFlavorSymmetryInvariant`) and, of the valence assignment, only its
compatibility `Parton.ValenceInvariant` with the symmetry.

Two invariance predicates on a family `D` are named, both instances of `Invariant`.
`IsChargeConjInvariant τ D` says that the fragmentation of the antiparton of `s` into the
antihadron `τ h` is the fragmentation of `s` into `h`, and `IsFlavorSymmetryInvariant τ ρ D` says
the same for a relabelling `ρ` of the quark flavours together with the permutation `τ` of the
multiplet it induces. The isospin reflection (charge symmetry) is the case where `ρ` exchanges the
up and the down flavour; it is a single element of isospin `SU(2)`, so invariance under it does
not give the isospin relations that tie a neutral member of a multiplet to the charged ones, such
as `D^{π⁰} = (D^{π⁺} + D^{π⁻}) / 2`, which are not covered here. Neither is a consequence of the
definition of a
fragmentation function as an interface, so both are hypotheses of the theorems that use them. Where
both hold with the same permutation of the multiplet, `Invariant.apply_eq_apply` relates the
relabelled and the conjugate parton inside a single hadron; this is one way the two invariances
reduce the number of independent light-hadron fragmentation functions. Where they act on the
multiplet by different permutations, they instead relate the combinations of different hadrons of
the multiplet.

For a hadron `h` and a quark flavour `i`, the *favoured* combination collects the fragmentation
into `h` of those species of flavour `i` that are valence constituents of `h`, and the
*unfavoured* combination collects the rest. A flavour for which exactly one of the quark and the
antiquark is a valence constituent is a `IsNetValenceFlavor`; for such a flavour each combination
is a single fragmentation function, conjugating the parton index exchanges the two, and their
difference is the valence combination `D_{q_i} - D_{qbar_i}` when the valence constituent is the
quark and its negative when it is the antiquark. For a flavour whose quark and antiquark both
occur, as in a flavour-neutral hadron, the favoured combination is the total fragmentation of the
flavour and the unfavoured one vanishes, so the two are not separated
(`favored_eq_add_of_quark_mem_of_antiquark_mem`).

The difference of the two combinations is the pairing of the vector `favoredSubUnfavoredVector`
with the fragmentation functions of the parton species. At a net valence flavour this vector is
`±(q_i - qbar_i)` and lies in the non-singlet sector `Parton.Species.nonSingletSector`, which a
flavour-blind evolution kernel does not mix with the singlet or the gluon. This is why, when the
moments of the species solve a flavour-blind moment-space system, the difference of the moments of
the favoured and the unfavoured combination evolves alone
(`IsMomentSolution.hasDerivAt_zMoment_favored_sub_zMoment_unfavored` in
`EpsilonEridani.QFT.Factorization.Evolution.FragmentationSumRule`). That needs no integrability of
the moment integrands: at a net valence flavour each combination is a single species. Where the
quark and the antiquark of the flavour are both valence constituents, or neither is, the vector has
quark singlet `2` or `-2`, so the combination is not non-singlet.

The pion triplet is worked out as an instance in the module
`EpsilonEridani.Particles.Fragmentation.Pion`, where the familiar `D_u^{π⁺} = D_{dbar}^{π⁺}` is
derived from the two invariances rather than assumed. The kaon quartet is a second instance, in
the module `EpsilonEridani.Particles.Fragmentation.Kaon`: there charge conjugation and the isospin
reflection act by different involutions, relating the doublet partners and the two doublets, and
every kaon's combinations at its non-strange and its strange flavour reduce to those of `K⁺`
without `Invariant.apply_eq_apply`.

## Main definitions

* `EpsilonEridani.Particles.Fragmentation.IsChargeConjInvariant` and
  `EpsilonEridani.Particles.Fragmentation.IsFlavorSymmetryInvariant`: the two invariance
  predicates.
* `EpsilonEridani.Particles.Fragmentation.partonConj`: conjugating the parton index alone.
* `EpsilonEridani.Particles.Fragmentation.favored` and
  `EpsilonEridani.Particles.Fragmentation.unfavored`: the two combinations of a hadron and a
  flavour.
* `EpsilonEridani.Particles.Fragmentation.favoredSubUnfavoredVector`: the coefficients of the
  favoured-minus-unfavoured combination on the parton species.
* `EpsilonEridani.Particles.Fragmentation.valenceStepFrag`: an explicit family satisfying the
  invariances and separating the two combinations.
* `EpsilonEridani.Particles.Fragmentation.flavorStepFrag`: an explicit family separating the
  combinations at one flavour from those at the others.

## Main statements

* `Fragmentation.favored_add_unfavored`: the two combinations add up to the total fragmentation
  of the flavour.
* `Fragmentation.favored_partonConj_eq_unfavored` and
  `Fragmentation.unfavored_partonConj_eq_favored`: on a net valence flavour, conjugating the parton
  index exchanges the two combinations.
* `Fragmentation.favored_sub_unfavored_eq_favoredSubUnfavoredVector_dotProduct` and
  `Fragmentation.zMoment_favored_sub_zMoment_unfavored`: the difference of the two combinations is
  the pairing of `favoredSubUnfavoredVector` with the species, and so is the difference of their
  moments when the moment integrands of the two species of the flavour are integrable.
* `Fragmentation.zMoment_favored_sub_zMoment_unfavored_of_isNetValenceFlavor`: at a net valence
  flavour the moment identity holds with no integrability assumption.
* `Fragmentation.favoredSubUnfavoredVector_mem_nonSingletSector_iff`: over a ring with `2 ≠ 0`,
  that vector is non-singlet exactly at a net valence flavour.
* `Fragmentation.favored_eq_of_invariant` and `Fragmentation.unfavored_eq_of_invariant`: a family
  invariant under a symmetry compatible with the valence assignment has the same combinations at a
  flavour in a hadron as at the image flavour in the image hadron.
* `Fragmentation.favored_conj_of_isChargeConjInvariant`: under charge-conjugation invariance a
  hadron and its antiparticle have the same favoured combination.
* `Fragmentation.favored_map_of_isFlavorSymmetryInvariant`: under flavour-symmetry invariance the
  favoured combination of a flavour in a hadron is that of the relabelled flavour in the image
  hadron.
* `Fragmentation.favored_valenceStepFrag_ne_unfavored`: the two combinations of `valenceStepFrag`
  differ at every net valence flavour.
* `Fragmentation.favored_flavorStepFrag_ne_of_ne` and
  `Fragmentation.unfavored_flavorStepFrag_ne_of_ne`: the combinations of `flavorStepFrag` at `j`
  differ from those at every other net valence flavour.

## References

* J. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §12.5.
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

open Parton
open scoped Matrix

variable {Hadron Flavor : Type}

/-! ### The two symmetry invariances -/

/-- A family is *charge-conjugation invariant* for the antiparticle map `τ` when the
fragmentation of the antiparton of `s` into the antihadron `τ h` is the fragmentation of `s` into
`h`, `D_{τ h}^{sbar} = D_h^s`. It is the relation that the action of charge conjugation on the
light-cone correlator imposes on the fragmentation functions of a multiplet. -/
abbrev IsChargeConjInvariant (τ : Hadron → Hadron) (D : Frag Hadron (Species Flavor)) : Prop :=
  Invariant τ Species.conj D

/-- A family is *flavour-symmetry invariant* for the symmetry `(τ, ρ)` — a relabelling `ρ` of the
quark flavours together with the permutation `τ` of the multiplet it induces — when
`D_{τ h}^{ρ s} = D_h^s`. The isospin reflection (charge symmetry) of a light-hadron multiplet is the
case where `ρ` exchanges the up and the down flavour; this is one element of isospin, not the full
`SU(2)` relations. -/
abbrev IsFlavorSymmetryInvariant (τ : Hadron → Hadron) (ρ : Flavor → Flavor)
    (D : Frag Hadron (Species Flavor)) : Prop :=
  Invariant τ (Species.map ρ) D

/-- Conjugating the parton index alone: the fragmentation of the antiparton of `s` into the *same*
hadron. This is not a symmetry of a family — it compares two different physical functions — and on
a net valence flavour it exchanges the favoured and the unfavoured combination. -/
def partonConj (D : Frag Hadron (Species Flavor)) : Frag Hadron (Species Flavor) :=
  comap id Species.conj D

theorem partonConj_eq_comap (D : Frag Hadron (Species Flavor)) :
    partonConj D = comap id Species.conj D :=
  (rfl)

@[simp]
theorem partonConj_apply (D : Frag Hadron (Species Flavor)) (h : Hadron) (s : Species Flavor)
    (z Q2 : ℝ) : partonConj D h s z Q2 = D h (Species.conj s) z Q2 :=
  comap_apply id Species.conj D h s z Q2

@[simp]
theorem partonConj_partonConj (D : Frag Hadron (Species Flavor)) :
    partonConj (partonConj D) = D := by
  funext h s z Q2
  simp

@[simp]
theorem zMoment_partonConj (D : Frag Hadron (Species Flavor)) (n : ℕ) (h : Hadron)
    (s : Species Flavor) (Q2 : ℝ) :
    zMoment (partonConj D) n h s Q2 = zMoment D n h (Species.conj s) Q2 :=
  zMoment_comap id Species.conj D n h s Q2

/-- Conjugating the parton index preserves the structural assumptions. -/
theorem Assumptions.partonConj {D : Frag Hadron (Species Flavor)} (hD : Assumptions D) :
    Assumptions (Fragmentation.partonConj D) :=
  hD.comap id Species.conj

/-! ### The favoured and the unfavoured combination -/

variable [DecidableEq Flavor]

/-- The *favoured* combination of the hadron `h` and the flavour `i` for the valence assignment
`valence`: the fragmentation into `h` of those species of flavour `i` that are valence constituents
of `h`. -/
def favored (valence : Hadron → Finset (Species Flavor)) (D : Frag Hadron (Species Flavor))
    (h : Hadron) (i : Flavor) (z Q2 : ℝ) : ℝ :=
  ∑ s ∈ Species.flavorPair i ∩ valence h, D h s z Q2

/-- The *unfavoured* combination of the hadron `h` and the flavour `i` for the valence assignment
`valence`: the fragmentation into `h` of those species of flavour `i` that are not valence
constituents of `h`. -/
def unfavored (valence : Hadron → Finset (Species Flavor)) (D : Frag Hadron (Species Flavor))
    (h : Hadron) (i : Flavor) (z Q2 : ℝ) : ℝ :=
  ∑ s ∈ Species.flavorPair i \ valence h, D h s z Q2

variable (valence : Hadron → Finset (Species Flavor)) (D : Frag Hadron (Species Flavor))

theorem favored_def (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    favored valence D h i z Q2 = ∑ s ∈ Species.flavorPair i ∩ valence h, D h s z Q2 :=
  (rfl)

theorem unfavored_def (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    unfavored valence D h i z Q2 = ∑ s ∈ Species.flavorPair i \ valence h, D h s z Q2 :=
  (rfl)

/-- The two combinations of a flavour add up to the total fragmentation of that flavour, the sum
over its quark and its antiquark. -/
theorem favored_add_unfavored (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    favored valence D h i z Q2 + unfavored valence D h i z Q2
      = D h (Species.quark i) z Q2 + D h (Species.antiquark i) z Q2 := by
  rw [favored_def, unfavored_def, Finset.sum_inter_add_sum_sdiff, Species.sum_flavorPair]

/-- Where a family is non-negative on the quark and the antiquark of a flavour, the favoured
combination of that flavour is non-negative. -/
theorem favored_nonneg {h : Hadron} {z Q2 : ℝ} (i : Flavor)
    (hD : ∀ s ∈ Species.flavorPair i, 0 ≤ D h s z Q2) : 0 ≤ favored valence D h i z Q2 :=
  Finset.sum_nonneg fun s hs => hD s (Finset.mem_inter.1 hs).1

/-- Where a family is non-negative on the quark and the antiquark of a flavour, the unfavoured
combination of that flavour is non-negative. -/
theorem unfavored_nonneg {h : Hadron} {z Q2 : ℝ} (i : Flavor)
    (hD : ∀ s ∈ Species.flavorPair i, 0 ≤ D h s z Q2) : 0 ≤ unfavored valence D h i z Q2 :=
  Finset.sum_nonneg fun s hs => hD s (Finset.mem_sdiff.1 hs).1

/-- The favoured combinations of a fragmentation family satisfy the structural assumptions. -/
theorem Assumptions.favored {D : Frag Hadron (Species Flavor)} (hD : Assumptions D)
    (valence : Hadron → Finset (Species Flavor)) :
    Assumptions (Fragmentation.favored valence D) :=
  hD.finsetSum fun h i => Species.flavorPair i ∩ valence h

/-- The unfavoured combinations of a fragmentation family satisfy the structural assumptions. -/
theorem Assumptions.unfavored {D : Frag Hadron (Species Flavor)} (hD : Assumptions D)
    (valence : Hadron → Finset (Species Flavor)) :
    Assumptions (Fragmentation.unfavored valence D) :=
  hD.finsetSum fun h i => Species.flavorPair i \ valence h

variable {valence D} {h : Hadron} {i : Flavor}

/-- When the quark of a flavour is its hadron's valence constituent and the antiquark is not,
the favoured combination of that flavour is the quark's fragmentation function. -/
theorem favored_eq_of_quark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∉ valence h) (z Q2 : ℝ) :
    favored valence D h i z Q2 = D h (Species.quark i) z Q2 := by
  rw [favored_def, Species.flavorPair_inter_of_quark_mem hq hq', Finset.sum_singleton]

/-- When the antiquark of a flavour is its hadron's valence constituent and the quark is not,
the favoured combination of that flavour is the antiquark's fragmentation function. -/
theorem favored_eq_of_antiquark_mem (hq' : Species.antiquark i ∈ valence h)
    (hq : Species.quark i ∉ valence h) (z Q2 : ℝ) :
    favored valence D h i z Q2 = D h (Species.antiquark i) z Q2 := by
  rw [favored_def, Species.flavorPair_inter_of_antiquark_mem hq' hq, Finset.sum_singleton]

/-- When the quark of a flavour is its hadron's valence constituent and the antiquark is not,
the unfavoured combination of that flavour is the antiquark's fragmentation function. -/
theorem unfavored_eq_of_quark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∉ valence h) (z Q2 : ℝ) :
    unfavored valence D h i z Q2 = D h (Species.antiquark i) z Q2 := by
  rw [unfavored_def, Species.flavorPair_sdiff_of_quark_mem hq hq', Finset.sum_singleton]

/-- When the antiquark of a flavour is its hadron's valence constituent and the quark is not,
the unfavoured combination of that flavour is the quark's fragmentation function. -/
theorem unfavored_eq_of_antiquark_mem (hq' : Species.antiquark i ∈ valence h)
    (hq : Species.quark i ∉ valence h) (z Q2 : ℝ) :
    unfavored valence D h i z Q2 = D h (Species.quark i) z Q2 := by
  rw [unfavored_def, Species.flavorPair_sdiff_of_antiquark_mem hq' hq, Finset.sum_singleton]

/-- When both the quark and the antiquark of a flavour are valence constituents of a hadron, as
in a flavour-neutral hadron, the favoured combination of that flavour is its total
fragmentation. -/
theorem favored_eq_add_of_quark_mem_of_antiquark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∈ valence h) (z Q2 : ℝ) :
    favored valence D h i z Q2 = D h (Species.quark i) z Q2 + D h (Species.antiquark i) z Q2 := by
  rw [favored_def, Finset.inter_eq_left.2 (Species.flavorPair_subset_iff.2 ⟨hq, hq'⟩),
    Species.sum_flavorPair]

/-- When both the quark and the antiquark of a flavour are valence constituents of a hadron, the
unfavoured combination of that flavour vanishes. -/
theorem unfavored_eq_zero_of_quark_mem_of_antiquark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∈ valence h) (z Q2 : ℝ) : unfavored valence D h i z Q2 = 0 := by
  rw [unfavored_def, Finset.sdiff_eq_empty_iff_subset.2 (Species.flavorPair_subset_iff.2 ⟨hq, hq'⟩),
    Finset.sum_empty]

/-- When neither the quark nor the antiquark of a flavour is a valence constituent of a hadron,
the favoured combination of that flavour vanishes. -/
theorem favored_eq_zero_of_quark_notMem_of_antiquark_notMem (hq : Species.quark i ∉ valence h)
    (hq' : Species.antiquark i ∉ valence h) (z Q2 : ℝ) : favored valence D h i z Q2 = 0 := by
  rw [favored_def,
    Finset.disjoint_iff_inter_eq_empty.1 (Species.disjoint_flavorPair_iff.2 ⟨hq, hq'⟩),
    Finset.sum_empty]

/-- When neither the quark nor the antiquark of a flavour is a valence constituent of a hadron,
the unfavoured combination of that flavour is its total fragmentation. -/
theorem unfavored_eq_add_of_quark_notMem_of_antiquark_notMem (hq : Species.quark i ∉ valence h)
    (hq' : Species.antiquark i ∉ valence h) (z Q2 : ℝ) :
    unfavored valence D h i z Q2
      = D h (Species.quark i) z Q2 + D h (Species.antiquark i) z Q2 := by
  rw [unfavored_def, Finset.sdiff_eq_self_of_disjoint (Species.disjoint_flavorPair_iff.2 ⟨hq, hq'⟩),
    Species.sum_flavorPair]

/-- On a flavour whose valence constituent is the quark, the difference of the two combinations is
the valence combination `D_{q_i} - D_{qbar_i}` of that flavour. -/
theorem favored_sub_unfavored_eq_of_quark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∉ valence h) (z Q2 : ℝ) :
    favored valence D h i z Q2 - unfavored valence D h i z Q2
      = D h (Species.quark i) z Q2 - D h (Species.antiquark i) z Q2 := by
  rw [favored_eq_of_quark_mem hq hq', unfavored_eq_of_quark_mem hq hq']

/-- On a flavour whose valence constituent is the antiquark, the difference of the two combinations
is the opposite `D_{qbar_i} - D_{q_i}` of the valence combination of that flavour. -/
theorem favored_sub_unfavored_eq_of_antiquark_mem (hq' : Species.antiquark i ∈ valence h)
    (hq : Species.quark i ∉ valence h) (z Q2 : ℝ) :
    favored valence D h i z Q2 - unfavored valence D h i z Q2
      = D h (Species.antiquark i) z Q2 - D h (Species.quark i) z Q2 := by
  rw [favored_eq_of_antiquark_mem hq' hq, unfavored_eq_of_antiquark_mem hq' hq]

/-! ### The favoured-minus-unfavoured vector -/

section Vector

variable {R : Type*}

variable (valence h i) in
/-- The vector of coefficients of the favoured-minus-unfavoured combination of the hadron `h` and
the flavour `i`: `1` on the species of flavour `i` that are valence constituents of `h`, `-1` on
the other species of flavour `i`, and `0` on the gluon and on every other flavour. Its pairing
with the fragmentation functions into `h` is `favored - unfavored`
(`favored_sub_unfavored_eq_favoredSubUnfavoredVector_dotProduct`). -/
def favoredSubUnfavoredVector [AddCommGroupWithOne R] : Species Flavor → R :=
  ∑ s ∈ Species.flavorPair i ∩ valence h, Pi.single s 1 -
    ∑ s ∈ Species.flavorPair i \ valence h, Pi.single s 1

variable (valence h i) in
theorem favoredSubUnfavoredVector_def [AddCommGroupWithOne R] :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) =
      ∑ s ∈ Species.flavorPair i ∩ valence h, Pi.single s 1 -
        ∑ s ∈ Species.flavorPair i \ valence h, Pi.single s 1 :=
  (rfl)

/-- The entries of `favoredSubUnfavoredVector`: `1` on a valence species of the flavour, `-1` on
a non-valence species of the flavour, and `0` off the flavour. -/
@[simp]
theorem favoredSubUnfavoredVector_apply [AddCommGroupWithOne R] (s : Species Flavor) :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) s =
      if s ∈ Species.flavorPair i then (if s ∈ valence h then 1 else -1) else 0 := by
  simp only [favoredSubUnfavoredVector_def, Pi.sub_apply, Finset.sum_apply, Pi.single_apply,
    Finset.sum_ite_eq, Finset.mem_inter, Finset.mem_sdiff]
  split_ifs <;> simp_all

/-- `favoredSubUnfavoredVector` is non-zero only on the species of the flavour. -/
theorem mem_flavorPair_of_favoredSubUnfavoredVector_ne_zero [AddCommGroupWithOne R]
    {s : Species Flavor}
    (hs : (favoredSubUnfavoredVector valence h i : Species Flavor → R) s ≠ 0) :
    s ∈ Species.flavorPair i := by
  by_contra hmem
  exact hs (by simp [hmem])

/-- A map preserving addition and `1`, such as a ring homomorphism, fixes
`favoredSubUnfavoredVector`: its entries are `1`, `-1` and `0`. -/
@[simp]
theorem map_comp_favoredSubUnfavoredVector {S F : Type*} [AddCommGroupWithOne R]
    [AddCommGroupWithOne S] [FunLike F R S] [AddMonoidHomClass F R S] [OneHomClass F R S]
    (f : F) :
    f ∘ (favoredSubUnfavoredVector valence h i : Species Flavor → R) =
      favoredSubUnfavoredVector valence h i := by
  ext s
  simp only [Function.comp_apply, favoredSubUnfavoredVector_apply]
  split_ifs <;> simp

/-- Pairing with `favoredSubUnfavoredVector` sums a vector over the valence species of the flavour
and subtracts its sum over the other species of the flavour. -/
@[simp]
theorem favoredSubUnfavoredVector_dotProduct [Fintype Flavor] [NonAssocRing R]
    (v : Species Flavor → R) :
    favoredSubUnfavoredVector valence h i ⬝ᵥ v =
      ∑ s ∈ Species.flavorPair i ∩ valence h, v s -
        ∑ s ∈ Species.flavorPair i \ valence h, v s := by
  simp [favoredSubUnfavoredVector_def, sub_dotProduct, sum_dotProduct]

variable (valence D h i) in
/-- **The favoured-minus-unfavoured combination is a linear combination of the species.** It is
the pairing of `favoredSubUnfavoredVector` with the fragmentation functions of the parton species
into `h`. -/
theorem favored_sub_unfavored_eq_favoredSubUnfavoredVector_dotProduct [Fintype Flavor]
    (z Q2 : ℝ) :
    favored valence D h i z Q2 - unfavored valence D h i z Q2 =
      favoredSubUnfavoredVector valence h i ⬝ᵥ fun s => D h s z Q2 := by
  rw [favoredSubUnfavoredVector_dotProduct, favored_def, unfavored_def]

/-- When the quark of a flavour is its hadron's valence constituent and the antiquark is not,
`favoredSubUnfavoredVector` is the valence vector `q_i - qbar_i`. -/
theorem favoredSubUnfavoredVector_eq_of_quark_mem [AddCommGroupWithOne R]
    (hq : Species.quark i ∈ valence h) (hq' : Species.antiquark i ∉ valence h) :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) =
      Pi.single (Species.quark i) 1 - Pi.single (Species.antiquark i) 1 := by
  rw [favoredSubUnfavoredVector_def, Species.flavorPair_inter_of_quark_mem hq hq',
    Species.flavorPair_sdiff_of_quark_mem hq hq', Finset.sum_singleton, Finset.sum_singleton]

/-- When the antiquark of a flavour is its hadron's valence constituent and the quark is not,
`favoredSubUnfavoredVector` is the opposite `qbar_i - q_i` of the valence vector. -/
theorem favoredSubUnfavoredVector_eq_of_antiquark_mem [AddCommGroupWithOne R]
    (hq' : Species.antiquark i ∈ valence h) (hq : Species.quark i ∉ valence h) :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) =
      Pi.single (Species.antiquark i) 1 - Pi.single (Species.quark i) 1 := by
  rw [favoredSubUnfavoredVector_def, Species.flavorPair_inter_of_antiquark_mem hq' hq,
    Species.flavorPair_sdiff_of_antiquark_mem hq' hq, Finset.sum_singleton, Finset.sum_singleton]

/-- When both the quark and the antiquark of a flavour are valence constituents, as in a
flavour-neutral hadron, `favoredSubUnfavoredVector` is the total `q_i + qbar_i` of the flavour. -/
theorem favoredSubUnfavoredVector_eq_of_quark_mem_of_antiquark_mem [AddCommGroupWithOne R]
    (hq : Species.quark i ∈ valence h) (hq' : Species.antiquark i ∈ valence h) :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) =
      Pi.single (Species.quark i) 1 + Pi.single (Species.antiquark i) 1 := by
  have hsub := Species.flavorPair_subset_iff.2 ⟨hq, hq'⟩
  rw [favoredSubUnfavoredVector_def, Finset.inter_eq_left.2 hsub,
    Finset.sdiff_eq_empty_iff_subset.2 hsub, Finset.sum_empty, sub_zero, Species.sum_flavorPair]

/-- When neither the quark nor the antiquark of a flavour is a valence constituent,
`favoredSubUnfavoredVector` is the opposite `-(q_i + qbar_i)` of the total of the flavour. -/
theorem favoredSubUnfavoredVector_eq_of_quark_notMem_of_antiquark_notMem [AddCommGroupWithOne R]
    (hq : Species.quark i ∉ valence h) (hq' : Species.antiquark i ∉ valence h) :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) =
      -(Pi.single (Species.quark i) 1 + Pi.single (Species.antiquark i) 1) := by
  have hdisj := Species.disjoint_flavorPair_iff.2 ⟨hq, hq'⟩
  rw [favoredSubUnfavoredVector_def, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
    Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sum_empty, zero_sub, Species.sum_flavorPair]

/-- **At a net valence flavour the favoured-minus-unfavoured combination is non-singlet**: its
vector has vanishing quark singlet and gluon component, so under a flavour-blind evolution kernel
it does not mix with the singlet or the gluon. -/
theorem favoredSubUnfavoredVector_mem_nonSingletSector [Fintype Flavor]
    [CommRing R] (hi : IsNetValenceFlavor valence h i) :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) ∈ Species.nonSingletSector := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [favoredSubUnfavoredVector_eq_of_quark_mem hq hq']
    exact Species.single_quark_sub_single_antiquark_mem_nonSingletSector i
  · rw [favoredSubUnfavoredVector_eq_of_antiquark_mem hq' hq, ← neg_sub]
    exact neg_mem (Species.single_quark_sub_single_antiquark_mem_nonSingletSector i)

/-- Over a ring in which `2 ≠ 0`, the favoured-minus-unfavoured combination of a flavour is
non-singlet exactly at a net valence flavour. Where the quark and the antiquark are both valence
constituents, or neither is, its quark singlet is `2` or `-2`, so it is not in the non-singlet
sector. -/
theorem favoredSubUnfavoredVector_mem_nonSingletSector_iff [Fintype Flavor] [CommRing R]
    [NeZero (2 : R)] :
    (favoredSubUnfavoredVector valence h i : Species Flavor → R) ∈ Species.nonSingletSector ↔
      IsNetValenceFlavor valence h i := by
  refine ⟨fun hmem => ?_, favoredSubUnfavoredVector_mem_nonSingletSector⟩
  have hs := (Species.mem_nonSingletSector.1 hmem).1
  by_contra hi
  have hboth : (Species.quark i ∈ valence h ∧ Species.antiquark i ∈ valence h) ∨
      (Species.quark i ∉ valence h ∧ Species.antiquark i ∉ valence h) := by
    rw [isNetValenceFlavor_iff] at hi
    tauto
  rcases hboth with ⟨hq, hq'⟩ | ⟨hq, hq'⟩
  · rw [favoredSubUnfavoredVector_eq_of_quark_mem_of_antiquark_mem hq hq'] at hs
    norm_num [Species.singlet_single_quark, Species.singlet_single_antiquark] at hs
    exact two_ne_zero hs
  · rw [favoredSubUnfavoredVector_eq_of_quark_notMem_of_antiquark_notMem hq hq'] at hs
    norm_num [Species.singlet_single_quark, Species.singlet_single_antiquark] at hs
    exact two_ne_zero hs

end Vector

/-! ### Moments of the combinations -/

/-- The `z`-moment of the favoured combination is the sum of the moments of its species, when
their moment integrands are integrable. -/
theorem zMoment_favored {n : ℕ} {Q2 : ℝ}
    (hint : ∀ s ∈ Species.flavorPair i ∩ valence h,
      MeasureTheory.IntegrableOn (fun z => z ^ n * D h s z Q2) (Set.Icc 0 1)) :
    zMoment (favored valence D) n h i Q2 =
      ∑ s ∈ Species.flavorPair i ∩ valence h, zMoment D n h s Q2 := by
  simp only [zMoment, favored_def, Finset.mul_sum]
  exact MeasureTheory.integral_finsetSum _ hint

/-- The `z`-moment of the unfavoured combination is the sum of the moments of its species, when
their moment integrands are integrable. -/
theorem zMoment_unfavored {n : ℕ} {Q2 : ℝ}
    (hint : ∀ s ∈ Species.flavorPair i \ valence h,
      MeasureTheory.IntegrableOn (fun z => z ^ n * D h s z Q2) (Set.Icc 0 1)) :
    zMoment (unfavored valence D) n h i Q2 =
      ∑ s ∈ Species.flavorPair i \ valence h, zMoment D n h s Q2 := by
  simp only [zMoment, unfavored_def, Finset.mul_sum]
  exact MeasureTheory.integral_finsetSum _ hint

/-- When the quark of a flavour is its hadron's valence constituent and the antiquark is not,
the `z`-moment of the favoured combination is the quark's `z`-moment. -/
theorem zMoment_favored_of_quark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∉ valence h) (n : ℕ) (Q2 : ℝ) :
    zMoment (favored valence D) n h i Q2 = zMoment D n h (Species.quark i) Q2 := by
  unfold zMoment
  simp only [favored_eq_of_quark_mem hq hq']

/-- When the antiquark of a flavour is its hadron's valence constituent and the quark is not,
the `z`-moment of the favoured combination is the antiquark's `z`-moment. -/
theorem zMoment_favored_of_antiquark_mem (hq' : Species.antiquark i ∈ valence h)
    (hq : Species.quark i ∉ valence h) (n : ℕ) (Q2 : ℝ) :
    zMoment (favored valence D) n h i Q2 = zMoment D n h (Species.antiquark i) Q2 := by
  unfold zMoment
  simp only [favored_eq_of_antiquark_mem hq' hq]

/-- When the quark of a flavour is its hadron's valence constituent and the antiquark is not,
the `z`-moment of the unfavoured combination is the antiquark's `z`-moment. -/
theorem zMoment_unfavored_of_quark_mem (hq : Species.quark i ∈ valence h)
    (hq' : Species.antiquark i ∉ valence h) (n : ℕ) (Q2 : ℝ) :
    zMoment (unfavored valence D) n h i Q2 = zMoment D n h (Species.antiquark i) Q2 := by
  unfold zMoment
  simp only [unfavored_eq_of_quark_mem hq hq']

/-- When the antiquark of a flavour is its hadron's valence constituent and the quark is not,
the `z`-moment of the unfavoured combination is the quark's `z`-moment. -/
theorem zMoment_unfavored_of_antiquark_mem (hq' : Species.antiquark i ∈ valence h)
    (hq : Species.quark i ∉ valence h) (n : ℕ) (Q2 : ℝ) :
    zMoment (unfavored valence D) n h i Q2 = zMoment D n h (Species.quark i) Q2 := by
  unfold zMoment
  simp only [unfavored_eq_of_antiquark_mem hq' hq]

/-- The difference of the `z`-moments of the favoured and the unfavoured combination is the
pairing of `favoredSubUnfavoredVector` with the moments of the species, when the moment integrands
of the two species of the flavour are integrable. -/
theorem zMoment_favored_sub_zMoment_unfavored [Fintype Flavor] {n : ℕ} {Q2 : ℝ}
    (hint : ∀ s ∈ Species.flavorPair i,
      MeasureTheory.IntegrableOn (fun z => z ^ n * D h s z Q2) (Set.Icc 0 1)) :
    zMoment (favored valence D) n h i Q2 - zMoment (unfavored valence D) n h i Q2 =
      favoredSubUnfavoredVector valence h i ⬝ᵥ fun s => zMoment D n h s Q2 := by
  rw [zMoment_favored fun s hs => hint s (Finset.mem_inter.1 hs).1,
    zMoment_unfavored fun s hs => hint s (Finset.mem_sdiff.1 hs).1,
    favoredSubUnfavoredVector_dotProduct]

/-- At a net valence flavour, the difference of the `z`-moments of the favoured and the unfavoured
combination is the pairing of `favoredSubUnfavoredVector` with the moments of the species, with no
integrability assumption: each combination is then a single species. -/
theorem zMoment_favored_sub_zMoment_unfavored_of_isNetValenceFlavor [Fintype Flavor] {n : ℕ}
    {Q2 : ℝ} (hi : IsNetValenceFlavor valence h i) :
    zMoment (favored valence D) n h i Q2 - zMoment (unfavored valence D) n h i Q2 =
      favoredSubUnfavoredVector valence h i ⬝ᵥ fun s => zMoment D n h s Q2 := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩ <;>
    simp [hq, hq', zMoment_favored_of_quark_mem, zMoment_unfavored_of_quark_mem,
      zMoment_favored_of_antiquark_mem, zMoment_unfavored_of_antiquark_mem,
      favoredSubUnfavoredVector_eq_of_quark_mem, favoredSubUnfavoredVector_eq_of_antiquark_mem]

/-! ### Reindexing the combinations by conjugation -/

/-- On a net valence flavour, conjugating the parton index carries the favoured combination to the
unfavoured one. -/
theorem favored_partonConj_eq_unfavored (hi : IsNetValenceFlavor valence h i) (z Q2 : ℝ) :
    favored valence (partonConj D) h i z Q2 = unfavored valence D h i z Q2 := by
  rw [favored_def, unfavored_def, ← hi.image_conj_inter_valence_eq_sdiff,
    Finset.sum_image Species.conj_involutive.injective.injOn]
  simp only [partonConj_apply]

/-- On a net valence flavour, conjugating the parton index carries the unfavoured combination to
the favoured one. -/
theorem unfavored_partonConj_eq_favored (hi : IsNetValenceFlavor valence h i) (z Q2 : ℝ) :
    unfavored valence (partonConj D) h i z Q2 = favored valence D h i z Q2 := by
  have := favored_partonConj_eq_unfavored (D := partonConj D) hi z Q2
  rwa [partonConj_partonConj, eq_comm] at this

/-- For a family invariant under `(τ, σ)`, a valence assignment compatible with `(τ, σ)`, and a map
`σ` carrying the two species of the flavour `i` onto those of the flavour `j`, the
favoured combination of `j` in the image hadron is the favoured combination of `i` in the hadron. -/
theorem favored_eq_of_invariant {τ : Hadron → Hadron} {σ : Species Flavor → Species Flavor}
    {j : Flavor} (hv : ValenceInvariant valence τ σ)
    (hpair : (Species.flavorPair i).image σ = Species.flavorPair j)
    (hD : Invariant τ σ D)
    (h : Hadron) (z Q2 : ℝ) : favored valence D (τ h) j z Q2 = favored valence D h i z Q2 := by
  rw [favored_def, favored_def, ← hpair, ← hv.image_inter_valence,
    hD.sum_image ((Species.injOn_of_image_flavorPair hpair).mono
      (Finset.coe_subset.2 Finset.inter_subset_left))]

/-- For a family invariant under `(τ, σ)`, a valence assignment compatible with `(τ, σ)`, and a map
`σ` carrying the two species of the flavour `i` onto those of the flavour `j`, the
unfavoured combination of `j` in the image hadron is the unfavoured combination of `i` in the
hadron. -/
theorem unfavored_eq_of_invariant {τ : Hadron → Hadron} {σ : Species Flavor → Species Flavor}
    {j : Flavor} (hv : ValenceInvariant valence τ σ)
    (hpair : (Species.flavorPair i).image σ = Species.flavorPair j)
    (hD : Invariant τ σ D)
    (h : Hadron) (z Q2 : ℝ) : unfavored valence D (τ h) j z Q2 = unfavored valence D h i z Q2 := by
  rw [unfavored_def, unfavored_def, ← hpair, ← hv.image_sdiff_valence,
    hD.sum_image ((Species.injOn_of_image_flavorPair hpair).mono
      (Finset.coe_subset.2 Finset.sdiff_subset))]

/-- Under charge-conjugation invariance for the antiparticle map `τ`, for a valence assignment
compatible with taking the antiparticle, a hadron and its antiparticle have the same favoured
combination at every flavour. -/
theorem favored_conj_of_isChargeConjInvariant {τ : Hadron → Hadron}
    (hv : ValenceInvariant valence τ Species.conj) (hCC : IsChargeConjInvariant τ D) (h : Hadron)
    (i : Flavor) (z Q2 : ℝ) : favored valence D (τ h) i z Q2 = favored valence D h i z Q2 :=
  favored_eq_of_invariant hv (Species.image_conj_flavorPair i) hCC h z Q2

/-- Under charge-conjugation invariance for the antiparticle map `τ`, for a valence assignment
compatible with taking the antiparticle, a hadron and its antiparticle have the same unfavoured
combination at every flavour. -/
theorem unfavored_conj_of_isChargeConjInvariant {τ : Hadron → Hadron}
    (hv : ValenceInvariant valence τ Species.conj) (hCC : IsChargeConjInvariant τ D) (h : Hadron)
    (i : Flavor) (z Q2 : ℝ) : unfavored valence D (τ h) i z Q2 = unfavored valence D h i z Q2 :=
  unfavored_eq_of_invariant hv (Species.image_conj_flavorPair i) hCC h z Q2

/-- Under flavour-symmetry invariance for `(τ, ρ)`, for a valence assignment compatible with the
symmetry, the favoured combination of the relabelled flavour in the image hadron is the favoured
combination of the flavour in the hadron. -/
theorem favored_map_of_isFlavorSymmetryInvariant {τ : Hadron → Hadron} {ρ : Flavor → Flavor}
    (hv : ValenceInvariant valence τ (Species.map ρ))
    (hFS : IsFlavorSymmetryInvariant τ ρ D) (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    favored valence D (τ h) (ρ i) z Q2 = favored valence D h i z Q2 :=
  favored_eq_of_invariant hv (Species.image_map_flavorPair ρ i) hFS h z Q2

/-- Under flavour-symmetry invariance for `(τ, ρ)`, for a valence assignment compatible with the
symmetry, the unfavoured combination of the relabelled flavour in the image hadron is the
unfavoured combination of the flavour in the hadron. -/
theorem unfavored_map_of_isFlavorSymmetryInvariant {τ : Hadron → Hadron} {ρ : Flavor → Flavor}
    (hv : ValenceInvariant valence τ (Species.map ρ))
    (hFS : IsFlavorSymmetryInvariant τ ρ D) (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    unfavored valence D (τ h) (ρ i) z Q2 = unfavored valence D h i z Q2 :=
  unfavored_eq_of_invariant hv (Species.image_map_flavorPair ρ i) hFS h z Q2

/-! ### An explicit family -/

/-- An explicit fragmentation family for a valence assignment: it takes the value `2 z` on the
valence species of a hadron and `1 - z` on every other species, cut off outside the unit interval.
It satisfies `Assumptions`, it is invariant under every symmetry the valence assignment is
compatible with (`invariant_valenceStepFrag`), so in particular it is charge-conjugation
invariant for a valence assignment compatible with taking the antiparticle, and it separates the
favoured from the unfavoured combination of every net valence flavour. -/
def valenceStepFrag (valence : Hadron → Finset (Species Flavor)) : Frag Hadron (Species Flavor) :=
  indicatorUnitInterval fun h s z _ => if s ∈ valence h then 2 * z else 1 - z

theorem valenceStepFrag_def (valence : Hadron → Finset (Species Flavor)) :
    valenceStepFrag valence
      = indicatorUnitInterval fun h s z _ => if s ∈ valence h then 2 * z else 1 - z :=
  (rfl)

/-- On the unit interval, `valenceStepFrag` is `2 z` on a valence species. -/
theorem valenceStepFrag_apply_of_mem (valence : Hadron → Finset (Species Flavor)) {h : Hadron}
    {s : Species Flavor} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ valence h) (Q2 : ℝ) :
    valenceStepFrag valence h s z Q2 = 2 * z := by
  rw [valenceStepFrag_def, indicatorUnitInterval_of_mem _ hz, ite_eq_left hs]

/-- On the unit interval, `valenceStepFrag` is `1 - z` off the valence species. -/
theorem valenceStepFrag_apply_of_notMem (valence : Hadron → Finset (Species Flavor)) {h : Hadron}
    {s : Species Flavor} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hs : s ∉ valence h) (Q2 : ℝ) :
    valenceStepFrag valence h s z Q2 = 1 - z := by
  rw [valenceStepFrag_def, indicatorUnitInterval_of_mem _ hz, ite_eq_right hs]

/-- `valenceStepFrag` is a fragmentation family: it is supported in, and non-negative on, the
unit interval. -/
theorem assumptions_valenceStepFrag (valence : Hadron → Finset (Species Flavor)) :
    Assumptions (valenceStepFrag valence) := by
  refine assumptions_indicatorUnitInterval fun h s z Q2 hz₀ hz₁ => ?_
  split
  · positivity
  · linarith

/-- `valenceStepFrag` is invariant under a map of the hadrons and a map of the species exactly
because the valence assignment is. -/
theorem invariant_valenceStepFrag (valence : Hadron → Finset (Species Flavor))
    {τ : Hadron → Hadron} {σ : Species Flavor → Species Flavor}
    (hv : ValenceInvariant valence τ σ) :
    Invariant τ σ (valenceStepFrag valence) := by
  rw [invariant_def, valenceStepFrag_def, comap_indicatorUnitInterval]
  congr 1
  funext h s z _
  simp only [comap_apply, hv.mem_iff]

/-- On a net valence flavour the favoured combination of `valenceStepFrag` is `2 z`. -/
theorem favored_valenceStepFrag (hi : IsNetValenceFlavor valence h i) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    favored valence (valenceStepFrag valence) h i z Q2 = 2 * z := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [favored_eq_of_quark_mem hq hq', valenceStepFrag_apply_of_mem valence hz hq]
  · rw [favored_eq_of_antiquark_mem hq' hq, valenceStepFrag_apply_of_mem valence hz hq']

/-- On a net valence flavour the unfavoured combination of `valenceStepFrag` is `1 - z`. -/
theorem unfavored_valenceStepFrag (hi : IsNetValenceFlavor valence h i) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    unfavored valence (valenceStepFrag valence) h i z Q2 = 1 - z := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [unfavored_eq_of_quark_mem hq hq', valenceStepFrag_apply_of_notMem valence hz hq']
  · rw [unfavored_eq_of_antiquark_mem hq' hq, valenceStepFrag_apply_of_notMem valence hz hq]

/-- On a net valence flavour, the favoured and the unfavoured combination of `valenceStepFrag` are
different functions of the momentum fraction and the scale: at `z = 1/2` the favoured combination
is `1` and the unfavoured one is `1/2`. For a valence assignment compatible with a symmetry,
`valenceStepFrag` is invariant under it (`invariant_valenceStepFrag`), so such an invariance does
not identify the two combinations; for the pion triplet this is
`exists_isChargeConjInvariant_and_isFlavorSymmetryInvariant_favored_ne_unfavored`, in the module
`EpsilonEridani.Particles.Fragmentation.Pion`. -/
theorem favored_valenceStepFrag_ne_unfavored (hi : IsNetValenceFlavor valence h i) :
    favored valence (valenceStepFrag valence) h i
      ≠ unfavored valence (valenceStepFrag valence) h i := by
  intro heq
  have h₁ := congr_fun (congr_fun heq (1 / 2)) 0
  rw [favored_valenceStepFrag hi (by norm_num), unfavored_valenceStepFrag hi (by norm_num)] at h₁
  norm_num at h₁

/-- An explicit fragmentation family for a valence assignment and a flavour `j`: it takes the value
`2 z` on the species of flavour `j` that are valence constituents of a hadron, `0` on the species
of flavour `j` that are not, and `1` on every other species, cut off outside the unit interval. It
satisfies `Assumptions`, it is invariant under every symmetry the valence assignment is compatible
with that carries the two species of `j` onto themselves (`invariant_flavorStepFrag`), and on net
valence flavours its combinations at `j` differ from those at every other flavour. -/
def flavorStepFrag (valence : Hadron → Finset (Species Flavor)) (j : Flavor) :
    Frag Hadron (Species Flavor) :=
  indicatorUnitInterval fun h s z _ =>
    if s ∈ Species.flavorPair j then (if s ∈ valence h then 2 * z else 0) else 1

theorem flavorStepFrag_def (valence : Hadron → Finset (Species Flavor)) (j : Flavor) :
    flavorStepFrag valence j = indicatorUnitInterval fun h s z _ =>
      if s ∈ Species.flavorPair j then (if s ∈ valence h then 2 * z else 0) else 1 :=
  (rfl)

/-- On the unit interval, `flavorStepFrag` is `2 z` on a valence species of the flavour `j`. -/
theorem flavorStepFrag_apply_of_mem_of_mem (valence : Hadron → Finset (Species Flavor))
    {j : Flavor} {h : Hadron} {s : Species Flavor} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hj : s ∈ Species.flavorPair j) (hs : s ∈ valence h) (Q2 : ℝ) :
    flavorStepFrag valence j h s z Q2 = 2 * z := by
  rw [flavorStepFrag_def, indicatorUnitInterval_of_mem _ hz, ite_eq_left hj, ite_eq_left hs]

/-- On the unit interval, `flavorStepFrag` is `0` on a non-valence species of the flavour `j`. -/
theorem flavorStepFrag_apply_of_mem_of_notMem (valence : Hadron → Finset (Species Flavor))
    {j : Flavor} {h : Hadron} {s : Species Flavor} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hj : s ∈ Species.flavorPair j) (hs : s ∉ valence h) (Q2 : ℝ) :
    flavorStepFrag valence j h s z Q2 = 0 := by
  rw [flavorStepFrag_def, indicatorUnitInterval_of_mem _ hz, ite_eq_left hj, ite_eq_right hs]

/-- On the unit interval, `flavorStepFrag` is `1` on a species not of the flavour `j`. -/
theorem flavorStepFrag_apply_of_notMem (valence : Hadron → Finset (Species Flavor))
    {j : Flavor} {h : Hadron} {s : Species Flavor} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hj : s ∉ Species.flavorPair j) (Q2 : ℝ) :
    flavorStepFrag valence j h s z Q2 = 1 := by
  rw [flavorStepFrag_def, indicatorUnitInterval_of_mem _ hz, ite_eq_right hj]

/-- `flavorStepFrag` is a fragmentation family: it is supported in, and non-negative on, the unit
interval. -/
theorem assumptions_flavorStepFrag (valence : Hadron → Finset (Species Flavor)) (j : Flavor) :
    Assumptions (flavorStepFrag valence j) := by
  refine assumptions_indicatorUnitInterval fun h s z Q2 hz₀ _ => ?_
  split_ifs <;> positivity

/-- `flavorStepFrag` is invariant under a symmetry compatible with the valence assignment that
carries the two species of the flavour `j` onto themselves. -/
theorem invariant_flavorStepFrag (valence : Hadron → Finset (Species Flavor)) {j : Flavor}
    {τ : Hadron → Hadron} {σ : Species Flavor → Species Flavor}
    (hv : ValenceInvariant valence τ σ)
    (hσ : ∀ s, σ s ∈ Species.flavorPair j ↔ s ∈ Species.flavorPair j) :
    Invariant τ σ (flavorStepFrag valence j) := by
  rw [invariant_def, flavorStepFrag_def, comap_indicatorUnitInterval]
  congr 1
  funext h s z _
  simp only [comap_apply, hv.mem_iff, hσ]

/-- When `j` is a net valence flavour, the favoured combination of `flavorStepFrag` at `j` is
`2 z`. -/
theorem favored_flavorStepFrag_self {j : Flavor} (hj : IsNetValenceFlavor valence h j) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    favored valence (flavorStepFrag valence j) h j z Q2 = 2 * z := by
  rcases isNetValenceFlavor_iff.1 hj with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [favored_eq_of_quark_mem hq hq',
      flavorStepFrag_apply_of_mem_of_mem valence hz (by simp) hq]
  · rw [favored_eq_of_antiquark_mem hq' hq,
      flavorStepFrag_apply_of_mem_of_mem valence hz (by simp) hq']

/-- When `j` is a net valence flavour, the unfavoured combination of `flavorStepFrag` at `j` is
`0`. -/
theorem unfavored_flavorStepFrag_self {j : Flavor} (hj : IsNetValenceFlavor valence h j) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    unfavored valence (flavorStepFrag valence j) h j z Q2 = 0 := by
  rcases isNetValenceFlavor_iff.1 hj with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [unfavored_eq_of_quark_mem hq hq',
      flavorStepFrag_apply_of_mem_of_notMem valence hz (by simp) hq']
  · rw [unfavored_eq_of_antiquark_mem hq' hq,
      flavorStepFrag_apply_of_mem_of_notMem valence hz (by simp) hq]

/-- On a net valence flavour `i` other than `j`, the favoured combination of `flavorStepFrag` is
`1`. -/
theorem favored_flavorStepFrag_of_ne {j : Flavor} (hi : IsNetValenceFlavor valence h i)
    (hij : i ≠ j) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    favored valence (flavorStepFrag valence j) h i z Q2 = 1 := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [favored_eq_of_quark_mem hq hq', flavorStepFrag_apply_of_notMem valence hz (by simp [hij])]
  · rw [favored_eq_of_antiquark_mem hq' hq,
      flavorStepFrag_apply_of_notMem valence hz (by simp [hij])]

/-- On a net valence flavour `i` other than `j`, the unfavoured combination of `flavorStepFrag` is
`1`. -/
theorem unfavored_flavorStepFrag_of_ne {j : Flavor} (hi : IsNetValenceFlavor valence h i)
    (hij : i ≠ j) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    unfavored valence (flavorStepFrag valence j) h i z Q2 = 1 := by
  rcases isNetValenceFlavor_iff.1 hi with ⟨hq, hq'⟩ | ⟨hq', hq⟩
  · rw [unfavored_eq_of_quark_mem hq hq',
      flavorStepFrag_apply_of_notMem valence hz (by simp [hij])]
  · rw [unfavored_eq_of_antiquark_mem hq' hq,
      flavorStepFrag_apply_of_notMem valence hz (by simp [hij])]

/-- For net valence flavours `i ≠ j`, the favoured combination of `flavorStepFrag` at `i` differs
from that at `j`, in any two hadrons: at `z = 0` the first is `1` and the second is `0`. -/
theorem favored_flavorStepFrag_ne_of_ne {j : Flavor} {h' : Hadron}
    (hi : IsNetValenceFlavor valence h i) (hj : IsNetValenceFlavor valence h' j) (hij : i ≠ j) :
    favored valence (flavorStepFrag valence j) h i
      ≠ favored valence (flavorStepFrag valence j) h' j := by
  intro heq
  have h₀ := congr_fun (congr_fun heq 0) 0
  rw [favored_flavorStepFrag_of_ne hi hij (by norm_num),
    favored_flavorStepFrag_self hj (by norm_num)] at h₀
  norm_num at h₀

/-- For net valence flavours `i ≠ j`, the unfavoured combination of `flavorStepFrag` at `i`
differs from that at `j`, in any two hadrons: at `z = 0` the first is `1` and the second is `0`. -/
theorem unfavored_flavorStepFrag_ne_of_ne {j : Flavor} {h' : Hadron}
    (hi : IsNetValenceFlavor valence h i) (hj : IsNetValenceFlavor valence h' j) (hij : i ≠ j) :
    unfavored valence (flavorStepFrag valence j) h i
      ≠ unfavored valence (flavorStepFrag valence j) h' j := by
  intro heq
  have h₀ := congr_fun (congr_fun heq 0) 0
  rw [unfavored_flavorStepFrag_of_ne hi hij (by norm_num),
    unfavored_flavorStepFrag_self hj (by norm_num)] at h₀
  norm_num at h₀

end Fragmentation
end Particles
end EpsilonEridani
