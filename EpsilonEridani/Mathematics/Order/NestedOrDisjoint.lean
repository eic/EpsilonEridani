/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Order.NestedOrDisjoint
import Mathlib.Order.Minimal

/-!
# The order structure of a laminar family

A laminar family in a partial order with a bottom element is a set whose elements are pairwise
nested or disjoint (`TauCeti.NestedOrDisjoint`). Its elements lying above a given non-bottom
element form a chain, so the Hasse diagram of the family does not branch upwards, and its
distinct maximal elements are disjoint. For laminar families of subgraphs these are the facts
behind the name "forest" in Zimmermann's forest formula.

## Main statements

* `Set.Pairwise.isChain_setOf_le`, `Set.Pairwise.eq_of_covBy`: the elements of a laminar family
  above a non-bottom element form a chain, so a non-bottom element has at most one immediate
  successor in the family.
* `Set.Pairwise.disjoint_of_maximal`, `Set.Pairwise.pairwiseDisjoint_setOf_maximal`: the maximal
  elements of a laminar family are pairwise disjoint.
* `Set.PairwiseDisjoint.eq_of_le_of_le`: a non-bottom element lies below at most one element of
  a pairwise disjoint family.

## References

* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Section 2.2.
-/

public section

open TauCeti

namespace Set.Pairwise

variable {α : Type*} [PartialOrder α] [OrderBot α] {F : Set α} {a b : α}

/-- In a laminar family, the elements above a non-bottom element form a chain. -/
theorem isChain_setOf_le (hF : F.Pairwise NestedOrDisjoint) (ha : a ≠ ⊥) :
    IsChain (· ≤ ·) {b ∈ F | a ≤ b} := by
  rintro b ⟨hb, hab⟩ c ⟨hc, hac⟩ hne
  rcases nestedOrDisjoint_def.mp (hF hb hc hne) with hle | hle | hd
  · exact .inl hle
  · exact .inr hle
  · exact (ha (disjoint_self.mp (hd.mono hab hac))).elim

/-- In a laminar family, a non-bottom element has at most one immediate successor, so that the
Hasse diagram of the family does not branch upwards. -/
theorem eq_of_covBy (hF : F.Pairwise NestedOrDisjoint) {a b c : F} (ha : (a : α) ≠ ⊥)
    (hab : a ⋖ b) (hac : a ⋖ c) : b = c := by
  have hb : (b : α) ∈ {d ∈ F | (a : α) ≤ d} := ⟨b.property, hab.le⟩
  have hc : (c : α) ∈ {d ∈ F | (a : α) ≤ d} := ⟨c.property, hac.le⟩
  rcases (hF.isChain_setOf_le ha).total hb hc with hbc | hcb
  · exact (Subtype.coe_le_coe.mp hbc).lt_or_eq.resolve_left (hac.2 hab.lt)
  · exact ((Subtype.coe_le_coe.mp hcb).lt_or_eq.resolve_left (hab.2 hac.lt)).symm

/-- Distinct maximal elements of a laminar family are disjoint. -/
theorem disjoint_of_maximal (hF : F.Pairwise NestedOrDisjoint) (ha : Maximal (· ∈ F) a)
    (hb : Maximal (· ∈ F) b) (hne : a ≠ b) : Disjoint a b := by
  rcases nestedOrDisjoint_def.mp (hF ha.prop hb.prop hne) with hle | hle | hd
  · exact (hne (ha.eq_of_le hb.prop hle)).elim
  · exact (hne (hb.eq_of_le ha.prop hle).symm).elim
  · exact hd

/-- The maximal elements of a laminar family are pairwise disjoint. -/
theorem pairwiseDisjoint_setOf_maximal (hF : F.Pairwise NestedOrDisjoint) :
    {a | Maximal (· ∈ F) a}.PairwiseDisjoint id := fun _ ha _ hb hne =>
  hF.disjoint_of_maximal ha hb hne

end Set.Pairwise

namespace Set.PairwiseDisjoint

variable {α : Type*} [PartialOrder α] [OrderBot α] {M : Set α} {a b c : α}

/-- A non-bottom element lies below at most one element of a pairwise disjoint family. -/
theorem eq_of_le_of_le (hM : M.PairwiseDisjoint id) (ha : a ≠ ⊥) (hb : b ∈ M) (hc : c ∈ M)
    (hab : a ≤ b) (hac : a ≤ c) : b = c :=
  hM.elim hb hc fun hd => ha (disjoint_self.mp (hd.mono hab hac))

end Set.PairwiseDisjoint
