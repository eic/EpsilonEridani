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
distinct maximal elements are disjoint. Conversely, assembling a pairwise disjoint family of
non-bottom elements from a family of non-bottom elements strictly inside each of its members
recovers the original data: the maximal elements of the union are the outer family, and the
elements of the union strictly inside each member are the corresponding inner family.
For laminar families of subgraphs these are the facts behind the name "forest" in Zimmermann's
forest formula.

## Main statements

* `Set.Pairwise.isChain_setOf_le`, `Set.Pairwise.eq_of_covBy`: the elements of a laminar family
  above a non-bottom element form a chain, so a non-bottom element has at most one immediate
  successor in the family.
* `Set.Pairwise.disjoint_of_maximal`, `Set.Pairwise.pairwiseDisjoint_setOf_maximal`: the maximal
  elements of a laminar family are pairwise disjoint.
* `Set.PairwiseDisjoint.setOf_maximal_union_iUnion_eq`,
  `Set.PairwiseDisjoint.setOf_lt_union_iUnion_eq`: a pairwise disjoint family `M` of non-bottom
  elements, assembled from families `Φ γ` of non-bottom elements strictly inside each `γ ∈ M`,
  is recovered from the union `M ∪ ⋃ γ, Φ γ`: its maximal elements are `M`, and its elements
  strictly inside `γ ∈ M` are `Φ γ`.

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

variable {α : Type*} [SemilatticeInf α] [OrderBot α] {M : Set α} {Φ : M → Set α}

/-- The maximal elements of `M ∪ ⋃ γ, Φ γ` are the elements of `M`, for a pairwise disjoint family
`M` of non-bottom elements and a family `Φ γ` of elements strictly inside each `γ ∈ M`. -/
theorem setOf_maximal_union_iUnion_eq (hdisj : M.PairwiseDisjoint id)
    (hne : ∀ γ ∈ M, γ ≠ ⊥) (hlt : ∀ γ : M, ∀ δ ∈ Φ γ, δ < (γ : α)) :
    {γ | Maximal (· ∈ M ∪ ⋃ γ, Φ γ) γ} = M := by
  ext γ
  refine ⟨fun hγ => ?_, fun hγ => ⟨.inl hγ, fun ε hε hle => ?_⟩⟩
  · rcases hγ.prop with hγM | hγΦ
    · exact hγM
    · obtain ⟨γ', hγ'⟩ := mem_iUnion.mp hγΦ
      exact ((hlt γ' γ hγ').ne (hγ.eq_of_le (.inl γ'.property) (hlt γ' γ hγ').le)).elim
  · rcases hε with hε | hε
    · exact (hdisj.eq_of_le hγ hε (hne γ hγ) hle).ge
    · obtain ⟨γ', hε⟩ := mem_iUnion.mp hε
      have hεγ' := (hlt γ' ε hε).le
      exact hεγ'.trans (hdisj.eq_of_le hγ γ'.property (hne γ hγ) (hle.trans hεγ')).ge

/-- The elements of `M ∪ ⋃ γ, Φ γ` strictly inside `γ ∈ M` are those of `Φ γ`, for a pairwise
disjoint family `M` of non-bottom elements and families `Φ γ` of non-bottom elements strictly
inside each `γ ∈ M`. -/
theorem setOf_lt_union_iUnion_eq (hdisj : M.PairwiseDisjoint id)
    (hne : ∀ γ ∈ M, γ ≠ ⊥) (hlt : ∀ γ : M, ∀ δ ∈ Φ γ, δ < (γ : α) ∧ δ ≠ ⊥) (γ : M) :
    {δ ∈ M ∪ ⋃ γ, Φ γ | δ < γ} = Φ γ := by
  ext δ
  refine ⟨fun ⟨hδ, hlt'⟩ => ?_, fun hδ => ⟨.inr (mem_iUnion.mpr ⟨γ, hδ⟩), (hlt γ δ hδ).1⟩⟩
  rcases hδ with hδ | hδ
  · exact (hlt'.ne (hdisj.eq_of_le hδ γ.property (hne δ hδ) hlt'.le)).elim
  · obtain ⟨γ', hδ'⟩ := mem_iUnion.mp hδ
    obtain rfl : γ' = γ :=
      Subtype.ext (hdisj.elim' γ'.property γ.property
        (ne_bot_of_le_ne_bot (hlt γ' δ hδ').2 (le_inf (hlt γ' δ hδ').1.le hlt'.le)))
    exact hδ'

end Set.PairwiseDisjoint
