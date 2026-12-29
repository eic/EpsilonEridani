/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.SetNotation

/-!
# Assembling a pairwise disjoint family with families strictly inside its members

A pairwise disjoint family `M` of non-bottom elements, assembled with families `Φ γ` of
non-bottom elements strictly inside each `γ ∈ M`, is recovered from the union `M ∪ ⋃ γ, Φ γ`:
its maximal elements are `M`, and its elements strictly inside `γ ∈ M` are `Φ γ`. For laminar
families of subgraphs this is the decomposition of a forest into its maximal elements and the
forests strictly inside them, in Zimmermann's forest formula.

## Main statements

* `Set.PairwiseDisjoint.setOf_maximal_union_iUnion_eq`: the maximal elements of
  `M ∪ ⋃ γ, Φ γ` are the elements of `M`.
* `Set.PairwiseDisjoint.setOf_lt_union_iUnion_eq`: the elements of `M ∪ ⋃ γ, Φ γ` strictly
  inside `γ ∈ M` are those of `Φ γ`.
* `Set.PairwiseDisjoint.le_or_disjoint_of_exists_le`: an element below some member of a pairwise
  disjoint family is below a given member or disjoint from it.
* `Set.PairwiseDisjoint.iUnion_of_forall_le`: pairwise disjoint families `Φ γ` below the members
  `γ` of a pairwise disjoint family have a pairwise disjoint union.
* `Set.PairwiseDisjoint.setOf_le_iUnion_eq`: for families `Φ γ` of non-bottom elements below the
  members `γ` of a pairwise disjoint family, the elements of `⋃ γ, Φ γ` below `γ` are those of
  `Φ γ`.
-/

public section

namespace Set.PairwiseDisjoint

/-- An element below some member of a pairwise disjoint family is below a given member of the family
or disjoint from it. -/
theorem le_or_disjoint_of_exists_le {α : Type*} [PartialOrder α] [OrderBot α] {N : Set α} {a b : α}
    (hN : N.PairwiseDisjoint id) (ha : ∃ c ∈ N, a ≤ c) (hb : b ∈ N) : a ≤ b ∨ Disjoint a b := by
  obtain ⟨c, hc, hle⟩ := ha
  rcases eq_or_ne c b with rfl | hne
  · exact .inl hle
  · exact .inr ((hN hc hb hne).mono_left hle)

/-- The union of pairwise disjoint families `Φ b` of elements below the members `b` of a pairwise
disjoint family is pairwise disjoint. -/
theorem iUnion_of_forall_le {α : Type*} [PartialOrder α] [OrderBot α] {N : Set α} {Φ : N → Set α}
    (hN : N.PairwiseDisjoint id) (hΦ : ∀ b, (Φ b).PairwiseDisjoint id)
    (hle : ∀ b, ∀ a ∈ Φ b, a ≤ (b : α)) : (⋃ b, Φ b).PairwiseDisjoint id := by
  intro a ha a' ha' hne
  obtain ⟨b, ha⟩ := mem_iUnion.mp ha
  obtain ⟨b', ha'⟩ := mem_iUnion.mp ha'
  rcases eq_or_ne b b' with rfl | h
  · exact hΦ b ha ha' hne
  · exact (hN b.property b'.property (Subtype.coe_ne_coe.mpr h)).mono (hle b a ha) (hle b' a' ha')

/-- The elements of `⋃ b, Φ b` below a member `b` of a pairwise disjoint family are those of `Φ b`,
for families `Φ b` of non-bottom elements below each member `b`. -/
theorem setOf_le_iUnion_eq {α : Type*} [PartialOrder α] [OrderBot α] {N : Set α} {Φ : N → Set α}
    (hN : N.PairwiseDisjoint id) (hΦ : ∀ b, ∀ a ∈ Φ b, a ≤ (b : α) ∧ a ≠ ⊥) (b : N) :
    {a ∈ ⋃ b, Φ b | a ≤ b} = Φ b := by
  ext a
  refine ⟨fun ⟨ha, hle⟩ => ?_, fun ha => ⟨mem_iUnion.mpr ⟨b, ha⟩, (hΦ b a ha).1⟩⟩
  obtain ⟨b', ha⟩ := mem_iUnion.mp ha
  obtain ⟨hle', hbot⟩ := hΦ b' a ha
  obtain rfl : b' = b := Subtype.ext <| hN.elim b'.property b.property fun hd =>
    hbot (le_bot_iff.mp (hd hle' hle))
  exact ha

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
  · exact (hdisj.setOf_le_iUnion_eq (fun γ δ hδ => ⟨(hlt γ δ hδ).1.le, (hlt γ δ hδ).2⟩) γ).subset
      ⟨hδ, hlt'.le⟩

end Set.PairwiseDisjoint
