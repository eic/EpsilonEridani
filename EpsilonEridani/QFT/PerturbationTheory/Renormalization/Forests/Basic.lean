/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.OneParticleIrreducible
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SuperficialDegree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Lattice
public import EpsilonEridani.Mathematics.Order.NestedOrDisjoint
import EpsilonEridani.Mathematics.Graph.Subgraph
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.NormNum.Basic

/-!
# Renormalisation parts and forests

Let `ω` assign to each subgraph its superficial degree of divergence, for instance
`fun γ => FeynmanIntegrals.superficialDegree d γ ν` for a scalar theory. A *renormalisation
part* of a graph `G` is a one-particle-irreducible subgraph `γ ≤ G` with at least one internal
line and `ω γ ≥ 0`; the requirement of an internal line excludes the bare vertex, the only
one-particle-irreducible graph without one. Two subgraphs are *disjoint* when they share no
vertex, which is `Disjoint` in the subgraph order (`Graph.disjoint_iff`); they are *nested or
disjoint* (`TauCeti.NestedOrDisjoint`) when one contains the other or they are disjoint, and
*overlapping* otherwise.

A *forest* of `G` is a set of renormalisation parts of `G`, any two of which are nested or
disjoint (`IsZimmermannForest`); it is a forest in Zimmermann's sense, not an acyclic graph
(`Graph.IsForest`), hence the name. It is *normal* if it does not contain `G` and *full* if it
does. Forests index the subtractions of Zimmermann's forest formula, and the decomposition of a
normal forest proved here is the bijection that turns the forest sum into the recursive
R-operation of Bogoliubov and Parasiuk.

## Main definitions

* `IsRenormalizationPart ω G γ`: `γ` is a renormalisation part of `G`.
* `IsZimmermannForest ω G F`, `IsNormalForest ω G F`, `IsFullForest ω G F`: forests of `G`.

## Main statements

* `IsZimmermannForest.finite`, `finite_setOf_isZimmermannForest`: a finite graph has finitely
  many forests, each of them finite.
* `IsZimmermannForest.isChain_setOf_le`, `IsZimmermannForest.eq_of_covBy`: the elements of a
  forest containing a given element form a chain, so every element has at most one immediate
  successor in the forest; this is the property that the name "forest" records.
* `IsNormalForest.setOf_maximal`: the maximal elements of a normal forest form a normal forest of
  pairwise disjoint parts.
* `normalForestEquivFullForest`: when `G` is itself a renormalisation part, `F ↦ insert G F`
  is a bijection from normal to full forests, with inverse `F ↦ F \ {G}`.
* `normalForestEquivSigma`: a normal forest of a finite graph is the same as a normal forest
  `M` of pairwise disjoint parts (its maximal elements) together with a normal forest of each
  element of `M` (the elements of the forest strictly inside it). By
  `isNormalForest_and_pairwiseDisjoint_iff`, such an `M` is just a set of pairwise disjoint proper
  renormalisation parts.
* `isRenormalizationPart_banana_pair`, `not_isZimmermannForest_banana_pair_pair`: the two-line
  subgraphs of the sunset graph of `φ⁴` theory are overlapping renormalisation parts.

## References

* W. Zimmermann, *Convergence of Bogoliubov's method of renormalization in momentum space*,
  Commun. Math. Phys. **15** (1969) 208–234, §2.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), §5.7.
-/

public section

open Set TauCeti
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {α β : Type*} {ω : Graph α β → ℝ} {G G' γ δ : Graph α β} {F F' : Set (Graph α β)}

/-! ### Renormalisation parts -/

/-- A renormalisation part of `G`, for the superficial degree of divergence `ω`, is a
one-particle-irreducible subgraph of `G` with at least one internal line and non-negative
degree. -/
def IsRenormalizationPart (ω : Graph α β → ℝ) (G γ : Graph α β) : Prop :=
  γ ≤ G ∧ γ.IsOneParticleIrreducible ∧ E(γ).Nonempty ∧ 0 ≤ ω γ

theorem isRenormalizationPart_iff : IsRenormalizationPart ω G γ ↔
    γ ≤ G ∧ γ.IsOneParticleIrreducible ∧ E(γ).Nonempty ∧ 0 ≤ ω γ := Iff.rfl

theorem IsRenormalizationPart.le (h : IsRenormalizationPart ω G γ) : γ ≤ G := h.1

theorem IsRenormalizationPart.isOneParticleIrreducible (h : IsRenormalizationPart ω G γ) :
    γ.IsOneParticleIrreducible := h.2.1

theorem IsRenormalizationPart.edgeSet_nonempty (h : IsRenormalizationPart ω G γ) :
    E(γ).Nonempty := h.2.2.1

theorem IsRenormalizationPart.nonneg (h : IsRenormalizationPart ω G γ) : 0 ≤ ω γ := h.2.2.2

/-- A renormalisation part has a vertex. -/
theorem IsRenormalizationPart.vertexSet_nonempty (h : IsRenormalizationPart ω G γ) :
    V(γ).Nonempty :=
  h.isOneParticleIrreducible.connected.nonempty

theorem IsRenormalizationPart.ne_bot (h : IsRenormalizationPart ω G γ) : γ ≠ ⊥ :=
  Graph.ne_bot_iff.mpr h.vertexSet_nonempty

/-- Two graphs that both contain a renormalisation part are not disjoint (a renormalisation part
is not disjoint from itself). -/
theorem IsRenormalizationPart.not_disjoint_of_le (h : IsRenormalizationPart ω G γ)
    (hδ : γ ≤ δ) (hδ' : γ ≤ δ') : ¬ Disjoint δ δ' := fun hd =>
  h.ne_bot (disjoint_self.mp (hd.mono hδ hδ'))

/-- A renormalisation part of `G` is one of every graph containing `G`. -/
theorem IsRenormalizationPart.mono (h : IsRenormalizationPart ω G γ) (hG : G ≤ G') :
    IsRenormalizationPart ω G' γ :=
  ⟨h.le.trans hG, h.2⟩

/-- The renormalisation parts of a subgraph `γ ≤ G` are the renormalisation parts of `G`
contained in `γ`: being a renormalisation part is intrinsic to the subgraph. -/
theorem isRenormalizationPart_iff_of_le (hγ : γ ≤ G) :
    IsRenormalizationPart ω γ δ ↔ δ ≤ γ ∧ IsRenormalizationPart ω G δ :=
  ⟨fun h => ⟨h.le, h.mono hγ⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-! ### Forests -/

/-- A forest of `G` is a set of renormalisation parts of `G` any two of which are nested or
disjoint. -/
def IsZimmermannForest (ω : Graph α β → ℝ) (G : Graph α β) (F : Set (Graph α β)) : Prop :=
  (∀ γ ∈ F, IsRenormalizationPart ω G γ) ∧ F.Pairwise NestedOrDisjoint

/-- A normal forest of `G` is a forest of `G` that does not contain `G`. -/
def IsNormalForest (ω : Graph α β → ℝ) (G : Graph α β) (F : Set (Graph α β)) : Prop :=
  IsZimmermannForest ω G F ∧ G ∉ F

/-- A full forest of `G` is a forest of `G` that contains `G`. -/
def IsFullForest (ω : Graph α β → ℝ) (G : Graph α β) (F : Set (Graph α β)) : Prop :=
  IsZimmermannForest ω G F ∧ G ∈ F

theorem isZimmermannForest_iff : IsZimmermannForest ω G F ↔
    (∀ γ ∈ F, IsRenormalizationPart ω G γ) ∧ F.Pairwise NestedOrDisjoint := Iff.rfl

theorem isNormalForest_iff : IsNormalForest ω G F ↔ IsZimmermannForest ω G F ∧ G ∉ F := Iff.rfl

theorem isFullForest_iff : IsFullForest ω G F ↔ IsZimmermannForest ω G F ∧ G ∈ F := Iff.rfl

theorem IsZimmermannForest.isRenormalizationPart (h : IsZimmermannForest ω G F) (hγ : γ ∈ F) :
    IsRenormalizationPart ω G γ :=
  h.1 γ hγ

/-- The elements of a forest are pairwise nested or disjoint. -/
theorem IsZimmermannForest.pairwise (h : IsZimmermannForest ω G F) :
    F.Pairwise NestedOrDisjoint :=
  h.2

/-- Any two elements of a forest, equal or not, are nested or disjoint. -/
theorem IsZimmermannForest.nestedOrDisjoint (h : IsZimmermannForest ω G F) (hγ : γ ∈ F)
    (hδ : δ ∈ F) : NestedOrDisjoint γ δ :=
  h.pairwise.forall₂ hγ hδ

theorem IsZimmermannForest.le (h : IsZimmermannForest ω G F) (hγ : γ ∈ F) : γ ≤ G :=
  (h.isRenormalizationPart hγ).le

/-- A set of pairwise disjoint renormalisation parts of `G` is a forest of `G`. -/
theorem isZimmermannForest_of_pairwiseDisjoint (h : ∀ γ ∈ F, IsRenormalizationPart ω G γ)
    (hF : F.PairwiseDisjoint id) : IsZimmermannForest ω G F :=
  ⟨h, hF.mono' fun _ _ hd => .of_disjoint hd⟩

theorem IsNormalForest.isZimmermannForest (h : IsNormalForest ω G F) :
    IsZimmermannForest ω G F :=
  h.1

theorem IsNormalForest.notMem (h : IsNormalForest ω G F) : G ∉ F := h.2

theorem IsFullForest.isZimmermannForest (h : IsFullForest ω G F) : IsZimmermannForest ω G F :=
  h.1

theorem IsFullForest.mem (h : IsFullForest ω G F) : G ∈ F := h.2

/-- A forest of `G` not containing `G` is a normal forest. -/
theorem IsZimmermannForest.isNormalForest (h : IsZimmermannForest ω G F) (hG : G ∉ F) :
    IsNormalForest ω G F :=
  ⟨h, hG⟩

/-- A forest of `G` containing `G` is a full forest. -/
theorem IsZimmermannForest.isFullForest (h : IsZimmermannForest ω G F) (hG : G ∈ F) :
    IsFullForest ω G F :=
  ⟨h, hG⟩

/-- An element of a normal forest is a proper subgraph. -/
theorem IsNormalForest.lt (h : IsNormalForest ω G F) (hγ : γ ∈ F) : γ < G :=
  (h.isZimmermannForest.le hγ).lt_of_ne fun he => h.notMem (he ▸ hγ)

/-- The sets of pairwise disjoint parts of `G` that are normal forests are the sets of pairwise
disjoint proper renormalisation parts of `G`: pairwise disjoint parts are automatically nested or
disjoint. -/
theorem isNormalForest_and_pairwiseDisjoint_iff :
    IsNormalForest ω G F ∧ F.PairwiseDisjoint id ↔
      (∀ γ ∈ F, IsRenormalizationPart ω G γ ∧ γ < G) ∧ F.PairwiseDisjoint id :=
  ⟨fun h => ⟨fun _ hγ => ⟨h.1.isZimmermannForest.isRenormalizationPart hγ, h.1.lt hγ⟩, h.2⟩,
    fun h => ⟨(isZimmermannForest_of_pairwiseDisjoint (fun γ hγ => (h.1 γ hγ).1) h.2).isNormalForest
      fun hG => (h.1 G hG).2.false, h.2⟩⟩

@[simp]
theorem isZimmermannForest_empty : IsZimmermannForest ω G ∅ := ⟨by simp, pairwise_empty _⟩

@[simp]
theorem isNormalForest_empty : IsNormalForest ω G ∅ :=
  isZimmermannForest_empty.isNormalForest (notMem_empty G)

/-- A subset of a forest is a forest. -/
theorem IsZimmermannForest.mono (h : IsZimmermannForest ω G F) (hF : F' ⊆ F) :
    IsZimmermannForest ω G F' :=
  ⟨fun _ hγ => h.isRenormalizationPart (hF hγ), h.pairwise.mono hF⟩

/-- A subset of a normal forest is a normal forest. -/
theorem IsNormalForest.mono (h : IsNormalForest ω G F) (hF : F' ⊆ F) : IsNormalForest ω G F' :=
  (h.isZimmermannForest.mono hF).isNormalForest fun hG => h.notMem (hF hG)

@[simp]
theorem isZimmermannForest_singleton :
    IsZimmermannForest ω G {γ} ↔ IsRenormalizationPart ω G γ := by
  simp [isZimmermannForest_iff]

theorem isZimmermannForest_insert : IsZimmermannForest ω G (insert γ F) ↔
    IsRenormalizationPart ω G γ ∧ IsZimmermannForest ω G F ∧ ∀ δ ∈ F, NestedOrDisjoint γ δ := by
  simp only [isZimmermannForest_iff, forall_mem_insert, pairwise_insert_of_symm_of_refl, and_assoc]

/-- A forest of a subgraph `γ ≤ G` is a forest of `G`. -/
theorem IsZimmermannForest.mono_left (h : IsZimmermannForest ω γ F) (hγ : γ ≤ G) :
    IsZimmermannForest ω G F :=
  ⟨fun _ hδ => (h.isRenormalizationPart hδ).mono hγ, h.pairwise⟩

/-- The forests of a subgraph `γ ≤ G` are the forests of `G` all of whose elements lie in
`γ`. -/
theorem isZimmermannForest_iff_of_le (hγ : γ ≤ G) :
    IsZimmermannForest ω γ F ↔ IsZimmermannForest ω G F ∧ ∀ δ ∈ F, δ ≤ γ :=
  ⟨fun h => ⟨h.mono_left hγ, fun _ hδ => h.le hδ⟩, fun ⟨h, hle⟩ =>
    ⟨fun δ hδ => (isRenormalizationPart_iff_of_le hγ).mpr ⟨hle δ hδ, h.isRenormalizationPart hδ⟩,
      h.pairwise⟩⟩

/-- A forest of a finite graph is finite. -/
theorem IsZimmermannForest.finite [Finite V(G)] [Finite E(G)] (h : IsZimmermannForest ω G F) :
    F.Finite :=
  Graph.finite_Iic.subset fun _ hγ => h.le hγ

/-- A finite graph has finitely many forests. -/
theorem finite_setOf_isZimmermannForest [Finite V(G)] [Finite E(G)] :
    {F | IsZimmermannForest ω G F}.Finite :=
  Graph.finite_Iic.finite_subsets.subset fun _ hF _ hγ => IsZimmermannForest.le hF hγ

/-! ### The order structure of a forest -/

/-- The elements of a forest containing a given element form a chain: a forest is a laminar
family whose elements are non-empty, so this is `Set.Pairwise.isChain_setOf_le`. -/
theorem IsZimmermannForest.isChain_setOf_le (h : IsZimmermannForest ω G F) (hγ : γ ∈ F) :
    IsChain (· ≤ ·) {δ ∈ F | γ ≤ δ} :=
  h.pairwise.isChain_setOf_le (h.isRenormalizationPart hγ).ne_bot

/-- Every element of a forest has at most one immediate successor in the forest, so that the
Hasse diagram of the forest does not branch upwards. -/
theorem IsZimmermannForest.eq_of_covBy (h : IsZimmermannForest ω G F) {a b c : F} (hab : a ⋖ b)
    (hac : a ⋖ c) : b = c :=
  h.pairwise.eq_of_covBy (h.isRenormalizationPart a.property).ne_bot hab hac

/-! ### Full and normal forests -/

/-- When `G` is a renormalisation part of itself, adding `G` to a forest gives a forest. -/
theorem IsZimmermannForest.insert_self (h : IsZimmermannForest ω G F)
    (hG : IsRenormalizationPart ω G G) : IsZimmermannForest ω G (insert G F) :=
  isZimmermannForest_insert.mpr ⟨hG, h, fun _ hδ => .of_ge (h.le hδ)⟩

/-- When `G` is itself a renormalisation part, `F ↦ insert G F` is a bijection from the normal
forests of `G` to its full forests, with inverse `F ↦ F \ {G}`. -/
def normalForestEquivFullForest (hG : IsRenormalizationPart ω G G) :
    {F // IsNormalForest ω G F} ≃ {F // IsFullForest ω G F} where
  toFun F := ⟨insert G F.val, F.property.isZimmermannForest.insert_self hG, mem_insert G _⟩
  invFun F := ⟨F.val \ {G}, F.property.isZimmermannForest.mono sdiff_subset, fun h => h.2 rfl⟩
  left_inv F := Subtype.ext (insert_sdiff_self_of_notMem F.property.notMem)
  right_inv F := Subtype.ext (insert_sdiff_singleton.trans (insert_eq_of_mem F.property.mem))

@[simp]
theorem coe_normalForestEquivFullForest_apply (hG : IsRenormalizationPart ω G G)
    (F : {F // IsNormalForest ω G F}) :
    (normalForestEquivFullForest hG F : Set (Graph α β)) = insert G F.val := (rfl)

@[simp]
theorem coe_normalForestEquivFullForest_symm_apply (hG : IsRenormalizationPart ω G G)
    (F : {F // IsFullForest ω G F}) :
    ((normalForestEquivFullForest hG).symm F : Set (Graph α β)) = F.val \ {G} := (rfl)

/-! ### The decomposition of a normal forest by its maximal elements -/

/-- The maximal elements of a normal forest form a normal forest of pairwise disjoint parts. -/
theorem IsNormalForest.setOf_maximal (h : IsNormalForest ω G F) :
    IsNormalForest ω G {γ | Maximal (· ∈ F) γ} ∧ {γ | Maximal (· ∈ F) γ}.PairwiseDisjoint id :=
  ⟨h.mono fun _ hγ => hγ.prop, h.isZimmermannForest.pairwise.pairwiseDisjoint_setOf_maximal⟩

/-- The elements of a normal forest strictly inside one of its elements `γ` form a normal
forest of `γ`. -/
theorem IsNormalForest.setOf_lt (h : IsNormalForest ω G F) (hγ : γ ∈ F) :
    IsNormalForest ω γ {δ ∈ F | δ < γ} :=
  IsZimmermannForest.isNormalForest ((isZimmermannForest_iff_of_le (h.isZimmermannForest.le hγ)).mpr
    ⟨h.isZimmermannForest.mono fun _ hδ => hδ.1, fun _ hδ => hδ.2.le⟩) fun hγ' => hγ'.2.false

/-- A normal forest of a finite graph is the union of its maximal elements and of the elements
strictly inside each of them. -/
theorem IsNormalForest.eq_union_iUnion [Finite V(G)] [Finite E(G)] (h : IsNormalForest ω G F) :
    F = {γ | Maximal (· ∈ F) γ} ∪
      ⋃ γ : {γ | Maximal (· ∈ F) γ}, {δ ∈ F | δ < (γ : Graph α β)} := by
  refine Subset.antisymm (fun δ hδ => ?_) (union_subset (fun _ hγ => hγ.prop) ?_)
  · obtain ⟨γ, hδγ, hγ⟩ := h.isZimmermannForest.finite.exists_le_maximal hδ
    rcases hδγ.lt_or_eq with hlt | rfl
    · exact .inr (mem_iUnion.mpr ⟨⟨γ, hγ⟩, hδ, hlt⟩)
    · exact .inl hγ
  · exact iUnion_subset fun _ _ hδ => hδ.1

section Assemble

variable {M : Set (Graph α β)} {Φ : M → Set (Graph α β)}

/-- Assembling a normal forest from a normal forest `M` of pairwise disjoint parts of `G` and a
normal forest `Φ γ` of each `γ ∈ M`. -/
theorem IsNormalForest.union_iUnion (hM : IsNormalForest ω G M) (hdisj : M.PairwiseDisjoint id)
    (hΦ : ∀ γ : M, IsNormalForest ω γ (Φ γ)) :
    IsNormalForest ω G (M ∪ ⋃ γ, Φ γ) := by
  have hsub (γ : M) {δ} (hδ : δ ∈ Φ γ) : δ ≤ γ := ((hΦ γ).lt hδ).le
  -- an element inside some `γ ∈ M` is nested with or disjoint from every element of `M`
  have hM' (γ : M) {δ} (hδ : δ ∈ Φ γ) {ε} (hε : ε ∈ M) : NestedOrDisjoint δ ε := by
    rcases eq_or_ne (γ : Graph α β) ε with h | h
    · exact .of_le (h ▸ hsub γ hδ)
    · exact .of_disjoint ((hdisj γ.property hε h).mono_left (hsub γ hδ))
  -- two elements inside elements of `M` are nested or disjoint
  have hΦ' (γ : M) {δ} (hδ : δ ∈ Φ γ) (γ' : M) {ε} (hε : ε ∈ Φ γ') : NestedOrDisjoint δ ε := by
    rcases eq_or_ne γ γ' with rfl | h
    · exact (hΦ γ).isZimmermannForest.nestedOrDisjoint hδ hε
    · exact .of_disjoint ((hdisj γ.property γ'.property (Subtype.coe_injective.ne h)).mono
        (hsub γ hδ) (hsub γ' hε))
  refine IsZimmermannForest.isNormalForest ⟨?_, fun δ hδ ε hε _ => ?_⟩ ?_
  · rintro δ (hδ | hδ)
    · exact hM.isZimmermannForest.isRenormalizationPart hδ
    · obtain ⟨γ, hδ⟩ := mem_iUnion.mp hδ
      exact ((hΦ γ).isZimmermannForest.isRenormalizationPart hδ).mono
        (hM.isZimmermannForest.le γ.property)
  · rcases hδ with hδ | hδ <;> rcases hε with hε | hε
    · exact hM.isZimmermannForest.nestedOrDisjoint hδ hε
    · obtain ⟨γ', hε⟩ := mem_iUnion.mp hε
      exact (hM' γ' hε hδ).symm
    · obtain ⟨γ, hδ⟩ := mem_iUnion.mp hδ
      exact hM' γ hδ hε
    · obtain ⟨γ, hδ⟩ := mem_iUnion.mp hδ
      obtain ⟨γ', hε⟩ := mem_iUnion.mp hε
      exact hΦ' γ hδ γ' hε
  · rintro (hG | hG)
    · exact hM.notMem hG
    · obtain ⟨γ, hG⟩ := mem_iUnion.mp hG
      exact ((hΦ γ).lt hG).not_ge (hM.isZimmermannForest.le γ.property)

/-- The maximal elements of the assembled normal forest are the elements of `M`. -/
theorem IsNormalForest.setOf_maximal_union_iUnion_eq (hM : IsNormalForest ω G M)
    (hdisj : M.PairwiseDisjoint id) (hΦ : ∀ γ : M, IsNormalForest ω γ (Φ γ)) :
    {γ | Maximal (· ∈ M ∪ ⋃ γ, Φ γ) γ} = M := by
  ext γ
  refine ⟨fun hγ => ?_, fun hγ => ⟨.inl hγ, fun ε hε hle => ?_⟩⟩
  · rcases hγ.prop with hγM | hγΦ
    · exact hγM
    · obtain ⟨γ', hγ'⟩ := mem_iUnion.mp hγΦ
      have hlt := (hΦ γ').lt hγ'
      exact (hlt.ne (hγ.eq_of_le (.inl γ'.property) hlt.le)).elim
  · have hpart := hM.isZimmermannForest.isRenormalizationPart hγ
    rcases hε with hε | hε
    · rcases eq_or_ne γ ε with rfl | hne
      · exact le_rfl
      · exact (hpart.not_disjoint_of_le le_rfl hle (hdisj hγ hε hne)).elim
    · obtain ⟨γ', hε⟩ := mem_iUnion.mp hε
      have hεγ' := ((hΦ γ').lt hε).le
      rcases eq_or_ne γ γ' with rfl | hne
      · exact hεγ'
      · exact (hpart.not_disjoint_of_le le_rfl (hle.trans hεγ')
          (hdisj hγ γ'.property hne)).elim

/-- The elements of the assembled normal forest strictly inside `γ ∈ M` are those of `Φ γ`. -/
theorem IsNormalForest.setOf_lt_union_iUnion_eq (hM : IsNormalForest ω G M)
    (hdisj : M.PairwiseDisjoint id) (hΦ : ∀ γ : M, IsNormalForest ω γ (Φ γ)) (γ : M) :
    {δ ∈ M ∪ ⋃ γ, Φ γ | δ < γ} = Φ γ := by
  ext δ
  refine ⟨fun ⟨hδ, hlt⟩ => ?_, fun hδ => ⟨.inr (mem_iUnion.mpr ⟨γ, hδ⟩), (hΦ γ).lt hδ⟩⟩
  rcases hδ with hδ | hδ
  · have hpart := hM.isZimmermannForest.isRenormalizationPart hδ
    exact (hpart.not_disjoint_of_le le_rfl hlt.le (hdisj hδ γ.property hlt.ne)).elim
  · obtain ⟨γ', hδ'⟩ := mem_iUnion.mp hδ
    rcases eq_or_ne γ' γ with rfl | hne
    · exact hδ'
    · have hpart := ((hΦ γ').isZimmermannForest.isRenormalizationPart hδ')
      exact (hpart.not_disjoint_of_le hpart.le hlt.le
        (hdisj γ'.property γ.property (Subtype.coe_injective.ne hne))).elim

end Assemble

private theorem sigma_ext {M M' : Set (Graph α β)}
    {hM : IsNormalForest ω G M ∧ M.PairwiseDisjoint id}
    {hM' : IsNormalForest ω G M' ∧ M'.PairwiseDisjoint id}
    {Φ : (γ : M) → {F // IsNormalForest ω γ F}} {Ψ : (γ : M') → {F // IsNormalForest ω γ F}}
    (h : M = M')
    (hΦ : ∀ γ (hγ : γ ∈ M) (hγ' : γ ∈ M'), (Φ ⟨γ, hγ⟩).val = (Ψ ⟨γ, hγ'⟩).val) :
    (⟨⟨M, hM⟩, Φ⟩ : Σ M : {M // IsNormalForest ω G M ∧ M.PairwiseDisjoint id},
      (γ : M.val) → {F // IsNormalForest ω γ F}) = ⟨⟨M', hM'⟩, Ψ⟩ := by
  subst h
  exact Sigma.ext rfl (heq_of_eq (funext fun γ => Subtype.ext (hΦ γ γ.property γ.property)))

/-- A normal forest of a finite graph `G` is the same as a normal forest `M` of pairwise
disjoint parts of `G` together with a normal forest of each element of `M`. The forward map
sends a forest to its maximal elements and, for each of them, to the elements of the forest
strictly inside it; the inverse map takes the union. -/
def normalForestEquivSigma [Finite V(G)] [Finite E(G)] :
    {F // IsNormalForest ω G F} ≃
      Σ M : {M // IsNormalForest ω G M ∧ M.PairwiseDisjoint id},
        (γ : M.val) → {F // IsNormalForest ω γ F} where
  toFun F := ⟨⟨{γ | Maximal (· ∈ F.val) γ}, F.property.setOf_maximal⟩,
    fun γ => ⟨{δ ∈ F.val | δ < γ}, F.property.setOf_lt γ.property.prop⟩⟩
  invFun p := ⟨p.1.val ∪ ⋃ γ, (p.2 γ).val,
    p.1.property.1.union_iUnion p.1.property.2 fun γ => (p.2 γ).property⟩
  left_inv F := Subtype.ext F.property.eq_union_iUnion.symm
  right_inv := by
    rintro ⟨⟨M, hM⟩, Φ⟩
    have hΦ (γ : M) : IsNormalForest ω γ (Φ γ).val := (Φ γ).property
    exact sigma_ext (hM.1.setOf_maximal_union_iUnion_eq hM.2 hΦ)
      fun γ _ hγ' => hM.1.setOf_lt_union_iUnion_eq hM.2 hΦ ⟨γ, hγ'⟩

@[simp]
theorem coe_normalForestEquivSigma_apply_fst [Finite V(G)] [Finite E(G)]
    (F : {F // IsNormalForest ω G F}) :
    ((normalForestEquivSigma F).1 : Set (Graph α β)) = {γ | Maximal (· ∈ F.val) γ} := (rfl)

@[simp]
theorem coe_normalForestEquivSigma_apply_snd [Finite V(G)] [Finite E(G)]
    (F : {F // IsNormalForest ω G F}) (γ : (normalForestEquivSigma F).1.val) :
    ((normalForestEquivSigma F).2 γ : Set (Graph α β)) = {δ ∈ F.val | δ < γ} := (rfl)

@[simp]
theorem coe_normalForestEquivSigma_symm_apply [Finite V(G)] [Finite E(G)]
    (p : Σ M : {M // IsNormalForest ω G M ∧ M.PairwiseDisjoint id},
      (γ : M.val) → {F // IsNormalForest ω γ F}) :
    (normalForestEquivSigma.symm p : Set (Graph α β)) = p.1.val ∪ ⋃ γ, (p.2 γ).val := (rfl)

/-! ### Two-line subgraphs of a banana graph -/

section Banana

variable {u v : α} {e₁ e₂ e₃ : β} {S : Set β}

/-- In four-dimensional scalar power counting, a pair of parallel lines, the one-loop bubble of
`φ⁴` theory, is a renormalisation part of every banana graph containing it. -/
theorem isRenormalizationPart_banana_pair (huv : u ≠ v) (hne : e₁ ≠ e₂) (hS : {e₁, e₂} ⊆ S) :
    IsRenormalizationPart (fun γ => FeynmanIntegrals.superficialDegree 4 γ fun _ => 1)
      (Graph.banana u v S) (Graph.banana u v {e₁, e₂}) := by
  refine ⟨(Graph.IsSpanningSubgraph.banana_mono hS).le,
    (Graph.isOneParticleIrreducible_banana_iff huv).mpr (encard_pair hne).ge, ⟨e₁, by simp⟩, ?_⟩
  simp only [FeynmanIntegrals.superficialDegree_banana huv, ncard_pair hne, finsum_mem_pair hne]
  norm_num

/-- Two pairs of parallel lines sharing exactly one line overlap, so no forest contains both.
In the three-line sunset graph of `φ⁴` theory they are renormalisation parts by
`isRenormalizationPart_banana_pair`, so the sunset graph has overlapping divergences. -/
theorem not_isZimmermannForest_banana_pair_pair (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    ¬ IsZimmermannForest ω G {Graph.banana u v {e₁, e₂}, Graph.banana u v {e₂, e₃}} := fun h =>
  Graph.not_nestedOrDisjoint_banana (by simp [insert_subset_iff, h₁₂, h₁₃])
    (by simp [insert_subset_iff, h₁₃.symm, h₂₃.symm])
    (h.nestedOrDisjoint (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)))

end Banana

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
