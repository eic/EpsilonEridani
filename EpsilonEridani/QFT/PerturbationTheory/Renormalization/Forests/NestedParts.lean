/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Basic
import EpsilonEridani.Mathematics.Data.Set.Pairwise.Basic

/-!
# Nested families of renormalisation parts

Let `N` be a set of pairwise disjoint subgraphs of a graph `G`, for example the maximal elements of
a normal forest of `G`, or its connected components. A set of pairwise disjoint renormalisation
parts of `G`, each of which lies in a member of `N`, is the same as a choice, for each member of
`N`, of a set of pairwise disjoint renormalisation parts of that member. This refinement
bijection `refinementEquiv` is the form in which a family of parts of `G` decomposes into parts of
the members of a disjoint family: the index decomposition of the iteration of the subgraph
coproduct in which a set of parts of `G` is chosen and then a set of parts of each of its members.
If a member of `N` is itself a renormalisation part, the chosen set may consist of that member
alone. For a finite graph there are finitely many such families.

The comparison with the contraction of `G` by a family of parts — the bijection between the two
ways of choosing a nested pair of families, on which the coassociativity of the subgraph coproduct
rests — is not in this file: it must identify the renormalisation parts of the contraction, whose
degree of divergence is carried by the label of the vertex that replaces a part. Its
graph-theoretic content, the images and preimages of subgraphs under contraction together with
their round trips, is in `EpsilonEridani.Mathematics.Graph.Contract.Subgraph`.

## Main definitions

* `refinementEquiv`: for a family `N` of pairwise disjoint subgraphs of `G`, the sets of pairwise
  disjoint renormalisation parts of `G` lying in the members of `N` are the families of sets of
  pairwise disjoint renormalisation parts of the members of `N`.

## Main statements

* `finite_pi_disjointParts`: in a finite graph there are finitely many choices of a set of pairwise
  disjoint renormalisation parts of each member of a family of subgraphs.

## References

* A. Connes and D. Kreimer, *Commun. Math. Phys.* **210** (2000), 249–273, §2.
-/

public section

open Set Graph
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {α β : Type*} {ω : Graph α β → ℝ} {G : Graph α β} {N : Set (Graph α β)}

instance [Finite V(G)] [Finite E(G)] :
    Finite {M // (IsZimmermannForest ω G M ∧ M.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ} :=
  Finite.of_injective _ (Subtype.impEmbedding _
    (fun M => IsZimmermannForest ω G M ∧ M.PairwiseDisjoint id) fun _ h => h.1).injective

/-- In a finite graph there are finitely many choices of a set of pairwise disjoint renormalisation
parts of each member of a family `N` of subgraphs. -/
theorem finite_pi_disjointParts [Finite V(G)] [Finite E(G)] (hN : N ⊆ Iic G) :
    Finite ((δ : N) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) := by
  have := (Graph.finite_Iic.subset hN).to_subtype
  have (δ : N) : Finite {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id} :=
    ((finite_setOf_isZimmermannForest_of_le (hN δ.property)).subset
      (sep_subset {M | IsZimmermannForest ω δ M} _)).to_subtype
  infer_instance

/-- For a family `N` of pairwise disjoint subgraphs of `G`, the union of sets of pairwise disjoint
renormalisation parts of the members of `N` is a set of pairwise disjoint renormalisation parts of
`G`. -/
theorem isZimmermannForest_and_pairwiseDisjoint_iUnion (hN : N ⊆ Iic G)
    (hdisj : N.PairwiseDisjoint id) {Φ : N → Set (Graph α β)}
    (hΦ : ∀ δ : N, IsZimmermannForest ω δ (Φ δ) ∧ (Φ δ).PairwiseDisjoint id) :
    IsZimmermannForest ω G (⋃ δ, Φ δ) ∧ (⋃ δ, Φ δ).PairwiseDisjoint id := by
  have hd := hdisj.iUnion_of_forall_le (fun δ => (hΦ δ).2) fun δ _ hγ => (hΦ δ).1.le hγ
  refine ⟨isZimmermannForest_of_pairwiseDisjoint (fun γ hγ => ?_) hd, hd⟩
  obtain ⟨δ, hγ⟩ := mem_iUnion.mp hγ
  exact ((hΦ δ).1.isRenormalizationPart hγ).mono (hN δ.property)

/-- For a family `N` of pairwise disjoint graphs and sets `Φ δ` of renormalisation parts of each
member `δ`, the members of the union of the `Φ δ` contained in `δ` are those of `Φ δ`. -/
theorem setOf_le_iUnion_isZimmermannForest_eq (hdisj : N.PairwiseDisjoint id)
    {Φ : N → Set (Graph α β)} (hΦ : ∀ δ : N, IsZimmermannForest ω δ (Φ δ)) (δ : N) :
    {γ ∈ ⋃ δ, Φ δ | γ ≤ δ} = Φ δ :=
  hdisj.setOf_le_iUnion_eq
    (fun δ _ hγ => ⟨(hΦ δ).le hγ, ((hΦ δ).isRenormalizationPart hγ).ne_bot⟩) δ

/-- **Refinements of a family of subgraphs.** Let `N` be a set of pairwise disjoint subgraphs of
`G`, for example renormalisation parts or connected components. A set of pairwise disjoint
renormalisation parts of `G`, each of which lies in a member of `N`, is the same as a choice, for
each member of `N`, of a set of pairwise disjoint renormalisation parts of it. If a member of `N`
is itself a renormalisation part, the chosen set may consist of that member. -/
def refinementEquiv (hN : N ⊆ Iic G) (hdisj : N.PairwiseDisjoint id) :
    {M // (IsZimmermannForest ω G M ∧ M.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ} ≃
      ((δ : N) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) where
  toFun M δ := ⟨{γ ∈ M.val | γ ≤ δ}, (isZimmermannForest_iff_of_le (hN δ.property)).mpr
    ⟨M.property.1.1.mono fun _ h => h.1, fun _ h => h.2⟩, M.property.1.2.subset fun _ h => h.1⟩
  invFun Φ := ⟨⋃ δ, (Φ δ).val,
    isZimmermannForest_and_pairwiseDisjoint_iUnion hN hdisj fun δ => (Φ δ).property, fun γ hγ => by
      obtain ⟨δ, hγ⟩ := mem_iUnion.mp hγ
      exact ⟨δ, δ.property, (Φ δ).property.1.le hγ⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext γ
    simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun ⟨_, _, hγ, _⟩ => hγ, fun hγ =>
      (M.property.2 γ hγ).imp fun _ h => ⟨h.1, hγ, h.2⟩⟩
  right_inv Φ := funext fun δ => Subtype.ext <|
    setOf_le_iUnion_isZimmermannForest_eq hdisj (fun δ => (Φ δ).property.1) δ

@[simp]
theorem coe_refinementEquiv_apply (hN : N ⊆ Iic G) (hdisj : N.PairwiseDisjoint id)
    (M : {M // (IsZimmermannForest ω G M ∧ M.PairwiseDisjoint id) ∧ ∀ γ ∈ M, ∃ δ ∈ N, γ ≤ δ})
    (δ : N) : (refinementEquiv hN hdisj M δ).val = {γ ∈ M.val | γ ≤ δ} := (rfl)

@[simp]
theorem coe_refinementEquiv_symm_apply (hN : N ⊆ Iic G) (hdisj : N.PairwiseDisjoint id)
    (Φ : (δ : N) → {M // IsZimmermannForest ω δ M ∧ M.PairwiseDisjoint id}) :
    ((refinementEquiv hN hdisj).symm Φ).val = ⋃ δ, (Φ δ).val := (rfl)

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
