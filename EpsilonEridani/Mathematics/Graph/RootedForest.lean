/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.SpanningKForest
import EpsilonEridani.Mathematics.Graph.Bridge

/-!
# Rooted forests of a multigraph

A set `F` of edges of a multigraph `G` is a forest rooted at a set `R` of vertices when it contains
no cycle and every connected component of the spanning subgraph on `F` contains exactly one vertex
of `R`. These are the edge sets that index the principal minors of the weighted Laplacian of `G`:
deleting the rows and columns of the vertices in `R` leaves a matrix whose determinant is the
weighted sum over the forests rooted at `R`.

When `R` contains exactly one vertex of each connected component of `G`, the forests rooted at `R`
are the spanning forests of `G`, whatever the choice of `R`. When `G` is connected and `R` has `k`
vertices, they are the spanning `k`-forests that separate the vertices of `R` from each other.

## Main definitions

* `Graph.IsRootedForest`: the forests of a multigraph rooted at a set of vertices.

## Main results

* `Graph.isRootedForest_iff_ncard_add_ncard`: a finite set `F` of edges is a forest rooted at `R`
  exactly when it joins every vertex to a vertex of `R` and has `|V| - |R|` edges.
* `Graph.isRootedForest_iff_isSpanningForest`: for one root in each component of `G`, the rooted
  forests are the spanning forests.
* `Graph.Connected.isRootedForest_iff_isSpanningKForest`: for `k` roots in a connected graph, the
  rooted forests are the spanning `k`-forests separating the roots.

## References

* TauCeti, `TauCeti.Combinatorics.SimpleGraph.RootedForest`, the simple-graph model for this file,
  especially `SimpleGraph.rootedForests` and `SimpleGraph.isAcyclic_and_existsUnique_reachable_iff`.
* R. B. Bapat, *Graphs and Matrices*, second edition, Springer, 2014, Chapter 4.
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G : Graph α β} {R : Set V(G)} {F : Set β}

/-- A *forest rooted at* a set `R` of vertices of `G` is a set `F` of edges of `G` that contains no
cycle and joins every vertex of `G` to exactly one vertex of `R`: every connected component of the
spanning subgraph on `F` contains exactly one root. -/
@[mk_iff]
structure IsRootedForest (G : Graph α β) (R : Set V(G)) (F : Set β) : Prop where
  /-- A rooted forest consists of edges of the graph. -/
  subset_edgeSet : F ⊆ E(G)
  /-- A rooted forest contains no cycle. -/
  isForest : (G.restrict F).IsForest
  /-- A rooted forest joins every vertex to exactly one root. -/
  existsUnique_reachable : ∀ v : V(G), ∃! r : V(G), r ∈ R ∧ (G.restrict F).Reachable v r

/-- A graph with finitely many edges has finitely many forests rooted at a given set. -/
theorem finite_setOf_isRootedForest [Finite E(G)] : {F | G.IsRootedForest R F}.Finite :=
  (toFinite E(G)).finite_subsets.subset fun _ hF => hF.subset_edgeSet

/-- A rooted forest of a graph with finitely many vertices has finitely many edges. -/
theorem IsRootedForest.finite [Finite V(G)] (hF : G.IsRootedForest R F) : F.Finite := by
  simpa only [edgeSet_restrict_of_subset hF.subset_edgeSet] using hF.isForest.finite_edgeSet

/-- Two roots joined by a rooted forest are equal. -/
theorem IsRootedForest.eq_of_reachable (hF : G.IsRootedForest R F) {r s : V(G)} (hr : r ∈ R)
    (hs : s ∈ R) (h : (G.restrict F).Reachable r s) : r = s :=
  (hF.existsUnique_reachable r).unique ⟨hr, Reachable.refl h.left_mem⟩ ⟨hs, h⟩

/-- The connected component of a root in the spanning subgraph on `F`. -/
private noncomputable def rootComponent (R : Set V(G)) (F : Set β) (r : R) :
    (G.restrict F).ConnectedComponent :=
  (G.restrict F).connectedComponentOf r.val (by simp)

private theorem rootComponent_eq_iff {r s : R} :
    rootComponent R F r = rootComponent R F s ↔ (G.restrict F).Reachable r.val s.val :=
  connectedComponentOf_eq_connectedComponentOf_iff _ _

private theorem rootComponent_surjective
    (h : ∀ v : V(G), ∃ r ∈ R, (G.restrict F).Reachable v r) :
    Function.Surjective (rootComponent R F) := by
  intro C
  obtain ⟨x, hx⟩ := C.property.nonempty
  obtain ⟨r, hr, hxr⟩ := h ⟨x, by simpa using C.property.le.vertexSet_mono hx⟩
  refine ⟨⟨r, hr⟩, ?_⟩
  rw [C.eq_connectedComponentOf hx]
  exact (connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hxr.symm

/-- The spanning subgraph on a forest rooted at `R` has one connected component for each root. -/
theorem IsRootedForest.componentCount_restrict (hF : G.IsRootedForest R F) :
    (G.restrict F).componentCount = R.ncard := by
  rw [componentCount_def, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (rootComponent R F) ⟨fun r s h => ?_, ?_⟩)).symm
  · exact Subtype.ext (hF.eq_of_reachable r.property s.property (rootComponent_eq_iff.mp h))
  · exact rootComponent_surjective fun v => (hF.existsUnique_reachable v).exists

/-- **Rooted forests by components.** The forests rooted at `R` are the acyclic sets of edges that
join no two vertices of `R` and whose spanning subgraph has `|R|` connected components. -/
theorem isRootedForest_iff_componentCount_restrict_eq [Finite V(G)] :
    G.IsRootedForest R F ↔ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧
      (∀ r ∈ R, ∀ s ∈ R, (G.restrict F).Reachable r s → r = s) ∧
      (G.restrict F).componentCount = R.ncard := by
  refine ⟨fun hF => ⟨hF.subset_edgeSet, hF.isForest, fun _ hr _ hs => hF.eq_of_reachable hr hs,
    hF.componentCount_restrict⟩, fun ⟨hFE, hforest, hsep, hc⟩ => ⟨hFE, hforest, fun v => ?_⟩⟩
  -- The roots lie in different components, and there are as many of them as components.
  have hinj : Function.Injective (rootComponent R F) := fun r s h =>
    Subtype.ext (hsep r r.property s s.property (rootComponent_eq_iff.mp h))
  have hsurj := (hinj.bijective_of_nat_card_le
    (by rw [← componentCount_def, hc, Nat.card_coe_set_eq])).2
  obtain ⟨r, hr⟩ := hsurj ((G.restrict F).connectedComponentOf v (by simp))
  have hvr : (G.restrict F).Reachable v r.val :=
    ((connectedComponentOf_eq_connectedComponentOf_iff _ _).mp hr).symm
  exact ⟨r, ⟨r.property, hvr⟩, fun s hs => hsep s hs.1 r r.property (hs.2.symm.trans hvr)⟩

/-- A forest rooted at `R` has `|V| - |R|` edges. -/
theorem IsRootedForest.ncard_add_ncard [Finite V(G)] (hF : G.IsRootedForest R F) :
    F.ncard + R.ncard = V(G).ncard := by
  have h := hF.isForest.ncard_edgeSet_add_componentCount
  rwa [edgeSet_restrict_of_subset hF.subset_edgeSet, hF.componentCount_restrict,
    vertexSet_restrict] at h

/-- **Rooted forests by counting.** A finite set of edges is a forest rooted at `R` exactly when it
joins every vertex to some vertex of `R` and has `|V| - |R|` edges. -/
theorem isRootedForest_iff_ncard_add_ncard [Finite V(G)] (hF : F.Finite) :
    G.IsRootedForest R F ↔ F ⊆ E(G) ∧ (∀ v : V(G), ∃ r ∈ R, (G.restrict F).Reachable v r) ∧
      F.ncard + R.ncard = V(G).ncard := by
  refine ⟨fun h => ⟨h.subset_edgeSet, fun v => (h.existsUnique_reachable v).exists,
    h.ncard_add_ncard⟩, fun ⟨hFE, hreach, hcard⟩ => ?_⟩
  have hE : E(G.restrict F) = F := edgeSet_restrict_of_subset hFE
  have : Finite E(G.restrict F) := by rw [hE]; exact hF
  have : Finite V(G.restrict F) := by rw [vertexSet_restrict]; infer_instance
  have hsurj := rootComponent_surjective hreach
  -- There are at most `|R|` components, and at least `|V| - |F| = |R|` of them.
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hL := loopNumber_add_ncard_vertexSet (G.restrict F)
  rw [← componentCount_def, Nat.card_coe_set_eq] at hle
  rw [hE, vertexSet_restrict] at hL
  have hc : (G.restrict F).componentCount = R.ncard := by omega
  have hinj := (hsurj.bijective_of_nat_card_le
    (by rw [← componentCount_def, hc, Nat.card_coe_set_eq])).1
  exact isRootedForest_iff_componentCount_restrict_eq.mpr
    ⟨hFE, loopNumber_eq_zero_iff.mp (by omega), fun r hr s hs h =>
      congrArg Subtype.val (@hinj ⟨r, hr⟩ ⟨s, hs⟩ (rootComponent_eq_iff.mpr h)), hc⟩

/-- **One root in each component.** If `R` contains exactly one vertex of each connected component
of `G`, the forests rooted at `R` are the spanning forests of `G`. -/
theorem isRootedForest_iff_isSpanningForest (hR : G.IsComponentTransversal R) :
    G.IsRootedForest R F ↔ G.IsSpanningForest F := by
  rw [isComponentTransversal_iff] at hR
  refine ⟨fun hF => ⟨hF.subset_edgeSet, hF.isForest, fun x y hxy => ?_⟩, fun hF =>
    ⟨hF.subset_edgeSet, hF.isForest, fun v => by simpa only [hF.reachable_restrict_iff] using hR v⟩⟩
  -- The roots of `x` and `y` in the forest are roots of the same component of `G`.
  obtain ⟨r, ⟨hr, hxr⟩, -⟩ := hF.existsUnique_reachable ⟨x, hxy.left_mem⟩
  obtain ⟨s, ⟨hs, hys⟩, -⟩ := hF.existsUnique_reachable ⟨y, hxy.right_mem⟩
  have hrs : r = s := (hR ⟨x, hxy.left_mem⟩).unique ⟨hr, hxr.mono restrict_le⟩
    ⟨hs, hxy.trans (hys.mono restrict_le)⟩
  exact hxr.trans (hrs ▸ hys.symm)

/-- **Several roots in a connected graph.** In a connected graph the forests rooted at a set `R`
of vertices are the spanning `|R|`-forests that join no two vertices of `R`. -/
theorem Connected.isRootedForest_iff_isSpanningKForest [Finite V(G)] (hG : G.Connected) :
    G.IsRootedForest R F ↔ G.IsSpanningKForest R.ncard F ∧
      ∀ r ∈ R, ∀ s ∈ R, (G.restrict F).Reachable r s → r = s := by
  obtain rfl | hR := R.eq_empty_or_nonempty
  · -- Both sides are false: `G` has a vertex, which no root can reach.
    obtain ⟨v, hv⟩ := hG.nonempty
    refine iff_of_false (fun hF => ?_) fun h => not_isSpanningKForest_zero (ncard_empty _ ▸ h.1)
    obtain ⟨r, ⟨hr, -⟩, -⟩ := hF.existsUnique_reachable ⟨v, hv⟩
    exact hr
  rw [isRootedForest_iff_componentCount_restrict_eq,
    isSpanningKForest_iff_componentCount_restrict_eq_of_connected hG]
  have := (ncard_pos R.toFinite).mpr hR
  tauto

end Graph
