/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.OneParticleIrreducible
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SuperficialDegree
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
import Mathlib.Tactic.NormNum.Basic

/-!
# Renormalisation parts

Let `ω` assign to each subgraph its superficial degree of divergence, for instance
`fun γ => FeynmanIntegrals.superficialDegree d γ ν` for a scalar theory. A *renormalisation
part* of a graph `G` is a one-particle-irreducible subgraph `γ ≤ G` with at least one internal
line and `ω γ ≥ 0`; the requirement of an internal line excludes the bare vertex, the only
one-particle-irreducible graph without one. Renormalisation parts are the subgraphs that the
subtractions of the R-operation act on, and the elements of the forests in
`EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Basic`.

## Main definitions

* `IsRenormalizationPart ω G γ`: `γ` is a renormalisation part of `G`.

## Main statements

* `IsRenormalizationPart.ne_bot`: a renormalisation part is non-empty, so it lies in at most one
  element of a pairwise disjoint family (`Set.PairwiseDisjoint.eq_of_le`,
  `Set.PairwiseDisjoint.elim'`).
* `isRenormalizationPart_iff_of_le`: being a renormalisation part is intrinsic to the subgraph.
* `isRenormalizationPart_banana_pair`: a pair of parallel lines, the one-loop bubble of `φ⁴`
  theory, is a renormalisation part of every graph containing it.

## References

* W. Zimmermann, *Convergence of Bogoliubov's method of renormalization in momentum space*,
  Commun. Math. Phys. **15** (1969) 208–234, §2.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), §5.7.
-/

public section

open Set EpsilonEridani
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {α β : Type*} {ω : Graph α β → ℝ} {G G' γ δ : Graph α β}

/-- A renormalisation part of `G`, for the superficial degree of divergence `ω`, is a
one-particle-irreducible subgraph of `G` with at least one internal line and non-negative
degree. -/
def IsRenormalizationPart (ω : Graph α β → ℝ) (G γ : Graph α β) : Prop :=
  γ ≤ G ∧ γ.IsOneParticleIrreducible ∧ E(γ).Nonempty ∧ 0 ≤ ω γ

@[simp low]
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

/-- A renormalisation part is not the empty graph `⊥`, since it has a vertex. It therefore lies
in at most one element of a pairwise disjoint family of subgraphs (`Set.PairwiseDisjoint.eq_of_le`,
`Set.PairwiseDisjoint.elim'`). -/
theorem IsRenormalizationPart.ne_bot (h : IsRenormalizationPart ω G γ) : γ ≠ ⊥ :=
  Graph.ne_bot_iff.mpr h.vertexSet_nonempty

/-- A renormalisation part of `G` is one of every graph containing `G`. -/
theorem IsRenormalizationPart.mono (h : IsRenormalizationPart ω G γ) (hG : G ≤ G') :
    IsRenormalizationPart ω G' γ :=
  ⟨h.le.trans hG, h.2⟩

/-- The renormalisation parts of a subgraph `γ ≤ G` are the renormalisation parts of `G`
contained in `γ`: being a renormalisation part is intrinsic to the subgraph. -/
theorem isRenormalizationPart_iff_of_le (hγ : γ ≤ G) :
    IsRenormalizationPart ω γ δ ↔ δ ≤ γ ∧ IsRenormalizationPart ω G δ :=
  ⟨fun h => ⟨h.le, h.mono hγ⟩, fun h => ⟨h.1, h.2.2⟩⟩

variable {α' β' : Type*} {H : Graph α' β'} {ω' : Graph α' β' → ℝ}

/-- Transporting a subgraph preserves the renormalisation-part condition when the degree test
is preserved. -/
theorem isRenormalizationPart_mapSubgraph_iff (f : G.Iso H) (S : Iic G)
    (hω : 0 ≤ ω' (f.mapSubgraph S) ↔ 0 ≤ ω S.val) :
    IsRenormalizationPart ω' H (f.mapSubgraph S) ↔ IsRenormalizationPart ω G S.val := by
  have hS : S.val ≤ G := S.property
  simp only [isRenormalizationPart_iff, f.mapSubgraph_le, hS, true_and,
    (f.subgraphIso S).isOneParticleIrreducible_iff, f.edgeSet_mapSubgraph,
    f.mapEdgeSet_nonempty_iff S.property.edgeSet_mono, hω]

/-! ### Two-line subgraphs of a banana graph -/

section Banana

variable {u v : α} {e₁ e₂ : β}

/-- In four-dimensional scalar power counting, a pair of parallel lines, the one-loop bubble of
`φ⁴` theory, is a renormalisation part of every graph containing it. -/
theorem isRenormalizationPart_banana_pair (huv : u ≠ v) (hne : e₁ ≠ e₂)
    (hG : Graph.banana u v {e₁, e₂} ≤ G) :
    IsRenormalizationPart (fun γ => FeynmanIntegrals.superficialDegree 4 γ fun _ => 1)
      G (Graph.banana u v {e₁, e₂}) := by
  refine ⟨hG,
    (Graph.isOneParticleIrreducible_banana_iff huv).mpr (encard_pair hne).ge, ⟨e₁, by simp⟩, ?_⟩
  simp only [FeynmanIntegrals.superficialDegree_banana huv, ncard_pair hne, finsum_mem_pair hne]
  norm_num

end Banana

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
