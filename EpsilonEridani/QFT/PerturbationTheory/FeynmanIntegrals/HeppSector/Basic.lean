/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.OrderedEdges
public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Hepp sector coordinates

The parameter of an edge is the product of the sector variables for the prefixes containing
that edge. In a product of edge parameters, the exponent of each sector variable therefore
counts the edges in the corresponding prefix.
-/

public section

open Finset Graph Set

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β : Type*} {G : Graph α β} {n : ℕ} {A : Type*} [CommMonoid A]

/-- The factor multiplying an edge parameter when each set in a finite family is rescaled by
its own variable. -/
noncomputable def edgeRescalingParameters {ι : Type*} [Fintype ι]
    (F : ι → Set β) (t : ι → A) (e : β) : A := by
  classical
  exact ∏ j, if e ∈ F j then t j else 1

/-- The upper-tail products giving the edge parameters in the order of a Hepp sector.
The value off the edge set is the empty product. -/
@[expose] noncomputable def heppSectorParameters (σ : Fin n ≃ E(G))
    (t : Fin n → A) : β → A :=
  edgeRescalingParameters (edgePrefix σ) t

@[simp]
theorem heppSectorParameters_apply (σ : Fin n ≃ E(G)) (t : Fin n → A) (i : Fin n) :
    heppSectorParameters σ t (σ i) = ∏ j ∈ Finset.Ici i, t j := by
  classical
  simp only [heppSectorParameters, edgeRescalingParameters, apply_mem_edgePrefix_iff,
    ← Finset.prod_filter,
    Finset.filter_le_eq_Ici]

@[simp]
theorem heppSectorParameters_of_notMem (σ : Fin n ≃ E(G)) (t : Fin n → A) {e : β}
    (he : e ∉ E(G)) : heppSectorParameters σ t e = 1 := by
  classical
  have hj (j : Fin n) : e ∉ edgePrefix σ j := fun h => he (edgePrefix_subset σ j h)
  simp [heppSectorParameters, edgeRescalingParameters, hj]

/-- In a product of edge parameters rescaled along a family of edge sets, the exponent for each
set counts its intersection with the edges in the product. -/
theorem prod_edgeRescalingParameters {ι : Type*} [Fintype ι] (F : ι → Set β) (t : ι → A)
    (S : Finset β) :
    ∏ e ∈ S, edgeRescalingParameters F t e =
      ∏ j, t j ^ ((S : Set β) ∩ F j).ncard := by
  classical
  simp only [edgeRescalingParameters]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_ite_one_eq_pow, ← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

/-- In a product of edge parameters, the exponent of each sector variable counts the selected
edges of the corresponding prefix. -/
theorem prod_heppSectorParameters (σ : Fin n ≃ E(G)) (t : Fin n → A) (S : Finset β) :
    ∏ e ∈ S, heppSectorParameters σ t e =
      ∏ j, t j ^ ((S : Set β) ∩ edgePrefix σ j).ncard := by
  classical
  exact prod_edgeRescalingParameters (edgePrefix σ) t S

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
