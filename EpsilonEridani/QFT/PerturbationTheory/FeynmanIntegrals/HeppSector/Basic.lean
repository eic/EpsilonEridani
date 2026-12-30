/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Algebra.BigOperators.Finset.Rescaling
public import EpsilonEridani.Mathematics.Order.Interval.Set.Fin
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Set.Card
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Hepp sector coordinates

The parameter of an edge is the product of the sector variables for the prefixes containing
that edge. In a product of edge parameters, each exponent counts the edges in the product
that belong to the corresponding prefix.
-/

public section

open Finset Graph Set

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β : Type*} {G : Graph α β} {n : ℕ} {A : Type*} [CommMonoid A]

/-- The upper-tail products giving the edge parameters in the order of a Hepp sector.
The value off the edge set is the empty product. -/
noncomputable def heppSectorParameters (σ : Fin n ≃ E(G))
    (t : Fin n → A) : β → A :=
  edgeRescalingParameters (edgePrefix σ) t

/-- Hepp coordinates apply simultaneous rescaling along the full chain of edge prefixes. -/
theorem heppSectorParameters_def (σ : Fin n ≃ E(G)) (t : Fin n → A) :
    heppSectorParameters σ t = edgeRescalingParameters (edgePrefix σ) t := (rfl)

@[simp]
theorem heppSectorParameters_apply (σ : Fin n ≃ E(G)) (t : Fin n → A) (i : Fin n) :
    heppSectorParameters σ t (σ i) = ∏ j ∈ Finset.Ici i, t j := by
  classical
  simp only [heppSectorParameters_def, edgeRescalingParameters_def, apply_mem_edgePrefix_iff,
    Finset.filter_le_eq_Ici]

@[simp]
theorem heppSectorParameters_of_notMem (σ : Fin n ≃ E(G)) (t : Fin n → A) {e : β}
    (he : e ∉ E(G)) : heppSectorParameters σ t e = 1 := by
  classical
  have hj (j : Fin n) : e ∉ edgePrefix σ j := fun h => he (edgePrefix_subset σ j h)
  simp [heppSectorParameters_def, edgeRescalingParameters_def, hj]

/-- In a product of edge parameters, the exponent of each sector variable counts the selected
edges of the corresponding prefix. -/
theorem prod_heppSectorParameters (σ : Fin n ≃ E(G)) (t : Fin n → A) (S : Finset β) :
    ∏ e ∈ S, heppSectorParameters σ t e =
      ∏ j, t j ^ ((S : Set β) ∩ edgePrefix σ j).ncard := by
  classical
  simp only [heppSectorParameters_def, edgeRescalingParameters_def]
  rw [Finset.prod_prod_filter_eq_prod_pow_card]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hset : (↑(S.filter fun e => e ∈ edgePrefix σ j) : Set β) =
      (S : Set β) ∩ edgePrefix σ j := by
    ext e
    simp
  rw [← hset, Set.ncard_coe_finset]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
