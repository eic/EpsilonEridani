/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Algebra.BigOperators.Finset.Rescaling
public import EpsilonEridani.Mathematics.Logic.Equiv.Fin.PrefixSet
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Hepp sector coordinates

The Hepp sector for an edge ordering `σ` is the region
`α (σ 0) ≤ α (σ 1) ≤ … ≤ α (σ (n - 1))`. The first edge has the smallest parameter.
For a nonempty ordering, the positive part is parametrized by `α (σ i) = ∏ j ≥ i, t j`
with `t j ∈ (0, 1]` before the last index and the last variable in `(0, ∞)`.
The product formula itself works in any commutative monoid. It turns Symanzik monomials
into products of sector-variable powers for ultraviolet power counting.

See K. Hepp, *Proof of the Bogoliubov–Parasiuk theorem on renormalization*, Commun. Math.
Phys. 2 (1966), 301–326.
-/

public section

open Finset Graph Set

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β : Type*} {G : Graph α β} {n : ℕ} {A : Type*} [CommMonoid A]

/-- The upper-tail products giving the edge parameters in the order of a Hepp sector.
For positive real parameters in increasing order, the sector variables are consecutive
parameter ratios, followed by the last parameter. The value off the edge set is the empty
product. -/
noncomputable def heppSectorParameters (σ : Fin n ≃ E(G))
    (t : Fin n → A) : β → A :=
  rescalingFactor (prefixSet σ) t

/-- Hepp coordinates apply simultaneous rescaling along the full chain of edge prefixes. -/
theorem heppSectorParameters_def (σ : Fin n ≃ E(G)) (t : Fin n → A) :
    heppSectorParameters σ t = rescalingFactor (prefixSet σ) t := (rfl)

@[simp]
theorem heppSectorParameters_apply (σ : Fin n ≃ E(G)) (t : Fin n → A) (i : Fin n) :
    heppSectorParameters σ t (σ i) = ∏ j ∈ Finset.Ici i, t j := by
  classical
  simp only [heppSectorParameters_def, rescalingFactor_def, apply_mem_prefixSet_iff,
    Finset.filter_le_eq_Ici]

@[simp]
theorem heppSectorParameters_of_notMem (σ : Fin n ≃ E(G)) (t : Fin n → A) {e : β}
    (he : e ∉ E(G)) : heppSectorParameters σ t e = 1 := by
  rw [heppSectorParameters_def]
  exact rescalingFactor_of_forall_notMem t fun j h => he (prefixSet_subset σ j h)

/-- In a product of edge parameters, the exponent of each sector variable counts the selected
edges of the corresponding prefix. -/
theorem prod_heppSectorParameters (σ : Fin n ≃ E(G)) (t : Fin n → A) (S : Finset β) :
    ∏ e ∈ S, heppSectorParameters σ t e =
      ∏ j, t j ^ ((S : Set β) ∩ prefixSet σ j).ncard := by
  rw [heppSectorParameters_def]
  exact prod_rescalingFactor (prefixSet σ) t S

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
