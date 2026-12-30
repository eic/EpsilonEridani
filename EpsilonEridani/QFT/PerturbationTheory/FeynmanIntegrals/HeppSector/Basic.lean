/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Algebra.BigOperators.Finset.Rescaling
public import EpsilonEridani.Mathematics.Logic.Equiv.Fin.PrefixSet
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Hepp sector coordinates

The Hepp sector for an edge ordering `σ` is the part of the positive orthant satisfying
`α (σ 0) ≤ α (σ 1) ≤ … ≤ α (σ (n - 1))`. Its closure satisfies the same inequalities in
the nonnegative orthant. For a nonempty ordering, the sector is parametrized by
`α (σ i) = ∏ j ≥ i, t j`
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

/-- The parameter at edge `σ i` is the product over sector indices `j ≥ i`, including `i`. -/
@[simp]
theorem heppSectorParameters_apply (σ : Fin n ≃ E(G)) (t : Fin n → A) (i : Fin n) :
    heppSectorParameters σ t (σ i) = ∏ j ∈ Finset.Ici i, t j := by
  classical
  simp only [heppSectorParameters_def, rescalingFactor_def, apply_mem_prefixSet_iff,
    Finset.filter_le_eq_Ici]

/-- The last edge parameter is the last sector variable. -/
@[simp]
theorem heppSectorParameters_last {k : ℕ} (σ : Fin (k + 1) ≃ E(G)) (t : Fin (k + 1) → A) :
    heppSectorParameters σ t (σ (Fin.last k)) = t (Fin.last k) := by
  rw [heppSectorParameters_apply, ← Fin.top_eq_last, Finset.Ici_top, Finset.prod_singleton]

/-- The parameter at an edge before the last is its sector variable times the next parameter. -/
theorem heppSectorParameters_castSucc {k : ℕ} (σ : Fin (k + 1) ≃ E(G))
    (t : Fin (k + 1) → A) (i : Fin k) :
    heppSectorParameters σ t (σ i.castSucc) =
      t i.castSucc * heppSectorParameters σ t (σ i.succ) := by
  have htail : Finset.Ioi i.castSucc = Finset.Ici i.succ := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.castSucc_lt_iff_succ_le]
  rw [heppSectorParameters_apply, heppSectorParameters_apply, ← Finset.insert_Ioi,
    Finset.prod_insert (by simp), htail]

@[simp]
theorem heppSectorParameters_of_notMem (σ : Fin n ≃ E(G)) (t : Fin n → A) {e : β}
    (he : e ∉ E(G)) : heppSectorParameters σ t e = 1 := by
  rw [heppSectorParameters_def]
  exact rescalingFactor_of_forall_notMem t fun j h => he (prefixSet_subset σ j h)

/-- In a product of edge parameters, the exponent of each sector variable counts the selected
edges of the corresponding prefix, by TauCeti's `Finset.prod_prod_filter_eq_prod_pow_card`. -/
theorem prod_heppSectorParameters (σ : Fin n ≃ E(G)) (t : Fin n → A) (S : Finset β) :
    ∏ e ∈ S, heppSectorParameters σ t e =
      ∏ j, t j ^ ((S : Set β) ∩ prefixSet σ j).ncard := by
  classical
  simp only [heppSectorParameters_def, rescalingFactor_def]
  rw [Finset.prod_prod_filter_eq_prod_pow_card S univ t (fun j e => e ∈ prefixSet σ j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hset : (↑(S.filter fun e => e ∈ prefixSet σ j) : Set β) = ↑S ∩ prefixSet σ j := by
    rw [Finset.coe_filter]
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
  rw [← Set.ncard_coe_finset, hset]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
