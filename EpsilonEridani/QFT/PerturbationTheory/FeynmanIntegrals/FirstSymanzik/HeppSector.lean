/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Combinatorics.Matroid.Flags
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic

/-!
# The first Symanzik polynomial in Hepp sector coordinates

In the edge order of a Hepp sector, replace the parameter of edge `i` by the product of the
sector variables from `i` onwards. In the monomial of a spanning forest, the exponent of the
`j`-th sector variable then counts the edges outside the forest among the first `j + 1` edges.
The loop number of that prefix is the minimum possible exponent. There is a unique spanning
forest attaining all these minima simultaneously, so after extracting these powers the remaining
polynomial has constant coefficient one and nonnegative integer coefficients.

This is the graph-polynomial input to power counting in Hepp sectors. See K. Hepp, *Proof of the
Bogoliubov–Parasiuk theorem on renormalization*, Commun. Math. Phys. 2 (1966), 301–326.
-/

public section

open Finset Graph MvPolynomial Set

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β : Type*} {G : Graph α β} {n : ℕ}

/-- The first `j + 1` edges in the order of a Hepp sector, using zero-based indices. -/
def heppEdgePrefix (σ : Fin n ≃ E(G)) (j : Fin n) : Set β :=
  (fun i => (σ i : β)) '' Set.Iic j

@[simp]
theorem apply_mem_heppEdgePrefix_iff (σ : Fin n ≃ E(G)) (i j : Fin n) :
    (σ i : β) ∈ heppEdgePrefix σ j ↔ i ≤ j := by
  constructor
  · rintro ⟨k, hk, hki⟩
    rwa [σ.injective (Subtype.ext hki)] at hk
  · exact fun hij => ⟨i, hij, rfl⟩

/-- Each prefix contains only edges of the graph. -/
theorem heppEdgePrefix_subset (σ : Fin n ≃ E(G)) (j : Fin n) :
    heppEdgePrefix σ j ⊆ E(G) := by
  rintro _ ⟨i, _, rfl⟩
  exact (σ i).property

/-- The edge prefixes increase in the sector order. -/
theorem heppEdgePrefix_mono (σ : Fin n ≃ E(G)) : Monotone (heppEdgePrefix σ) :=
  fun _ _ h => image_mono (Iic_subset_Iic.mpr h)

/-- The upper-tail products giving the edge parameters in the order of a Hepp sector.
The value off the edge set is the empty product. -/
noncomputable def heppSectorParameters {A : Type*} [CommMonoid A]
    (σ : Fin n ≃ E(G)) (t : Fin n → A) (e : β) : A := by
  classical
  exact ∏ j, if e ∈ heppEdgePrefix σ j then t j else 1

@[simp]
theorem heppSectorParameters_apply {A : Type*} [CommMonoid A]
    (σ : Fin n ≃ E(G)) (t : Fin n → A) (i : Fin n) :
    heppSectorParameters σ t (σ i) = ∏ j ∈ Finset.Ici i, t j := by
  classical
  simp only [heppSectorParameters, apply_mem_heppEdgePrefix_iff, ← Finset.prod_filter]
  congr 1
  ext j
  simp

@[simp]
theorem heppSectorParameters_of_notMem {A : Type*} [CommMonoid A]
    (σ : Fin n ≃ E(G)) (t : Fin n → A) {e : β} (he : e ∉ E(G)) :
    heppSectorParameters σ t e = 1 := by
  classical
  have hj (j : Fin n) : e ∉ heppEdgePrefix σ j := fun h => he (heppEdgePrefix_subset σ j h)
  simp [heppSectorParameters, hj]

/-- Counting edges in every prefix determines a subset of the graph's edges. -/
private theorem eq_of_ncard_inter_heppEdgePrefix (σ : Fin n ≃ E(G)) {S T : Set β}
    (hS : S ⊆ E(G)) (hT : T ⊆ E(G))
    (hcard : ∀ j, (S ∩ heppEdgePrefix σ j).ncard = (T ∩ heppEdgePrefix σ j).ncard) :
    S = T := by
  have membership (i : Fin n) : (σ i : β) ∈ S ↔ (σ i : β) ∈ T := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have compare {U W : Set β}
          (hlt : ∀ j < i, (σ j : β) ∈ U → (σ j : β) ∈ W)
          (hc : (U ∩ heppEdgePrefix σ i).ncard = (W ∩ heppEdgePrefix σ i).ncard)
          (hi : (σ i : β) ∈ W) : (σ i : β) ∈ U := by
        have hsub : U ∩ heppEdgePrefix σ i ⊆ W ∩ heppEdgePrefix σ i := by
          rintro e ⟨he, ⟨j, hj, rfl⟩⟩
          refine ⟨?_, (apply_mem_heppEdgePrefix_iff σ j i).mpr hj⟩
          rcases lt_or_eq_of_le (Set.mem_Iic.mp hj) with hj | rfl
          · exact hlt j hj he
          · exact hi
        have hfin : (W ∩ heppEdgePrefix σ i).Finite :=
          ((finite_Iic i).image _).subset inter_subset_right
        have heq := eq_of_subset_of_ncard_le hsub hc.ge hfin
        have hm : (σ i : β) ∈ W ∩ heppEdgePrefix σ i := ⟨hi, by simp⟩
        rw [← heq] at hm
        exact hm.1
      exact ⟨compare (fun j hj => (ih j hj).mpr) (hcard i).symm,
        compare (fun j hj => (ih j hj).mp) (hcard i)⟩
  exact subset_antisymm (fun e he => by
    obtain ⟨i, hi⟩ := σ.surjective ⟨e, hS he⟩
    simpa [hi] using (membership i).mp (by simpa [hi] using he))
    (fun e he => by
      obtain ⟨i, hi⟩ := σ.surjective ⟨e, hT he⟩
      simpa [hi] using (membership i).mpr (by simpa [hi] using he))

/-- Exactly one spanning forest meets every edge prefix in a spanning forest of that prefix. -/
theorem existsUnique_isSpanningForest_heppEdgePrefix (σ : Fin n ≃ E(G)) :
    ∃! T, G.IsSpanningForest T ∧
      ∀ j, (G.restrict (heppEdgePrefix σ j)).IsSpanningForest (T ∩ heppEdgePrefix σ j) := by
  obtain ⟨T, hT, hprefix⟩ :=
    exists_isBase_forall_isBasis'_inter G.cycleMatroid _ (heppEdgePrefix_mono σ)
  have hT' := cycleMatroid_isBase_iff.mp hT
  have hprefix' (j : Fin n) := isSpanningForest_restrict_iff_cycleMatroid_isBasis'.mpr (hprefix j)
  refine ⟨T, ⟨hT', hprefix'⟩, fun U hU => ?_⟩
  refine eq_of_ncard_inter_heppEdgePrefix σ hU.1.subset_edgeSet hT'.subset_edgeSet fun j => ?_
  have hUbasis := isSpanningForest_restrict_iff_cycleMatroid_isBasis'.mp (hU.2 j)
  exact congrArg ENat.toNat (hUbasis.isBasis_inter_ground.encard_eq_encard
    (hprefix j).isBasis_inter_ground)

/-- In a forest monomial the exponent of each sector variable counts the omitted prefix edges. -/
private theorem prod_heppSectorParameters {A : Type*} [CommMonoid A]
    (σ : Fin n ≃ E(G)) (t : Fin n → A) (S : Finset β) :
    ∏ e ∈ S, heppSectorParameters σ t e =
      ∏ j, t j ^ ((S : Set β) ∩ heppEdgePrefix σ j).ncard := by
  classical
  simp only [heppSectorParameters]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Set.ncard_coe_finset]
  congr 2
  push_cast
  rfl

/-- In Hepp coordinates the first Symanzik polynomial is the prefix-loop monomial times
`1 + P`, where `P` has natural coefficients and zero constant term. The identity holds as a
polynomial substitution and at every coordinate value, including on the boundary of the sector. -/
theorem eval_symanzikU_heppSectorParameters [Finite V(G)] (σ : Fin n ≃ E(G)) :
    ∃ P : MvPolynomial (Fin n) ℕ, constantCoeff P = 0 ∧
      ∀ {A : Type*} [CommSemiring A] (t : Fin n → A),
        eval (heppSectorParameters σ t) (symanzikU A G) =
          (∏ j, t j ^ loopNumber (G.restrict (heppEdgePrefix σ j))) *
            (1 + eval₂ (Nat.castRingHom A) t P) := by
  classical
  let : Finite E(G) := Finite.of_equiv (Fin n) σ
  obtain ⟨T, hT, huniq⟩ := existsUnique_isSpanningForest_heppEdgePrefix σ
  let forests := (finite_setOf_isSpanningForest (G := G)).toFinset
  let loops (j : Fin n) := loopNumber (G.restrict (heppEdgePrefix σ j))
  let count (U : Set β) (j : Fin n) := ((E(G) \ U) ∩ heppEdgePrefix σ j).ncard
  let term (U : Set β) : MvPolynomial (Fin n) ℕ := ∏ j, X j ^ (count U j - loops j)
  have hmem : ∀ U, U ∈ forests ↔ G.IsSpanningForest U := fun U => by simp [forests]
  have hTmem := (hmem T).mpr hT.1
  have hcount (U : Set β) (hU : G.IsSpanningForest U) (j : Fin n) :
      loops j ≤ count U j := hU.loopNumber_restrict_le_ncard _
  refine ⟨∑ U ∈ forests.erase T, term U, ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hUF := (hmem U).mp (Finset.mem_of_mem_erase hU)
    have hex : ∃ j, loops j < count U j := by
      by_contra! h
      have hAll (j : Fin n) : count U j = loops j := le_antisymm (h j) (hcount U hUF j)
      exact (Finset.ne_of_mem_erase hU) (huniq U
        ⟨hUF, fun j => (hUF.ncard_sdiff_inter_eq_loopNumber_restrict_iff _).mp (hAll j)⟩)
    obtain ⟨j, hj⟩ := hex
    simp only [term, map_prod, map_pow, constantCoeff_X]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow (Nat.sub_ne_zero_of_lt hj))
  · intro A _ t
    rw [symanzikU_eq_sum_prod, map_sum, ← Finset.add_sum_erase _ _ hTmem,
      eval₂_sum, mul_add, Finset.mul_sum]
    have hfactor (U : Set β) (hU : G.IsSpanningForest U) :
        eval (heppSectorParameters σ t) (∏ e ∈ (E(G) \ U).toFinite.toFinset, X e) =
          (∏ j, t j ^ loops j) * eval₂ (Nat.castRingHom A) t (term U) := by
      simp only [map_prod, eval_X, prod_heppSectorParameters, Finite.coe_toFinset, term,
        eval₂_prod, eval₂_pow, eval₂_X, ← Finset.prod_mul_distrib, ← pow_add,
        Nat.add_sub_of_le (hcount U hU _)]
      rfl
    have hterm : term T = 1 := by
      have heq (j : Fin n) : count T j = loops j :=
        (hT.1.ncard_sdiff_inter_eq_loopNumber_restrict_iff _).mpr (hT.2 j)
      simp [term, heq]
    rw [hfactor T hT.1, hterm, eval₂_one]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun U hU =>
      hfactor U ((hmem U).mp (Finset.mem_of_mem_erase hU)))

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
