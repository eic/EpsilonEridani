/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Factorisation of the first Symanzik polynomial under rescaling of a subgraph

Let `H ≤ G` be a subgraph of a finite multigraph `G`, and rescale the Schwinger parameters of the
edges of `H` by a common factor, `X e ↦ λ X e` for `e ∈ E(H)`. The monomial of the complement of a
spanning forest `T` of `G` acquires the factor `λ ^ k`, with `k` the number of edges of `H`
outside `T`. Since `T ∩ E(H)` contains no cycle, `k ≥ loopNumber H`, with equality exactly when
`T ∩ E(H)` is a spanning forest of `H`. Those spanning forests split as `T = T₁ ∪ T₂` with `T₁` a
spanning forest of `H` and `T₂` one of the quotient `G / H = G.contract E(H)`, and every such pair
occurs. Hence `ρ_λ U_G = λ ^ loopNumber H * (U_H * U_{G/H} + λ * R)` for a polynomial `R` in `λ`
and the edge variables. Dually, under the rescaling of the edges outside `H`, the highest power of
`λ` is `λ ^ loopNumber (G / H)`, with the same coefficient `U_H * U_{G/H}`.

These statements are recorded through the weighted homogeneous components of Mathlib
(`MvPolynomial.weightedHomogeneousComponent`), for the weight `E(H).indicator 1` counting the
edges of `H` in a monomial, respectively `E(H)ᶜ.indicator 1` counting the others. Under `ρ_λ` the
component of weight `k` is multiplied by `λ ^ k`, so the vanishing of the components below
`loopNumber H` and the identification of the component at `loopNumber H` say exactly that
`ρ_λ U_G = λ ^ loopNumber H * (U_H * U_{G/H} + λ * R)`. This is the combinatorial input to
ultraviolet power counting in a Hepp sector, where the parameters of a nested family of subgraphs
are scaled to zero, and to the subtraction of subdivergences.

## Main results

* `weightedHomogeneousComponent_symanzikU_eq_zero_of_lt`: every monomial of `U_G` has at least
  `loopNumber H` variables of edges of `H`.
* `weightedHomogeneousComponent_loopNumber_symanzikU`: the part of `U_G` with exactly
  `loopNumber H` variables of edges of `H` is `U_H * U_{G/H}`.
* `weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_lt`: every monomial of `U_G` has at
  most `loopNumber (G / H)` variables of edges outside `H`.
* `weightedHomogeneousComponent_compl_loopNumber_symanzikU`: the part of `U_G` with exactly
  `loopNumber (G / H)` variables of edges outside `H` is `U_H * U_{G/H}`.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §3.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
* K. Hepp, *Proof of the Bogoliubov–Parasiuk theorem on renormalization*, Commun. Math. Phys. 2
  (1966) 301.
-/

public section

open Set Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β R : Type*} [CommSemiring R] {G H : Graph α β}

/-- The component of the first Symanzik polynomial of weight `k`, for the weight counting the
variables of edges in `S`, is the sum of the monomials of the spanning forests leaving exactly `k`
edges of `S` outside. -/
private theorem weightedHomogeneousComponent_symanzikU_eq_finsum [Finite E(G)] (S : Set β)
    (k : ℕ) :
    weightedHomogeneousComponent (S.indicator 1) k (symanzikU R G) =
      ∑ᶠ T ∈ {T | G.IsSpanningForest T ∧ ((E(G) \ T) ∩ S).ncard = k},
        ∏ᶠ e ∈ E(G) \ T, (X e : MvPolynomial β R) := by
  classical
  have hfin : {T | G.IsSpanningForest T ∧ ((E(G) \ T) ∩ S).ncard = k}.Finite :=
    finite_setOf_isSpanningForest.subset fun T hT => hT.1
  have hset : hfin.toFinset = (finite_setOf_isSpanningForest (G := G)).toFinset.filter
      fun T => ((E(G) \ T) ∩ S).ncard = k := by
    ext T
    simp
  rw [symanzikU_eq_sum_prod, map_sum, finsum_mem_eq_finite_toFinset_sum _ hfin, hset,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  -- The monomial of `T` has weight the number of edges of `S` outside `T`.
  have hhom : IsWeightedHomogeneous (S.indicator 1)
      (∏ e ∈ (E(G) \ T).toFinite.toFinset, (X e : MvPolynomial β R))
      ((E(G) \ T) ∩ S).ncard := by
    convert IsWeightedHomogeneous.prod _ _ _ fun e _ => isWeightedHomogeneous_X R _ e using 1
    simp only [indicator_apply, Pi.one_apply, Finset.sum_boole, Nat.cast_id,
      ncard_eq_toFinset_card _ (toFinite ((E(G) \ T) ∩ S))]
    congr 1
    ext e
    simp
  rw [finprod_mem_eq_finite_toFinset_prod _ (E(G) \ T).toFinite]
  split_ifs with h
  · rw [← h, hhom.weightedHomogeneousComponent_same]
  · exact hhom.weightedHomogeneousComponent_ne _ (Ne.symm h)

/-- The monomials of the spanning forests of `G` meeting `F` in a spanning forest of
`G.restrict F` sum to `U_{G.restrict F} * U_{G / F}`: such a forest is the union of a spanning
forest of `G.restrict F` and one of `G / F`, and its monomial is the product of theirs. -/
private theorem finsum_isSpanningForest_restrict_inter_eq_mul [Finite E(G)] (F : Set β) :
    ∑ᶠ T ∈ {T | G.IsSpanningForest T ∧ (G.restrict F).IsSpanningForest (T ∩ F)},
        ∏ᶠ e ∈ E(G) \ T, (X e : MvPolynomial β R) =
      symanzikU R (G.restrict F) * symanzikU R (G.contract F) := by
  classical
  have hfin : {T | G.IsSpanningForest T ∧ (G.restrict F).IsSpanningForest (T ∩ F)}.Finite :=
    finite_setOf_isSpanningForest.subset fun T hT => hT.1
  -- A pair of forests determines its two pieces by intersecting with `F` and its complement.
  have hparts (T₁ T₂ : Set β) (h₁ : (G.restrict F).IsSpanningForest T₁)
      (h₂ : (G.contract F).IsSpanningForest T₂) :
      (T₁ ∪ T₂) ∩ F = T₁ ∧ (T₁ ∪ T₂) \ F = T₂ := by
    have hT₁ : T₁ ⊆ F :=
      h₁.subset_edgeSet.trans (by rw [edgeSet_restrict]; exact inter_subset_right)
    have hT₂ : Disjoint T₂ F := (h₁.isSpanningForest_contract_iff.mp h₂).2
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hT₁, hT₂.inter_eq, union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty.mpr hT₁, hT₂.sdiff_eq_left, empty_union]
  rw [symanzikU_def, symanzikU_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest,
    finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningForest, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_nbij' (fun T => (T ∩ F, T \ F)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_product] at hT ⊢
    exact ⟨hT.2, hT.2.isSpanningForest_contract_iff.mpr
      ⟨by rw [sdiff_union_inter]; exact hT.1, disjoint_sdiff_left⟩⟩
  · intro p hp
    simp only [Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hp ⊢
    refine ⟨?_, by rw [(hparts p.1 p.2 hp.1 hp.2).1]; exact hp.1⟩
    rw [union_comm]
    exact (hp.1.isSpanningForest_contract_iff.mp hp.2).1
  · intro T _
    exact inter_union_sdiff T F
  · intro p hp
    simp only [Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hp
    exact Prod.ext (hparts p.1 p.2 hp.1 hp.2).1 (hparts p.1 p.2 hp.1 hp.2).2
  · intro T _
    -- The complement of `T` splits into its parts inside and outside `F`.
    have hsplit : E(G) \ T = (E(G.restrict F) \ (T ∩ F)) ∪ (E(G.contract F) \ (T \ F)) := by
      ext e
      simp only [edgeSet_restrict, edgeSet_contract, mem_sdiff, mem_union, mem_inter_iff]
      tauto
    have hdisj : Disjoint (E(G.restrict F) \ (T ∩ F)) (E(G.contract F) \ (T \ F)) := by
      rw [edgeSet_restrict, edgeSet_contract]
      exact disjoint_left.mpr fun e he he' => he'.1.2 he.1.2
    rw [hsplit, finprod_mem_union hdisj (toFinite _) (toFinite _)]

variable [Finite V(G)] [Finite E(G)]

/-- The edges outside a spanning forest `T` of `G` number `loopNumber H + loopNumber (G / H)`,
counted inside and outside a subgraph `H`. -/
private theorem ncard_inter_compl_add_ncard_inter (hle : H ≤ G) {T : Set β}
    (hT : G.IsSpanningForest T) :
    ((E(G) \ T) ∩ E(H)ᶜ).ncard + ((E(G) \ T) ∩ E(H)).ncard =
      loopNumber H + loopNumber (G.contract E(H)) := by
  rw [loopNumber_add_contract hle, ← hT.ncard_sdiff_eq_loopNumber, ← sdiff_eq, add_comm]
  exact ncard_inter_add_ncard_sdiff_eq_ncard _ _ (toFinite _)

/-- **Leading power under rescaling of a subgraph.** Every monomial of the first Symanzik
polynomial of `G` contains at least `loopNumber H` variables of edges of a subgraph `H`: its
components of lower weight, for the weight counting those variables, vanish. -/
theorem weightedHomogeneousComponent_symanzikU_eq_zero_of_lt (hle : H ≤ G) {k : ℕ}
    (hk : k < loopNumber H) :
    weightedHomogeneousComponent (E(H).indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => absurd hT.2 (ne_of_gt ?_)
  rw [loopNumber_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle)
    (edgeSet_restrict_of_subset hle.edgeSet_mono).symm] at hk
  exact hk.trans_le (hT.1.loopNumber_restrict_le_ncard E(H))

/-- **Factorisation under rescaling of a subgraph.** The part of the first Symanzik polynomial of
`G` with exactly `loopNumber H` variables of edges of a subgraph `H` is `U_H * U_{G / H}`. -/
theorem weightedHomogeneousComponent_loopNumber_symanzikU (hle : H ≤ G) :
    weightedHomogeneousComponent (E(H).indicator 1) (loopNumber H) (symanzikU R G) =
      symanzikU R H * symanzikU R (G.contract E(H)) := by
  have hE := (edgeSet_restrict_of_subset hle.edgeSet_mono).symm
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum,
    symanzikU_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle) hE,
    loopNumber_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle) hE,
    ← finsum_isSpanningForest_restrict_inter_eq_mul]
  exact finsum_mem_congr (ext fun T => and_congr_right fun hT =>
    hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff E(H)) fun _ _ => rfl

/-- **Leading power under rescaling of the complement of a subgraph.** Every monomial of the first
Symanzik polynomial of `G` contains at most `loopNumber (G / H)` variables of edges outside a
subgraph `H`: its components of higher weight, for the weight counting those variables,
vanish. -/
theorem weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_lt (hle : H ≤ G) {k : ℕ}
    (hk : loopNumber (G.contract E(H)) < k) :
    weightedHomogeneousComponent (E(H)ᶜ.indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => ?_
  have hsum := ncard_inter_compl_add_ncard_inter hle hT.1
  have hL := hT.1.loopNumber_restrict_le_ncard E(H)
  rw [← loopNumber_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle)
    (edgeSet_restrict_of_subset hle.edgeSet_mono).symm] at hL
  have := hT.2
  omega

/-- **Factorisation under rescaling of the complement of a subgraph.** The part of the first
Symanzik polynomial of `G` with exactly `loopNumber (G / H)` variables of edges outside a
subgraph `H` is `U_H * U_{G / H}`. -/
theorem weightedHomogeneousComponent_compl_loopNumber_symanzikU (hle : H ≤ G) :
    weightedHomogeneousComponent (E(H)ᶜ.indicator 1) (loopNumber (G.contract E(H)))
        (symanzikU R G) =
      symanzikU R H * symanzikU R (G.contract E(H)) := by
  have hE := (edgeSet_restrict_of_subset hle.edgeSet_mono).symm
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum,
    symanzikU_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle) hE,
    ← finsum_isSpanningForest_restrict_inter_eq_mul]
  refine finsum_mem_congr (ext fun T => and_congr_right fun hT => ?_) fun _ _ => rfl
  rw [← hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff,
    ← loopNumber_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle) hE]
  have hsum := ncard_inter_compl_add_ncard_inter hle hT
  omega

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
