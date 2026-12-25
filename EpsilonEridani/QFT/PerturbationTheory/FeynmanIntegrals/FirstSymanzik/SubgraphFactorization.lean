/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Duality
public import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.WeightedHomogeneousExtensions
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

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

These statements are first recorded through the weighted homogeneous components of Mathlib
(`MvPolynomial.weightedHomogeneousComponent`), for the weight `E(H).indicator 1` counting the
edges of `H` in a monomial, respectively `E(H)ᶜ.indicator 1` counting the others. Under `ρ_λ` the
component of weight `k` is multiplied by `λ ^ k` (TauCeti's
`MvPolynomial.IsWeightedHomogeneous.aeval_pow_mul`), so the vanishing of the components below
`loopNumber H` and the identification of the component at `loopNumber H` give the rescaled form
`ρ_λ U_G = λ ^ loopNumber H * (U_H * U_{G/H} + λ * R)`, with `R` the explicit sum of the higher
components. The statements are evaluations at a point `x : β → A` of any commutative `R`-algebra
`A`, for instance real Schwinger parameters, with the factor `c : A` and `ρ_c` substituting
`c ^ (E(H).indicator 1 e) * x e` for `X e`. Taking `A = MvPolynomial β R` and `x = X` gives the
identity of polynomials; there a constant factor `λ` is the case `c = C λ`, where `ρ_c` is
TauCeti's `MvPolynomial.rescale` by `fun e => λ ^ (E(H).indicator 1 e)`.

This is the `U` part of the combinatorial input to ultraviolet power counting in a Hepp sector,
where the parameters of a nested family of subgraphs are scaled to zero, for a single subgraph.
The iterated statement along a nested chain of subgraphs and the analogue for the second Symanzik
polynomial are separate.

## Main results

* `weightedHomogeneousComponent_symanzikU_eq_finsum`: the part of `U_G` with exactly `k`
  variables of edges of a set `S` is the sum over the spanning forests leaving `k` edges of `S`
  outside.
* `symanzikU_restrict_mul_symanzikU_contract`: `U_{G.restrict F} * U_{G/F}` is the sum over the
  spanning forests of `G` meeting `F` in a spanning forest of `G.restrict F`.
* `weightedHomogeneousComponent_symanzikU_eq_zero_of_lt_loopNumber`: every monomial of `U_G` has
  at least `loopNumber H` variables of edges of `H`.
* `weightedHomogeneousComponent_loopNumber_symanzikU`: the part of `U_G` with exactly
  `loopNumber H` variables of edges of `H` is `U_H * U_{G/H}`.
* `weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_loopNumber_contract_lt`: every monomial
  of `U_G` has at most `loopNumber (G / F)` variables of edges outside an edge set `F`.
* `weightedHomogeneousComponent_compl_loopNumber_contract_symanzikU`: the part of `U_G` with
  exactly `loopNumber (G / H)` variables of edges outside `H` is `U_H * U_{G/H}`.
* `aeval_pow_indicator_mul_symanzikU`: rescaling the edges of `H` by `c`,
  `ρ_c U_G = c ^ loopNumber H * (U_H * U_{G/H} + c * R)`, at any point `x` of any `R`-algebra.
* `aeval_pow_indicator_compl_mul_symanzikU`: rescaling the edges outside `H` by `c`, the highest
  power of `c` in `ρ_c U_G` is `c ^ loopNumber (G / H)`, with coefficient `U_H * U_{G/H}`.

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
theorem weightedHomogeneousComponent_symanzikU_eq_finsum [Finite E(G)] (S : Set β)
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
  have hhom := isWeightedHomogeneous_prod_X_indicator (R := R) (E(G) \ T).toFinite.toFinset S
  rw [Finite.coe_toFinset] at hhom
  rw [finprod_mem_eq_finite_toFinset_prod _ (E(G) \ T).toFinite]
  split_ifs with h
  · rw [← h, hhom.weightedHomogeneousComponent_same]
  · exact hhom.weightedHomogeneousComponent_ne _ (Ne.symm h)

/-- **Product of the restriction and the contraction.** `U_{G.restrict F} * U_{G / F}` is the sum
of the monomials of the spanning forests of `G` meeting `F` in a spanning forest of
`G.restrict F`: such a forest is the union of a spanning forest of `G.restrict F` and one of
`G / F`, and its monomial is the product of theirs. -/
theorem symanzikU_restrict_mul_symanzikU_contract [Finite E(G)] (F : Set β) :
    symanzikU R (G.restrict F) * symanzikU R (G.contract F) =
      ∑ᶠ T ∈ {T | G.IsSpanningForest T ∧ (G.restrict F).IsSpanningForest (T ∩ F)},
        ∏ᶠ e ∈ E(G) \ T, (X e : MvPolynomial β R) := by
  symm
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

/-- The components of the first Symanzik polynomial of weight above `S.ncard`, for the weight
counting the variables of edges in a finite set `S`, vanish. -/
private theorem weightedHomogeneousComponent_symanzikU_eq_zero_of_ncard_lt [Finite E(G)]
    {S : Set β}
    (hS : S.Finite) {k : ℕ} (hk : S.ncard < k) :
    weightedHomogeneousComponent (S.indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => absurd hT.2 (ne_of_lt ?_)
  exact (ncard_le_ncard inter_subset_right hS).trans_lt hk

variable [Finite V(G)] [Finite E(G)]

/-- **Leading power under rescaling of a subgraph.** Every monomial of the first Symanzik
polynomial of `G` contains at least `loopNumber H` variables of edges of a subgraph `H`: its
components of lower weight, for the weight counting those variables, vanish. -/
theorem weightedHomogeneousComponent_symanzikU_eq_zero_of_lt_loopNumber (hle : H ≤ G) {k : ℕ}
    (hk : k < loopNumber H) :
    weightedHomogeneousComponent (E(H).indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => absurd hT.2 (ne_of_gt ?_)
  rw [← loopNumber_restrict_edgeSet hle] at hk
  exact hk.trans_le (hT.1.loopNumber_restrict_le_ncard E(H))

/-- **Factorisation under rescaling of a subgraph.** The part of the first Symanzik polynomial of
`G` with exactly `loopNumber H` variables of edges of a subgraph `H` is `U_H * U_{G / H}`. -/
theorem weightedHomogeneousComponent_loopNumber_symanzikU (hle : H ≤ G) :
    weightedHomogeneousComponent (E(H).indicator 1) (loopNumber H) (symanzikU R G) =
      symanzikU R H * symanzikU R (G.contract E(H)) := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum, ← symanzikU_restrict_edgeSet hle,
    ← loopNumber_restrict_edgeSet hle, symanzikU_restrict_mul_symanzikU_contract]
  exact finsum_mem_congr (ext fun T => and_congr_right fun hT =>
    hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff E(H)) fun _ _ => rfl

/-- **Leading power under rescaling of the complement of an edge set.** Every monomial of the first
Symanzik polynomial of `G` contains at most `loopNumber (G / F)` variables of edges outside an
edge set `F`, for instance the edges of a subgraph: its components of higher weight, for the
weight counting those variables, vanish. -/
theorem weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_loopNumber_contract_lt
    {F : Set β} {k : ℕ} (hk : loopNumber (G.contract F) < k) :
    weightedHomogeneousComponent (Fᶜ.indicator 1) k (symanzikU R G) = 0 := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum]
  refine finsum_mem_of_eqOn_zero fun T hT => ?_
  have hsum := hT.1.ncard_sdiff_inter_compl_add_ncard_sdiff_inter F
  have hL := hT.1.loopNumber_restrict_le_ncard F
  have := hT.2
  omega

/-- **Factorisation under rescaling of the complement of a subgraph.** The part of the first
Symanzik polynomial of `G` with exactly `loopNumber (G / H)` variables of edges outside a
subgraph `H` is `U_H * U_{G / H}`. -/
theorem weightedHomogeneousComponent_compl_loopNumber_contract_symanzikU (hle : H ≤ G) :
    weightedHomogeneousComponent (E(H)ᶜ.indicator 1) (loopNumber (G.contract E(H)))
        (symanzikU R G) =
      symanzikU R H * symanzikU R (G.contract E(H)) := by
  rw [weightedHomogeneousComponent_symanzikU_eq_finsum, ← symanzikU_restrict_edgeSet hle,
    symanzikU_restrict_mul_symanzikU_contract]
  refine finsum_mem_congr (ext fun T => and_congr_right fun hT => ?_) fun _ _ => rfl
  rw [← hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff]
  have hsum := hT.ncard_sdiff_inter_compl_add_ncard_sdiff_inter E(H)
  omega

/-- **Rescaling a subgraph.** Rescaling the parameters `x` of the edges of a subgraph `H` by `c`,
`x e ↦ c * x e` for `e ∈ E(H)`, turns the value of the first Symanzik polynomial of `G` into
`c ^ loopNumber H * (U_H(x) * U_{G / H}(x) + c * R)`, where `R` collects the values of the
components with more than `loopNumber H` variables of edges of `H`, each weighted by the excess
power of `c`. Taking `x = X` gives the identity of polynomials. -/
theorem aeval_pow_indicator_mul_symanzikU {A : Type*} [CommSemiring A] [Algebra R A]
    (hle : H ≤ G) (c : A) (x : β → A) :
    aeval (fun e => c ^ (E(H).indicator 1 : β → ℕ) e * x e) (symanzikU R G) =
      c ^ loopNumber H * (aeval x (symanzikU R H) * aeval x (symanzikU R (G.contract E(H))) +
        c * ∑ m ∈ Finset.range E(H).ncard,
          c ^ m * aeval x (weightedHomogeneousComponent (E(H).indicator 1) (loopNumber H + 1 + m)
            (symanzikU R G))) := by
  set w : β → ℕ := E(H).indicator 1
  set L := loopNumber H
  have hfin : E(H).Finite := (toFinite E(G)).subset hle.edgeSet_mono
  -- Split `U_G` into its components below `L`, at `L`, and above `L`.
  have hsum := sum_range_weightedHomogeneousComponent (n := L + 1 + E(H).ncard) (w := w)
    (φ := symanzikU R G) fun k hk =>
      weightedHomogeneousComponent_symanzikU_eq_zero_of_ncard_lt hfin (by omega)
  rw [Finset.sum_range_add, Finset.sum_range_succ] at hsum
  -- The components below `L` vanish, and the one at `L` is `U_H * U_{G / H}`.
  have hlow : ∑ k ∈ Finset.range L, weightedHomogeneousComponent w k (symanzikU R G) = 0 :=
    Finset.sum_eq_zero fun k hk =>
      weightedHomogeneousComponent_symanzikU_eq_zero_of_lt_loopNumber hle (Finset.mem_range.mp hk)
  rw [hlow, zero_add, weightedHomogeneousComponent_loopNumber_symanzikU hle] at hsum
  -- Each component of weight `k` picks up `c ^ k` under the rescaling.
  have hscale (k : ℕ) := (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) k
    (symanzikU R G)).aeval_pow_mul c x
  conv_lhs => rw [← hsum]
  rw [map_add, map_sum, ← weightedHomogeneousComponent_loopNumber_symanzikU hle, hscale,
    weightedHomogeneousComponent_loopNumber_symanzikU hle, map_mul]
  simp only [hscale, mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => by ring)

/-- **Rescaling the complement of a subgraph.** Rescaling the parameters `x` of the edges outside a
subgraph `H` by `c`, `x e ↦ c * x e` for `e ∉ E(H)`, turns the value of the first Symanzik
polynomial of `G` into a sum of the powers of `c` up to `c ^ loopNumber (G / H)`, whose
coefficient is `U_H(x) * U_{G / H}(x)`. Taking `x = X` gives the identity of polynomials. -/
theorem aeval_pow_indicator_compl_mul_symanzikU {A : Type*} [CommSemiring A] [Algebra R A]
    (hle : H ≤ G) (c : A) (x : β → A) :
    aeval (fun e => c ^ (E(H)ᶜ.indicator 1 : β → ℕ) e * x e) (symanzikU R G) =
      ∑ k ∈ Finset.range (loopNumber (G.contract E(H))),
          c ^ k * aeval x (weightedHomogeneousComponent (E(H)ᶜ.indicator 1) k (symanzikU R G)) +
        c ^ loopNumber (G.contract E(H)) *
          (aeval x (symanzikU R H) * aeval x (symanzikU R (G.contract E(H)))) := by
  -- The components above `loopNumber (G / H)` vanish.
  have hsum := sum_range_weightedHomogeneousComponent (n := loopNumber (G.contract E(H)) + 1)
    (w := E(H)ᶜ.indicator 1) (φ := symanzikU R G) fun k hk =>
      weightedHomogeneousComponent_compl_symanzikU_eq_zero_of_loopNumber_contract_lt (by omega)
  conv_lhs => rw [← hsum]
  -- Each component of weight `k` picks up `c ^ k` under the rescaling.
  simp only [map_sum, (weightedHomogeneousComponent_isWeightedHomogeneous _ _).aeval_pow_mul]
  rw [Finset.sum_range_succ, weightedHomogeneousComponent_compl_loopNumber_contract_symanzikU hle,
    map_mul]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
