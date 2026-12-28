/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
import EpsilonEridani.Mathematics.Algebra.BigOperators.FinprodExtensions
import EpsilonEridani.Mathematics.Graph.MatrixTree
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.ReducedLaplacian
import Mathlib.Algebra.BigOperators.Field

/-!
# The second Symanzik polynomial and the quadratic form of the loop momenta

Give each edge `e` of a connected graph a weight `x e`, and let the external momenta enter through a
quadratic form `Q` with associated bilinear form `B`. The weighted sum `∑ e, x e * Q (k e)` over the
edges is a quadratic polynomial in the loop momenta of the routing `k`, with the loop matrix `A` as
its quadratic part. Completing the square leaves the constant

`∑ e, x e * Q (q e) - ∑ i, ∑ j, A⁻¹ i j * B (b i) (b j)`, with `b i = ∑ e, (C i e * x e) • q e`,

where `q` is any routing of the external momenta and `C` is the matrix of fundamental cycles of a
spanning forest. This file proves that the constant is `F₀ / U`, the ratio of the momentum part of
the second Symanzik polynomial to the first (`eval_symanzikF₀_div_eval_symanzikU`). It is the
exponent that the Gaussian integral over the loop momenta produces in the Schwinger representation.
The quadratic form need not be positive, and the weights need only be nonzero with `U ≠ 0`.

The proof reads the weights as resistances. Completing the square removes the loop momenta, so the
constant is a quadratic form in the external momenta alone, and conservation of momentum expresses
it by its values on unit flows between two legs. The value on a unit flow from `v` to `w` is the
effective resistance: the flow it leaves is the differential of a potential, and Cramer's rule for
the weighted Laplacian (`Graph.det_reducedWeightedLapMatrix_singleton_mul_sub_eq`) and the
matrix-tree theorem write its value as a sum over the spanning two-forests separating `v` from `w`.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §§3–4.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
* TauCeti, `TauCeti.Combinatorics.ElectricalNetwork.SpanningTree`, for Kirchhoff's formula for the
  effective resistance of a simple graph with conductances, whose proof by Cramer's rule is
  followed here.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

section Residual

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix of the quadratic form with weights `x` after completing the square in the span of the
rows of `C`. -/
private noncomputable def residual (C : Matrix ι κ ℝ) (x : κ → ℝ) : Matrix κ κ ℝ :=
  diagonal x - diagonal x * Cᵀ * (C * diagonal x * Cᵀ)⁻¹ * C * diagonal x

private theorem residual_mul_transpose {C : Matrix ι κ ℝ} {x : κ → ℝ}
    (hA : IsUnit (C * diagonal x * Cᵀ).det) : residual C x * Cᵀ = 0 := by
  have h : diagonal x * Cᵀ * (C * diagonal x * Cᵀ)⁻¹ * C * diagonal x * Cᵀ =
      diagonal x * Cᵀ * ((C * diagonal x * Cᵀ)⁻¹ * (C * diagonal x * Cᵀ)) := by
    simp only [Matrix.mul_assoc]
  rw [residual, Matrix.sub_mul, h, nonsing_inv_mul _ hA, Matrix.mul_one, sub_self]

private theorem isSymm_residual (C : Matrix ι κ ℝ) (x : κ → ℝ) : (residual C x).IsSymm := by
  simp only [IsSymm, residual, transpose_sub, transpose_mul, diagonal_transpose,
    transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

/-- The inverse weights undo the residual form up to a combination of the rows of `C`. -/
private theorem inv_mul_residual_mulVec (C : Matrix ι κ ℝ) {x : κ → ℝ} (hx : ∀ e, x e ≠ 0)
    (d : κ → ℝ) : (fun e => (x e)⁻¹ * (residual C x *ᵥ d) e) =
      d - Cᵀ *ᵥ (((C * diagonal x * Cᵀ)⁻¹ * C * diagonal x) *ᵥ d) := by
  have h : residual C x *ᵥ d =
      diagonal x *ᵥ (d - Cᵀ *ᵥ (((C * diagonal x * Cᵀ)⁻¹ * C * diagonal x) *ᵥ d)) := by
    simp only [residual, sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  ext e
  rw [h, mulVec_diagonal, inv_mul_cancel_left₀ (hx e)]

variable {ν M : Type*} [Fintype ν] [AddCommGroup M] [Module ℝ M] (B : LinearMap.BilinForm ℝ M)

omit [DecidableEq κ] in
/-- A matrix form of vectors `∑ k, D k e • P k` is the sum of the forms of the coefficients `D k`,
weighted by the bilinear form of the vectors `P k`. -/
private theorem sum_mul_bilin_sum_smul (K : Matrix κ κ ℝ) (D : ν → κ → ℝ) (P : ν → M) :
    ∑ e, ∑ f, K e f * B (∑ k, D k e • P k) (∑ k, D k f • P k) =
      ∑ k, ∑ k', (D k ⬝ᵥ K *ᵥ D k') * B (P k) (P k') := by
  have h (e f : κ) : K e f * B (∑ k, D k e • P k) (∑ k, D k f • P k) =
      ∑ k, ∑ k', D k e * (K e f * D k' f) * B (P k) (P k') := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
  simp only [h, mulVec, dotProduct, mul_sum, sum_mul]
  calc
    _ = ∑ e, ∑ k, ∑ f, ∑ k', D k e * (K e f * D k' f) * B (P k) (P k') :=
      sum_congr rfl fun e _ => sum_comm
    _ = ∑ k, ∑ e, ∑ k', ∑ f, D k e * (K e f * D k' f) * B (P k) (P k') := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_comm

/-- **Completing the square.** The quadratic form with weights `x`, minus the square completed by
the rows of `C`, is the residual form. -/
private theorem sum_mul_sub_eq_sum_residual (C : Matrix ι κ ℝ) (x : κ → ℝ) (q : κ → M) :
    ∑ e, x e * B (q e) (q e) - ∑ i, ∑ j, (C * diagonal x * Cᵀ)⁻¹ i j *
        B (∑ e, (C i e * x e) • q e) (∑ e, (C j e * x e) • q e) =
      ∑ e, ∑ f, residual C x e f * B (q e) (q f) := by
  have h (e f : κ) : residual C x e f = (if e = f then x e else 0) -
      (fun i => C i e * x e) ⬝ᵥ (C * diagonal x * Cᵀ)⁻¹ *ᵥ fun j => C j f * x f := by
    have hC : residual C x = diagonal x -
        (C * diagonal x)ᵀ * ((C * diagonal x * Cᵀ)⁻¹ * (C * diagonal x)) := by
      simp only [residual, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [hC, Matrix.sub_apply, diagonal_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply (M := (C * diagonal x * Cᵀ)⁻¹), transpose_apply, mul_diagonal,
      dotProduct, mulVec]
  simp only [h, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  congr 1
  exact sum_mul_bilin_sum_smul B _ (fun e i => C i e * x e) q

/-- The residual form does not see a combination of the rows of `C`. When the vectors `p l` sum to
zero, it depends on the remaining coefficients `d l` only through their differences. -/
private theorem sum_residual_mul_bilin_eq {C : Matrix ι κ ℝ} {x : κ → ℝ}
    (hA : IsUnit (C * diagonal x * Cᵀ).det) (hB : ∀ m m', B m m' = B m' m) {d : ν → κ → ℝ}
    {p : ν → M} (hp : ∑ l, p l = 0) {ℓ : ι → M} {q : κ → M}
    (hq : ∀ e, q e = ∑ l, d l e • p l + ∑ i, C i e • ℓ i) :
    ∑ e, ∑ f, residual C x e f * B (q e) (q f) =
      -(∑ l, ∑ l', ((d l' - d l) ⬝ᵥ residual C x *ᵥ (d l' - d l)) * B (p l) (p l')) / 2 := by
  set K := residual C x
  have hK : Kᵀ = K := isSymm_residual C x
  have hsymm (z z' : κ → ℝ) : z ⬝ᵥ K *ᵥ z' = z' ⬝ᵥ K *ᵥ z := by
    conv_lhs => rw [← hK, dotProduct_transpose_mulVec]
  have hKC (z : κ → ℝ) (i : ι) : z ⬝ᵥ K *ᵥ C i = 0 := by
    have h : K *ᵥ C i = 0 := funext fun e => congrFun (congrFun (residual_mul_transpose hA) e) i
    rw [h, dotProduct_zero]
  have hq' (e : κ) :
      q e = ∑ k : ν ⊕ ι, (Sum.elim d (fun i => C i) k : κ → ℝ) e • Sum.elim p ℓ k := by
    rw [hq, Fintype.sum_sum_type]
    rfl
  have h₁ : ∑ l, ∑ l', (d l ⬝ᵥ K *ᵥ d l) * B (p l) (p l') = 0 := by
    simp only [← mul_sum, ← map_sum, hp, map_zero, mul_zero, sum_const_zero]
  have h₂ : ∑ l, ∑ l', (d l' ⬝ᵥ K *ᵥ d l') * B (p l) (p l') = 0 := by
    rw [sum_comm]
    simpa only [hB (p _) (p _)] using h₁
  have h (l l' : ν) : ((d l' - d l) ⬝ᵥ K *ᵥ (d l' - d l)) * B (p l) (p l') =
      (d l' ⬝ᵥ K *ᵥ d l') * B (p l) (p l') + (d l ⬝ᵥ K *ᵥ d l) * B (p l) (p l') -
        2 * ((d l ⬝ᵥ K *ᵥ d l') * B (p l) (p l')) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm (d l') (d l)]
    ring
  have hrhs : ∑ l, ∑ l', ((d l' - d l) ⬝ᵥ K *ᵥ (d l' - d l)) * B (p l) (p l') =
      -(2 * ∑ l, ∑ l', (d l ⬝ᵥ K *ᵥ d l') * B (p l) (p l')) := by
    simp only [h, sum_sub_distrib, sum_add_distrib, h₁, h₂, add_zero, zero_sub, mul_sum]
  rw [hrhs, neg_neg, mul_div_cancel_left₀ _ two_ne_zero]
  simp_rw [hq']
  rw [sum_mul_bilin_sum_smul]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hKC, hsymm (C _), zero_mul,
    sum_const_zero, add_zero]

end Residual

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] {o : G.Orientation}

/-- The product of the edge variables times the principal minor off `v` and `w` of the Laplacian
weighted by the inverse variables is the sum over the spanning two-forests that separate `v` from
`w`, each weighted by the variables of the omitted edges. -/
private theorem finprod_mul_det_reducedWeightedLapMatrix_pair [Finite V(G)] (hG : G.Connected)
    {x : β → ℝ} (hx : ∀ e ∈ E(G), x e ≠ 0) {v w : V(G)} (hvw : v ≠ w)
    [Fintype {u : V(G) // u ∉ ({v, w} : Set V(G))}]
    [∀ F, Decidable ((G.restrict F).Reachable v w)] :
    (∏ᶠ e ∈ E(G), x e) *
        (reducedWeightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) {v, w}).det =
      ∑ F ∈ (finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset,
        if (G.restrict F).Reachable v w then 0 else ∏ᶠ e ∈ E(G) \ F, x e := by
  classical
  have hset : {F | G.IsSpanningKForest ({v, w} : Set V(G)).ncard F ∧
      ∀ r ∈ ({v, w} : Set V(G)), ∀ s ∈ ({v, w} : Set V(G)), (G.restrict F).Reachable r s → r = s} =
      ↑((finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset.filter
        fun F => ¬ (G.restrict F).Reachable v w) := by
    ext F
    simp only [Set.ncard_pair hvw, Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset]
    refine and_congr_right fun _ => ⟨fun h hr => hvw (h v (by simp) w (by simp) hr), ?_⟩
    rintro h r (rfl | rfl) s (rfl | rfl) hr
    exacts [rfl, (h hr).elim, (h hr.symm).elim, rfl]
  rw [o.det_reducedWeightedLapMatrix_eq_finsum_isSpanningKForest_and_eq_of_reachable hG, hset,
    finsum_mem_coe_finset, mul_sum, sum_filter]
  refine sum_congr rfl fun F hF => ?_
  rw [ite_not]
  refine if_congr Iff.rfl rfl ?_
  have hFE : F ⊆ E(G) := IsSpanningKForest.subset_edgeSet (by simpa using hF)
  rw [finprod_subtype_mem_eq_finprod_mem hFE fun e => (x e)⁻¹,
    finprod_mem_mul_finprod_mem_inv hFE (Set.toFinite _) fun e he => hx e (hFE he)]

omit [DecidableEq (E(G) \ T : Set β)] in
/-- The combinations of the fundamental cycles are the cycles, whose boundary vanishes. -/
private theorem exists_transpose_mulVec_eq_iff (hT : G.IsSpanningForest T) {z : E(G) → ℝ} :
    (∃ y, ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))ᵀ *ᵥ y = z) ↔
      boundaryLinear ℝ o.tail o.head z = 0 := by
  let a : Empty → V(G) := Empty.elim
  have hz : boundaryLinear ℝ o.tail o.head z = 0 ↔
      z ∈ momentumRoutings ℝ o a (0 : Empty → ℝ) := by
    rw [mem_momentumRoutings_iff_boundaryLinear_eq]
    simp [funext_iff]
  have hC (y : (E(G) \ T : Set β) → ℝ) :
      ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))ᵀ *ᵥ y = loopRouting ℝ ℝ o hT y := by
    ext e
    simp [loopRouting_apply, mulVec, dotProduct]
  simp only [hz, hC]
  constructor
  · rintro ⟨y, rfl⟩
    exact loopRouting_mem_momentumRoutings_zero hT y
  · intro h
    exact ⟨_, by simpa using (eq_loopRouting_add_treeRouting hT h).symm⟩

/-- **A unit flow from `v` to `w`.** The first Symanzik polynomial times the residual form of a
flow with a unit source at `v` and a unit sink at `w` is the sum over the spanning two-forests that
separate `v` from `w`. -/
private theorem eval_symanzikU_mul_residual [Finite V(G)] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {x : β → ℝ} (hx : ∀ e ∈ E(G), x e ≠ 0)
    (hU : eval x (symanzikU ℝ G) ≠ 0) [DecidableEq E(G)] {v w : V(G)}
    [∀ F, Decidable ((G.restrict F).Reachable v w)] {d : E(G) → ℝ}
    (hd : boundaryLinear ℝ o.tail o.head d = Pi.single v 1 - Pi.single w 1) :
    eval x (symanzikU ℝ G) * (d ⬝ᵥ residual ((fundamentalCycleMatrix o hT).map
        (Int.castRingHom ℝ)) (x ∘ Subtype.val) *ᵥ d) =
      ∑ F ∈ (finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset,
        if (G.restrict F).Reachable v w then 0 else ∏ᶠ e ∈ E(G) \ F, x e := by
  classical
  let := Fintype.ofFinite V(G)
  set C := (fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ)
  have hA : IsUnit (C * diagonal (x ∘ Subtype.val) * Cᵀ).det := by
    rw [← loopMatrix_def, det_loopMatrix_eq_eval_symanzikU]
    exact hU.isUnit
  -- The residual form is orthogonal to the cycles, so it is the differential of a potential `ψ`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ, edgeDifferential o.tail o.head ψ = residual C (x ∘ Subtype.val) *ᵥ d := by
    rw [← mem_exactCochains_iff ℝ,
      mem_exactCochains_iff_forall_mem_cycleSpace_dotProduct_eq_zero]
    intro z hz
    rw [mem_cycleSpace_iff, transpose_signedIncMatrix_mulVec_eq_boundaryLinear,
      ← exists_transpose_mulVec_eq_iff hT] at hz
    obtain ⟨y, rfl⟩ := hz
    rw [dotProduct_comm, ← (isSymm_residual C _).eq, dotProduct_transpose_mulVec,
      mulVec_mulVec, residual_mul_transpose hA, zero_mulVec, dotProduct_zero]
  have hdot : d ⬝ᵥ residual C (x ∘ Subtype.val) *ᵥ d = ψ v - ψ w := by
    have h := sum_edgeDifferential_smul_eq_sum_smul_boundaryLinear ℝ o.tail o.head ψ d univ
      (by simp) (by simp)
    rw [hd] at h
    rw [← hψ, dotProduct_comm, dotProduct]
    simpa [mul_sub, Pi.single_apply] using h
  have hLap : weightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) *ᵥ ψ =
      Pi.single v 1 - Pi.single w 1 := by
    have h := inv_mul_residual_mulVec C (x := x ∘ Subtype.val) (fun e => hx e e.property) d
    simp only [Function.comp_apply] at h
    rw [weightedLapMatrix_mulVec, hψ, h, map_sub, hd,
      (exists_transpose_mulVec_eq_iff hT).mp ⟨_, rfl⟩, sub_zero]
  rw [hdot]
  obtain rfl | hvw := eq_or_ne v w
  · simp
  rw [eval_symanzikU_eq_finprod_mul_det o (hG.isComponentTransversal_singleton w) hx, mul_assoc,
    det_reducedWeightedLapMatrix_singleton_mul_sub_eq hvw hLap,
    finprod_mul_det_reducedWeightedLapMatrix_pair hG hx hvw]

omit [DecidableEq (E(G) \ T : Set β)] in
/-- Every momentum routing is the sum of the external momenta carried along scalar flows `d l` and
of loop momenta. The flow `d l' - d l` runs from the leg `l` to the leg `l'`. -/
private theorem exists_flow [Fintype L] [AddCommGroup M] [Module ℝ M] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) :
    ∃ (d : L → E(G) → ℝ) (ℓ : (E(G) \ T : Set β) → M),
      (∀ l l', boundaryLinear ℝ o.tail o.head (d l' - d l) =
        Pi.single (a l) 1 - Pi.single (a l') 1) ∧
      ∀ e, q e = ∑ l, d l e • p l +
        ∑ i, (fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ) i e • ℓ i := by
  classical
  have hp : ∑ l, p l = 0 := (nonempty_momentumRoutings_iff_of_connected hG).mp ⟨q, hq⟩
  -- Send the external momentum of each leg from a fixed vertex `r` along a scalar flow.
  obtain ⟨r, hr⟩ := hG.nonempty
  have hflow (l : L) : ∃ d : E(G) → ℝ,
      boundaryLinear ℝ o.tail o.head d = Pi.single ⟨r, hr⟩ 1 - Pi.single (a l) 1 := by
    obtain ⟨d, -, hd⟩ := exists_supported_chain_of_reachable ℝ o (S := E(G)) (x := ⟨r, hr⟩)
      (y := a l) (by simpa using hG.reachable hr (a l).property)
    exact ⟨d, by rw [← transpose_signedIncMatrix_mulVecLin_eq_boundaryLinear, hd]⟩
  choose d hd using hflow
  let q₀ : E(G) → M := fun e => ∑ l, d l e • p l
  have hq₀ : q₀ ∈ momentumRoutings ℝ o a p := by
    have h : q₀ = ∑ l, fun e => d l e • p l := by
      ext e
      rw [Finset.sum_apply]
    rw [mem_momentumRoutings_iff_boundaryLinear_eq, h, map_sum]
    simp only [boundaryLinear_smul_const ℝ, hd]
    ext v
    simp [Pi.single_apply, sub_smul, hp, sum_filter, ite_smul, eq_comm]
  -- Two routings differ by loop momenta.
  refine ⟨d, (q - q₀) ∘ Set.inclusion Set.sdiff_subset, fun l l' => ?_, fun e => ?_⟩
  · rw [map_sub, hd, hd]
    abel
  · have h := congrFun (congrArg₂ (· - ·) (eq_loopRouting_add_treeRouting hT hq)
      (eq_loopRouting_add_treeRouting hT hq₀)) e
    simp only [add_sub_add_right_eq_sub, ← map_sub] at h
    rw [Pi.sub_apply, sub_eq_iff_eq_add', loopRouting_apply] at h
    simp only [map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
    exact h

/-- **The second Symanzik polynomial from the loop momenta.** The ratio `F₀ / U` is the quadratic
form `∑ e, x e * Q (q e)` of any routing `q` of the external momenta, minus the square completed in
the loop momenta: the inverse loop matrix applied to the weighted sums of `q` around the fundamental
cycles of any spanning forest. -/
theorem eval_symanzikF₀_div_eval_symanzikU [Finite V(G)] [Fintype L] [AddCommGroup M] [Module ℝ M]
    (hG : G.Connected) (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), x e ≠ 0) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    eval x (symanzikF₀ G Q a p) / eval x (symanzikU ℝ G) =
      ∑ e : E(G), x e * Q (q e) -
        ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j *
          QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
            (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) := by
  classical
  let B := QuadraticMap.associated (R := ℝ) Q
  have hp : ∑ l, p l = 0 := (nonempty_momentumRoutings_iff_of_connected hG).mp ⟨q, hq⟩
  have hA := (det_loopMatrix_eq_eval_symanzikU o hT x).symm ▸ hU.isUnit
  rw [loopMatrix_def] at hA
  obtain ⟨d, ℓ, hd, hdq⟩ := exists_flow hG hT hq
  have hsq := sum_mul_sub_eq_sum_residual B
    ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ)) (x ∘ Subtype.val) q
  rw [sum_residual_mul_bilin_eq B hA (QuadraticMap.associated_isSymm ℝ Q) hp hdq,
    ← loopMatrix_def] at hsq
  refine Eq.trans ?_ (hsq.symm.trans ?_)
  swap
  · simp only [B, map_apply, Int.coe_castRingHom, Function.comp_apply,
      QuadraticMap.associated_eq_self_apply]
  have hweight (F : Set β) := twoForestWeight_eq_neg_sum_not_reachable Q a hp F
  rw [div_eq_iff hU, symanzikF₀_eq_sum_prod, map_sum, div_mul_eq_mul_div, neg_mul, sum_mul]
  have hterm (l l' : L) : ((d l' - d l) ⬝ᵥ residual ((fundamentalCycleMatrix o hT).map
      (Int.castRingHom ℝ)) (x ∘ Subtype.val) *ᵥ (d l' - d l)) * B (p l) (p l') *
        eval x (symanzikU ℝ G) = ∑ F ∈ (finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset,
          (if (G.restrict F).Reachable (a l) (a l') then 0 else B (p l) (p l')) *
            ∏ᶠ e ∈ E(G) \ F, x e := by
    rw [mul_right_comm, mul_comm (_ ⬝ᵥ _), eval_symanzikU_mul_residual hG hT hx hU (hd l l'),
      sum_mul]
    exact sum_congr rfl fun F _ => by split_ifs <;> ring
  simp only [sum_mul, hterm]
  rw [sum_congr rfl fun l _ => sum_comm, sum_comm, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun F _ => ?_
  rw [map_mul, eval_C, hweight, map_prod, finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
  simp only [eval_X, ← sum_mul, B]
  ring

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
