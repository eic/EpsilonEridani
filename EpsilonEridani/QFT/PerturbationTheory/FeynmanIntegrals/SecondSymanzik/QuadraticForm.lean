/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
import EpsilonEridani.Mathematics.Graph.MatrixTree
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.CompletingSquare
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

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] {o : G.Orientation}

/-- **A unit flow from `v` to `w`.** The first Symanzik polynomial times the residual form of a
flow with a unit source at `v` and a unit sink at `w` is the sum over the spanning two-forests that
separate `v` from `w`. -/
private theorem eval_symanzikU_mul_dotProduct_rowSpanResidual [Finite V(G)] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {x : β → ℝ} (hx : ∀ e ∈ E(G), x e ≠ 0)
    (hU : eval x (symanzikU ℝ G) ≠ 0) [DecidableEq E(G)] {v w : V(G)}
    [∀ F, Decidable ((G.restrict F).Reachable v w)] {d : E(G) → ℝ}
    (hd : boundaryLinear ℝ o.tail o.head d = Pi.single v 1 - Pi.single w 1) :
    eval x (symanzikU ℝ G) * (d ⬝ᵥ rowSpanResidual ((fundamentalCycleMatrix o hT).map
        (Int.castRingHom ℝ)) (diagonal (x ∘ Subtype.val)) *ᵥ d) =
      ∑ F ∈ (finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset,
        if (G.restrict F).Reachable v w then 0 else ∏ᶠ e ∈ E(G) \ F, x e := by
  classical
  let := Fintype.ofFinite V(G)
  set C := (fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ)
  have hA : IsUnit (C * diagonal (x ∘ Subtype.val) * Cᵀ).det := by
    rw [← loopMatrix_def, det_loopMatrix_eq_eval_symanzikU]
    exact hU.isUnit
  -- The cycles are the combinations of the rows of `C`.
  have hcycle : LinearMap.range Cᵀ.mulVecLin = cycleSpace ℝ o :=
    range_mulVecLin_transpose_map_fundamentalCycleMatrix o hT ℝ
  -- The residual form is orthogonal to the cycles, so it is the differential of a potential `ψ`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ, edgeDifferential o.tail o.head ψ =
      rowSpanResidual C (diagonal (x ∘ Subtype.val)) *ᵥ d := by
    rw [← mem_exactCochains_iff ℝ,
      mem_exactCochains_iff_forall_mem_cycleSpace_dotProduct_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := hcycle.ge hz
    rw [mulVecLin_apply, dotProduct_transpose_mulVec, mulVec_mulVec, mul_rowSpanResidual hA,
      zero_mulVec, dotProduct_zero]
  have hdot : d ⬝ᵥ rowSpanResidual C (diagonal (x ∘ Subtype.val)) *ᵥ d = ψ v - ψ w := by
    have h := sum_edgeDifferential_smul_eq_sum_smul_boundaryLinear ℝ o.tail o.head ψ d univ
      (by simp) (by simp)
    rw [hd] at h
    rw [← hψ, dotProduct_comm, dotProduct]
    simpa [mul_sub, Pi.single_apply] using h
  have hLap : weightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) *ᵥ ψ =
      Pi.single v 1 - Pi.single w 1 := by
    -- Dividing by the weights turns the residual form of `d` into `d` minus a cycle `c`.
    obtain ⟨c, hc, h⟩ : ∃ c ∈ cycleSpace ℝ o,
        (fun e : E(G) => (x e)⁻¹ * edgeDifferential o.tail o.head ψ e) = d - c := by
      refine ⟨_, hcycle.le (LinearMap.mem_range_self _ (((C * diagonal (x ∘ Subtype.val) * Cᵀ)⁻¹ *
        C * diagonal (x ∘ Subtype.val)) *ᵥ d)), funext fun e => ?_⟩
      rw [hψ, rowSpanResidual_mulVec, mulVec_diagonal, Function.comp_apply,
        inv_mul_cancel_left₀ (hx e e.property), mulVecLin_apply]
    rw [mem_cycleSpace_iff, transpose_signedIncMatrix_mulVec_eq_boundaryLinear] at hc
    rw [weightedLapMatrix_mulVec, h, map_sub, hd, hc, sub_zero]
  rw [hdot]
  obtain rfl | hvw := eq_or_ne v w
  · simp
  have hset : {F | G.IsSpanningKForest 2 F ∧ ¬ (G.restrict F).Reachable v w} =
      ↑((finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset.filter
        fun F => ¬ (G.restrict F).Reachable v w) := by
    ext F
    simp
  rw [eval_symanzikU_eq_finprod_mul_det o (hG.isComponentTransversal_singleton w) hx, mul_assoc,
    det_reducedWeightedLapMatrix_singleton_mul_sub_eq hvw hLap,
    o.finprod_mul_det_reducedWeightedLapMatrix_inv_pair hG hx hvw, hset, finsum_mem_coe_finset,
    sum_filter]
  exact sum_congr rfl fun F _ => ite_not ..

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
  set C := (fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ) with hC
  have hW := isSymm_diagonal (x ∘ Subtype.val : E(G) → ℝ)
  set K := rowSpanResidual C (diagonal (x ∘ Subtype.val))
  -- The routing carries the external momenta along scalar flows `D l` through the forest.
  let D : Matrix L E(G) ℝ := of fun l => treeRouting ℝ ℝ T o a (Pi.single l 1)
  have hD (l l' : L) : boundaryLinear ℝ o.tail o.head (D l' - D l) =
      Pi.single (a l) 1 - Pi.single (a l') 1 := by
    have hrow (l : L) : D l = treeRouting ℝ ℝ T o a (Pi.single l 1) := funext fun _ => of_apply ..
    have h := treeRouting_mem_momentumRoutings (R := ℝ) (o := o) (a := a)
      (p := (Pi.single l' 1 - Pi.single l 1 : L → ℝ)) hT
      ((nonempty_momentumRoutings_iff_of_connected hG).mpr (by simp))
    rw [hrow, hrow, ← map_sub, mem_momentumRoutings_iff_boundaryLinear_eq.mp h]
    ext v
    simp [Pi.single_apply, eq_comm]
  have hDq (e : E(G)) : q e = ∑ l, D l e • p l +
      ∑ i, C i e • (q ∘ Set.inclusion Set.sdiff_subset) i := by
    conv_lhs => rw [eq_loopRouting_add_treeRouting hT hq, add_comm]
    rw [Pi.add_apply, treeRouting_apply_eq_sum_smul, loopRouting_apply]
    simp only [D, hC, of_apply, map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
  have hsq : ∑ e : E(G), x e * Q (q e) - ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT)
        (x ∘ Subtype.val))⁻¹ i j * B (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
          (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) =
      -(∑ l, ∑ l', ((D l' - D l) ⬝ᵥ K *ᵥ (D l' - D l)) * B (p l) (p l')) / 2 := by
    have h₁ := sum_smul_sub_sum_inv_smul_eq_sum_rowSpanResidual_smul C hW B q
    have h₂ := sum_smul_add_sum_smul_of_mul_transpose_eq_zero B (rowSpanResidual_mul_transpose hA)
      (mul_rowSpanResidual hA) (fun e => ∑ l, D l e • p l) (q ∘ Set.inclusion Set.sdiff_subset)
    have h₃ := (hW.rowSpanResidual C).sum_dotProduct_mulVec_sub_smul B D hp
    simp only [← hDq] at h₂
    rw [h₂, ← loopMatrix_def] at h₁
    simp only [smul_eq_mul] at h₁ h₃
    rw [h₃, neg_neg, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, ← h₁]
    simp [B, C, mul_diagonal, diagonal_apply, QuadraticMap.associated_eq_self_apply,
      -fundamentalCycleMatrix_apply]
  rw [hsq]
  have hweight (F : Set β) := twoForestWeight_eq_neg_sum_not_reachable Q a hp F
  rw [div_eq_iff hU, symanzikF₀_eq_sum_prod, map_sum, div_mul_eq_mul_div, neg_mul, sum_mul]
  have hterm (l l' : L) : ((D l' - D l) ⬝ᵥ K *ᵥ (D l' - D l)) * B (p l) (p l') *
        eval x (symanzikU ℝ G) = ∑ F ∈ (finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset,
          (if (G.restrict F).Reachable (a l) (a l') then 0 else B (p l) (p l')) *
            ∏ᶠ e ∈ E(G) \ F, x e := by
    rw [mul_right_comm, mul_comm (_ ⬝ᵥ _),
      eval_symanzikU_mul_dotProduct_rowSpanResidual hG hT hx hU (hD l l'), sum_mul]
    exact sum_congr rfl fun F _ => by split_ifs <;> ring
  simp only [sum_mul, hterm]
  rw [sum_congr rfl fun l _ => sum_comm, sum_comm, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun F _ => ?_
  rw [map_mul, eval_C, hweight, map_prod, finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
  simp only [eval_X, ← sum_mul, B]
  ring

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
