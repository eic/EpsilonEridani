/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import EpsilonEridani.Mathematics.Graph.MatrixTree
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.CompletingSquare
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.ReducedLaplacian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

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
The quadratic form need not be positive, and individual weights may vanish as long as `U ≠ 0`.

The proof reads the weights as resistances. Completing the square removes the loop momenta, so the
constant is a quadratic form in the external momenta alone, and conservation of momentum expresses
it by its values on unit flows between two legs. The value on a unit flow from `v` to `w` is the
effective resistance: the flow that remains, multiplied by the resistances, is the differential of a
potential, and Cramer's rule for the weighted Laplacian
(`Graph.det_reducedWeightedLapMatrix_singleton_mul_sub_eq`) and the matrix-tree theorem write `U`
times its value as a sum over the spanning two-forests separating `v` from `w`.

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

/-- **A unit flow from `v` to `w`.** Complete the square of the form with the edge weights
`x` along the fundamental cycles. The first Symanzik polynomial times the value of the resulting
Schur complement on a flow with a unit source at `v` and a unit sink at `w` is the sum, over the
spanning two-forests that separate `v` from `w`, of the products of the weights of the omitted
edges. -/
private theorem eval_symanzikU_mul_dotProduct_rowSpanSchurCompl [Finite V(G)] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {x : β → ℝ} (hx : ∀ e ∈ E(G), x e ≠ 0)
    (hU : eval x (symanzikU ℝ G) ≠ 0) [DecidableEq E(G)] {v w : V(G)}
    [∀ F, Decidable ((G.restrict F).Reachable v w)] {d : E(G) → ℝ}
    (hd : boundaryLinear ℝ o.tail o.head d = Pi.single v 1 - Pi.single w 1) :
    eval x (symanzikU ℝ G) * (d ⬝ᵥ rowSpanSchurCompl ((fundamentalCycleMatrix o hT).map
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
  -- The Schur complement sends `d` to a function orthogonal to the cycles, which is therefore the
  -- differential of a potential `ψ`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ, edgeDifferential o.tail o.head ψ =
      rowSpanSchurCompl C (diagonal (x ∘ Subtype.val)) *ᵥ d := by
    rw [← mem_exactCochains_iff ℝ,
      mem_exactCochains_iff_forall_mem_cycleSpace_dotProduct_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := hcycle.ge hz
    rw [mulVecLin_apply, dotProduct_transpose_mulVec, mulVec_mulVec, mul_rowSpanSchurCompl hA,
      zero_mulVec, dotProduct_zero]
  have hdot : d ⬝ᵥ rowSpanSchurCompl C (diagonal (x ∘ Subtype.val)) *ᵥ d = ψ v - ψ w := by
    have h := sum_edgeDifferential_smul_eq_sum_smul_boundaryLinear ℝ o.tail o.head ψ d univ
      (by simp) (by simp)
    rw [hd] at h
    rw [← hψ, dotProduct_comm, dotProduct]
    simpa [mul_sub, Pi.single_apply] using h
  have hLap : weightedLapMatrix o.tail o.head (fun e => (x e)⁻¹) *ᵥ ψ =
      Pi.single v 1 - Pi.single w 1 := by
    -- Dividing this differential by the weights gives `d` minus a cycle `c`.
    obtain ⟨c, hc, h⟩ : ∃ c ∈ cycleSpace ℝ o,
        (fun e : E(G) => (x e)⁻¹ * edgeDifferential o.tail o.head ψ e) = d - c := by
      refine ⟨_, hcycle.le (LinearMap.mem_range_self _ (((C * diagonal (x ∘ Subtype.val) * Cᵀ)⁻¹ *
        C * diagonal (x ∘ Subtype.val)) *ᵥ d)), funext fun e => ?_⟩
      rw [hψ, rowSpanSchurCompl_mulVec, mulVec_diagonal, Function.comp_apply,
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

/-- The completed square of a routing `q` is minus half the sum, over the pairs of legs, of the
values of the Schur complement on the unit flows between them, each weighted by the bilinear form of
the two external momenta. -/
private theorem sum_mul_sub_sum_inv_loopMatrix_mul_eq [Fintype L] [DecidableEq L]
    [DecidableEq E(G)] [AddCommGroup M] [Module ℝ M] (hT : G.IsSpanningForest T) {a : L → V(G)}
    {p : L → M} {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p) (hp : ∑ l, p l = 0)
    (Q : QuadraticForm ℝ M) {x : E(G) → ℝ}
    (hA : IsUnit (loopMatrix (fundamentalCycleMatrix o hT) x).det) :
    ∑ e, x e * Q (q e) - ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT) x)⁻¹ i j *
        QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
          (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) =
      -(∑ l, ∑ l', ((treeRouting ℝ ℝ T o a (Pi.single l' 1) -
            treeRouting ℝ ℝ T o a (Pi.single l 1)) ⬝ᵥ
          rowSpanSchurCompl ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ)) (diagonal x) *ᵥ
            (treeRouting ℝ ℝ T o a (Pi.single l' 1) - treeRouting ℝ ℝ T o a (Pi.single l 1))) *
        QuadraticMap.associated Q (p l) (p l')) / 2 := by
  -- The routing carries the external momenta along the scalar flows `D l` through the forest.
  let D : Matrix L E(G) ℝ := of fun l => treeRouting ℝ ℝ T o a (Pi.single l 1)
  have hD (l : L) : treeRouting ℝ ℝ T o a (Pi.single l 1) = D l :=
    funext fun _ => (of_apply ..).symm
  have hDq (e : E(G)) : q e = ∑ l, D l e • p l +
      ∑ i, (fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ) i e •
        (q ∘ Set.inclusion Set.sdiff_subset) i := by
    conv_lhs => rw [eq_loopRouting_add_treeRouting hT hq, add_comm]
    rw [Pi.add_apply, treeRouting_apply_eq_sum_smul, loopRouting_apply]
    simp only [D, of_apply, map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
  rw [loopMatrix_def] at hA
  have h := two_smul_sum_smul_sub_sum_inv_smul (QuadraticMap.associated (R := ℝ) Q)
    (isSymm_diagonal x) hA D hp hDq
  rw [← loopMatrix_def, nsmul_eq_mul, Nat.cast_ofNat, mul_comm, ← eq_div_iff two_ne_zero] at h
  simp only [smul_eq_mul] at h
  simp only [hD]
  refine Eq.trans ?_ h
  simp [mul_diagonal, diagonal_apply, QuadraticMap.associated_eq_self_apply,
    -fundamentalCycleMatrix_apply]

private theorem eval_symanzikF₀_div_eval_symanzikU_of_weights_ne_zero
    [Fintype L] [AddCommGroup M] [Module ℝ M]
    (hG : G.Connected) (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), x e ≠ 0) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    eval x (symanzikF₀ G Q a p) / eval x (symanzikU ℝ G) =
      ∑ e : E(G), x e * Q (q e) -
        ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j *
          QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
            (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) := by
  classical
  let := hG.finite_connectedComponent
  let := Graph.finite_vertexSet (K := G)
  have hp : ∑ l, p l = 0 := (nonempty_momentumRoutings_iff_of_connected hG).mp ⟨q, hq⟩
  have hA := (det_loopMatrix_eq_eval_symanzikU o hT x).symm ▸ hU.isUnit
  -- Completing the square leaves the Schur complement on the unit flows between two legs.
  refine Eq.trans ?_ (sum_mul_sub_sum_inv_loopMatrix_mul_eq hT hq hp Q hA).symm
  have hweight (F : Set β) := twoForestWeight_eq_neg_sum_not_reachable Q a hp F
  rw [div_eq_iff hU, symanzikF₀_eq_sum_prod, map_sum, div_mul_eq_mul_div, neg_mul, sum_mul]
  -- On each unit flow it is a sum over the spanning two-forests that separate the two legs.
  have hterm (l l' : L) := (mul_comm ..).trans <|
    eval_symanzikU_mul_dotProduct_rowSpanSchurCompl hG hT hx hU
      (boundaryLinear_treeRouting_single_sub_single (R := ℝ) (o := o) hG hT a l l')
  simp only [sum_mul, mul_right_comm _ _ (eval x (symanzikU ℝ G)), hterm]
  -- Exchange the sums over the legs and over the forests, and compare forest by forest.
  rw [sum_congr rfl fun l _ => sum_comm, sum_comm, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun F _ => ?_
  have hswap (l l' : L) : (if (G.restrict F).Reachable (a l) (a l') then 0 else
      ∏ᶠ e ∈ E(G) \ F, x e) * QuadraticMap.associated Q (p l) (p l') =
        (if (G.restrict F).Reachable (a l) (a l') then 0 else
          QuadraticMap.associated Q (p l) (p l')) * ∏ᶠ e ∈ E(G) \ F, x e := by
    split_ifs <;> ring
  simp only [hswap]
  rw [map_mul, eval_C, hweight, map_prod, finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
  simp only [eval_X, ← sum_mul]
  ring

variable [AddCommGroup M]

section CyclePairing

open scoped TensorProduct

variable {R : Type*} [CommRing R] [Module R M]

/-- Pair two weighted fundamental-cycle sums of a fixed routing using a bilinear form,
with the edge weights treated as polynomial variables. -/
noncomputable def cyclePairingPolynomial (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (i j : (E(G) \ T : Set β)) :
    MvPolynomial β R :=
  B.baseChange (MvPolynomial β R)
    (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT i e : R) • q e))
    (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT j e : R) • q e))

omit [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] in
/-- The cycle pairing is the base-changed bilinear form applied to the two tensor sums. -/
theorem cyclePairingPolynomial_def (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (i j : (E(G) \ T : Set β)) :
    cyclePairingPolynomial (o := o) hT B q i j =
      B.baseChange (MvPolynomial β R)
        (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT i e : R) • q e))
        (∑ e : E(G), X e.val ⊗ₜ[R] ((fundamentalCycleMatrix o hT j e : R) • q e)) := by
  unfold cyclePairingPolynomial
  rfl

omit [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] in
/-- Evaluating the cycle-pairing polynomial pairs the cycle sums at the supplied weights. -/
@[simp]
theorem eval_cyclePairingPolynomial (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (x : β → R) (i j : (E(G) \ T : Set β)) :
    eval x (cyclePairingPolynomial (o := o) hT B q i j) =
      B (∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q e)
        (∑ e, (fundamentalCycleMatrix o hT j e * x e : R) • q e) := by
  change aeval x _ = _
  rw [cyclePairingPolynomial_def, ← LinearMap.BilinForm.baseChange_rTensor_rTensor (aeval x),
    LinearMap.BilinForm.baseChange_self_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, aeval_X,
    TensorProduct.lid_tmul, smul_smul, mul_comm (x _)]

end CyclePairing

variable [Module ℝ M]

private theorem eval_completedSquare (hT : G.IsSpanningForest T) (q : E(G) → M)
    (Q : QuadraticForm ℝ M) {x : β → ℝ} (hU : eval x (symanzikU ℝ G) ≠ 0) :
    eval x (symanzikU ℝ G * (∑ e : E(G), X e.val * C (Q (q e))) -
      ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT)
        (fun e => X e.val : E(G) → MvPolynomial β ℝ)).adjugate i j *
          cyclePairingPolynomial (o := o) hT (QuadraticMap.associated Q) q i j) =
      eval x (symanzikU ℝ G) *
        (∑ e : E(G), x e * Q (q e) -
            ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j *
              QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
                (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e)) := by
  simp only [map_sub, map_mul (eval x), map_sum (eval x), eval_X, eval_C,
    ← eval_symanzikU_mul_inv_loopMatrix o hT hU, eval_cyclePairingPolynomial,
    mul_sub, mul_sum, mul_assoc]

/-- On a connected graph, the adjugate of the loop matrix clears the denominator of the
completed square. The polynomial identity holds at all weights, including those where
`U` evaluates to zero. -/
theorem symanzikF₀_eq_mul_sub_sum_adjugate_mul_cyclePairingPolynomial [Fintype L] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) :
    symanzikF₀ G Q a p =
      symanzikU ℝ G * (∑ e : E(G), X e.val * C (Q (q e))) -
        ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT)
          (fun e => X e.val : E(G) → MvPolynomial β ℝ)).adjugate i j *
            cyclePairingPolynomial (o := o) hT (QuadraticMap.associated Q) q i j := by
  classical
  refine MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ))
    (fun _ => Set.Ioi_infinite _) fun x hx => ?_
  have hpos (e : β) : 0 < x e := hx e (Set.mem_univ _)
  have hU₀ : eval x (symanzikU ℝ G) ≠ 0 :=
    (eval_symanzikU_pos (fun e _ => hpos e)).ne'
  have h := (div_eq_iff hU₀).mp
    (eval_symanzikF₀_div_eval_symanzikU_of_weights_ne_zero hG hT hq Q
      (fun e _ => (hpos e).ne') hU₀)
  rw [eval_completedSquare hT q Q hU₀, h, mul_comm]

/-- **The second Symanzik polynomial from the loop momenta.** The ratio `F₀ / U` is the quadratic
form `∑ e, x e * Q (q e)` of any routing `q` of the external momenta on a connected graph, minus
the square completed in the loop momenta. This correction applies the inverse loop matrix to
the weighted sums of `q` around the fundamental cycles of any spanning forest. Individual edge
weights may vanish where the first Symanzik polynomial evaluates to a nonzero value. -/
theorem eval_symanzikF₀_div_eval_symanzikU [Fintype L]
    (hG : G.Connected) (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) {x : β → ℝ}
    (hU : eval x (symanzikU ℝ G) ≠ 0) :
    eval x (symanzikF₀ G Q a p) / eval x (symanzikU ℝ G) =
      ∑ e : E(G), x e * Q (q e) -
        ∑ i, ∑ j, (loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j *
          QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
            (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) := by
  apply (div_eq_iff hU).mpr
  rw [symanzikF₀_eq_mul_sub_sum_adjugate_mul_cyclePairingPolynomial hG hT hq Q]
  rw [eval_completedSquare hT q Q hU, mul_comm]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
