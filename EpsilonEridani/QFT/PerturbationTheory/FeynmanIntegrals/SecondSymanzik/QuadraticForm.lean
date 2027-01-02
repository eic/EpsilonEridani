/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
public import EpsilonEridani.Mathematics.Algebra.MvPolynomial.WeightedRowPairing.Basic
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.MatrixExtensions
import EpsilonEridani.Mathematics.Graph.MatrixTree
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.CompletingSquare
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.ReducedLaplacian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The second Symanzik polynomial and the quadratic form of the loop momenta

Give each edge `e` of a connected graph a weight `x e`, and let the external momenta enter through a
quadratic form `Q` with associated bilinear form `B`. The weighted sum `∑ e, x e * Q (k e)` over the
edges is a quadratic polynomial in the loop momenta of the routing `k`, with the loop matrix `A` as
its quadratic part. Completing the square leaves the constant

`∑ e, x e * Q (q e) - ∑ i, ∑ j, A⁻¹ i j * B (b i) (b j)`, with `b i = ∑ e, (C i e * x e) • q e`,

where `q` is any routing of the external momenta and `C` is the matrix of fundamental cycles of a
spanning forest. This file proves that the constant is `F₀ / U`, the ratio of the momentum part of
the second Symanzik polynomial to the first (`eval_symanzikF₀_div_eval_symanzikU`).
For this algebraic identity the quadratic form may be indefinite, and individual weights may
vanish as long as `U ≠ 0`.
In the positive-weight Euclidean Schwinger representation, the Gaussian integral over loop
momenta contributes the exponential factor `exp (-F₀ / U)` for the momentum term.

When all weights are nonzero and `U ≠ 0`, the proof reads the weights as resistances.
Completing the square removes the
loop momenta, so the constant is a quadratic form in the external momenta alone. Conservation of
momentum expresses it by its values on unit flows between two legs. The value on a unit flow from
`v` to `w` is the effective resistance. The flow that remains, multiplied by the resistances, is the
differential of a potential. Cramer's rule for the weighted Laplacian
(`Graph.det_reducedWeightedLapMatrix_singleton_mul_sub_eq`) and the matrix-tree theorem write `U`
times its value as a sum over the spanning two-forests separating `v` from `w`. The adjugate
identity `symanzikF₀_eq_mul_sub_completedSquareCorrection` clears the denominator
to give a polynomial identity. Mathlib’s `MvPolynomial.funext_set` extends the identity from
positive weights to all weights. The ratio formula follows wherever `U ≠ 0`.
Mathlib's `Matrix.toMvPolynomial` encodes the weighted kinetic term, and
`RingHom.map_adjugate` evaluates the adjugate of the polynomial loop matrix.
The correction uses TauCeti's `Matrix.trace_transpose_mul_eq_sum` and
`Matrix.adjugate_eq_det_smul_of_mul_eq_one`.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §2, equations (6) and (8)–(9), for the convention and completed square, and §4 for forests.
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
    rw [← weightedGram_def, det_weightedGram_eq_eval_symanzikU]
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

/-- The diagonal-weight specialization of the Schur-complement expansion. -/
private theorem sub_sum_inv_weightedGram_eq_sum_rowSpanSchurCompl
    [DecidableEq E(G)] [AddCommGroup M] [Module ℝ M] (hT : G.IsSpanningForest T)
    (Q : QuadraticForm ℝ M) (q : E(G) → M) (x : E(G) → ℝ) :
    ∑ e, x e * Q (q e) - ∑ i, ∑ j, (weightedGram (fundamentalCycleMatrix o hT) x)⁻¹ i j *
        QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
          (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) =
      ∑ e, ∑ e', rowSpanSchurCompl ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))
        (diagonal x) e e' * QuadraticMap.associated Q (q e) (q e') := by
  have h := sum_smul_sub_sum_inv_smul_eq_sum_rowSpanSchurCompl_diagonal_smul
    ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ)) x
    (QuadraticMap.associated (R := ℝ) Q) q
  rw [← weightedGram_def] at h
  simpa only [smul_eq_mul, QuadraticMap.associated_eq_self_apply,
    Matrix.map_apply, Int.coe_castRingHom] using h

/-- The completed square of a routing `q` is minus half the sum, over the pairs of legs, of the
values of the Schur complement on the unit flows between them, each weighted by the bilinear form of
the two external momenta. -/
private theorem sum_rowSpanSchurCompl_mul_eq [Fintype L] [DecidableEq L]
    [DecidableEq E(G)] [AddCommGroup M] [Module ℝ M] (hT : G.IsSpanningForest T) {a : L → V(G)}
    {p : L → M} {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p) (hp : ∑ l, p l = 0)
    (Q : QuadraticForm ℝ M) {x : E(G) → ℝ}
    (hA : IsUnit (weightedGram (fundamentalCycleMatrix o hT) x).det) :
    ∑ e, ∑ e', rowSpanSchurCompl ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))
        (diagonal x) e e' * QuadraticMap.associated Q (q e) (q e') =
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
  rw [weightedGram_def] at hA
  have hW := (isSymm_diagonal x).rowSpanSchurCompl
    ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))
  have h := hW.two_smul_sum_smul_eq_neg_sum_dotProduct_mulVec_sub_smul
    (QuadraticMap.associated (R := ℝ) Q) (rowSpanSchurCompl_mul_transpose hA) D hp hDq
  rw [nsmul_eq_mul, Nat.cast_ofNat, mul_comm, ← eq_div_iff two_ne_zero] at h
  simpa only [hD, smul_eq_mul] using h

private theorem eval_symanzikF₀_div_eval_symanzikU_of_weights_ne_zero
    [Fintype L] [AddCommGroup M] [Module ℝ M]
    (hG : G.Connected) (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), x e ≠ 0) (hU : eval x (symanzikU ℝ G) ≠ 0)
    [DecidableEq E(G)] :
    eval x (symanzikF₀ G Q a p) / eval x (symanzikU ℝ G) =
      ∑ e, ∑ e', rowSpanSchurCompl ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))
        (diagonal (x ∘ Subtype.val)) e e' * QuadraticMap.associated Q (q e) (q e') := by
  classical
  let := hG.finite_connectedComponent
  let := Graph.finite_vertexSet (K := G)
  have hp : ∑ l, p l = 0 := (nonempty_momentumRoutings_iff_of_connected hG).mp ⟨q, hq⟩
  have hA := (det_weightedGram_eq_eval_symanzikU o hT x).symm ▸ hU.isUnit
  -- Completing the square leaves the Schur complement on the unit flows between two legs.
  refine Eq.trans ?_ (sum_rowSpanSchurCompl_mul_eq hT hq hp Q hA).symm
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

section Correction

variable {R : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

omit [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] in
/-- The polynomial correction from completing the loop square, with the denominator
cleared by the adjugate of the loop matrix. -/
noncomputable def completedSquareCorrection (o : G.Orientation) (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) : MvPolynomial β R :=
  letI := Fintype.ofFinite (E(G) \ T : Set β)
  letI := Classical.decEq (E(G) \ T : Set β)
  let A := weightedGram (fundamentalCycleMatrix o hT)
    (fun e => X e.val : E(G) → MvPolynomial β R)
  let P : Matrix (E(G) \ T : Set β) (E(G) \ T : Set β) (MvPolynomial β R) :=
    ((fundamentalCycleMatrix o hT).map (Int.castRingHom R)).weightedRowPairingPolynomial
      Subtype.val B q
  (A.adjugateᵀ * P).trace

/-- Expand the completed-square correction as a sum of products of adjugate entries and
weighted cycle-pairing polynomials. -/
theorem completedSquareCorrection_eq_sum (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) :
    completedSquareCorrection o hT B q =
      ∑ i, ∑ j, (weightedGram (fundamentalCycleMatrix o hT)
        (fun e => X e.val : E(G) → MvPolynomial β R)).adjugate i j *
          ((fundamentalCycleMatrix o hT).map (Int.castRingHom R)).weightedRowPairingPolynomial
            Subtype.val B q i j := by
  have hf : Fintype.ofFinite (E(G) \ T : Set β) = ‹Fintype (E(G) \ T : Set β)› :=
    Subsingleton.elim _ _
  have hd : Classical.decEq (E(G) \ T : Set β) = ‹DecidableEq (E(G) \ T : Set β)› :=
    Subsingleton.elim _ _
  unfold completedSquareCorrection
  dsimp only
  rw [hf, hd]
  exact Matrix.trace_transpose_mul_eq_sum _ _

/-- Evaluate the completed-square correction using the adjugate of the evaluated loop matrix
and the pairings of the weighted cycle sums, at arbitrary edge weights. -/
@[simp]
theorem eval_completedSquareCorrection (hT : G.IsSpanningForest T)
    (B : LinearMap.BilinForm R M) (q : E(G) → M) (x : β → R) :
    eval x (completedSquareCorrection o hT B q) =
      ∑ i, ∑ j, (weightedGram (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)).adjugate i j *
        B (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
          (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) := by
  have hmap := (eval x).map_adjugate (weightedGram (fundamentalCycleMatrix o hT)
    (fun e => X e.val : E(G) → MvPolynomial β R))
  simp only [RingHom.mapMatrix_apply, RingHom.map_weightedGram, Function.comp_def, eval_X] at hmap
  simp only [completedSquareCorrection_eq_sum, map_sum, map_mul,
    Matrix.eval_weightedRowPairingPolynomial, Matrix.map_apply, Int.coe_castRingHom]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (· * _) (congrFun₂ hmap i j)

end Correction

variable [AddCommGroup M] [Module ℝ M]

private theorem eval_completedSquare (hT : G.IsSpanningForest T) (q : E(G) → M)
    (Q : QuadraticForm ℝ M) {x : β → ℝ} (hU : eval x (symanzikU ℝ G) ≠ 0)
    [DecidableEq E(G)] :
    eval x (symanzikU ℝ G *
      rename Subtype.val (Matrix.toMvPolynomial (replicateRow Unit fun e => Q (q e)) ()) -
      completedSquareCorrection o hT (QuadraticMap.associated Q) q) =
      eval x (symanzikU ℝ G) *
        ∑ e, ∑ e', rowSpanSchurCompl ((fundamentalCycleMatrix o hT).map (Int.castRingHom ℝ))
          (diagonal (x ∘ Subtype.val)) e e' * QuadraticMap.associated Q (q e) (q e') := by
  let A := weightedGram (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)
  have hdet : A.det = eval x (symanzikU ℝ G) := det_weightedGram_eq_eval_symanzikU o hT x
  have hA : IsUnit A.det := hdet.symm ▸ hU.isUnit
  have hadj := adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv A hA)
  rw [hdet] at hadj
  have hcorrection : eval x (completedSquareCorrection o hT (QuadraticMap.associated Q) q) =
      eval x (symanzikU ℝ G) * ∑ i, ∑ j, A⁻¹ i j *
        QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
          (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) := by
    rw [eval_completedSquareCorrection]
    change (∑ i, ∑ j, A.adjugate i j * _) = _
    simp only [hadj, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  rw [map_sub, map_mul, eval_rename_toMvPolynomial_eq_sum, hcorrection,
    ← sub_sum_inv_weightedGram_eq_sum_rowSpanSchurCompl, mul_sub]
  simp only [A, replicateRow_apply, Function.comp_apply]

omit [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] in
/-- For a routing `q` of the external momenta on a connected graph, `F₀` equals
`U * ∑ e, X e * Q (q e)` minus the adjugate correction from completing the loop square.
The identity holds at all weights, including those where `U` evaluates to zero. -/
theorem symanzikF₀_eq_mul_sub_completedSquareCorrection [Fintype L] (hG : G.Connected)
    (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) :
    symanzikF₀ G Q a p =
      symanzikU ℝ G *
        rename Subtype.val (Matrix.toMvPolynomial (replicateRow Unit fun e => Q (q e)) ()) -
        completedSquareCorrection o hT (QuadraticMap.associated Q) q := by
  classical
  let := Fintype.ofFinite (E(G) \ T : Set β)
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
the inverse-loop-matrix correction applied to the weighted sums of `q` around the fundamental
cycles of any spanning forest. Individual edge
weights may vanish where the first Symanzik polynomial evaluates to a nonzero value. -/
theorem eval_symanzikF₀_div_eval_symanzikU [Fintype L]
    (hG : G.Connected) (hT : G.IsSpanningForest T) {a : L → V(G)} {p : L → M} {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (Q : QuadraticForm ℝ M) {x : β → ℝ}
    (hU : eval x (symanzikU ℝ G) ≠ 0) :
    eval x (symanzikF₀ G Q a p) / eval x (symanzikU ℝ G) =
      ∑ e : E(G), x e * Q (q e) -
        ∑ i, ∑ j, (weightedGram (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j *
          QuadraticMap.associated Q (∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e)
            (∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e) := by
  classical
  rw [symanzikF₀_eq_mul_sub_completedSquareCorrection hG hT hq Q,
    eval_completedSquare hT q Q hU]
  exact (mul_div_cancel_left₀ _ hU).trans
    (sub_sum_inv_weightedGram_eq_sum_rowSpanSchurCompl hT Q q (x ∘ Subtype.val)).symm

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
