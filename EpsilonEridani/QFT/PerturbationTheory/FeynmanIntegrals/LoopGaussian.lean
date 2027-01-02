/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.EuclideanIntegral
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gaussian.PosDef
import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix.WeightedGram
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.BilinearForm
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.QuadraticForm

/-!
# Gaussian integration over the loop momenta

In the Schwinger representation of a Euclidean Feynman integral, the edge `e` carries a parameter
`x e > 0`, and the momenta enter through the Gaussian `exp (-∑ e, x e * (‖k e‖ ^ 2 + m e ^ 2))`.
This file integrates that Gaussian over all momentum routings `k`.

Fix a spanning forest with fundamental cycle matrix `C`, and let `q` be any routing of the external
momenta. The other routings differ from `q` by loop momenta `ℓ`, and

`∑ e, x e * ‖k e‖ ^ 2 =
  ∑ i, ∑ j, A i j * ⟪ℓ i, ℓ j⟫ + 2 * ∑ i, ⟪Q i, ℓ i⟫ + ∑ e, x e * ‖q e‖ ^ 2`,

where `A` is the loop matrix and `Q i = ∑ e, (C i e * x e) • q e` is the weighted sum of `q` around
the `i`-th cycle. With the measure `d ^ d ℓ / π ^ (d / 2)` for each loop momentum (`loopMeasure`),
the integral in `d` dimensions is therefore

`(det A) ^ (-d / 2) * exp (∑ i, ∑ j, A⁻¹ i j * ⟪Q i, Q j⟫ - ∑ e, x e * (‖q e‖ ^ 2 + m e ^ 2))`,

and `det A` is the first Symanzik polynomial `U` at `x`. For a connected graph the exponent is
`-F / U`, with `F` the second Symanzik polynomial, by the completed square of
`eval_symanzikF₀_div_eval_symanzikU`.

## Main results

* `sum_mul_norm_sq_sum_smul_add` and `sum_mul_norm_sq_loopRouting_add`: the quadratic form in the
  loop momenta, for any integral cycle matrix and for the fundamental cycles of a spanning forest.
* `Matrix.PosDef.lintegral_exp_neg_sum_mul_inner_add_pi_loopMeasure`: the Gaussian integral of a
  positive definite matrix over loop momenta.
* `lintegral_exp_neg_routingMeasure` and
  `lintegral_exp_neg_routingMeasure_eq_eval_symanzikU_rpow_mul_exp`: the Gaussian integral over
  momentum routings, in terms of the loop matrix and of the first Symanzik polynomial.
* `lintegral_exp_neg_routingMeasure_eq_symanzik`: the same integral for a connected graph, in terms
  of the two Symanzik polynomials.

## References

* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2-3.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585, §3.
-/

public section

open Finset Graph Matrix MeasureTheory Module Real
open scoped ENNReal RealInnerProductSpace

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

section QuadraticForm

variable {α β M : Type*} {G : Graph α β} [Fintype E(G)] [SeminormedAddCommGroup M]
  [InnerProductSpace ℝ M]

/-- The weighted sum of the squared edge momenta `∑ i, C i e • ℓ i + q e`, for any integral cycle
matrix `C`, is a quadratic polynomial in the loop momenta `ℓ`. Its quadratic part is the loop matrix
of `C`. -/
theorem sum_mul_norm_sq_sum_smul_add {ι : Type*} [Fintype ι] (C : Matrix ι E(G) ℤ) (x : E(G) → ℝ)
    (ℓ : ι → M) (q : E(G) → M) :
    ∑ e, x e * ‖∑ i, C i e • ℓ i + q e‖ ^ 2 =
      ∑ i, ∑ j, weightedGram C x i j * ⟪ℓ i, ℓ j⟫ +
        2 * ∑ i, ⟪∑ e, (C i e * x e) • q e, ℓ i⟫ + ∑ e, x e * ‖q e‖ ^ 2 := by
  have hquad : ∑ e, x e * ‖∑ i, C i e • ℓ i‖ ^ 2 =
      ∑ i, ∑ j, weightedGram C x i j * ⟪ℓ i, ℓ j⟫ := by
    simp only [weightedGram_apply, sum_mul]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, mul_sum,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [real_inner_comm]
      ring
  have hlin : ∑ e, x e * ⟪∑ i, C i e • ℓ i, q e⟫ = ∑ i, ⟪∑ e, (C i e * x e) • q e, ℓ i⟫ := by
    simpa only [Matrix.map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul, smul_eq_mul,
      innerₗ_apply_apply, fun e => real_inner_comm (q e) (∑ i, C i e • ℓ i)] using
      (C.map (Int.castRingHom ℝ)).sum_smul_bilin_sum_smul (innerₗ M) x q ℓ
  simp only [norm_add_sq_real, mul_add, sum_add_distrib, hquad, ← hlin, mul_sum]
  congr 2
  exact sum_congr rfl fun e _ => by ring

/-- **The quadratic form in the loop momenta.** The weighted sum of the squared edge momenta has the
loop matrix as its quadratic part, and its linear part pairs each loop momentum with the weighted
sum of `q` around its fundamental cycle. -/
theorem sum_mul_norm_sq_loopRouting_add [DecidableEq V(G)] {T : Set β}
    [Fintype (E(G) \ T : Set β)] (o : G.Orientation) (hT : G.IsSpanningForest T)
    (x : E(G) → ℝ) (ℓ : (E(G) \ T : Set β) → M) (q : E(G) → M) :
    ∑ e, x e * ‖loopRouting ℝ M o hT ℓ e + q e‖ ^ 2 =
      ∑ i, ∑ j, weightedGram (fundamentalCycleMatrix o hT) x i j * ⟪ℓ i, ℓ j⟫ +
        2 * ∑ i, ⟪∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e, ℓ i⟫ +
          ∑ e, x e * ‖q e‖ ^ 2 := by
  simp only [loopRouting_apply, sum_mul_norm_sq_sum_smul_add]

end QuadraticForm

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **The Gaussian integral over loop momenta.** With the measure `d ^ d k / π ^ (d / 2)` for each
loop momentum, the Gaussian of a positive definite matrix `A` has integral `(det A) ^ (-d / 2)`
times the exponential from completing the square. -/
theorem _root_.Matrix.PosDef.lintegral_exp_neg_sum_mul_inner_add_pi_loopMeasure {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → M) :
    ∫⁻ ℓ, ENNReal.ofReal (rexp (-∑ i, ∑ j, A i j * ⟪ℓ i, ℓ j⟫ + 2 * ∑ i, ⟪b i, ℓ i⟫))
        ∂Measure.pi (fun _ => loopMeasure M) =
      ENNReal.ofReal (A.det ^ (-(finrank ℝ M : ℝ) / 2) *
        rexp (∑ i, ∑ j, A⁻¹ i j * ⟪b i, b j⟫)) := by
  have hdet := hA.det_pos
  have hπ : π ^ (-(Fintype.card ι * finrank ℝ M : ℝ) / 2) *
      (π ^ Fintype.card ι / A.det) ^ (finrank ℝ M / 2 : ℝ) =
        A.det ^ (-(finrank ℝ M : ℝ) / 2) := by
    have hexp : -(Fintype.card ι * finrank ℝ M : ℝ) / 2 =
        Fintype.card ι * (-(finrank ℝ M / 2 : ℝ)) := by ring
    rw [hexp, rpow_natCast_mul pi_nonneg, neg_div, rpow_neg (by positivity), rpow_neg hdet.le,
      div_rpow (by positivity) hdet.le]
    field_simp
  rw [pi_loopMeasure, lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal
      (hA.integrable_exp_neg_sum_mul_inner_add b) (.of_forall fun _ => (exp_pos _).le),
    hA.integral_exp_neg_sum_mul_inner_add, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hπ]

section Routing

variable {α β L : Type*} {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)] [Fintype L]
  {T : Set β} [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] {o : G.Orientation}
  {a : L → V(G)} {p : L → M} {q : E(G) → M}

/-- **The Gaussian integral over momentum routings**, in terms of the loop matrix of any spanning
forest and any routing `q` of the external momenta. The measure is `d ^ d ℓ / π ^ (d / 2)` for each
loop momentum. -/
theorem lintegral_exp_neg_routingMeasure (hT : G.IsSpanningForest T)
    (hq : q ∈ momentumRoutings ℝ o a p) (m : β → ℝ) {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    ∫⁻ k, ENNReal.ofReal (rexp (-∑ e, x e * (‖k e‖ ^ 2 + m e ^ 2)))
        ∂routingMeasure (loopMeasure M) o a p =
      ENNReal.ofReal ((weightedGram (fundamentalCycleMatrix o hT) x).det ^
        (-(finrank ℝ M : ℝ) / 2) *
        rexp (∑ i, ∑ j, (weightedGram (fundamentalCycleMatrix o hT) x)⁻¹ i j *
            ⟪∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e,
              ∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e⟫ -
          ∑ e, x e * (‖q e‖ ^ 2 + m e ^ 2))) := by
  let Q (i : (E(G) \ T : Set β)) : M := ∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e
  have hexp (ℓ : (E(G) \ T : Set β) → M) :
      ENNReal.ofReal (rexp (-∑ e, x e * (‖(loopRouting ℝ M o hT ℓ + q) e‖ ^ 2 + m e ^ 2))) =
        ENNReal.ofReal (rexp (-∑ e, x e * (‖q e‖ ^ 2 + m e ^ 2))) *
          ENNReal.ofReal (rexp (-∑ i, ∑ j, weightedGram (fundamentalCycleMatrix o hT) x i j *
            ⟪ℓ i, ℓ j⟫ + 2 * ∑ i, ⟪(-Q) i, ℓ i⟫)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    simp only [mul_add, sum_add_distrib, Pi.add_apply, Pi.neg_apply, inner_neg_left,
      sum_neg_distrib, sum_mul_norm_sq_loopRouting_add, Q]
    congr 2
    ring
  rw [lintegral_routingMeasure_eq_of_mem hT hq]
  simp only [hexp]
  have hA := posDef_weightedGram_fundamentalCycleMatrix o hT hx
  rw [lintegral_const_mul _ (by fun_prop), hA.lintegral_exp_neg_sum_mul_inner_add_pi_loopMeasure,
    ← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
  simp only [Pi.neg_apply, inner_neg_neg, neg_add_eq_sub, Q]

/-- **The Gaussian integral over momentum routings**, with the first Symanzik polynomial as its
determinant. The measure is `d ^ d ℓ / π ^ (d / 2)` for each loop momentum. -/
theorem lintegral_exp_neg_routingMeasure_eq_eval_symanzikU_rpow_mul_exp (hT : G.IsSpanningForest T)
    (hq : q ∈ momentumRoutings ℝ o a p) (m : β → ℝ) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    ∫⁻ k, ENNReal.ofReal (rexp (-∑ e : E(G), x e * (‖k e‖ ^ 2 + m e ^ 2)))
        ∂routingMeasure (loopMeasure M) o a p =
      ENNReal.ofReal (MvPolynomial.eval x (symanzikU ℝ G) ^ (-(finrank ℝ M : ℝ) / 2) *
        rexp (∑ i, ∑ j, (weightedGram (fundamentalCycleMatrix o hT) (x ∘ Subtype.val))⁻¹ i j *
            ⟪∑ e, (fundamentalCycleMatrix o hT i e * x e) • q e,
              ∑ e, (fundamentalCycleMatrix o hT j e * x e) • q e⟫ -
          ∑ e : E(G), x e * (‖q e‖ ^ 2 + m e ^ 2))) := by
  rw [← det_weightedGram_eq_eval_symanzikU o hT]
  exact lintegral_exp_neg_routingMeasure hT hq m fun e => hx e e.property

omit [Fintype (E(G) \ T : Set β)] [DecidableEq (E(G) \ T : Set β)] in
/-- **The Gaussian integral over momentum routings in terms of the Symanzik polynomials.** For a
connected graph and external momenta that sum to zero, it is `U ^ (-d / 2) * exp (-F / U)`, where
`U` and `F` are the values of the two Symanzik polynomials at the weights `x`. The measure is
`d ^ d ℓ / π ^ (d / 2)` for each loop momentum. -/
theorem lintegral_exp_neg_routingMeasure_eq_symanzik (hG : G.Connected)
    (o : G.Orientation) (a : L → V(G)) (hp : ∑ l, p l = 0) (m : β → ℝ) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 < x e) :
    ∫⁻ k, ENNReal.ofReal (rexp (-∑ e : E(G), x e * (‖k e‖ ^ 2 + m e ^ 2)))
        ∂routingMeasure (loopMeasure M) o a p =
      ENNReal.ofReal (MvPolynomial.eval x (symanzikU ℝ G) ^ (-(finrank ℝ M : ℝ) / 2) *
        rexp (-(MvPolynomial.eval x (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M))
          a p m) / MvPolynomial.eval x (symanzikU ℝ G)))) := by
  classical
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
  obtain ⟨q, hq⟩ :=
    (nonempty_momentumRoutings_iff_of_connected (R := ℝ) (o := o) (a := a) hG).mpr hp
  have hU : 0 < MvPolynomial.eval x (symanzikU ℝ G) := eval_symanzikU_pos hx
  have hassoc : QuadraticMap.associated (R := ℝ) (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) =
      innerₗ M := QuadraticMap.associated_left_inverse ℝ fun v w => real_inner_comm w v
  have hF₀ := eval_symanzikF₀_div_eval_symanzikU hG hT hq
    (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) hU.ne'
  simp only [hassoc, LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq] at hF₀
  rw [lintegral_exp_neg_routingMeasure_eq_eval_symanzikU_rpow_mul_exp hT hq m hx, eval_symanzikF,
    add_div, mul_div_cancel_left₀ _ hU.ne', hF₀]
  congr 3
  simp only [mul_add, sum_add_distrib, mul_comm (m _ ^ 2)]
  ring

end Routing

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
