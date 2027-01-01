/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Constructions.OrthantSlice
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.Schwinger
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.FeynmanParameters
import EpsilonEridani.Mathematics.Logic.Function.ExtendExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.MvPolynomialZeroLocusExtensions

/-!
# The Feynman-parameter representation of the Euclidean Feynman integral

Let `G` be a connected graph with `L` loops, propagator powers `ν e` and momenta in dimension `d`.
Both Symanzik polynomials are homogeneous, `U` of degree `L` and `F` of degree `L + 1`. In the
Schwinger representation, the integral along each ray of the positive orthant is therefore a Gamma
integral. Where `F` is positive, it converges if and only if `L * d / 2 < ∑ ν`, that is, when the
superficial degree of divergence of `G` is negative. Where `F` vanishes, it is infinite, and so is
the power of `F` below in `ℝ≥0∞`. What remains is an integral over a slice `∑ e ∈ S, x e = 1` of the
orthant, with integrand

`∏ e, x e ^ (ν e - 1) * U(x) ^ (∑ ν - (L + 1) * d / 2) * F(x) ^ (-(∑ ν - L * d / 2))`.

The set `S` of edges is arbitrary, as long as it is not empty. This is the Cheng–Wu theorem. For the
set of all edges the slice is the relative interior of the standard simplex, and the formula is the
usual Feynman-parameter representation.

## Main results

* `euclideanLIntegral_eq_lintegral_feynmanParameters`: the representation in `ℝ≥0∞`, also for
  divergent integrals.
* `euclideanIntegral_eq_integral_feynmanParameters`: the representation as a Bochner integral.

## References

* H. Cheng and T. T. Wu, *Expanding Protons: Scattering at High Energies*, MIT Press (1987),
  appendix on Feynman parameters.
* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2-3.
-/

public section

open Graph MeasureTheory Module Set
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β}

variable [Fintype E(G)]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace M] [BorelSpace M] [DecidableEq V(G)] [Fintype L] [Finite V(G)]
  {S : Finset E(G)} {ν : β → ℝ}

omit [DecidableEq V(G)] in
/-- The part of the Schwinger integrand in front of the exponential is homogeneous on the positive
orthant, of degree `∑ ν - L * d / 2 - n` for `n` edges and `L` loops. -/
private theorem ofReal_pow_card_mul_weight {t : ℝ} (ht : 0 < t) {x : E(G) → ℝ}
    (hx : ∀ e, 0 < x e) (d : ℝ) :
    ENNReal.ofReal (t ^ Fintype.card E(G)) *
        ((∏ e : E(G), ENNReal.ofReal ((t • x) e ^ (ν e - 1))) * ENNReal.ofReal
          (MvPolynomial.eval (Function.extend Subtype.val (t • x) 0) (symanzikU ℝ G) ^ (-d / 2))) =
      ENNReal.ofReal (t ^ (∑ e : E(G), ν e - G.loopNumber * d / 2)) *
        ((∏ e : E(G), ENNReal.ofReal (x e ^ (ν e - 1))) * ENNReal.ofReal
          (MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) ^ (-d / 2))) := by
  have hu : 0 < MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) :=
    eval_symanzikU_pos (Function.extend_subtypeVal_pos hx)
  have hpow : t ^ (∑ e : E(G), ν e) *
      MvPolynomial.eval (Function.extend Subtype.val (t • x) 0) (symanzikU ℝ G) ^ (-d / 2) =
      t ^ (∑ e : E(G), ν e - G.loopNumber * d / 2) *
        MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) ^ (-d / 2) := by
    rw [Function.extend_smul_zero, symanzikU_isHomogeneous.eval_smul,
      Real.mul_rpow (by positivity) hu.le, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 2
    ring
  rw [← mul_assoc, ofReal_pow_card_mul_prod_rpow_sub_one ht hx fun e => ν e, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity), hpow, ENNReal.ofReal_mul (by positivity)]
  ring

omit [Fintype E(G)] [FiniteDimensional ℝ M] [MeasurableSpace M] [BorelSpace M]
  [DecidableEq V(G)] in
/-- The ratio `F / U` of the Symanzik polynomials is homogeneous of degree one. Its negative is the
exponent in the Schwinger representation. -/
private theorem eval_symanzikF_div_eval_symanzikU_smul [Finite E(G)] (Q : QuadraticForm ℝ M)
    (a : L → V(G)) (p : L → M) (m : β → ℝ) {t : ℝ} (ht : t ≠ 0) (x : E(G) → ℝ) :
    MvPolynomial.eval (Function.extend Subtype.val (t • x) 0) (symanzikF G Q a p m) /
        MvPolynomial.eval (Function.extend Subtype.val (t • x) 0) (symanzikU ℝ G) =
      t * (MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikF G Q a p m) /
        MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G)) := by
  rw [Function.extend_smul_zero, symanzikU_isHomogeneous.eval_smul,
    (symanzikF_isHomogeneous Q a p m).eval_smul, pow_succ, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ht), mul_div_assoc]

/-- **The Feynman-parameter representation, with the Cheng–Wu theorem.** For a connected graph with
`L` loops and external momenta that sum to zero, let `L * d / 2 < ∑ e, ν e`. The Feynman integral in
dimension `d` is the integral of
`∏ e, x e ^ (ν e - 1) * U(x) ^ (∑ ν - (L + 1) * d / 2) * F(x) ^ (-(∑ ν - L * d / 2))` over the slice
`∑ e ∈ S, x e = 1` of the positive orthant, times `Γ(∑ ν - L * d / 2) / ∏ e, Γ(ν e)`. The set `S` of
edges is arbitrary and not empty. The identity holds in `ℝ≥0∞`, also for divergent integrals. -/
theorem euclideanLIntegral_eq_lintegral_feynmanParameters (hG : G.Connected) (o : G.Orientation)
    (a : L → V(G)) {p : L → M} (hp : ∑ l, p l = 0) (m : β → ℝ) (hν : ∀ e : E(G), 0 < ν e)
    (hS : S.Nonempty) (hs : (G.loopNumber : ℝ) * finrank ℝ M / 2 < ∑ e : E(G), ν e) :
    euclideanLIntegral o a p m ν =
      ENNReal.ofReal (Real.Gamma (∑ e : E(G), ν e - G.loopNumber * finrank ℝ M / 2)) /
          (∏ e : E(G), ENNReal.ofReal (Real.Gamma (ν e))) *
        ∫⁻ x, (∏ e : E(G), ENNReal.ofReal (x e ^ (ν e - 1))) *
          ENNReal.ofReal (MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) ^
            (∑ e : E(G), ν e - (G.loopNumber + 1) * finrank ℝ M / 2)) *
          ENNReal.ofReal (MvPolynomial.eval (Function.extend Subtype.val x 0)
            (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m)) ^
              (-(∑ e : E(G), ν e - G.loopNumber * finrank ℝ M / 2)) ∂orthantSliceMeasure S := by
  let u (x : E(G) → ℝ) : ℝ := MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G)
  let f (x : E(G) → ℝ) : ℝ := MvPolynomial.eval (Function.extend Subtype.val x 0)
    (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m)
  let w (x : E(G) → ℝ) : ℝ≥0∞ := (∏ e : E(G), ENNReal.ofReal (x e ^ (ν e - 1))) *
    ENNReal.ofReal (u x ^ (-(finrank ℝ M : ℝ) / 2))
  let s : ℝ := ∑ e : E(G), ν e - G.loopNumber * finrank ℝ M / 2
  have hs₀ : 0 < s := sub_pos.mpr hs
  have hum : Measurable u := by fun_prop
  have hfm : Measurable f := by fun_prop
  have hu {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) : 0 < u x :=
    eval_symanzikU_pos (Function.extend_subtypeVal_pos hx)
  rw [euclideanLIntegral_eq_lintegral_symanzik hG o a hp m ν hν, ← ENNReal.mul_div_right_comm]
  congr 1
  calc _ = ∫⁻ x in univ.pi fun _ : E(G) => Ioi (0 : ℝ),
        w x * ENNReal.ofReal (Real.exp (-(f x / u x))) := by
        refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
          fun x hx => ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hu fun e => hx e (Set.mem_univ e)).le _),
          ← mul_assoc]
    _ = ENNReal.ofReal (Real.Gamma s) *
          ∫⁻ x, w x * ENNReal.ofReal (f x / u x) ^ (-s) ∂orthantSliceMeasure S :=
        lintegral_orthant_mul_exp_neg hS hs₀ (by fun_prop) (by fun_prop)
          (fun t ht x hx => ofReal_pow_card_mul_weight ht hx (finrank ℝ M))
          (fun t ht x _ => eval_symanzikF_div_eval_symanzikU_smul _ a p m ht.ne' x)
    _ = _ := by
        refine congrArg _ (lintegral_congr_ae
          ((ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => ?_))
        have hux := hu hx.1
        have hexp : u x ^ (-(finrank ℝ M : ℝ) / 2) * u x ^ s =
            u x ^ (∑ e : E(G), ν e - (G.loopNumber + 1) * finrank ℝ M / 2) := by
          rw [← Real.rpow_add hux]
          congr 1
          ring
        have hfu : ENNReal.ofReal (f x / u x) ^ (-s) =
            ENNReal.ofReal (u x ^ s) * ENNReal.ofReal (f x) ^ (-s) := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hux).le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hux), Real.inv_rpow hux.le,
            Real.rpow_neg hux.le, inv_inv]
        dsimp only [w]
        rw [hfu, ← mul_assoc, mul_assoc (∏ e : E(G), _), ← ENNReal.ofReal_mul (by positivity), hexp]

/-- **The Feynman-parameter representation as a Bochner integral**, for the same slices as
`euclideanLIntegral_eq_lintegral_feynmanParameters`. For a divergent Feynman integral both sides
are `0`. -/
theorem euclideanIntegral_eq_integral_feynmanParameters (hG : G.Connected) (o : G.Orientation)
    (a : L → V(G)) {p : L → M} (hp : ∑ l, p l = 0) (m : β → ℝ) (hν : ∀ e : E(G), 0 < ν e)
    (hS : S.Nonempty) (hs : (G.loopNumber : ℝ) * finrank ℝ M / 2 < ∑ e : E(G), ν e) :
    euclideanIntegral o a p m ν =
      Real.Gamma (∑ e : E(G), ν e - G.loopNumber * finrank ℝ M / 2) /
          (∏ e : E(G), Real.Gamma (ν e)) *
        ∫ x, (∏ e : E(G), x e ^ (ν e - 1)) *
          MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) ^
            (∑ e : E(G), ν e - (G.loopNumber + 1) * finrank ℝ M / 2) *
          MvPolynomial.eval (Function.extend Subtype.val x 0)
            (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m) ^
              (-(∑ e : E(G), ν e - G.loopNumber * finrank ℝ M / 2)) ∂orthantSliceMeasure S := by
  have hs₀ := sub_pos.mpr hs
  have hQ (q : M) : 0 ≤ LinearMap.BilinMap.toQuadraticMap (innerₗ M) q := by
    simp
  have hΓ (r : ℝ) (hr : 0 < r) : (ENNReal.ofReal (Real.Gamma r)).toReal = Real.Gamma r :=
    ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos hr).le
  rw [euclideanIntegral_eq_toReal,
    euclideanLIntegral_eq_lintegral_feynmanParameters hG o a hp m hν hS hs]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_prod, hΓ _ (hν _), hΓ _ hs₀]
  congr 1
  have hprod {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) : 0 < ∏ e : E(G), x e ^ (ν e - 1) :=
    Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (hx e) _
  have hU {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
      0 < MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) :=
    eval_symanzikU_pos (Function.extend_subtypeVal_pos hx)
  by_cases hF : symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m = 0
  · -- The integrand in `ℝ≥0∞` is infinite almost everywhere, and the real integrand is zero.
    have htop : ∀ᵐ x ∂orthantSliceMeasure S, (∏ e : E(G), ENNReal.ofReal (x e ^ (ν e - 1))) *
          ENNReal.ofReal (MvPolynomial.eval (Function.extend Subtype.val x 0) (symanzikU ℝ G) ^
            (∑ e : E(G), ν e - (G.loopNumber + 1) * finrank ℝ M / 2)) *
          ENNReal.ofReal 0 ^ (-(∑ e : E(G), ν e - G.loopNumber * finrank ℝ M / 2)) = ∞ := by
      refine (ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => ?_
      rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs₀),
        ← ENNReal.ofReal_prod_of_nonneg fun e _ => Real.rpow_nonneg (hx.1 e).le _]
      exact ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (hprod hx.1)).ne'
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hU hx.1) _)).ne')
    simp only [hF, map_zero, Real.zero_rpow (neg_ne_zero.mpr hs₀.ne'), mul_zero, integral_zero]
    rw [lintegral_congr_ae htop, lintegral_const, ENNReal.top_mul']
    split_ifs <;> simp
  · have hFpos {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
        0 < MvPolynomial.eval (Function.extend Subtype.val x 0)
          (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m) :=
      (eval_symanzikF_pos_iff _ a p m hQ (Function.extend_subtypeVal_pos hx)).mpr hF
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => (mul_pos
        (mul_pos (hprod hx.1) (Real.rpow_pos_of_pos (hU hx.1) _))
        (Real.rpow_pos_of_pos (hFpos hx.1) _)).le)
      (Measurable.aestronglyMeasurable (by fun_prop))]
    refine congrArg _ (lintegral_congr_ae
      ((ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => ?_))
    have hUx := Real.rpow_pos_of_pos (hU hx.1)
      (∑ e : E(G), ν e - (G.loopNumber + 1) * finrank ℝ M / 2)
    simp only [ENNReal.ofReal_mul (mul_pos (hprod hx.1) hUx).le, ENNReal.ofReal_mul (hprod hx.1).le,
      ENNReal.ofReal_rpow_of_pos (hFpos hx.1),
      ENNReal.ofReal_prod_of_nonneg fun e _ => Real.rpow_nonneg (hx.1 e).le _]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
