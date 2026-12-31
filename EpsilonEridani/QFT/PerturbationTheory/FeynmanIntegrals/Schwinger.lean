/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.EuclideanIntegral
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.LIntegral
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.LoopGaussian
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Schwinger parameters for the Euclidean Feynman integral

The Schwinger parameter identity replaces each inverse power of a propagator denominator by
a Laplace integral on the positive half-line. The identity in `ℝ≥0∞` also covers a vanishing
denominator, where both sides are infinite. Applying the product formula for lower integrals and
Tonelli gives an integral over the positive orthant with an inner integral over the momentum
routings. The dependence on the momenta in the inner integral is a quadratic exponential,
and Gaussian integration (`lintegral_exp_neg_routingMeasure_eq_symanzik`) evaluates it in terms of
the two Symanzik polynomials `U` and `F`.

## Main results

* `euclideanLIntegral_eq_lintegral_schwinger`: the exchange of the parameter and momentum
  integrals.
* `euclideanLIntegral_eq_lintegral_symanzik`: the Schwinger representation of the Feynman integral
  of a connected graph, with integrand `∏ e, t e ^ (ν e - 1) * U ^ (-d / 2) * exp (-F / U)`.
* `euclideanLIntegral_ne_top_iff_lintegral_symanzik_ne_top`: the momentum-space integral converges
  if and only if the parametric integral does.

## References

The parametrization follows Itzykson and Zuber, *Quantum Field Theory*, §6-2-3.
The scalar identity is `EpsilonEridani.lintegral_rpow_mul_exp_neg_mul_Ioi`, and the
product formula is `TauCeti.lintegral_fintype_prod_eq_prod`.
-/

public section

open Finset Graph MeasureTheory Set
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace M] [BorelSpace M] [DecidableEq V(G)] [Fintype L]

/-- **Tonelli's step in Schwinger parametrization.** The Feynman integral is the lower integral
over positive Schwinger parameters of the quadratic exponential integrated over the momentum
routings, weighted by the propagator powers and normalized by the Gamma factors. The identity
holds for massless edges and divergent integrals. -/
theorem euclideanLIntegral_eq_lintegral_schwinger
    (o : G.Orientation) (a : L → V(G)) (p : L → M) (m ν : β → ℝ)
    (hν : ∀ e : E(G), 0 < ν e) :
    euclideanLIntegral o a p m ν =
      (∫⁻ t in univ.pi (fun _ : E(G) => Ioi (0 : ℝ)),
        (∏ e : E(G), ENNReal.ofReal (t e ^ (ν e - 1))) *
          ∫⁻ k, ENNReal.ofReal (Real.exp (-∑ e : E(G), t e * (‖k e‖ ^ 2 + m e ^ 2)))
            ∂routingMeasure (loopMeasure M) o a p) /
        ∏ e : E(G), ENNReal.ofReal (Real.Gamma (ν e)) := by
  have hGamma (e : E(G)) : ENNReal.ofReal (Real.Gamma (ν e)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos (hν e))).ne'
  apply (ENNReal.eq_div_iff (Finset.prod_ne_zero_iff.mpr fun e _ => hGamma e)
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)).mpr
  let μ := routingMeasure (loopMeasure M) o a p
  let ρ := volume.restrict (Ioi (0 : ℝ))
  let kernel (k : E(G) → M) (e : E(G)) (t : ℝ) :=
    ENNReal.ofReal (t ^ (ν e - 1) * Real.exp (-((‖k e‖ ^ 2 + m e ^ 2) * t)))
  let f (k : E(G) → M) (t : E(G) → ℝ) := ∏ e, kernel k e (t e)
  have hmeas : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f kernel
    fun_prop
  have hprod (k : E(G) → M) :
      ∫⁻ t, f k t ∂Measure.pi (fun _ : E(G) => ρ) =
        (∏ e : E(G), ENNReal.ofReal (Real.Gamma (ν e))) * euclideanLIntegrand m ν k := by
    simp only [f]
    have hkernel (e : E(G)) : Measurable (kernel k e) := by
      unfold kernel
      fun_prop
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ hkernel,
      euclideanLIntegrand_def, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ => lintegral_rpow_mul_exp_neg_mul_Ioi (hν e) _
  rw [euclideanLIntegral_def, ← lintegral_const_mul _ (measurable_euclideanLIntegrand m ν)]
  calc
    _ = ∫⁻ k, ∫⁻ t, f k t ∂Measure.pi (fun _ : E(G) => ρ) ∂μ :=
      lintegral_congr fun k => (hprod k).symm
    _ = ∫⁻ t, ∫⁻ k, f k t ∂μ ∂Measure.pi (fun _ : E(G) => ρ) :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      rw [← Measure.restrict_pi_pi (fun _ : E(G) => volume) (fun _ => Ioi (0 : ℝ))]
      refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) ?_
      intro t ht
      dsimp only
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun k => ?_
      simp only [f, kernel]
      rw [← sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg, ← prod_mul_distrib]
      · refine prod_congr rfl fun e _ => ?_
        rw [mul_comm (t e) _, ENNReal.ofReal_mul (Real.rpow_nonneg (ht e (Set.mem_univ e)).le _)]
      · exact fun _ _ => (Real.exp_pos _).le

/-- **The Schwinger representation.** For a connected graph and external momenta that sum to zero,
the Feynman integral in dimension `d` is the integral of
`∏ e, t e ^ (ν e - 1) * U(t) ^ (-d / 2) * exp (-F(t) / U(t))` over the positive orthant, divided by
`∏ e, Γ(ν e)`, with `U` and `F` the two Symanzik polynomials. The identity holds in `ℝ≥0∞`, also
for divergent integrals. The parameters are extended by zero to the labels that are not edges, on
which `U` and `F` do not depend (`vars_symanzikU_subset_edgeSet`,
`vars_symanzikF_subset_edgeSet`). -/
theorem euclideanLIntegral_eq_lintegral_symanzik [Finite V(G)] (hG : G.Connected)
    (o : G.Orientation) (a : L → V(G)) {p : L → M} (hp : ∑ l, p l = 0) (m ν : β → ℝ)
    (hν : ∀ e : E(G), 0 < ν e) :
    euclideanLIntegral o a p m ν =
      (∫⁻ t in univ.pi (fun _ : E(G) => Ioi (0 : ℝ)),
        (∏ e : E(G), ENNReal.ofReal (t e ^ (ν e - 1))) *
          ENNReal.ofReal
            (MvPolynomial.eval (Function.extend Subtype.val t 0) (symanzikU ℝ G) ^
                (-(Module.finrank ℝ M : ℝ) / 2) *
              Real.exp (-(MvPolynomial.eval (Function.extend Subtype.val t 0)
                  (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m) /
                MvPolynomial.eval (Function.extend Subtype.val t 0) (symanzikU ℝ G))))) /
        ∏ e : E(G), ENNReal.ofReal (Real.Gamma (ν e)) := by
  rw [euclideanLIntegral_eq_lintegral_schwinger o a p m ν hν]
  congr 1
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun t ht => ?_
  have hext (e : E(G)) : Function.extend Subtype.val t (0 : β → ℝ) e = t e :=
    Subtype.val_injective.extend_apply t 0 e
  have hpos (e) (he : e ∈ E(G)) : 0 < Function.extend Subtype.val t (0 : β → ℝ) e := by
    rw [hext ⟨e, he⟩]
    exact ht ⟨e, he⟩ (Set.mem_univ _)
  rw [← lintegral_exp_neg_routingMeasure_eq_symanzik hG o a hp m hpos]
  simp only [hext]

/-- **Convergence in Schwinger parameters.** The momentum-space integral is finite if and only if
the integral over the Schwinger parameters is. -/
theorem euclideanLIntegral_ne_top_iff_lintegral_symanzik_ne_top [Finite V(G)] (hG : G.Connected)
    (o : G.Orientation) (a : L → V(G)) {p : L → M} (hp : ∑ l, p l = 0) (m ν : β → ℝ)
    (hν : ∀ e : E(G), 0 < ν e) :
    euclideanLIntegral o a p m ν ≠ ∞ ↔
      ∫⁻ t in univ.pi (fun _ : E(G) => Ioi (0 : ℝ)),
        (∏ e : E(G), ENNReal.ofReal (t e ^ (ν e - 1))) *
          ENNReal.ofReal
            (MvPolynomial.eval (Function.extend Subtype.val t 0) (symanzikU ℝ G) ^
                (-(Module.finrank ℝ M : ℝ) / 2) *
              Real.exp (-(MvPolynomial.eval (Function.extend Subtype.val t 0)
                  (symanzikF G (LinearMap.BilinMap.toQuadraticMap (innerₗ M)) a p m) /
                MvPolynomial.eval (Function.extend Subtype.val t 0) (symanzikU ℝ G)))) ≠ ∞ := by
  have hΓ : ∏ e : E(G), ENNReal.ofReal (Real.Gamma (ν e)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ =>
      (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos (hν e))).ne'
  rw [euclideanLIntegral_eq_lintegral_symanzik hG o a hp m ν hν, ne_eq, ENNReal.div_eq_top_iff]
  simp [hΓ, ENNReal.prod_ne_top]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
