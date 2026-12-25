/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.EuclideanIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Schwinger parameters for the Euclidean Feynman integral

The Schwinger parameter identity replaces each inverse power of a propagator denominator by
a Laplace integral on the positive half-line. The identity in `ℝ≥0∞` also covers a vanishing
denominator, where both sides are infinite. Applying the product formula for lower integrals and
Tonelli gives an integral over the positive orthant with an inner integral over the momentum
routings. The dependence on the momenta in the inner integral is a quadratic exponential,
the form needed for Gaussian integration.

The parametrization follows Itzykson and Zuber, *Quantum Field Theory*, §6-2-3.
The scalar calculation uses Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi`, and the product
formula is `TauCeti.lintegral_fintype_prod_eq_prod`.
-/

public section

open Finset Graph MeasureTheory Set
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

/-- The lower integral of the Schwinger kernel for a nonnegative denominator `D`.
At `D = 0` it agrees with the infinite value of the inverse power. -/
theorem lintegral_schwinger_kernel {ν D : ℝ} (hν : 0 < ν) (hD : 0 ≤ D) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (ν - 1) * Real.exp (-(D * t))) =
      ENNReal.ofReal (Real.Gamma ν) * ENNReal.ofReal D ^ (-ν) := by
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      0 ≤ t ^ (ν - 1) * Real.exp (-(D * t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  obtain rfl | hD := hD.eq_or_lt
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hν),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hν)).ne', ← not_ne_iff]
    rw [lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn]
    simpa [IntegrableOn] using not_integrableOn_Ioi_rpow (ν - 1)
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν hD) hn,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hν hD, one_div, ← Real.rpow_neg_eq_inv_rpow,
      ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _), ENNReal.ofReal_rpow_of_pos hD, mul_comm]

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
    exact prod_congr rfl fun e _ => lintegral_schwinger_kernel (hν e) (by positivity)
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

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
