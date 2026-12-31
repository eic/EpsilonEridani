/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# A leading-order solution that vanishes at one scale vanishes at every scale

The leading-order evolution equation is linear, so two solutions that agree at one scale differ by a
solution that vanishes there. This file shows that such a solution vanishes at every scale of an
open interval on which the coupling is continuous.

The moments `n ≥ 1` of a solution satisfy linear ordinary differential equations, whose solution
with zero initial value is zero. The moment `n = 0` is not available, because `P_gq` and `P_gg`
behave as `1 / z` at small `z`; it is not needed, because the moments `n ≥ 1` of `f_i(x)` are all
the moments of `x f_i(x)`, and an integrable function on a bounded interval is determined by its
moments. The conclusion is therefore one for almost every `x`. At a point `x` at which the integral
of the plus distribution in the convolution converges it holds without exception, by
`Convolution.eq_zero_of_ae_eq_zero_of_intervalIntegrable_plusOneMinus`.

## Main definitions

* `IsLOMomentRegular c αs T f`: the integrability and domination hypotheses under which the moments
  `n ≥ 1` follow the evolution equation.

## Main results

* `IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_loKernelMatrix`: a solution that vanishes for
  almost every `x` at one scale does so at every scale.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set QCD Particles.Parton EpsilonEridani.QFT.Factorization.Convolution

variable {c : ColorFactors} {Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]
  {αs : RunningCoupling} {T : Set ℝ}

/-- The regularity under which the first and higher moments of a family `f` of densities follow the
leading-order evolution equation on the set `T` of log scales. -/
structure IsLOMomentRegular (c : ColorFactors) (αs : RunningCoupling) (T : Set ℝ)
    (f : PDF.Pdf (Species Flavor)) : Prop where
  /-- The first-moment integrands are integrable on `(0, 1]`. -/
  integrableOn : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1)
  /-- The Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_j` at index two is integrable on the unit
  square. -/
  integrableOn_plusConvolveIntegrand : ∀ j, ∀ τ ∈ T,
    IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1)
  /-- The first-moment integrand of the right-hand side is dominated by an integrable function,
  locally uniformly in the scale. -/
  dominated : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x

/-- **A leading-order solution that vanishes at one scale vanishes at every scale**, for almost
every `x`. The set `T` of log scales is an open interval, stated as an open preconnected set, on
which the coupling is continuous. -/
theorem IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_loKernelMatrix
    {f : PDF.Pdf (Species Flavor)}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f) (hTo : IsOpen T)
    (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hreg : IsLOMomentRegular c αs T f)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ₀) = 0) (i : Species Flavor) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ) = 0 := by
  have hpow (n : ℕ) (j : Species Flavor) {s : ℝ} (hs : s ∈ T) :
      IntegrableOn (fun x => x ^ (n + 1) * f j x (Real.exp s)) (Ioc 0 1) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    simpa only [pow_succ, mul_assoc] using integrableOn_Icc_pow_mul
      ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).2 (hreg.integrableOn j s hs)) n
  -- All moments with `n ≥ 1` solve a linear system with zero initial value.
  have hmom (n : ℕ) : momentVector f (n + 1) τ = 0 := by
    have hN : 1 < ((((n + 1 : ℕ) : ℂ)) + 1).re := by
      simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2N : (2 : ℂ).re ≤ (((n + 1 : ℕ) : ℂ) + 1).re := by
      simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re,
        Complex.re_ofNat]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h0 : momentVector f (n + 1) τ₀ = 0 := by
      funext j
      rw [momentVector_apply, PDF.mellinMoment_eq_intervalIntegral,
        intervalIntegral.integral_of_le zero_le_one, integral_eq_zero_of_ae, Complex.ofReal_zero,
        Pi.zero_apply]
      filter_upwards [h₀ j] with x hx
      rw [hx, mul_zero, Pi.zero_apply]
    have hder (s : ℝ) (hs : s ∈ T) := hf.hasDerivAt_momentVector (n := n + 1) (hTo.mem_nhds hs)
      (fun j => Filter.eventually_of_mem (hTo.mem_nhds hs) fun r hr =>
        (hpow n j hr).aestronglyMeasurable) (fun j => hpow n j hs) (fun j => by
          obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated j s hs
          refine ⟨ε, hε, bound, hb, ?_⟩
          filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx01 r hr
          refine le_trans ?_ (hx r hr)
          rw [pow_succ, mul_assoc, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (by simpa only [abs_of_nonneg (pow_nonneg hx01.1.le n)] using
              pow_le_one₀ hx01.1.le hx01.2))
      (mellinDis_dglapGenerator_loKernelMatrix c hN
        (fun j => mellinDisConvergent_natCast_add_one_iff.2 (hpow n j hs))
        fun _ j => Or.inr
          (CoefficientFunctional.integrableOn_plusConvolveIntegrand_of_re_le_re
            (hreg.integrableOn_plusConvolveIntegrand j s hs) h2N))
    simpa using sum_eq_of_hasDerivAt_smul_mulVec_of_mulVec_eq_zero (H := Unit) hTo hTc
      (hα.div_const (2 * Real.pi)) (F := fun _ => momentVector f (n + 1)) (fun _ => hder)
      (Matrix.mulVec_zero _) hτ₀ hτ (by simpa using h0)
  -- So `x f_i(x)` has only vanishing moments.
  have hae := ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero (μ := volume) (a := 0) (b := 1)
    (f := fun x => x * f i x (Real.exp τ))
    ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).2 (hreg.integrableOn i τ hτ)) fun n => by
      have h := congrFun (hmom n) i
      rw [momentVector_apply, Pi.zero_apply, Complex.ofReal_eq_zero,
        PDF.mellinMoment_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc] at h
      simpa only [pow_succ, mul_assoc] using h
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hx hx01
  exact (mul_eq_zero.1 hx).resolve_left hx01.1.ne'

end Evolution
end Factorization
end QFT
end EpsilonEridani
