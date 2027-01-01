/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# Uniqueness of solutions of the evolution equation, almost everywhere on `(0, 1]`

On an open interval of log scales with a continuous coupling, let a solution of the evolution
equation be regular (`IsMomentRegular`) and vanish at one scale for almost every `x ∈ (0, 1]`. It
then vanishes at every scale for almost every `x ∈ (0, 1]`, if the Mellin transform intertwines the
generator with a matrix at every moment `n ≥ 1`.

The moments `n ≥ 1` of a solution satisfy linear ordinary differential equations, whose solution
with zero initial value is zero (`sum_eq_of_hasDerivAt_smul_mulVec_of_mulVec_eq_zero`). The moment
`n = 0` is not available, because `P_gq` and `P_gg` behave as `1 / z` at small `z`; it is not
needed, because the moments `n ≥ 1` of `f_i(x)` are those of the integrable function `x f_i(x)`, and
determine it for almost every `x` (`ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero`). The
solution vanishes at every `0 < x < 1` at which the integrand of `[1 / (1 - z)]₊` in the convolution
is integrable, by `Convolution.eq_zero_of_ae_eq_zero_of_intervalIntegrable_plusOneMinus`.

## Main results

* `IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_ae_eq_zero`: a regular solution that vanishes for
  almost every `x ∈ (0, 1]` at one scale does so at every scale;
  `IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_ae_eq_zero_of_loKernelMatrix`: the leading order.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977) 298.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set Matrix QCD Particles.Parton EpsilonEridani.QFT.Factorization.Convolution

variable {αs : RunningCoupling} {T : Set ℝ} {ι : Type} [Fintype ι]
  {C : Matrix ι ι CoefficientFunctional} {f : PDF.Pdf ι}

/-- **A moment-regular solution that vanishes at one scale for almost every `x ∈ (0, 1]` does so at
every scale.** The set `T` of log scales is an open interval, stated as an open preconnected set, on
which the coupling is continuous, the solution satisfies the regularity hypotheses
`IsMomentRegular`, and at every `n ≥ 1` the Mellin transform at `n + 1` intertwines the generator
with a matrix `γ n` that does not depend on the scale. -/
theorem IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_ae_eq_zero
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T) (hreg : IsMomentRegular C αs T f)
    {γ : ℕ → Matrix ι ι ℂ}
    (hγ : ∀ n : ℕ, 1 ≤ n → ∀ τ ∈ T,
      (fun i => mellinDis (dglapGenerator C (fun j y => f j y (Real.exp τ)) i) ((n : ℂ) + 1)) =
        γ n *ᵥ fun j => mellinDis (fun y => f j y (Real.exp τ)) ((n : ℂ) + 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ₀) = 0) (i : ι) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ) = 0 := by
  -- The moments `n ≥ 1` solve a linear system with zero initial value, so they all vanish.
  have hmom (n : ℕ) (hn : 1 ≤ n) : momentVector f n τ = 0 := by
    have h0 : momentVector f n τ₀ = 0 := funext fun j => momentVector_apply_eq_zero_iff.2 <| by
      rw [integral_Icc_eq_integral_Ioc]
      exact integral_eq_zero_of_ae ((h₀ j).mono fun x hx => mul_eq_zero_of_right _ hx)
    simpa using sum_eq_of_hasDerivAt_smul_mulVec_of_mulVec_eq_zero (H := Unit) hTo hTc
      (hα.div_const (2 * Real.pi)) (F := fun _ => momentVector f n)
      (fun _ s hs => hreg.hasDerivAt_momentVector hf hn (hTo.mem_nhds hs) (hγ n hn s hs))
      (Matrix.mulVec_zero _) hτ₀ hτ (by simpa using h0)
  have hae := ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero (μ := volume) (a := 0) (b := 1)
    (f := fun x => x * f i x (Real.exp τ))
    ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).2 (hreg.integrableOn i τ hτ)) fun n => by
      simpa only [pow_succ, mul_assoc] using
        momentVector_apply_eq_zero_iff.1 (congrFun (hmom (n + 1) (Nat.le_add_left 1 n)) i)
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hx hx01
  exact (mul_eq_zero.1 hx).resolve_left hx01.1.ne'

/-- **A leading-order solution that vanishes at one scale for almost every `x ∈ (0, 1]` does so at
every scale**, on an open interval `T` of log scales on which the coupling is continuous. The
solution satisfies the regularity hypotheses `IsMomentRegular`, and the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_j` at index two is integrable on the unit square at every scale in `T`. -/
theorem IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_ae_eq_zero_of_loKernelMatrix
    {c : ColorFactors} {Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]
    {f : PDF.Pdf (Species Flavor)} (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hTo : IsOpen T) (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hreg : IsMomentRegular (loKernelMatrix c) αs T f)
    (hplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ₀) = 0) (i : Species Flavor) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ) = 0 := by
  have hre {n : ℕ} (hn : 1 ≤ n) : 1 < ((n : ℂ) + 1).re ∧ (2 : ℂ).re ≤ ((n : ℂ) + 1).re := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.re_ofNat]
    constructor <;> linarith
  exact hf.ae_eq_zero_of_ae_eq_zero hTo hTc hα hreg (fun n hn s hs =>
    mellinDis_dglapGenerator_loKernelMatrix c (hre hn).1
      (fun j => mellinDisConvergent_natCast_add_one_iff.2 (hreg.integrableOn_pow_mul hn j hs))
      fun _ j => Or.inr (CoefficientFunctional.integrableOn_plusConvolveIntegrand_of_re_le_re
        (hplus j s hs) (hre hn).2)) hτ₀ hτ h₀ i

end EpsilonEridani.QFT.Factorization.Evolution
