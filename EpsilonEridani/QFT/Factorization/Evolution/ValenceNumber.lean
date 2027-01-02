/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Equation
import EpsilonEridani.QFT.Factorization.Evolution.Consistency

/-!
# Conservation of valence numbers by leading-order evolution

Let `f` solve the leading-order evolution equation in the momentum fraction `x`, the generator
equation of `loKernelMatrix c`. The valence density `q_i - qbar_i` is a non-singlet combination, so
the gluon drops out before any moment is taken and it solves the scalar equation of `P_qq`. Its
integral does not depend on the scale, because `γ_qq(1) = 0`. This is a case of
`IsDGLAPGeneratorLogScaleEquation.integral_dotProduct_eq_of_pqq`, which holds for every non-singlet
combination.

The equation is assumed on a set `T` of log scales, and the integrals are compared at two scales of
an open and preconnected `T`, that is, of an open interval. This covers the half-line above the
Landau pole of a one-loop coupling. The coupling is not assumed to be continuous.

The full moment system
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`) does not give
this, because the moments of `P_gq` and `P_gg` diverge at the index one. For the same reason the
convergence hypotheses on the zeroth moment concern the valence density only. The zeroth moments of
the quark and of the antiquark density may diverge separately, as they do for a sea that rises at
least as fast as `1 / x` at small `x`.

## Main statements

* `IsDGLAPGeneratorLogScaleEquation.integral_valenceDensity_eq_of_loKernelMatrix`: the integral
  `∫₀¹ (q_i - qbar_i)(x, Q²) dx` is the same at all `Q²` with `log Q²` in an open preconnected `T`.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B **126**
  (1977) 298.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Particles.Parton Particles.Parton.Species QCD

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
  {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}

/-- **The valence numbers are conserved by leading-order evolution.** Let `f` solve the generator
equation of `loKernelMatrix c` on an open preconnected set `T` of log scales. Suppose that at every
log scale in `T` the integral of `[1 / (1 - z)]₊` in the convolution converges at every `0 < x < 1`
for the quark and the antiquark density of the flavour `i`, the valence density `q_i - qbar_i` is
integrable on `(0, 1]`, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ (q_i - qbar_i)` converges
absolutely at the index one, and `(α_s / 2π) P_qq ⊗ (q_i - qbar_i)` is dominated, at almost every
`x ∈ (0, 1]`, by an integrable bound locally uniformly in the scale. Then
`∫₀¹ (q_i - qbar_i)(x, Q²) dx` is the same at any two positive scales with logarithms in `T`. The
quark and the antiquark density need not be integrable separately. -/
theorem IsDGLAPGeneratorLogScaleEquation.integral_valenceDensity_eq_of_loKernelMatrix
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f) (hTo : IsOpen T)
    (hTc : IsPreconnected T) {i : Flavor}
    (hplus : ∀ s ∈ flavorPair i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1)
    (hint : ∀ τ ∈ T, IntegrableOn (PDF.valenceDensity f i (Real.exp τ)) (Ioc 0 1))
    (hplusN : ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (PDF.valenceDensity f i (Real.exp τ)) 1) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
          (fun _ x Q2 => PDF.valenceDensity f i Q2 x) () x s| ≤ bound x)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hT1 : Real.log Q1 ∈ T)
    (hT2 : Real.log Q2 ∈ T) :
    ∫ x in (0 : ℝ)..1, PDF.valenceDensity f i Q1 x =
      ∫ x in (0 : ℝ)..1, PDF.valenceDensity f i Q2 x := by
  let w : Species Flavor → ℝ := Pi.single (quark i) 1 - Pi.single (antiquark i) 1
  have hval (x Q2 : ℝ) : (w ⬝ᵥ fun s => f s x Q2) = PDF.valenceDensity f i Q2 x := by
    simp [w, sub_dotProduct]
  rw [loKernelMatrix_eq_flavorBlindMatrix] at hf
  have key := hf.integral_dotProduct_eq_of_pqq hTo hTc (w := w)
    (single_quark_sub_single_antiquark_mem_nonSingletSector i)
    (fun s hs => hplus s <| by
      by_contra hmem
      rw [mem_flavorPair, not_or] at hmem
      exact hs (by simp [w, hmem.1, hmem.2]))
    (by simpa only [hval] using hint) (by simpa only [hval] using hplusN)
    (by simpa only [hval] using hbound) hQ1 hQ2 hT1 hT2
  simpa only [hval] using key

end Evolution
end Factorization
end QFT
end EpsilonEridani
