/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Factorization.Evolution.Generator

/-!
# Conservation of valence numbers by leading-order evolution

Let `f` solve the leading-order evolution equation in the momentum fraction `x`, the generator
equation of `loKernelMatrix c`. A non-singlet combination `w ⬝ᵥ f`, such as the valence density
`q_i - qbar_i`, then solves the scalar equation of `P_qq`: the gluon drops out before any moment is
taken. Its zeroth moment evolves by `γ_qq(1) = 0`, so it does not depend on the scale.

The full moment system
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`) does not give
this, because the moments of `P_gq` and `P_gg` diverge at the index one. For the same reason the
convergence hypotheses on the zeroth moment concern the combination `w ⬝ᵥ f` only. The zeroth
moments of the quark and of the antiquark density may diverge separately, as they do for a sea
that rises at least as fast as `1 / x` at small `x`.

## Main statements

* `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loKernelMatrix`: a non-singlet combination of a
  leading-order solution solves the scalar equation of `P_qq`.
* `IsDGLAPGeneratorLogScaleEquation.integral_dotProduct_eq_of_loKernelMatrix`: the integral
  `∫₀¹ (w ⬝ᵥ f)(x, Q²) dx` is the same at all positive `Q²`.
* `IsDGLAPGeneratorLogScaleEquation.integral_valenceDensity_eq_of_loKernelMatrix`: the case
  `∫₀¹ (q_i - qbar_i)(x, Q²) dx`.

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

open Matrix MeasureTheory Set Particles.Parton Particles.Parton.Species QCD

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
  {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}

/-- **Non-singlet combinations of parton densities evolve with `P_qq` alone.** Let `f` solve the
generator equation of `loKernelMatrix c`. For a non-singlet `w`, the combination `w ⬝ᵥ f` solves the
scalar equation of `P_qq` at every `0 < x ≤ 1`, provided that the integral of the plus distribution
`[1 / (1 - z)]₊` in the convolution converges at every `0 < x < 1` for every density with a non-zero
weight. The gluon density has weight zero, so nothing is required of it. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loKernelMatrix
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2 := by
  rw [loKernelMatrix_def] at hf
  exact hf.dotProduct_of_mem_nonSingletSector_of_pairing hw
    (fun s hs x hx τ => intervalIntegrable_pqq_regular_mul c <|
      intervalIntegrable_of_plusOneMinus_integrand <| by
        simpa only [Convolution.mellinTestFunction_one _ hx.2.le] using hplus s hs x hx τ)
    fun s hs x hx τ => Or.inr (hplus s hs x hx τ)

/-- **The integral of a non-singlet combination is conserved by leading-order evolution.** Let `f`
solve the generator equation of `loKernelMatrix c`, and let `w` be non-singlet. Suppose that the
integral of `[1 / (1 - z)]₊` in the convolution converges at every `0 < x < 1` for every density
with a non-zero weight, and that at every log scale the combination `w ⬝ᵥ f` is integrable on
`(0, 1]`, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ (w ⬝ᵥ f)` converges absolutely at the index one,
and the right-hand side of the scalar equation is dominated, at almost every `x ∈ (0, 1]`, by an
integrable bound locally uniformly in the scale. Then `∫₀¹ (w ⬝ᵥ f)(x, Q²) dx` is the same at any
two positive scales, because `γ_qq(1) = 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.integral_dotProduct_eq_of_loKernelMatrix
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1)
    (hint : ∀ τ, IntegrableOn (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) (Ioc 0 1))
    (hplusN : ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) 1) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
          (fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) () x s| ≤ bound x)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    ∫ x in (0 : ℝ)..1, w ⬝ᵥ (fun s => f s x Q1) = ∫ x in (0 : ℝ)..1, w ⬝ᵥ fun s => f s x Q2 := by
  have h1 : ((0 : ℕ) : ℂ) + 1 = 1 := by simp
  have hderiv (τ : ℝ) : HasDerivAt (fun σ => ((PDF.mellinMoment
      (fun _ : Unit => fun x Q2 => w ⬝ᵥ fun s => f s x Q2) 0 () (Real.exp σ) : ℝ) : ℂ)) 0 τ := by
    obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound τ
    have h := (hf.dotProduct_of_loKernelMatrix hw hplus).hasDerivAt_ofReal_mellinMoment_of_pairing
      (n := 0) (τ := τ) (by rw [h1]; exact mellinDisConvergent_pqq_regular c (by simp))
      (.of_forall fun σ => by simpa only [pow_zero, one_mul] using (hint σ).aestronglyMeasurable)
      (by simpa only [pow_zero, one_mul] using hint τ) (Or.inr (by rw [h1]; exact hplusN τ))
      hε hb (by simpa only [pow_zero, one_mul] using hbd)
    -- The rate is the anomalous dimension `γ_qq(1)`, which vanishes.
    rwa [h1, ← gammaQQ_eq_complexMoment c (by simp), gammaQQ_one, mul_zero, zero_mul] at h
  have h := Complex.ofReal_injective (eq_of_hasDerivAt_zero hderiv (Real.log Q1) (Real.log Q2))
  simpa only [PDF.mellinMoment_eq_intervalIntegral, pow_zero, one_mul, Real.exp_log hQ1,
    Real.exp_log hQ2] using h

/-- **The valence numbers are conserved by leading-order evolution.** Let `f` solve the generator
equation of `loKernelMatrix c`. Suppose that the integral of `[1 / (1 - z)]₊` in the convolution
converges at every `0 < x < 1` for the quark and the antiquark density of the flavour `i`, and that
at every log scale the valence density `q_i - qbar_i` is integrable on `(0, 1]`, the Mellin
integrand of `[1 / (1 - z)]₊ ⊗ (q_i - qbar_i)` converges absolutely at the index one, and
`(α_s / 2π) P_qq ⊗ (q_i - qbar_i)` is dominated, at almost every `x ∈ (0, 1]`, by an integrable
bound locally uniformly in the scale. Then `∫₀¹ (q_i - qbar_i)(x, Q²) dx` is the same at any two
positive scales. The quark and the antiquark density need not be integrable separately. -/
theorem IsDGLAPGeneratorLogScaleEquation.integral_valenceDensity_eq_of_loKernelMatrix
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f) {i : Flavor}
    (hplus : ∀ s ∈ flavorPair i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1)
    (hint : ∀ τ, IntegrableOn (PDF.valenceDensity f i (Real.exp τ)) (Ioc 0 1))
    (hplusN : ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (PDF.valenceDensity f i (Real.exp τ)) 1) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
          (fun _ x Q2 => PDF.valenceDensity f i Q2 x) () x s| ≤ bound x)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    ∫ x in (0 : ℝ)..1, PDF.valenceDensity f i Q1 x =
      ∫ x in (0 : ℝ)..1, PDF.valenceDensity f i Q2 x := by
  let w : Species Flavor → ℝ := Pi.single (quark i) 1 - Pi.single (antiquark i) 1
  have hval (x Q2 : ℝ) : (w ⬝ᵥ fun s => f s x Q2) = PDF.valenceDensity f i Q2 x := by
    simp [w, sub_dotProduct]
  have key := hf.integral_dotProduct_eq_of_loKernelMatrix (w := w)
    (single_quark_sub_single_antiquark_mem_nonSingletSector i)
    (fun s hs => hplus s <| by
      by_contra hmem
      rw [mem_flavorPair, not_or] at hmem
      exact hs (by simp [w, hmem.1, hmem.2]))
    (by simpa only [hval] using hint) (by simpa only [hval] using hplusN)
    (by simpa only [hval] using hbound) hQ1 hQ2
  simpa only [hval] using key

end Evolution
end Factorization
end QFT
end EpsilonEridani
