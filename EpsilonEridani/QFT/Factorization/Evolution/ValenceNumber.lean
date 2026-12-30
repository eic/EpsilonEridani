/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.QFT.Factorization.Evolution.Consistency

/-!
# Conservation of valence numbers by leading-order evolution

Let `f` solve the leading-order evolution equation in the momentum fraction `x`, the generator
equation of `loKernelMatrix c`. A non-singlet combination `w ⬝ᵥ f`, such as the valence density
`q_i - qbar_i`, then solves the scalar equation of `P_qq`: the gluon drops out before any moment is
taken. Its zeroth moment evolves by `γ_qq(1) = 0`, so it does not depend on the scale. Only the
quark-quark channel enters, so the moment and conservation theorems for `w ⬝ᵥ f` are stated for
every flavour-blind kernel matrix with `P_qq` in that channel. Both `loKernelMatrix c` and
`loTimelikeKernelMatrix c` are of this form.

The equation is assumed on a set `T` of log scales, and the integrals are compared at two scales of
an open and preconnected `T`, that is, of an open interval. This covers the half-line above the
Landau pole of a one-loop coupling. The coupling is not assumed to be continuous.

The full moment system
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`) does not give
this, because the moments of `P_gq` and `P_gg` diverge at the index one. For the same reason the
convergence hypotheses on the zeroth moment concern the combination `w ⬝ᵥ f` only. The zeroth
moments of the quark and of the antiquark density may diverge separately, as they do for a sea
that rises at least as fast as `1 / x` at small `x`.

## Main statements

* `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loKernelMatrix`: a non-singlet combination of a
  leading-order solution solves the scalar equation of `P_qq`.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_dotProduct_of_pqq`: the
  `n`-th moment of a non-singlet combination evolves by `γ_qq(n + 1)`, for every `n ≥ 0`.
* `IsDGLAPGeneratorLogScaleEquation.integral_dotProduct_eq_of_pqq`: the integral
  `∫₀¹ (w ⬝ᵥ f)(x, Q²) dx` is the same at all `Q²` with `log Q²` in an open preconnected `T`.
* `IsDGLAPGeneratorLogScaleEquation.integral_valenceDensity_eq_of_loKernelMatrix`: the case
  `∫₀¹ (q_i - qbar_i)(x, Q²) dx` for the leading-order kernels.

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
  {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}

/-- **Non-singlet combinations of parton densities evolve with `P_qq` alone.** Let `f` solve the
generator equation of `loKernelMatrix c` on a set `T` of log scales. For a non-singlet `w`, the
combination `w ⬝ᵥ f` solves the scalar equation of `P_qq` on `T` at every `0 < x ≤ 1`, provided that
the integral of the plus distribution `[1 / (1 - z)]₊` in the convolution converges at every
`0 < x < 1` and every log scale in `T` for every density with a non-zero weight. The gluon density
has weight zero, so nothing is required of it.

At `x = 1` that integral diverges unless the density vanishes there. Both the equation of `f` and
that of the combination then take it to be zero, the value of a divergent integral in Mathlib, so
at this endpoint the theorem relates two equations with the same convention and does not assert
that the convolution converges. The moments do not depend on the value at the endpoint. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loKernelMatrix
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs T
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2 := by
  rw [loKernelMatrix_def] at hf
  exact hf.dotProduct_of_mem_nonSingletSector_of_pqq hw hplus

/-- **The moments of a non-singlet combination evolve with `γ_qq` alone.** Let `f` solve the
generator equation of a flavour-blind matrix with `P_qq` in the quark-quark channel, such as
`loKernelMatrix c`, on a neighbourhood `T` of the log scale `τ`. For a non-singlet `w`, the `n`-th
moment of the combination `w ⬝ᵥ f` has at `τ` the derivative `α_s / 2π` times `γ_qq(n + 1)` times
itself. This holds at every `n`, including `n = 0`, which the full moment system excludes. The
integrability, absolute convergence and domination hypotheses on the moment concern the combination
only, not the densities separately. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_dotProduct_of_pqq
    {qg gq gg : CoefficientFunctional}
    (hf : IsDGLAPGeneratorLogScaleEquation (flavorBlindMatrix (pqq c).pairing qg gq gg) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector) {n : ℕ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1)
    (hmeas : ∀ᶠ σ in nhds τ, AEStronglyMeasurable
      (fun x => x ^ n * (w ⬝ᵥ fun s => f s x (Real.exp σ))) (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * (w ⬝ᵥ fun s => f s x (Real.exp τ))) (Ioc 0 1))
    (hplusN : IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) ((n : ℂ) + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
        (fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) () x s| ≤ bound x) :
    HasDerivAt (fun σ => ((PDF.mellinMoment
        (fun _ : Unit => fun x Q2 => w ⬝ᵥ fun s => f s x Q2) n () (Real.exp σ) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * gammaQQ c (n + 1) *
        ((PDF.mellinMoment
          (fun _ : Unit => fun x Q2 => w ⬝ᵥ fun s => f s x Q2) n () (Real.exp τ) : ℝ) : ℂ)) τ := by
  have hN : 0 < ((n : ℂ) + 1).re := by
    simpa using n.cast_add_one_pos (α := ℝ)
  rw [gammaQQ_eq_complexMoment c hN]
  exact (hf.dotProduct_of_mem_nonSingletSector_of_pqq hw
    hplus).hasDerivAt_ofReal_mellinMoment_of_pairing hT (mellinDisConvergent_pqq_regular c hN)
    hmeas hint (Or.inr hplusN) hε hb hbound

/-- **The integral of a non-singlet combination is conserved by leading-order evolution.** Let `f`
solve the generator equation of a flavour-blind matrix with `P_qq` in the quark-quark channel, such
as `loKernelMatrix c`, on an open preconnected set `T` of log scales, and let `w` be non-singlet.
Suppose that at every log scale in `T` the integral of `[1 / (1 - z)]₊` in the convolution converges
at every `0 < x < 1` for every density with a non-zero weight, the combination `w ⬝ᵥ f` is
integrable on `(0, 1]`, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ (w ⬝ᵥ f)` converges absolutely at
the index one, and the right-hand side of the scalar equation is dominated, at almost every
`x ∈ (0, 1]`, by an integrable bound locally uniformly in the scale. Then `∫₀¹ (w ⬝ᵥ f)(x, Q²) dx`
is the same at any two positive scales with logarithms in `T`, because `γ_qq(1) = 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.integral_dotProduct_eq_of_pqq
    {qg gq gg : CoefficientFunctional}
    (hf : IsDGLAPGeneratorLogScaleEquation (flavorBlindMatrix (pqq c).pairing qg gq gg) αs T f)
    (hTo : IsOpen T) (hTc : IsPreconnected T) {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1)
    (hint : ∀ τ ∈ T, IntegrableOn (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) (Ioc 0 1))
    (hplusN : ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) 1) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
          (fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) () x s| ≤ bound x)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hT1 : Real.log Q1 ∈ T)
    (hT2 : Real.log Q2 ∈ T) :
    ∫ x in (0 : ℝ)..1, w ⬝ᵥ (fun s => f s x Q1) = ∫ x in (0 : ℝ)..1, w ⬝ᵥ fun s => f s x Q2 := by
  have h1 : ((0 : ℕ) : ℂ) + 1 = 1 := by simp
  have hN : 0 < (1 : ℂ).re := by simp
  have hint' (τ : ℝ) (hτ : τ ∈ T) :
      Convolution.MellinDisConvergent (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) 1 := by
    rw [← h1]
    exact Convolution.mellinDisConvergent_natCast_add_one_iff.mpr
      (by simpa only [pow_zero, one_mul] using hint τ hτ)
  have hreg := mellinDisConvergent_pqq_regular c hN
  -- The scalar equation of `P_qq` has the `1 × 1` matrix `γ_qq(1) = 0` at the index one.
  have key := (hf.dotProduct_of_mem_nonSingletSector_of_pqq hw
      hplus).dotProduct_mellinDis_eq_of_vecMul_eq_zero (N := 1) (γ := 0) (w := 1)
    (vecMul_zero _) hTo hTc (fun _ _ => hint')
    (fun _ _ τ hτ => by
      obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound τ hτ
      exact ⟨ε, hε, bound, hb,
        by simpa only [Complex.one_re, sub_self, Real.rpow_zero, one_mul] using hbd⟩)
    (fun _ _ τ hτ => mellinDis_dglapGenerator _
      (fun _ => (pqq c).mellinDisConvergent_convolve_pairing hreg (hint' τ hτ)
        (Or.inr (hplusN τ hτ)))
      fun _ => by
        have h := (pqq c).mellinDis_convolve_pairing hreg (hint' τ hτ) (Or.inr (hplusN τ hτ))
        rwa [← gammaQQ_eq_complexMoment c hN, gammaQQ_one] at h)
    hT1 hT2
  simp only [one_dotProduct, Finset.univ_unique, Finset.sum_singleton, Real.exp_log hQ1,
    Real.exp_log hQ2] at key
  rw [← h1, Convolution.mellinDis_natCast_add_one_eq_ofReal,
    Convolution.mellinDis_natCast_add_one_eq_ofReal] at key
  simpa only [pow_zero, one_mul, intervalIntegral.integral_of_le zero_le_one] using
    Complex.ofReal_injective key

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
  rw [loKernelMatrix_def] at hf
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
