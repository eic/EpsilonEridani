/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# Uniqueness of the solutions of the DGLAP equation

Two solutions of the DGLAP equation with the same kernels and coupling that agree at one scale
agree at every scale. In the momentum fraction the equation is an integro-differential one with
divergent terms, so the argument goes through the moments. These solve a linear ordinary
differential system, whose solutions are unique, and the moments of high enough order determine an
integrable function on a bounded interval up to a null set. Convergence of the integral of
`[1 / (1 - z)]₊` in the convolution then removes the null set.

The equation `IsDGLAPGeneratorLogScaleEquation C αs f` alone does not include the convergence of
the integrals in it: in the formalization a divergent integral has the value zero. The solutions
here are those within the domain of the generator, as in an abstract Cauchy problem.

## Main definitions

* `MemDGLAPDomain k f`: the density `f` on `(0, 1]` has a `k`-th moment, `[1 / (1 - z)]₊ ⊗ f` is
  defined at every momentum fraction, and its `k`-th moment converges absolutely.
* `IsDGLAPSolution C αs k f`: the family `f` solves the equation of the kernel matrix `C`, is in the
  domain at every scale, and has moments that can be differentiated under the integral.

## Main statements

* `MemDGLAPDomain.mono`, `IsDGLAPSolution.mono`: both notions pass to larger orders `k`.
* `MemDGLAPDomain.sub`, `IsDGLAPSolution.sub`, `IsDGLAPSolution.sub_loKernelMatrix`: both are
  closed under differences, for the leading-order kernels with no further hypothesis.
* `IsDGLAPSolution.isMomentSolution_momentVector_loKernelMatrix`: the moments of order `n ≥ k ≥ 1`
  of a leading-order solution solve `loMomentSystem`.
* `ae_eq_of_isMomentSolution`: families on `(0, B]` whose moments solve one system and which agree
  almost everywhere at one scale agree almost everywhere at every scale.
* `IsDGLAPSolution.eq_of_isMomentSolution`, `IsDGLAPSolution.eq_of_ae_eq_loKernelMatrix`: solutions
  that agree almost everywhere at one scale are equal at every momentum fraction and scale.

## References

* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. 81 (1982) 1, §4.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set Matrix QCD Particles.Parton

/-! ### Densities in the domain of the generator -/

/-- The domain of the DGLAP generator for the weight `x ^ k`: the densities `f` on `(0, 1]` for
which the integral defining `[1 / (1 - z)]₊ ⊗ f` converges at every momentum fraction, and which
have a `k`-th moment and an absolutely convergent `k`-th moment of `[1 / (1 - z)]₊ ⊗ f`. -/
structure MemDGLAPDomain (k : ℕ) (f : ℝ → ℝ) : Prop where
  /-- The integrand of the `k`-th moment is integrable. -/
  integrableOn_pow_mul : IntegrableOn (fun x => x ^ k * f x) (Ioc 0 1)
  /-- The `k`-th moment of `[1 / (1 - z)]₊ ⊗ f` converges absolutely as a double integral. -/
  integrableOn_plusConvolveIntegrand : IntegrableOn
    (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) f (k + 1))
    (Ioc 0 1 ×ˢ Ioc 0 1)
  /-- The integral that defines `[1 / (1 - z)]₊ ⊗ f` converges at every momentum fraction. -/
  intervalIntegrable_plusOneMinus : ∀ x ∈ Ioc (0 : ℝ) 1, IntervalIntegrable
    (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction f x z - f x)) volume 0 1

namespace MemDGLAPDomain

variable {k n : ℕ} {f g : ℝ → ℝ}

/-- The domain grows with the order `k` of the weight. -/
theorem mono (hkn : k ≤ n) (hf : MemDGLAPDomain k f) : MemDGLAPDomain n f where
  integrableOn_pow_mul := Convolution.integrableOn_pow_mul_of_le hkn hf.integrableOn_pow_mul
  integrableOn_plusConvolveIntegrand :=
    CoefficientFunctional.integrableOn_plusConvolveIntegrand_of_re_le_re
      hf.integrableOn_plusConvolveIntegrand (by simpa using hkn)
  intervalIntegrable_plusOneMinus := hf.intervalIntegrable_plusOneMinus

/-- The difference of two densities in the domain is in the domain. -/
theorem sub (hf : MemDGLAPDomain k f) (hg : MemDGLAPDomain k g) : MemDGLAPDomain k (f - g) where
  integrableOn_pow_mul := by
    simpa only [Pi.sub_def, mul_sub] using hf.integrableOn_pow_mul.sub hg.integrableOn_pow_mul
  integrableOn_plusConvolveIntegrand := by
    rw [CoefficientFunctional.plusConvolveIntegrand_sub]
    exact hf.integrableOn_plusConvolveIntegrand.sub hg.integrableOn_plusConvolveIntegrand
  intervalIntegrable_plusOneMinus x hx := by
    refine ((hf.intervalIntegrable_plusOneMinus x hx).sub
      (hg.intervalIntegrable_plusOneMinus x hx)).congr fun z _ => ?_
    simp only [Pi.sub_def, Convolution.mellinTestFunction_sub]
    ring

end MemDGLAPDomain

/-! ### Solutions within the domain -/

section Solution

variable {ι : Type} [Fintype ι]

/-- The family `f i x Q²` solves the DGLAP equation of the kernel matrix `C` within the domain of
the generator: it satisfies the equation at every `0 < x ≤ 1` and every scale, it is in the domain
`MemDGLAPDomain k` at every scale, and the `k`-th moment integrand of the right-hand side is
dominated locally uniformly in the scale, so that the moments can be differentiated under the
integral. -/
structure IsDGLAPSolution (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling) (k : ℕ)
    (f : ι → ℝ → ℝ → ℝ) : Prop where
  /-- The evolution equation of the kernel matrix `C`. -/
  isDGLAPGeneratorLogScaleEquation : IsDGLAPGeneratorLogScaleEquation C αs f
  /-- At every scale the densities are in the domain of the generator. -/
  memDGLAPDomain : ∀ j τ, MemDGLAPDomain k fun x => f j x (Real.exp τ)
  /-- The `k`-th moment integrand of the right-hand side is dominated locally uniformly in the
  scale. -/
  exists_bound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ k * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x

/-- **Families whose moments solve one system and which agree at one scale agree at every scale.**
Let the moments over `(0, B]` of order `n ≥ k` of two families `f` and `g` solve the same
moment-space system. If the families agree almost everywhere on `(0, B]` at the squared scale `Q2₀`,
for every index, then they do at every squared scale `Q2` at which their `k`-th moments converge.
For `B = 1` the moments are those of `momentVector`. -/
theorem ae_eq_of_isMomentSolution {S : DglapMomentSystem ι} {B : ℝ} {f g : ι → ℝ → ℝ → ℝ} {k : ℕ}
    (hf : ∀ n : ℕ, k ≤ n → IsMomentSolution S n fun τ i =>
      ((∫ x in (0 : ℝ)..B, x ^ n * f i x (Real.exp τ) : ℝ) : ℂ))
    (hg : ∀ n : ℕ, k ≤ n → IsMomentSolution S n fun τ i =>
      ((∫ x in (0 : ℝ)..B, x ^ n * g i x (Real.exp τ) : ℝ) : ℂ))
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2)
    (h0 : ∀ i, (f i · Q2₀) =ᵐ[volume.restrict (Ioc 0 B)] (g i · Q2₀)) {i : ι}
    (hfi : IntegrableOn (fun x => x ^ k * f i x Q2) (Ioc 0 B))
    (hgi : IntegrableOn (fun x => x ^ k * g i x Q2) (Ioc 0 B)) :
    (f i · Q2) =ᵐ[volume.restrict (Ioc 0 B)] (g i · Q2) := by
  classical
  rcases lt_or_ge B 0 with hB | hB
  · rw [Ioc_eq_empty (not_lt.mpr hB.le), Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  -- The moments agree at `Q2₀`, hence at `Q2`, since one evolution operator carries both.
  have hmom0 (n : ℕ) (j : ι) :
      ∫ x in (0 : ℝ)..B, x ^ n * f j x Q2₀ = ∫ x in (0 : ℝ)..B, x ^ n * g j x Q2₀ := by
    rw [intervalIntegral.integral_of_le hB, intervalIntegral.integral_of_le hB]
    exact integral_congr_ae ((h0 j).mono fun x hx => congrArg (x ^ n * ·) hx)
  have hmom (n : ℕ) (hn : k ≤ n) :
      ∫ x in Icc 0 B, x ^ n * f i x Q2 = ∫ x in Icc 0 B, x ^ n * g i x Q2 := by
    have hF := (hf n hn).eq_momentEvolution_mulVec (Real.log Q2₀) (Real.log Q2)
    have hG := (hg n hn).eq_momentEvolution_mulVec (Real.log Q2₀) (Real.log Q2)
    simp only [Real.exp_log hQ2₀, Real.exp_log hQ2, hmom0] at hF hG
    have h := Complex.ofReal_injective (congrFun (hF.trans hG.symm) i)
    rwa [intervalIntegral.integral_of_le hB, intervalIntegral.integral_of_le hB,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  -- A function on `[0, B]` is determined by its moments; apply this to `x ^ k f` and `x ^ k g`.
  have hae := ae_eq_of_forall_setIntegral_Icc_pow_mul_eq
    (Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc hfi)
    (Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc hgi)
    fun n => by simpa only [← mul_assoc, ← pow_add] using hmom (n + k) (Nat.le_add_left k n)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae,
    ae_restrict_mem measurableSet_Ioc] with x hx hx0
  exact mul_left_cancel₀ (pow_ne_zero k hx0.1.ne') hx

namespace IsDGLAPSolution

variable {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {k n : ℕ}
  {f g : ι → ℝ → ℝ → ℝ}

/-- A solution for the weight `x ^ k` is one for every weight `x ^ n` with `n ≥ k`. -/
theorem mono (hkn : k ≤ n) (hf : IsDGLAPSolution C αs k f) : IsDGLAPSolution C αs n f where
  isDGLAPGeneratorLogScaleEquation := hf.isDGLAPGeneratorLogScaleEquation
  memDGLAPDomain j τ := (hf.memDGLAPDomain j τ).mono hkn
  exists_bound i τ := by
    obtain ⟨ε, hε, bound, hb, hbd⟩ := hf.exists_bound i τ
    refine ⟨ε, hε, bound, hb, ?_⟩
    filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx01 s hs
    exact abs_pow_mul_le_of_abs_pow_mul_le hx01 hkn (hx s hs)

/-- The difference of two solutions within the domain is a solution within the domain as soon as
it solves the equation; see `IsDGLAPGeneratorLogScaleEquation.sub` for the latter. -/
theorem sub (hf : IsDGLAPSolution C αs k f) (hg : IsDGLAPSolution C αs k g)
    (h : IsDGLAPGeneratorLogScaleEquation C αs (f - g)) : IsDGLAPSolution C αs k (f - g) where
  isDGLAPGeneratorLogScaleEquation := h
  memDGLAPDomain j τ := (hf.memDGLAPDomain j τ).sub (hg.memDGLAPDomain j τ)
  exists_bound i τ := by
    obtain ⟨ε, hε, bf, hbf, hf'⟩ := hf.exists_bound i τ
    obtain ⟨δ, hδ, bg, hbg, hg'⟩ := hg.exists_bound i τ
    refine ⟨min ε δ, lt_min hε hδ, bf + bg, hbf.add hbg, ?_⟩
    filter_upwards [hf', hg', ae_restrict_mem measurableSet_Ioc] with x hfx hgx hx s hs
    -- The right-hand sides are the derivatives in the scale, so they subtract.
    have hrhs : dglapGeneratorRhsLogScale C αs (f - g) i x s =
        dglapGeneratorRhsLogScale C αs f i x s - dglapGeneratorRhsLogScale C αs g i x s :=
      (h.hasDerivAt i hx s).unique ((hf.isDGLAPGeneratorLogScaleEquation.hasDerivAt i hx s).sub
        (hg.isDGLAPGeneratorLogScaleEquation.hasDerivAt i hx s))
    rw [hrhs, mul_sub]
    exact (abs_sub _ _).trans (add_le_add
      (hfx s (Metric.ball_subset_ball (min_le_left ε δ) hs))
      (hgx s (Metric.ball_subset_ball (min_le_right ε δ) hs)))

/-- **Solutions that agree at one scale are equal at every momentum fraction and scale.** Let `f`
and `g` solve the equation of `C` within the domain of the generator, and let their moments of order
`n ≥ k` solve one moment-space system. If they agree almost everywhere on `(0, 1]` at the squared
scale `Q2₀`, for every index, then `f i x Q2 = g i x Q2` for every `i`, every `0 < x ≤ 1`, not only
almost every one, and every `Q2 > 0`. -/
theorem eq_of_isMomentSolution {S : DglapMomentSystem ι} (hf : IsDGLAPSolution C αs k f)
    (hg : IsDGLAPSolution C αs k g)
    (hfS : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector f n))
    (hgS : ∀ n : ℕ, k ≤ n → IsMomentSolution S n (momentVector g n))
    {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀)
    (h0 : ∀ i, (f i · Q2₀) =ᵐ[volume.restrict (Ioc 0 1)] (g i · Q2₀)) (i : ι) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) {Q2 : ℝ} (hQ2 : 0 < Q2) : f i x Q2 = g i x Q2 := by
  have hmv (u : ι → ℝ → ℝ → ℝ) (n : ℕ) : momentVector u n = fun τ j =>
      ((∫ x in (0 : ℝ)..1, x ^ n * u j x (Real.exp τ) : ℝ) : ℂ) := by
    funext τ j
    rw [momentVector_apply, PDF.mellinMoment_eq_intervalIntegral]
  simp only [hmv] at hfS hgS
  have hfd := hf.memDGLAPDomain i (Real.log Q2)
  have hgd := hg.memDGLAPDomain i (Real.log Q2)
  simp only [Real.exp_log hQ2] at hfd hgd
  exact Convolution.eq_of_ae_eq_of_intervalIntegrable_mellinTestFunction
    (ae_eq_of_isMomentSolution hfS hgS hQ2₀ hQ2 h0 hfd.integrableOn_pow_mul
      hgd.integrableOn_pow_mul) hx
    (hfd.intervalIntegrable_plusOneMinus x hx) (hgd.intervalIntegrable_plusOneMinus x hx)

end IsDGLAPSolution

end Solution

/-! ### The leading-order kernels -/

namespace IsDGLAPSolution

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
  {αs : RunningCoupling} {k : ℕ} {f g : Species Flavor → ℝ → ℝ → ℝ}

/-- The difference of two leading-order solutions within the domain is one. -/
theorem sub_loKernelMatrix (hf : IsDGLAPSolution (loKernelMatrix c) αs k f)
    (hg : IsDGLAPSolution (loKernelMatrix c) αs k g) :
    IsDGLAPSolution (loKernelMatrix c) αs k (f - g) :=
  hf.sub hg <| hf.isDGLAPGeneratorLogScaleEquation.sub_loKernelMatrix c
    hg.isDGLAPGeneratorLogScaleEquation
    (fun j x hx τ => (hf.memDGLAPDomain j τ).intervalIntegrable_plusOneMinus x hx)
    fun j x hx τ => (hg.memDGLAPDomain j τ).intervalIntegrable_plusOneMinus x hx

/-- The moments of order `n ≥ k ≥ 1` of a leading-order solution within the domain solve the
moment-space system `loMomentSystem`, for a coupling continuous in the log scale. -/
theorem isMomentSolution_momentVector_loKernelMatrix (hα : Continuous fun τ => αs (Real.exp τ))
    (hf : IsDGLAPSolution (loKernelMatrix c) αs k f) (hk : 1 ≤ k) {n : ℕ} (hkn : k ≤ n) :
    IsMomentSolution (loMomentSystem c αs hα) n (momentVector f n) :=
  hf.isDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix hα hk hkn
    (fun j τ => (hf.memDGLAPDomain j τ).integrableOn_pow_mul)
    (fun j τ => (hf.memDGLAPDomain j τ).integrableOn_plusConvolveIntegrand) hf.exists_bound

/-- **Leading-order solutions that agree at one scale are equal at every momentum fraction and
scale.** The coupling is continuous in the log scale and the order of the weight is `k ≥ 1`.
Agreement at the squared scale `Q2₀` is needed only almost everywhere. -/
theorem eq_of_ae_eq_loKernelMatrix (hα : Continuous fun τ => αs (Real.exp τ))
    (hf : IsDGLAPSolution (loKernelMatrix c) αs k f)
    (hg : IsDGLAPSolution (loKernelMatrix c) αs k g) (hk : 1 ≤ k) {Q2₀ : ℝ} (hQ2₀ : 0 < Q2₀)
    (h0 : ∀ i, (f i · Q2₀) =ᵐ[volume.restrict (Ioc 0 1)] (g i · Q2₀)) (i : Species Flavor) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) {Q2 : ℝ} (hQ2 : 0 < Q2) : f i x Q2 = g i x Q2 :=
  hf.eq_of_isMomentSolution hg
    (fun _ hn => hf.isMomentSolution_momentVector_loKernelMatrix hα hk hn)
    (fun _ hn => hg.isMomentSolution_momentVector_loKernelMatrix hα hk hn) hQ2₀ h0 i hx hQ2

end IsDGLAPSolution

end EpsilonEridani.QFT.Factorization.Evolution
