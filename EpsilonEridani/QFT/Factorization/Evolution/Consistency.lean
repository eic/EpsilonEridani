/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Factorization.DIS.LO
public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
/-!

# Evolution/Factorization Consistency

This module provides consistency checks linking evolved PDFs to factorized
observables across scales, and the conservation laws of the evolution in `x`.

A solution `f` of the DGLAP generator equation has moments that evolve by the matrix `γ` through
which the Mellin transform intertwines the generator. A left eigenvector `w` of `γ` therefore gives
a combination `∑ i, w i * ∫₀¹ x ^ (N - 1) f_i dx` that evolves on its own, at any complex Mellin
index `N`; for a left null vector it does not depend on the scale. For the leading-order spacelike
kernels at `N = 2`, when `n_f` is the number of quark flavours, the vector `(1, …, 1)` is such a
null vector, because every column of the anomalous-dimension matrix sums to zero there. The
conserved combination is the total momentum of the partons.

The equation is assumed on a set of log scales, because a perturbative coupling need not exist at
every scale; the conservation laws hold on an open interval of log scales, for example above the
Landau pole of the one-loop coupling. The laws assume that the Mellin transforms converge, and that
the right-hand side of the equation with the weight of the Mellin transform has an integrable bound,
locally uniform in the scale. For the leading-order kernels the Mellin integrand of the plus part is
also assumed to converge absolutely. The running coupling is not assumed to be continuous.

## Main results

* `loStructureFunction_scaleConsistency`: the leading-order structure function agrees at two scales
  at which the kernels and the densities agree.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_dotProduct_mellinDis_of_vecMul_eq_smul`: a left
  eigenvector of the matrix of a generator at one complex index, with eigenvalue `μ`, gives a
  combination of the Mellin transforms of a solution whose derivative in the log scale is
  `αs / 2π * μ` times itself, under these hypotheses near the scale.
* `IsDGLAPGeneratorLogScaleEquation.dotProduct_mellinDis_eq_of_vecMul_eq_zero`: under these
  hypotheses, a left null vector of the matrix of a generator at one complex index gives a
  combination of the Mellin transforms of a solution that is conserved on an open interval of log
  scales. The convergence, domination and intertwining
  hypotheses are required only for the components on which the null vector does not vanish.
* `IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_of_loKernelMatrix`: under these
  hypotheses, when `n_f` is the number of quark flavours, the total momentum of a solution of the
  leading-order spacelike equation is the same at any two positive scales whose logarithms lie in
  the open interval on which the equation holds.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. 81 (1982) 1, §4.

-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

variable {Flavor : Type}

lemma loStructureFunction_eq_of_pdf_eq [Fintype Flavor]
    (C : DIS.HardKernel Flavor)
    (f g : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (hEq : ∀ i z Q2, f i z Q2 = g i z Q2)
    (x Q2 : ℝ) :
    DIS.loStructureFunction C f x Q2 = DIS.loStructureFunction C g x Q2 := by
  simp [DIS.loStructureFunction, DIS.loChannel, hEq]

/-- If the evolved PDFs agree pointwise at two scales, the LO observable agrees too. -/
lemma loStructureFunction_scaleConsistency [Fintype Flavor]
    (C : DIS.HardKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (Q2a Q2b x : ℝ)
    (hKernelEq : ∀ i x' z, C i x' z Q2a = C i x' z Q2b)
    (hEq : ∀ i z, f i z Q2a = f i z Q2b) :
    DIS.loStructureFunction C f x Q2a = DIS.loStructureFunction C f x Q2b := by
  simp [DIS.loStructureFunction, DIS.loChannel, hKernelEq, hEq]

/-! ### Conservation laws of the evolution in `x` -/

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Parton.Species

/-- **A left eigenvector gives a combination that evolves on its own.** Let `f` solve the generator
equation of `C` on a neighbourhood `T` of the log scale `τ`, and let the Mellin transform at the
complex index `N` intertwine the generator with the matrix `γ` at `τ`. If `w ᵥ* γ = μ • w`, then
the combination `∑ i, w i * M[f_i](N)`, with `M[f_i](N) = ∫₀¹ x ^ (N - 1) f_i(x, e^s) dx`, has
derivative `αs(e^τ) / 2π * μ` times itself at `τ`. For the components `i` with `w i ≠ 0`, the Mellin
integrands are assumed to be measurable near `τ` and integrable at `τ`, and the right-hand side with
the weight `x ^ (Re N - 1)` to be dominated, at almost every `x ∈ (0, 1]`, by an integrable bound
uniformly near `τ`. The intertwining is also required only for these components. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_dotProduct_mellinDis_of_vecMul_eq_smul
    {ι : Type} [Fintype ι] {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling}
    {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ}
    {γ : Matrix ι ι ℂ} {w : ι → ℂ} {μ : ℂ} (hw : w ᵥ* γ = μ • w) {τ : ℝ}
    (hT : T ∈ nhds τ)
    (hmeas : ∀ i, w i ≠ 0 → ∀ᶠ s in nhds τ, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, w i ≠ 0 → Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N)
    (hbound : ∀ i, w i ≠ 0 → ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ i, w i ≠ 0 →
      Convolution.mellinDis (dglapGenerator C (fun j x => f j x (Real.exp τ)) i) N =
        (γ *ᵥ fun j => Convolution.mellinDis (fun x => f j x (Real.exp τ)) N) i) :
    HasDerivAt (fun s => w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * μ *
        (w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N)) τ := by
  -- Each term of the sum has the coupling times `w i * (γ *ᵥ M) i` as its derivative.
  have hd (i : ι) : HasDerivAt
      (fun s => w i * Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) *
        (w i * (γ *ᵥ fun j => Convolution.mellinDis (fun x => f j x (Real.exp τ)) N) i)) τ := by
    by_cases hi : w i = 0
    · simpa only [hi, zero_mul, mul_zero] using hasDerivAt_const τ (0 : ℂ)
    · obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i hi
      rw [← hC i hi, mul_left_comm]
      exact (hf.hasDerivAt_mellinDis hT (hmeas i hi) (hint i hi) hε hb hbd).const_mul (w i)
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i
  -- The sum of these derivatives is the coupling times `w ⬝ᵥ γ *ᵥ M = (w ᵥ* γ) ⬝ᵥ M`.
  rw [← Finset.mul_sum, ← dotProduct, dotProduct_mulVec, hw, smul_dotProduct, smul_eq_mul,
    ← mul_assoc] at hsum
  simpa only [dotProduct] using hsum

/-- **A left null vector gives a conserved combination of moments.** Let `f` solve the generator
equation of `C` on an open interval `T` of log scales, stated as an open preconnected set, and let
the Mellin transform at the complex index `N` intertwine the generator of `C` with the matrix `γ` at
every log scale in `T`. If `w ᵥ* γ = 0`, the combination `∑ i, w i * M[f_i](N)`, with
`M[f_i](N) = ∫₀¹ x ^ (N - 1) f_i(x, e^τ) dx`, is the same at any two log scales in `T`. The Mellin
transforms of the densities are assumed to converge at `N` at every log scale in `T`, and the
right-hand side with the weight `x ^ (Re N - 1)` to be dominated, at almost every `x ∈ (0, 1]`, by
an integrable bound locally uniformly in the scale. These conditions and the intertwining are
required only for the components `i` with `w i ≠ 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_mellinDis_eq_of_vecMul_eq_zero
    {ι : Type} [Fintype ι] {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling}
    {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ}
    {γ : Matrix ι ι ℂ} {w : ι → ℂ} (hw : w ᵥ* γ = 0)
    (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hint : ∀ i, w i ≠ 0 → ∀ τ ∈ T,
      Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N)
    (hbound : ∀ i, w i ≠ 0 → ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ i, w i ≠ 0 → ∀ τ ∈ T,
      Convolution.mellinDis (dglapGenerator C (fun j x => f j x (Real.exp τ)) i) N =
        (γ *ᵥ fun j => Convolution.mellinDis (fun x => f j x (Real.exp τ)) N) i)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ T) (hτ₂ : τ₂ ∈ T) :
    (w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp τ₁)) N) =
      w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp τ₂)) N := by
  have hd (τ : ℝ) (hτ : τ ∈ T) : HasDerivAt
      (fun s => w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp s)) N) 0 τ := by
    simpa only [mul_zero, zero_mul] using
      hf.hasDerivAt_dotProduct_mellinDis_of_vecMul_eq_smul (μ := 0)
        (hw.trans (zero_smul ℂ w).symm) (hTo.mem_nhds hτ)
        (fun i hi => Filter.eventually_of_mem (hTo.mem_nhds hτ) fun s hs =>
          (Convolution.mellinDisConvergent_def.1 (hint i hi s hs)).aestronglyMeasurable)
        (fun i hi => hint i hi τ hτ) (fun i hi => hbound i hi τ hτ) fun i hi => hC i hi τ hτ
  exact hTo.is_const_of_deriv_eq_zero hTc
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) hτ₁ hτ₂

section Momentum

variable {c : ColorFactors} [Fintype Flavor] [DecidableEq Flavor]

/-- **The leading-order spacelike evolution in `x` conserves the total momentum.** Let `f` solve
the generator equation of `loKernelMatrix c`, with `n_f` the number of quark flavours, on an open
interval `T` of log scales, stated as an open preconnected set. Suppose that at every log scale in
`T` the integrands `x f_j(x)` are integrable on `(0, 1]`, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N = 2` for every entry with a plus part, and the
first-moment integrand of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an
integrable bound locally uniformly in the scale. Then `∑ s, ∫₀¹ x f_s(x, Q²) dx`, over the quarks,
the antiquarks and the gluon, is the same at any two positive squared scales whose logarithms lie in
`T`. In particular the momentum sum rule, that this sum is one, holds at every such squared scale
once it holds at one. -/
theorem IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_of_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {αs : RunningCoupling}
    {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x)
    {Q2₁ Q2₂ : ℝ} (hQ2₁ : 0 < Q2₁) (hQ2₂ : 0 < Q2₂)
    (hT₁ : Real.log Q2₁ ∈ T) (hT₂ : Real.log Q2₂ ∈ T) :
    ∑ s, PDF.mellinMoment f 1 s Q2₁ = ∑ s, PDF.mellinMoment f 1 s Q2₂ := by
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  have hint' (j : Species Flavor) (τ : ℝ) (hτ : τ ∈ T) :
      Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) 2 :=
    h2 ▸ Convolution.mellinDisConvergent_natCast_add_one_iff.mpr
      (by simpa only [pow_one] using hint j τ hτ)
  have key := hf.dotProduct_mellinDis_eq_of_vecMul_eq_zero
    (one_vecMul_flavorBlindMatrix_two_eq_zero c hnf) hTo hTc (fun j _ => hint' j)
    (fun i _ τ hτ => by
      obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i τ hτ
      refine ⟨ε, hε, bound, hb, ?_⟩
      filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
      have hre : (2 : ℂ).re - 1 = 1 := by norm_num
      rw [hre, Real.rpow_one]
      simpa only [abs_mul, abs_of_pos hx0.1] using hx s hs)
    (fun i _ τ hτ => congrFun (mellinDis_dglapGenerator_loKernelMatrix c (by norm_num)
      (fun t => hint' t τ hτ) fun s t => (hplus s t).imp_right fun h => h τ hτ) i)
    hT₁ hT₂
  rw [← h2] at key
  simpa only [one_dotProduct, Convolution.mellinDis_eq_mellinMoment, Real.exp_log hQ2₁,
    Real.exp_log hQ2₂, ← Complex.ofReal_sum, Complex.ofReal_inj] using key

end Momentum

end Evolution
end Factorization
end QFT
end EpsilonEridani
