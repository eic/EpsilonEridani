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
which the Mellin transform intertwines the generator. A left null vector `w` of `γ` therefore gives
a combination `∑ i, w i * ∫₀¹ x ^ (N - 1) f_i dx` that does not depend on the scale, at any complex
Mellin index `N`. For the leading-order spacelike kernels at `N = 2` the vector `(1, …, 1)` is such
a null vector, because every column of the anomalous-dimension matrix sums to zero there. The
conserved combination is the total momentum of the partons.

The moments are differentiated directly, not through a `DglapMomentSystem`, so the running
coupling is not assumed to be continuous.

## Main results

* `loStructureFunction_scaleConsistency`: the leading-order structure function agrees at two scales
  at which the kernels and the densities agree.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis`: the Mellin transform of a solution at a
  complex index is differentiable in the log scale, with derivative the coupling times the Mellin
  transform of the generator.
* `IsDGLAPGeneratorLogScaleEquation.dotProduct_mellinDis_eq_of_vecMul_eq_zero`: a left null vector
  of the matrix of a generator at one complex index gives a conserved combination of the Mellin
  transforms of a solution.
* `IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_of_loKernelMatrix`: the total momentum
  of a solution of the leading-order spacelike equation is the same at any two positive scales.
* `IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_one_of_loKernelMatrix`: the momentum
  sum rule at one positive scale gives it at every positive scale.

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

/-- **Differentiation of the Mellin transform under the integral sign.** Let `f` solve the
generator equation of `C`. If at the complex index `N` the Mellin transform of `f_i` converges at
every log scale, and for almost every `x ∈ (0, 1]` the right-hand side with the weight
`x ^ (Re N - 1)` is dominated by an integrable `bound x`, uniformly in a ball around `τ`, then the
Mellin transform of `f_i` at `N` has derivative `αs(e^τ) / 2π` times that of the generator. For the
integer moments this is `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis
    {ι : Type} [Fintype ι] {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs f) {N : ℂ} {i : ι} {τ : ℝ}
    (hint : ∀ s, Convolution.MellinDisConvergent (fun x => f i x (Real.exp s)) N) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j x => f j x (Real.exp τ)) i) N) τ := by
  have hdiff : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ Metric.ball τ ε,
      HasDerivAt (fun s => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ))
        ((x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)) s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s _ =>
      (hf.hasDerivAt i hx s).ofReal_comp.const_mul _
  have hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)) :=
    Filter.Eventually.of_forall fun s =>
      (Convolution.mellinDisConvergent_def.1 (hint s)).aestronglyMeasurable
  have hnorm : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ Metric.ball τ ε,
      ‖(x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)‖ ≤ bound x := by
    filter_upwards [hbound, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    exact hx s hs
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ hε) hmeas
    (Convolution.mellinDisConvergent_def.1 (hint τ)) (aestronglyMeasurable_of_hasDerivAt hmeas
      (hdiff.mono fun x hx => hx τ (Metric.mem_ball_self hε))) hnorm hb hdiff).2
  -- The Mellin transform of the right-hand side is the coupling times that of the generator.
  have hpull : ∫ x in Ioc (0 : ℝ) 1,
        (x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x τ : ℂ) =
      ((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j x => f j x (Real.exp τ)) i) N := by
    rw [Convolution.mellinDis_def, ← integral_const_mul]
    congr 1 with x
    rw [dglapGeneratorRhsLogScale_def, Complex.ofReal_mul]
    ring
  simpa only [Convolution.mellinDis_def, hpull] using key

/-- **A left null vector gives a conserved combination of moments.** Let `f` solve the generator
equation of `C`, and let the Mellin transform at the complex index `N` intertwine the generator of
`C` with the matrix `γ` at every log scale. If `w ᵥ* γ = 0`, the combination
`∑ i, w i * M[f_i](N)`, with `M[f_i](N) = ∫₀¹ x ^ (N - 1) f_i(x, e^τ) dx`, is the same at any two
log scales. The Mellin transforms of the densities are assumed to converge at `N` at every log
scale, and the right-hand side with the weight `x ^ (Re N - 1)` to be dominated, at almost every
`x ∈ (0, 1]`, by an integrable bound locally uniformly in the scale. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_mellinDis_eq_of_vecMul_eq_zero
    {ι : Type} [Fintype ι] {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs f) {N : ℂ}
    {γ : Matrix ι ι ℂ} {w : ι → ℂ} (hw : w ᵥ* γ = 0)
    (hint : ∀ j τ, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ, (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j x => f j x (Real.exp τ)) i) N) =
      γ *ᵥ fun j => Convolution.mellinDis (fun x => f j x (Real.exp τ)) N)
    (τ₁ τ₂ : ℝ) :
    (w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp τ₁)) N) =
      w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp τ₂)) N := by
  refine eq_of_hasDerivAt_zero
    (g := fun τ => w ⬝ᵥ fun i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N)
    (fun τ => ?_) τ₁ τ₂
  have hd (i : ι) := (hbound i τ).elim fun _ ⟨hε, _, hb, hbd⟩ =>
    hf.hasDerivAt_mellinDis (hint i) hε hb hbd
  -- The derivative is the coupling times `w ⬝ᵥ γ *ᵥ M = (w ᵥ* γ) ⬝ᵥ M`.
  have hzero : w ⬝ᵥ (fun i => Convolution.mellinDis
      (dglapGenerator C (fun j x => f j x (Real.exp τ)) i) N) = 0 := by
    rw [hC τ, dotProduct_mulVec, hw, zero_dotProduct]
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hd i).const_mul (w i)
  simp only [mul_left_comm (w _), ← Finset.mul_sum] at hsum
  simp only [dotProduct] at hzero ⊢
  rwa [hzero, mul_zero] at hsum

section Momentum

variable {c : ColorFactors} [Fintype Flavor] [DecidableEq Flavor]

/-- **The leading-order spacelike evolution in `x` conserves the total momentum.** Let `f` solve
the generator equation of `loKernelMatrix c`, with `n_f` the number of quark flavours. Suppose that
at every log scale the integrands `x f_j(x)` are integrable on `(0, 1]`, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N = 2` for every entry with a plus part, and the
first-moment integrand of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an
integrable bound locally uniformly in the scale. Then `∑ s, ∫₀¹ x f_s(x, Q²) dx`, over the quarks,
the antiquarks and the gluon, is the same at any two positive squared scales. -/
theorem IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_of_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {αs : RunningCoupling}
    {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f)
    (hint : ∀ j τ, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x)
    {Q2₁ Q2₂ : ℝ} (hQ2₁ : 0 < Q2₁) (hQ2₂ : 0 < Q2₂) :
    ∑ s, PDF.mellinMoment f 1 s Q2₁ = ∑ s, PDF.mellinMoment f 1 s Q2₂ := by
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  have hint' (j : Species Flavor) (τ : ℝ) :
      Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) 2 :=
    h2 ▸ Convolution.mellinDisConvergent_natCast_add_one_iff.mpr
      (by simpa only [pow_one] using hint j τ)
  have key := hf.dotProduct_mellinDis_eq_of_vecMul_eq_zero
    (one_vecMul_flavorBlindMatrix_two_eq_zero c hnf) hint'
    (fun i τ => by
      obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i τ
      refine ⟨ε, hε, bound, hb, ?_⟩
      filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
      have hre : (2 : ℂ).re - 1 = 1 := by norm_num
      rw [hre, Real.rpow_one, ← abs_of_pos hx0.1, ← abs_mul, abs_of_pos hx0.1]
      exact hx s hs)
    (fun τ => mellinDis_dglapGenerator_loKernelMatrix c (by norm_num) (fun t => hint' t τ)
      fun s t => (hplus s t).imp_right fun h => h τ)
    (Real.log Q2₁) (Real.log Q2₂)
  rw [← h2] at key
  simpa only [one_dotProduct, Convolution.mellinDis_eq_mellinMoment, Real.exp_log hQ2₁,
    Real.exp_log hQ2₂, ← Complex.ofReal_sum, Complex.ofReal_inj] using key

/-- **The momentum sum rule is preserved by the leading-order spacelike evolution in `x`.** Under
the hypotheses of `IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_of_loKernelMatrix`, the
sum rule `∑ s, ∫₀¹ x f_s(x, Q²) dx = 1` at one positive squared scale `Q2₀` gives it at every
positive squared scale `Q2`. -/
theorem IsDGLAPGeneratorLogScaleEquation.sum_mellinMoment_one_eq_one_of_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {αs : RunningCoupling}
    {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs f)
    (hint : ∀ j τ, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x)
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2)
    (h₀ : ∑ s, PDF.mellinMoment f 1 s Q2₀ = 1) :
    ∑ s, PDF.mellinMoment f 1 s Q2 = 1 :=
  (hf.sum_mellinMoment_one_eq_of_loKernelMatrix hnf hint hplus hbound hQ2 hQ2₀).trans h₀

end Momentum

end Evolution
end Factorization
end QFT
end EpsilonEridani
