/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricIntegralExtensions
import EpsilonEridani.Mathematics.Topology.MetricSpace.OrdConnected
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The moments of a solution of the evolution equation of a generator

Let a family `f` of densities solve the evolution equation `∂_τ f = (α_s / 2π) C ⊗ f` of the
generator of a matrix `C` of coefficient functionals on a set `T` of log scales `τ = log Q²`
(`IsDGLAPGeneratorLogScaleEquation`). Where the Mellin transform intertwines the generator with a
matrix `γ`, the Mellin transforms of the densities solve on `T` the linear system
`M' = (α_s / 2π) γ M` of `Evolution/MomentSpace.lean` (`IsMomentSolutionOn`).

The step is a differentiation under the integral sign, and needs the right-hand side to be
dominated by an integrable function of `x`, locally uniformly in the scale within `T`. The set `T`
has to be an interval near each of its points: its intersection with a ball around the point is
order-connected (`EpsilonEridani.Mathematics.Topology.MetricSpace.OrdConnected`). Intervals and open
sets are of this kind. The derivative is taken within `T`, so at an endpoint, such as the matching
scale of a flavour threshold, it is one-sided, and nothing is assumed about the densities or the
coupling outside `T`.

`Evolution/MomentSpace.lean` indexes moments by the power `n` of `x`; the Mellin index is then
`N = n + 1`.

## Main definitions

* `IsMomentRegular C αs T f`: conditions on the first moments of `f` on `T` under which all moments
  `n ≥ 1` of a solution can be differentiated under the integral.

## Main results

* `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis`: under a domination of the
  right-hand side, almost everywhere in `x` and locally uniformly in the scale, the Mellin transform
  of a solution on a set `T` of log scales is differentiable within `T`, at a complex index, at
  every scale near which `T` is an interval, with derivative `αs / 2π` times the Mellin transform of
  the generator, one-sided at an endpoint of `T`.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_ofReal_mellinMoment` is the case of the integer
  moments, and `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis` and
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` are the two-sided forms.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing`: the moments of a
  solution of the scalar equation of one kernel evolve by the complex moment of that kernel.
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing` is the
  same for the moments of a family of densities, a combination of which solves that equation.
  These statements hold at every log scale of which `T` is a neighbourhood.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis_of_eq_mulVec` at a complex index, and
  `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_momentVector` and
  `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector` for the integer moments: when the
  Mellin transform intertwines the generator with a matrix at a log scale, the vector of moments of
  a solution has as its derivative there `αs / 2π` times that matrix applied to itself.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis`: when this holds at every log
  scale of a set `T` that is an interval near each of its points, the transforms of a solution on
  `T` solve on `T` the moment-space system of that matrix, endpoints included. The names with the
  suffixes `_flavorBlindMatrix` and `_loKernelMatrix` are the cases of four kernels in normal form
  and of the leading-order kernels, and those with `momentVector` in place of `mellinDis` the cases
  of the integer moments.
  `IsMomentRegular.isMomentSolutionOn_momentVector` is the case of the moments `n ≥ 1` under
  `IsMomentRegular`.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`: when the Mellin transform
  intertwines the generator with the matrix of a moment-space system, the moments of a solution
  at all log scales (`T = Set.univ`) solve that system.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix`: for the
  flavour-blind matrix of four kernels in normal form that intertwining holds with the
  flavour-blind matrix of their complex moments at `n + 1`, so the `n`-th moments of a solution
  solve the system with that matrix.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`: the `n`-th
  moments, `n ≥ 1`, of a solution of the generator equation of `loKernelMatrix` solve the
  leading-order moment-space system.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. 81 (1982) 1, §4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable {ι : Type} [Fintype ι]

/-- **Differentiation of the Mellin transform under the integral sign, within a set.** Let `f` solve
the generator equation of `C` on a set `T` of log scales, let `τ ∈ T` be a scale near which `T` is
an interval, stated as order-connectedness of its intersection with a ball, and let `N` be a complex
index. If the Mellin integrands `x ^ (N - 1) f_i(x, e^s)` are almost everywhere strongly measurable
on `(0, 1]` at every scale `s ∈ T` near `τ` and integrable at `τ`, and for almost every `x ∈ (0, 1]`
the right-hand side with the weight `x ^ (Re N - 1)` is dominated by an integrable `bound x`,
uniformly for `s ∈ T` in a ball around `τ`, then the Mellin transform of `f_i` at `N` has within `T`
the derivative `αs(e^τ) / 2π` times the Mellin transform of the generator at `τ`. At an endpoint of
`T`, such as the matching scale of a flavour threshold, the derivative is one-sided and nothing is
assumed on the other side. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ} {i : ι} {τ : ℝ}
    (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
      x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivWithinAt (fun s => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) N) T τ := by
  -- On the smaller of the two balls `T` is an interval and the right-hand side is dominated.
  obtain ⟨δ, hδ, hTδ⟩ := hT
  have hconv : Convex ℝ (T ∩ Metric.ball τ (min δ ε)) := by
    have h : T ∩ Metric.ball τ (min δ ε) = T ∩ Metric.ball τ δ ∩ Metric.ball τ ε := by
      ext s
      simp only [mem_inter_iff, Metric.mem_ball, lt_min_iff, and_assoc]
    exact h ▸ (hTδ.inter (convex_ball τ ε).ordConnected).convex
  have hdiff : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ T ∩ Metric.ball τ (min δ ε),
      HasDerivWithinAt (fun s => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ))
        ((x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)) T s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs =>
      ((hf.hasDerivWithinAt i hx hs.1).ofReal_comp).const_mul _
  have hnorm : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ s ∈ T ∩ Metric.ball τ (min δ ε),
      ‖(x : ℂ) ^ (N - 1) * (dglapGeneratorRhsLogScale C αs f i x s : ℂ)‖ ≤ bound x := by
    filter_upwards [hbound, ae_restrict_mem measurableSet_Ioc] with x hx hx0 s hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    exact hx s ⟨hs.1, Metric.ball_subset_ball (min_le_right δ ε) hs.2⟩
  rw [← Convolution.mellinDis_const_mul]
  simpa only [Convolution.mellinDis_def, dglapGeneratorRhsLogScale_def] using
    hasDerivWithinAt_integral_of_dominated_loc_of_deriv_le (lt_min hδ hε) hconv hτ hmeas
      (Convolution.mellinDisConvergent_def.1 hint) hnorm hb hdiff

/-- **Differentiation of the Mellin transform under the integral sign.** This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis` at a log scale `τ` of which the set
`T` is a neighbourhood: the Mellin transform of `f_i` at `N` is differentiable in the log scale at
`τ` with derivative `αs(e^τ) / 2π` times the Mellin transform of the generator. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinDis
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ} {i : ι} {τ : ℝ}
    (hT : T ∈ nhds τ)
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) N) τ :=
  (hf.hasDerivWithinAt_mellinDis (exists_ordConnected_inter_ball_of_mem_nhds hT)
    (mem_of_mem_nhds hT) (hmeas.filter_mono nhdsWithin_le_nhds) hint hε hb
    (hbound.mono fun _ hx s hs => hx s hs.2)).hasDerivAt hT

/-- **The moments of a solution are driven by the Mellin transform of the generator, within a
set.** This is `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis` at `N = n + 1`, with
the measurability, integrability and domination hypotheses stated for the moment integrands
`x ^ n f_i`: the `n`-th moment `mellinMoment f n i`, as a complex number, has within `T` the
derivative `αs(e^τ) / 2π` times the Mellin transform of the generator at the index `n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_ofReal_mellinMoment
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ} {i : ι} {τ : ℝ}
    (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1)) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivWithinAt (fun s => ((PDF.mellinMoment f n i (Real.exp s) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) T τ := by
  simpa only [Convolution.mellinDis_eq_mellinMoment] using
    hf.hasDerivWithinAt_mellinDis (N := (n : ℂ) + 1) hT hτ
      (hmeas.mono fun _ => Convolution.aestronglyMeasurable_cpow_natCast_add_one_mul_iff.mpr)
      (Convolution.mellinDisConvergent_natCast_add_one_iff.mpr hint) hε hb
      (Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff.mpr hbound)

/-- **The moments of a solution are driven by the Mellin transform of the generator.** This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_ofReal_mellinMoment` at a log scale `τ` of which
the set `T` is a neighbourhood: the `n`-th moment `mellinMoment f n i`, as a complex number, has at
`τ` the derivative `αs(e^τ) / 2π` times the Mellin transform of the generator at the index
`n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ} {i : ι} {τ : ℝ}
    (hT : T ∈ nhds τ)
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1)) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => ((PDF.mellinMoment f n i (Real.exp s) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) τ :=
  (hf.hasDerivWithinAt_ofReal_mellinMoment (exists_ordConnected_inter_ball_of_mem_nhds hT)
    (mem_of_mem_nhds hT) (hmeas.filter_mono nhdsWithin_le_nhds) hint hε hb
    (hbound.mono fun _ hx s hs => hx s hs.2)).hasDerivAt hT

/-- **The moments of a solution of a scalar equation evolve by the moment of its kernel.** Let `f`
solve the scalar generator equation of a kernel `P` in normal form on a neighbourhood of the log
scale `τ`. At an index `n + 1` at which the regular part of `P` converges, and under the domination
of `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment` and the absolute convergence of
the plus part at the scale `τ`, the `n`-th moment of `f` has derivative `αs(e^τ) / 2π` times
`P.complexMoment (n + 1)` times the moment itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing
    {P : KernelForm} {αs : RunningCoupling} {T : Set ℝ} {f : Unit → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => P.pairing) αs T f) {n : ℕ}
    {τ : ℝ} (hT : T ∈ nhds τ) (hP : Convolution.MellinDisConvergent P.regular ((n : ℂ) + 1))
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f () x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun x => x ^ n * f () x (Real.exp τ)) (Ioc 0 1))
    (hplus : P.plusCoeff = 0 ∨ IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f () x (Real.exp τ)) ((n : ℂ) + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => P.pairing) αs f () x s| ≤
        bound x) :
    HasDerivAt (fun s => ((PDF.mellinMoment f n () (Real.exp s) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * P.complexMoment ((n : ℂ) + 1) *
        ((PDF.mellinMoment f n () (Real.exp τ) : ℝ) : ℂ)) τ := by
  have h := hf.hasDerivAt_ofReal_mellinMoment hT hmeas hint hε hb hbound
  have hgen : dglapGenerator (Matrix.of fun _ _ : Unit => P.pairing)
      (fun j w => f j w (Real.exp τ)) () =
        CoefficientFunctional.convolve P.pairing fun w => f () w (Real.exp τ) := by
    funext x
    simp [dglapGenerator_apply]
  rwa [hgen, P.mellinDis_convolve_pairing hP
    (Convolution.mellinDisConvergent_natCast_add_one_iff.mpr hint) hplus,
    Convolution.mellinDis_eq_mellinMoment, ← mul_assoc] at h

/-- **The moments of a combination that solves a scalar equation evolve by the moment of its
kernel.** Let the combination `w ⬝ᵥ f` of a family of densities solve the scalar generator equation
of a kernel `P` in normal form on a neighbourhood of the log scale `τ`. Under the hypotheses of
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment_of_pairing`, and if for every
density with a non-zero weight the moment integrand is integrable at every scale near `τ`, the
combination of the `n`-th moments of `f` has derivative `αs(e^τ) / 2π` times
`P.complexMoment (n + 1)` times itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing
    {P : KernelForm} {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} {w : ι → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => P.pairing) αs T
      fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) {n : ℕ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hP : Convolution.MellinDisConvergent P.regular ((n : ℂ) + 1))
    (hint : ∀ s, w s ≠ 0 → ∀ᶠ σ in nhds τ,
      IntegrableOn (fun x => x ^ n * f s x (Real.exp σ)) (Ioc 0 1))
    (hplus : P.plusCoeff = 0 ∨ IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => w ⬝ᵥ fun s => f s x (Real.exp τ)) ((n : ℂ) + 1))
      (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => P.pairing) αs
        (fun _ x Q2 => w ⬝ᵥ fun s => f s x Q2) () x s| ≤ bound x) :
    HasDerivAt (fun σ => ((w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp σ) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * P.complexMoment ((n : ℂ) + 1) *
        ((w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp τ) : ℝ) : ℂ)) τ := by
  have hterm : ∀ᶠ σ in nhds τ, ∀ s,
      IntegrableOn (fun x => w s * (x ^ n * f s x (Real.exp σ))) (Ioc 0 1) :=
    Filter.eventually_all.2 fun s => by
      by_cases hs : w s = 0
      · simp [hs]
      · exact (hint s hs).mono fun σ h => h.const_mul (w s)
  have hpow (σ x : ℝ) : x ^ n * (w ⬝ᵥ fun s => f s x (Real.exp σ)) =
      ∑ s, w s * (x ^ n * f s x (Real.exp σ)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  have hsum : ∀ᶠ σ in nhds τ,
      IntegrableOn (fun x => x ^ n * (w ⬝ᵥ fun s => f s x (Real.exp σ))) (Ioc 0 1) :=
    hterm.mono fun σ h => by simp only [hpow]; exact integrable_finsetSum _ fun s _ => h s
  -- Near `τ` the combination of the moments is the moment of the combination.
  have hmom : ∀ᶠ σ in nhds τ, (w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp σ)) =
      PDF.mellinMoment (fun _ : Unit => fun x Q2 => w ⬝ᵥ fun s => f s x Q2) n () (Real.exp σ) :=
    hterm.mono fun σ h => by
      simp only [PDF.mellinMoment_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        hpow]
      rw [integral_finsetSum _ fun s _ => h s]
      simp only [integral_const_mul, dotProduct]
  rw [hmom.self_of_nhds]
  exact (hf.hasDerivAt_ofReal_mellinMoment_of_pairing hT hP
    (hsum.mono fun σ h => h.aestronglyMeasurable) hsum.self_of_nhds hplus hε hb hbound
    ).congr_of_eventuallyEq (hmom.mono fun σ h => congrArg Complex.ofReal h)

/-- **The vector of Mellin transforms of a solution evolves by the matrix of the generator, within
a set.** Let `f` solve the generator equation of `C` on a set `T` of log scales that is an interval
near `τ ∈ T`, and let the Mellin transform at the complex index `N` intertwine the
generator of `C` with the matrix `γ` at `τ`. Under the measurability, convergence and domination
hypotheses of `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis` for every component, the
vector of the Mellin transforms at `N` has at `τ` within `T` the derivative `αs(e^τ) / 2π` times `γ`
applied to itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis_of_eq_mulVec
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {N : ℂ}
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ i, ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f i x (Real.exp s) : ℂ)) (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, Convolution.MellinDisConvergent (fun x => f i x (Real.exp τ)) N)
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) N) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) N) :
    HasDerivWithinAt (fun s i => Convolution.mellinDis (fun x => f i x (Real.exp s)) N)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) •
        (γ *ᵥ fun j => Convolution.mellinDis (fun x => f j x (Real.exp τ)) N)) T τ := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i
  simpa only [← hC, Pi.smul_apply, smul_eq_mul] using
    hf.hasDerivWithinAt_mellinDis hT hτ (hmeas i) (hint i) hε hb hbd

/-- **The vector of moments of a solution evolves by the matrix of the generator, within a
set.** This is `IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_mellinDis_of_eq_mulVec` at
`N = n + 1`, with the measurability, integrability and domination hypotheses stated for the moment
integrands `x ^ n f_i`. When the Mellin transform at `n + 1` intertwines the generator of `C` with
the matrix `γ` at `τ`, the `n`-th moment vector `momentVector f n` has at `τ` within `T` the
derivative `αs(e^τ) / 2π` times `γ` applied to itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ}
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) (hτ : τ ∈ T)
    (hmeas : ∀ i, ∀ᶠ s in nhdsWithin τ T, AEStronglyMeasurable
      (fun x => x ^ n * f i x (Real.exp s)) (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivWithinAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) T τ := by
  simpa only [momentVector_eq_mellinDis] using
    hf.hasDerivWithinAt_mellinDis_of_eq_mulVec hT hτ
      (fun i => (hmeas i).mono fun _ =>
        Convolution.aestronglyMeasurable_cpow_natCast_add_one_mul_iff.mpr)
      (fun i => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint i))
      (fun i => by
        simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i) hC

/-- **The vector of moments of a solution evolves by the matrix of the generator.** This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivWithinAt_momentVector` at a log scale `τ` of which the set
`T` is a neighbourhood. Under the measurability, integrability and domination hypotheses for every
component, and if the Mellin transform at `n + 1` intertwines the generator of `C` with the matrix
`γ` at `τ`, the `n`-th moment vector `momentVector f n` has at `τ` the derivative `αs(e^τ) / 2π`
times `γ` applied to itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) {n : ℕ}
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hmeas : ∀ i, ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f i x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : ∀ i, IntegrableOn (fun x => x ^ n * f i x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) τ :=
  (hf.hasDerivWithinAt_momentVector (exists_ordConnected_inter_ball_of_mem_nhds hT)
    (mem_of_mem_nhds hT) (fun i => (hmeas i).filter_mono nhdsWithin_le_nhds) hint
    (fun i => have ⟨ε, hε, bound, hb, h⟩ := hbound i
      ⟨ε, hε, bound, hb, h.mono fun _ hx s hs => hx s hs.2⟩) hC).hasDerivAt hT

/-- The regularity under which the first and higher moments of a family `f` of densities can be
differentiated in the scale under the integral, on the set `T` of log scales, when `f` solves the
evolution equation with the matrix `C` of coefficient functionals. -/
structure IsMomentRegular (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling) (T : Set ℝ)
    (f : ι → ℝ → ℝ → ℝ) : Prop where
  /-- The first-moment integrands are integrable on `(0, 1]`. -/
  integrableOn : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1)
  /-- The first-moment integrand of the right-hand side is dominated by an integrable function,
  locally uniformly in the scales of `T`. -/
  dominated : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
      |x * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x

/-- For a moment-regular family all the moment integrands with `n ≥ 1` are integrable. -/
theorem IsMomentRegular.integrableOn_pow_mul {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} (hreg : IsMomentRegular C αs T f) {n : ℕ}
    (hn : 1 ≤ n) (j : ι) {τ : ℝ} (hτ : τ ∈ T) :
    IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := hreg.integrableOn j τ hτ
  rw [← integrableOn_Icc_iff_integrableOn_Ioc] at h ⊢
  simpa only [pow_succ, mul_assoc] using h.continuousOn_mul (continuousOn_pow m) isCompact_Icc

/-- **The Mellin transforms of a solution of the generator equation on a set of log scales solve the
moment-space system there.** Let `f` solve the generator equation of `C` with running coupling `αs`
on a set `T` of log scales that is an interval near each of its points, and let `N` be a complex
index. Suppose that at every log scale in `T` the Mellin transforms of the densities converge at
`N`, the right-hand side with the weight `x ^ (Re N - 1)` is dominated, at almost every
`x ∈ (0, 1]`, by an integrable bound locally uniformly in the scale within `T`, and the Mellin
transform at `N` intertwines the generator of `C` with the matrix `γ`. Then the vector of the
transforms at `N` solves on `T` the linear system with matrix `γ` and log-scale coupling
`τ ↦ αs(e^τ)`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {N : ℂ} {γ : Matrix ι ι ℂ}
    (hint : ∀ j, ∀ τ ∈ T, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ ∈ T, (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) N) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) N) :
    IsMomentSolutionOn γ (fun τ => αs (Real.exp τ)) T
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N :=
  isMomentSolutionOn_iff.2 fun τ hτ => hf.hasDerivWithinAt_mellinDis_of_eq_mulVec (hT τ hτ) hτ
    (fun j => eventually_mem_nhdsWithin.mono fun s hs =>
      (Convolution.mellinDisConvergent_def.1 (hint j s hs)).aestronglyMeasurable)
    (fun j => hint j τ hτ) (fun i => hbound i τ hτ) (hC τ hτ)

/-- **The moments of a solution of the generator equation on a set of log scales solve the
moment-space system there.** This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis` at `N = n + 1`, with the convergence
and domination hypotheses stated for the moment integrands `x ^ n f_j(x)`: the `n`-th moment vector
`momentVector f n` solves on `T` the linear system with matrix `γ` and log-scale coupling
`τ ↦ αs(e^τ)`. An endpoint of `T` is included: for densities that evolve on one side of a flavour
threshold this gives the one-sided equation at the matching scale that the results on evolution
across the threshold assume. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {T : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected)
    {n : ℕ} {γ : Matrix ι ι ℂ}
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ ∈ T, (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolutionOn γ (fun τ => αs (Real.exp τ)) T (momentVector f n) := by
  simpa only [momentVector_eq_mellinDis] using hf.isMomentSolutionOn_mellinDis hT
    (fun j τ hτ => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint j τ hτ))
    (fun i τ hτ => by
      simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i τ hτ) hC

/-- **The moments `n ≥ 1` of a moment-regular solution solve the moment-space system** on a set `T`
of log scales that is an interval near each of its points, with a matrix `γ` with which the Mellin
transform at `n + 1` intertwines the generator at every scale in `T`. This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector` under `IsMomentRegular`, whose
conditions on the first moments imply those on the higher ones. -/
theorem IsMomentRegular.isMomentSolutionOn_momentVector {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {f : ι → ℝ → ℝ → ℝ} (hreg : IsMomentRegular C αs T f)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {n : ℕ} (hn : 1 ≤ n)
    {γ : Matrix ι ι ℂ}
    (hγ : ∀ τ ∈ T,
      (fun i => mellinDis (dglapGenerator C (fun j y => f j y (Real.exp τ)) i) ((n : ℂ) + 1)) =
        γ *ᵥ fun j => mellinDis (fun y => f j y (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolutionOn γ (fun τ => αs (Real.exp τ)) T (momentVector f n) := by
  refine hf.isMomentSolutionOn_momentVector hT (fun j τ hτ => hreg.integrableOn_pow_mul hn j hτ)
    (fun i τ hτ => ?_) hγ
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated i τ hτ
  refine ⟨ε, hε, bound, hb, ?_⟩
  filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx01 s hs
  refine le_trans ?_ (hx s hs)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx01.1.le n), abs_of_pos hx01.1]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hx01.1.le hx01.2 (by lia)) (abs_nonneg _)

/-- **The moments of a solution of the generator equation solve the moment-space system.** Let
`f` solve the generator equation of `C` with running coupling `αs` at all log scales, and let `S` be
a moment-space system with log-scale coupling `τ ↦ αs(e^τ)`. The whole line is needed because
`DglapMomentSystem` and `IsMomentSolution` concern all log scales; on a smaller set of log scales
use `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector`. Suppose that at every log
scale the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the moment integrand of the
right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally uniformly
in the scale, and the Mellin transform at `n + 1` intertwines the generator of `C` with `S.gamma n`.
Then the `n`-th moment vector `momentVector f n`, `τ ↦ (mellinMoment f n j (e^τ))_j`, solves `S` at
index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector
    {C : Matrix ι ι CoefficientFunctional} {αs : RunningCoupling} {f : ι → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation C αs univ f) {n : ℕ} {S : DglapMomentSystem ι}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x)
    (hC : ∀ τ, (fun i => Convolution.mellinDis
        (dglapGenerator C (fun j w => f j w (Real.exp τ)) i) ((n : ℂ) + 1)) =
      S.gamma n *ᵥ fun j => Convolution.mellinDis (fun w => f j w (Real.exp τ)) ((n : ℂ) + 1)) :
    IsMomentSolution S n (momentVector f n) := by
  rw [isMomentSolution_iff_isMomentSolutionOn, hα]
  exact hf.isMomentSolutionOn_momentVector
    (fun _ _ => exists_ordConnected_inter_ball_of_mem_nhds Filter.univ_mem)
    (fun j τ _ => hint j τ)
    (fun i τ _ => by simpa only [univ_inter] using hbound i τ) fun τ _ => hC τ

/-- **The Mellin transforms of a solution of a flavour-blind evolution equation on a set of log
scales solve there the moment-space system of the kernel moments.** Let `f` solve the generator
equation of the flavour-blind matrix of four kernels in normal form with running coupling `αs` on a
set `T` of log scales that is an interval near each of its points, and let `N` be a complex index.
Suppose that the Mellin transforms of the four regular parts converge at `N`, and that at every log
scale in `T` the transforms of the densities converge at `N`, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N` for every entry with a plus part, and the
right-hand side with the weight `x ^ (Re N - 1)` is dominated, at almost every `x ∈ (0, 1]`, by an
integrable bound locally uniformly in the scale within `T`. Then the vector of the transforms at `N`
solves on `T` the linear system whose matrix is the flavour-blind matrix of the complex moments of
the four kernels at `N`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_flavorBlindMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N)
    (hint : ∀ j, ∀ τ ∈ T, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hplus : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) N) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs f i x s| ≤
            bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (Pqq.complexMoment N) (Pqg.complexMoment N)
      (Pgq.complexMoment N) (Pgg.complexMoment N)) (fun τ => αs (Real.exp τ)) T
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N :=
  hf.isMomentSolutionOn_mellinDis hT hint hbound fun τ hτ =>
    mellinDis_dglapGenerator_flavorBlindMatrix hqq hqg hgq hgg (fun t => hint t τ hτ)
      (fun s t => (hplus s t).imp_right fun h => h τ hτ)

/-- **The moments of a solution of a flavour-blind evolution equation on a set of log scales solve
there the moment-space system of the kernel moments.** This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_flavorBlindMatrix` at `N = n + 1`,
with the convergence and domination hypotheses stated for the moment integrands `x ^ n f_j(x)`: the
`n`-th moment vector `momentVector f n` solves on `T` the linear system whose matrix is the
flavour-blind matrix of the complex moments of the four kernels at the Mellin index `n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector_flavorBlindMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {n : ℕ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular (n + 1))
    (hqg : Convolution.MellinDisConvergent Pqg.regular (n + 1))
    (hgq : Convolution.MellinDisConvergent Pgq.regular (n + 1))
    (hgg : Convolution.MellinDisConvergent Pgg.regular (n + 1))
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs f i x s| ≤
            bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (Pqq.complexMoment (n + 1)) (Pqg.complexMoment (n + 1))
      (Pgq.complexMoment (n + 1)) (Pgg.complexMoment (n + 1))) (fun τ => αs (Real.exp τ)) T
      (momentVector f n) := by
  simpa only [momentVector_eq_mellinDis] using
    hf.isMomentSolutionOn_mellinDis_flavorBlindMatrix hT hqq hqg hgq hgg
      (fun j τ hτ => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint j τ hτ)) hplus
      fun i τ hτ => by
        simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i τ hτ

/-- **The moments of a solution of a flavour-blind evolution equation solve the moment-space
system of the kernel moments.** Let `f` solve the generator equation of the flavour-blind matrix
of four kernels in normal form with running coupling `αs` at all log scales, and let `S` be a
moment-space system with log-scale coupling `τ ↦ αs(e^τ)` whose matrix at the index `n` is the
flavour-blind matrix of the complex moments of the four kernels at the Mellin index `n + 1`. Suppose
that the Mellin transforms of the four regular parts converge at `n + 1`, and that at every log
scale the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `n + 1` for every entry with a plus part, and the
moment integrand of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an integrable
bound locally uniformly in the scale. Then the `n`-th moment vector `momentVector f n` solves `S` at
index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_flavorBlindMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {Pqq Pqg Pgq Pgg : KernelForm}
    {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs univ f) {n : ℕ}
    {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (Pqq.complexMoment (n + 1)) (Pqg.complexMoment (n + 1))
      (Pgq.complexMoment (n + 1)) (Pgg.complexMoment (n + 1)))
    (hqq : Convolution.MellinDisConvergent Pqq.regular (n + 1))
    (hqg : Convolution.MellinDisConvergent Pqg.regular (n + 1))
    (hgq : Convolution.MellinDisConvergent Pgq.regular (n + 1))
    (hgg : Convolution.MellinDisConvergent Pgg.regular (n + 1))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing) αs f i x s| ≤
            bound x) :
    IsMomentSolution S n (momentVector f n) := by
  rw [isMomentSolution_iff_isMomentSolutionOn, hS, hα]
  exact hf.isMomentSolutionOn_momentVector_flavorBlindMatrix
    (fun _ _ => exists_ordConnected_inter_ball_of_mem_nhds Filter.univ_mem)
    hqq hqg hgq hgg
    (fun j τ _ => hint j τ) (fun s t => (hplus s t).imp_right fun h τ _ => h τ)
    fun i τ _ => by simpa only [univ_inter] using hbound i τ

/-- **The Mellin transforms of a solution of the leading-order evolution equation on a set of log
scales solve there the leading-order moment-space system.** Let `f` solve the generator equation of
`loKernelMatrix c` with running coupling `αs` on a set `T` of log scales that is an interval near
each of its points, and let `1 < Re N`, which makes the Mellin transforms of the regular parts of
the four kernels converge. Suppose that at every log scale in `T` the transforms of the densities
converge at `N`, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `N` for
every entry with a plus part, and the right-hand side with the weight `x ^ (Re N - 1)` is dominated,
at almost every `x ∈ (0, 1]`, by an integrable bound locally uniformly in the scale within `T`. Then
the vector of the transforms at `N` solves on `T` the linear system with matrix
`flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)` at `N`. The coupling need not exist outside `T`, as
below a Landau pole. At small `z` the regular parts of `P_gq` and `P_gg` behave as `2 C_F / z` and
`2 C_A / z`, so for `Re N ≤ 1` the first transform diverges if `C_F ≠ 0` and the second if
`C_A ≠ 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_loKernelMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {N : ℂ}
    (hN : 1 < N.re)
    (hint : ∀ j, ∀ τ ∈ T, Convolution.MellinDisConvergent (fun x => f j x (Real.exp τ)) N)
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) N) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        x ^ (N.re - 1) * |dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (gammaQQ c N) (gammaQG c N) (gammaGQ c N) (gammaGG c N))
      (fun τ => αs (Real.exp τ)) T
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) N :=
  hf.isMomentSolutionOn_mellinDis hT hint hbound fun τ hτ =>
    mellinDis_dglapGenerator_loKernelMatrix c hN (fun t => hint t τ hτ)
      (fun s t => (hplus s t).imp_right fun h => h τ hτ)

/-- **The moments of a solution of the leading-order evolution equation on a set of log scales solve
there the leading-order moment-space system.** This is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis_loKernelMatrix` at `N = n + 1` with
`n ≥ 1`: the `n`-th moment vector `momentVector f n` solves on `T` the linear system with matrix
`flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)` at the Mellin index `n + 1`. The index `n = 0` is
excluded because the Mellin transform of the regular part of `P_gq` diverges at the index one if
`C_F ≠ 0`, and that of `P_gg` if `C_A ≠ 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector_loKernelMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hT : ∀ τ ∈ T, ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected) {n : ℕ}
    (hn : 1 ≤ n)
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ T ∩ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolutionOn (flavorBlindMatrix (gammaQQ c (n + 1)) (gammaQG c (n + 1))
      (gammaGQ c (n + 1)) (gammaGG c (n + 1))) (fun τ => αs (Real.exp τ)) T (momentVector f n) := by
  have hN : 1 < ((n : ℂ) + 1).re := by
    simpa using Nat.succ_le_iff.1 hn
  simpa only [momentVector_eq_mellinDis] using
    hf.isMomentSolutionOn_mellinDis_loKernelMatrix hT hN
      (fun j τ hτ => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint j τ hτ)) hplus
      fun i τ hτ => by
        simpa only [Convolution.ae_rpow_natCast_add_one_mul_abs_le_iff] using hbound i τ hτ

/-- **The moments of a solution of the leading-order evolution equation solve the leading-order
moment-space system.** Let `f` solve the generator equation of `loKernelMatrix c` with running
coupling `αs` at all log scales, and let `S` be a moment-space system with log-scale coupling
`τ ↦ αs(e^τ)` whose matrix at the index `n ≥ 1` is `flavorBlindMatrix (γ_qq) (γ_qg) (γ_gq) (γ_gg)`
at the Mellin index `n + 1`. Suppose that at every log scale the moment integrands `x ^ n f_j(x)`
are integrable on `(0, 1]`, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at
`n + 1` for every entry with a plus part, and the moment integrand of the right-hand side is
dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally uniformly in the scale. Then
the `n`-th moment vector `momentVector f n` solves `S` at index `n`. The Mellin transforms of the
regular parts of the four kernels converge at `n + 1` because `n ≥ 1`. The index `n = 0` is excluded
because that of `P_gq` diverges at the index one if `C_F ≠ 0`, and that of `P_gg` if `C_A ≠ 0`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
    {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs univ f) {n : ℕ} (hn : 1 ≤ n)
    {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (gammaQQ c (n + 1)) (gammaQG c (n + 1))
      (gammaGQ c (n + 1)) (gammaGG c (n + 1)))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolution S n (momentVector f n) := by
  rw [isMomentSolution_iff_isMomentSolutionOn, hS, hα]
  exact hf.isMomentSolutionOn_momentVector_loKernelMatrix
    (fun _ _ => exists_ordConnected_inter_ball_of_mem_nhds Filter.univ_mem) hn
    (fun j τ _ => hint j τ) (fun s t => (hplus s t).imp_right fun h τ _ => h τ)
    fun i τ _ => by simpa only [univ_inter] using hbound i τ

end Evolution
end Factorization
end QFT
end EpsilonEridani
