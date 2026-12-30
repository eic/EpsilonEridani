/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.NumberSumRule
public import EpsilonEridani.QFT.Factorization.Evolution.ValenceNumber

/-!
# Scale independence of nuclear sum rules

The nuclear momentum and number sum rules hold at every scale of the evolution once they hold at
one. The file proves this from two hypotheses on the evolution. As in `NuclearPdf.MomentumSumRule`,
the momentum constraint is that the flavour-summed per-nucleon momentum integral
`∑_i ∫_0^A x f_i^A(x, Q²) dx` equals one. The target counts of the number sum rules may be those of
any nucleus, including the up and down counts and zero net valence for all other flavours.

* **From the moment-space system.** Under momentum-conserving and flavour-wise valence-conserving
  moment-space evolution, `NuclearPdf.MomentumSumRule.of_isMomentSolution` and
  `NuclearPdf.NumberSumRule.of_isMomentSolution` give the equivalence. Here the reduction of the
  density evolution to the moment-space system is an input.
* **From the leading-order equation in `x`.** Here the per-nucleus densities solve the generator
  equation of `loKernelMatrix c`, and the conservation laws are consequences of the kernels. The
  momentum moments evolve by the anomalous dimensions at `N = 2`, whose columns sum to zero when
  `n_f` is the number of quark flavours. At `N = 1` the moments of `P_gq` and `P_gg` diverge, so the
  valence numbers do not follow from the full moment system. They follow from the scalar equation of
  `P_qq` solved by each valence density `q_i - qbar_i`, with `γ_qq(1) = 0`.

For the number sum rules, integrability at positive scales is needed for the signed valence
combinations only, including those of zero net valence, and not for the quark and antiquark
densities separately. The momentum sum rule from the equation in `x` needs `x f_j` to be integrable
for every species `j`. The remaining hypotheses in `x` are the convergence of the integrals of the
plus distribution `[1 / (1 - z)]₊` and the domination that justifies differentiating the moments
under the integral sign. They are stated for the per-nucleus densities on `(0, 1]`.

The first route assumes the evolution at every log scale `τ = log Q²` and a coupling continuous
there, as `DglapMomentSystem` does. The second assumes the equation on an open preconnected set `T`
of log scales only, and no continuity of the coupling. It therefore applies on the half-line above
the Landau pole of a one-loop coupling.

## Main statements

* `NuclearPdf.sumRules_iff_forall_pos_of_isMomentSolution`: the equivalence of the sum rules at one
  positive scale and at every positive scale, from the moment-space system.
* `NuclearPdf.MomentumSumRule.of_isDGLAPGeneratorLogScaleEquation`: the leading-order equation in
  `x` preserves the momentum sum rule.
* `NuclearPdf.NumberSumRule.of_isDGLAPGeneratorLogScaleEquation`: it preserves the number sum rule
  of each flavour.
* `NuclearPdf.sumRules_iff_forall_log_mem_of_isDGLAPGeneratorLogScaleEquation`: the equivalence,
  from the leading-order equation in `x`.

## References

* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, §2.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Matrix Nuclei MeasureTheory Set
open QFT.Factorization QFT.Factorization.Evolution

variable {Flavor : Type} {nuc : Nucleus} [Fintype Flavor]

/-- Under momentum-conserving and flavour-wise valence-conserving moment-space evolution, with
integrable valence densities at positive scales, imposing the nuclear momentum and number sum
rules at any one positive scale is equivalent to imposing them at every positive scale. The
prescribed net valence counts `count` are fixed independently of the scale. -/
theorem sumRules_iff_forall_pos_of_isMomentSolution (f : NuclearPdf nuc (Species Flavor))
    (count : Flavor → ℝ) {Sm : DglapMomentSystem (Species Flavor)}
    {Sv : DglapMomentSystem Flavor} {Q0 : ℝ} (hQ0 : 0 < Q0)
    (hm : IsMomentSolution Sm momentumMomentIndex (momentVector f.perNucleus 1))
    (hmcol : ∀ j, ∑ i, Sm.gamma momentumMomentIndex i j = 0)
    (hv : IsMomentSolution Sv valenceMomentIndex (momentVector f.valencePdf.perNucleus 0))
    (hvrow : ∀ i j, Sv.gamma valenceMomentIndex i j = 0)
    (hi : ∀ i Q, 0 < Q →
      IntervalIntegrable (valenceDensity f.perNucleon i Q) volume 0 nuc.massNumber) :
    (f.MomentumSumRule Q0 ∧ ∀ i, f.NumberSumRule i Q0 (count i)) ↔
      ∀ Q, 0 < Q → f.MomentumSumRule Q ∧ ∀ i, f.NumberSumRule i Q (count i) := by
  constructor
  · rintro ⟨hm0, hv0⟩ Q hQ
    exact ⟨hm0.of_isMomentSolution hm hmcol hQ0 hQ,
      fun i => (hv0 i).of_isMomentSolution hv (hvrow i) hQ0 hQ (hi i Q hQ)⟩
  · exact fun h => h Q0 hQ0

/-! ### The leading-order evolution equation in the momentum fraction -/

section LeadingOrder

variable [DecidableEq Flavor] {c : QFT.QCD.ColorFactors} {αs : RunningCoupling}
  {T : Set ℝ} {f : NuclearPdf nuc (Species Flavor)}

/-- **The nuclear momentum sum rule is preserved by leading-order evolution in `x`.** Let the
per-nucleus densities solve the generator equation of `loKernelMatrix c` on an open preconnected set
`T` of log scales, and let `n_f` be the number of quark flavours. Suppose that at every log scale in
`T` the momentum densities are integrable on `(0, 1]`, the Mellin integrands of
`[1 / (1 - z)]₊ ⊗ f_j` converge absolutely at `N = 2`, and the first-moment integrand of the
right-hand side is dominated, at almost every `x ∈ (0, 1]`, by an integrable bound locally uniformly
in the scale. Then the momentum sum rule at one positive scale with logarithm in `T` gives it at
every such scale. The coupling is not assumed to be continuous. -/
theorem MomentumSumRule.of_isDGLAPGeneratorLogScaleEquation {Q1 Q2 : ℝ}
    (h : f.MomentumSumRule Q1) (hnf : (Fintype.card Flavor : ℂ) = c.nF)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f.perNucleus)
    (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f.perNucleus j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ j, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus j x s| ≤ bound x)
    (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hT1 : Real.log Q1 ∈ T) (hT2 : Real.log Q2 ∈ T) :
    f.MomentumSumRule Q2 := by
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  have hconv (j : Species Flavor) {τ : ℝ} (hτ : τ ∈ T) :
      Convolution.MellinDisConvergent (fun x => f.perNucleus j x (Real.exp τ)) 2 :=
    h2 ▸ Convolution.mellinDisConvergent_natCast_add_one_iff.mpr
      (by simpa only [pow_one] using hint j τ hτ)
  -- The derivative of the total momentum is a multiple of the column sums at `N = 2`.
  have hderiv (τ : ℝ) (hτ : τ ∈ T) : HasDerivAt
      (fun σ => ∑ s, ((mellinMoment f.perNucleus 1 s (Real.exp σ) : ℝ) : ℂ)) 0 τ := by
    have hd (s : Species Flavor) : HasDerivAt
        (fun σ => ((mellinMoment f.perNucleus 1 s (Real.exp σ) : ℝ) : ℂ))
        (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * Convolution.mellinDis
          (dglapGenerator (loKernelMatrix c) (fun j w => f.perNucleus j w (Real.exp τ)) s)
          (((1 : ℕ) : ℂ) + 1)) τ := by
      obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound s τ hτ
      exact hf.hasDerivAt_ofReal_mellinMoment (n := 1) (i := s) (hTo.mem_nhds hτ)
        ((hTo.eventually_mem hτ).mono fun σ hσ => by
          simpa only [pow_one] using (hint s σ hσ).aestronglyMeasurable)
        (by simpa only [pow_one] using hint s τ hτ) hε hb (by simpa only [pow_one] using hbd)
    have hgen : (fun s => Convolution.mellinDis
        (dglapGenerator (loKernelMatrix c) (fun j w => f.perNucleus j w (Real.exp τ)) s) 2) =
        Species.flavorBlindMatrix (gammaQQ c 2) (gammaQG c 2) (gammaGQ c 2) (gammaGG c 2) *ᵥ
          fun t => Convolution.mellinDis (fun w => f.perNucleus t w (Real.exp τ)) 2 :=
      mellinDis_dglapGenerator_loKernelMatrix c (by norm_num) (fun t => hconv t hτ)
        fun _ t => Or.inr (hplus t τ hτ)
    refine (HasDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) => hd s).congr_deriv ?_
    rw [← Finset.mul_sum, h2, ← one_dotProduct, hgen, dotProduct_mulVec,
      one_vecMul_flavorBlindMatrix_two_eq_zero c hnf, zero_dotProduct, mul_zero]
  have key := hTo.is_const_of_deriv_eq_zero hTc
    (fun τ hτ => (hderiv τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hderiv τ hτ).deriv) hT1 hT2
  simp only [Real.exp_log hQ1, Real.exp_log hQ2, ← Complex.ofReal_sum, Complex.ofReal_inj] at key
  rw [momentumSumRule_iff_sum_mellinMoment_perNucleus] at h ⊢
  exact key.symm.trans h

/-- **The nuclear number sum rules are preserved by leading-order evolution in `x`.** Let the
per-nucleus densities solve the generator equation of `loKernelMatrix c` on an open preconnected set
`T` of log scales. For a flavour `i`, suppose that at every log scale in `T` the integral of
`[1 / (1 - z)]₊` in the convolution converges at every `0 < x < 1` for the quark and the antiquark
density, the valence density `q_i - qbar_i` is integrable on its support, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ (q_i - qbar_i)` converges absolutely at `N = 1`, and
`(α_s / 2π) P_qq ⊗ (q_i - qbar_i)` is dominated, at almost every `x ∈ (0, 1]`, by an integrable
bound locally uniformly in the scale. Then the number sum rule of the flavour `i` at one positive
scale with logarithm in `T` gives it at every such scale. The quark and the antiquark density need
not be integrable separately, and nothing is required of the gluon density. -/
theorem NumberSumRule.of_isDGLAPGeneratorLogScaleEquation {i : Flavor} {Q1 Q2 count : ℝ}
    (h : f.NumberSumRule i Q1 count)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f.perNucleus)
    (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hplus : ∀ s ∈ Species.flavorPair i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction
        (fun y => f.perNucleus s y (Real.exp τ)) x z - f.perNucleus s x (Real.exp τ))) volume 0 1)
    (hint : ∀ τ ∈ T, IntervalIntegrable (valenceDensity f.perNucleon i (Real.exp τ)) volume
      0 nuc.massNumber)
    (hplusN : ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (valenceDensity f.perNucleus i (Real.exp τ)) 1) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
          (fun _ x Q2 => valenceDensity f.perNucleus i Q2 x) () x s| ≤ bound x)
    (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hT1 : Real.log Q1 ∈ T) (hT2 : Real.log Q2 ∈ T) :
    f.NumberSumRule i Q2 count := by
  have hi (τ : ℝ) (hτ : τ ∈ T) :
      IntervalIntegrable (valenceDensity f.perNucleus i (Real.exp τ)) volume 0 1 :=
    (f.intervalIntegrable_valenceDensity_perNucleus_iff i _).2 (hint τ hτ)
  have hcons := hf.integral_valenceDensity_eq_of_loKernelMatrix hTo hTc hplus
    (fun τ hτ => (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hi τ hτ))
    hplusN hbound hQ1 hQ2 hT1 hT2
  -- The zeroth moment of the per-nucleus valence density is its integral over `(0, 1]`.
  have hmom (Q : ℝ) : mellinMoment f.valencePdf.perNucleus 0 i Q =
      ∫ x in (0 : ℝ)..1, valenceDensity f.perNucleus i Q x := by
    simp only [mellinMoment_eq_intervalIntegral, pow_zero, one_mul, valencePdf_perNucleus_apply]
  rw [numberSumRule_iff_mellinMoment_zero_valencePdf_perNucleus, hmom] at h ⊢
  exact ⟨by simpa only [Real.exp_log hQ2] using hi (Real.log Q2) hT2, hcons.symm.trans h.2⟩

/-- **The nuclear sum rules at one scale and at every scale are equivalent under leading-order
evolution in `x`.** Let the per-nucleus densities solve the generator equation of
`loKernelMatrix c` on an open preconnected set `T` of log scales, with `n_f` the number of quark
flavours. Under the hypotheses of `MomentumSumRule.of_isDGLAPGeneratorLogScaleEquation`, and
of `NumberSumRule.of_isDGLAPGeneratorLogScaleEquation` for every flavour, imposing the momentum and
number sum rules at any one positive scale with logarithm in `T` is equivalent to imposing them at
every such scale. The prescribed net valence counts `count` are fixed independently of the scale. -/
theorem sumRules_iff_forall_log_mem_of_isDGLAPGeneratorLogScaleEquation (count : Flavor → ℝ)
    {Q0 : ℝ} (hQ0 : 0 < Q0) (hT0 : Real.log Q0 ∈ T) (hnf : (Fintype.card Flavor : ℂ) = c.nF)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f.perNucleus)
    (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hmint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f.perNucleus j x (Real.exp τ)) (Ioc 0 1))
    (hmplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f.perNucleus j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hmbound : ∀ j, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f.perNucleus j x s| ≤ bound x)
    (hplus : ∀ i, ∀ s ∈ Species.flavorPair i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction
        (fun y => f.perNucleus s y (Real.exp τ)) x z - f.perNucleus s x (Real.exp τ))) volume 0 1)
    (hvint : ∀ i, ∀ τ ∈ T, IntervalIntegrable (valenceDensity f.perNucleon i (Real.exp τ)) volume
      0 nuc.massNumber)
    (hvplus : ∀ i, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (valenceDensity f.perNucleus i (Real.exp τ)) 1) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hvbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
          (fun _ x Q2 => valenceDensity f.perNucleus i Q2 x) () x s| ≤ bound x) :
    (f.MomentumSumRule Q0 ∧ ∀ i, f.NumberSumRule i Q0 (count i)) ↔
      ∀ Q, 0 < Q → Real.log Q ∈ T → f.MomentumSumRule Q ∧ ∀ i, f.NumberSumRule i Q (count i) :=
  ⟨fun ⟨hm, hv⟩ _ hQ hT =>
    ⟨hm.of_isDGLAPGeneratorLogScaleEquation hnf hf hTo hTc hmint hmplus hmbound hQ0 hQ hT0 hT,
      fun i => (hv i).of_isDGLAPGeneratorLogScaleEquation hf hTo hTc (hplus i) (hvint i) (hvplus i)
        (hvbound i) hQ0 hQ hT0 hT⟩,
    fun h => h Q0 hQ0 hT0⟩

end LeadingOrder

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
