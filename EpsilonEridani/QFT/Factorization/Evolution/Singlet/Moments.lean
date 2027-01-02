/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Equation
public import EpsilonEridani.QFT.Factorization.Evolution.Singlet.Solution
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The singlet and gluon moments of a solution of the leading-order evolution equation

Let the densities `f_s(x, Q²)` of the quarks, antiquarks and the gluon solve the leading-order
evolution equation in the momentum fraction `x`, the generator equation of `loKernelMatrix c`, and
let `n_f` be the number of quark flavours. For `n ≥ 1` this file proves that the `n`-th moments of
the quark singlet `Σ = ∑_i (q_i + qbar_i)` and of the gluon density form a closed two-component
system,

  `∂_τ (Σ_n, g_n) = (αs(e^τ) / 2π) γ^S(n + 1) (Σ_n, g_n)`,  `τ = log Q²`,

with the singlet matrix `γ^S` (`gammaS`), and hence that they evolve by the matrix exponential of
`Evolution/Singlet/Solution.lean`. The moment index `n` counts powers of `x`, so that the matrix is
evaluated at the Mellin index `N = n + 1`. The index `n = 0` is excluded because the Mellin
transforms of the regular parts of `P_gq` and `P_gg` diverge at `N = 1`.

The first statement is local in the scale. The solution and its asymptotic form hold on an open
interval of log scales on which the coupling is continuous. This covers the half-line above the
Landau pole of a one-loop coupling. Only the statement about `DglapMomentSystem`, which has a
coupling continuous at all log scales, assumes the equation on the whole line.

## Main statements

* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_singletGluon_momentVector`: the derivative of the
  pair `(Σ_n, g_n)` at a log scale of which the domain of the equation is a neighbourhood.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_singletGluon_momentVector`: the pair solves
  every two-component moment-space system with the same coupling and with matrix `γ^S(n + 1)` at the
  index `n`.
* `IsDGLAPGeneratorLogScaleEquation.singletGluon_momentVector_eq_exp_mulVec`:
  `(Σ_n, g_n)(τ) = exp (t γ^S(n + 1)) (Σ_n, g_n)(τ₀)`, with `t = ∫_{τ₀}^{τ} αs(e^s) / 2π ds`, for
  `τ₀` and `τ` in an open interval of log scales.
* `IsDGLAPGeneratorLogScaleEquation.tendsto_singletGluon_momentVector_one`: if `t → ∞` as `τ → ∞`,
  the momentum fractions of the quarks and of the gluon tend to the total momentum at `τ₀` times
  the asymptotic partition `(1 - f_g, f_g)`, with `f_g` the `asymptoticGluonFraction`.

## References

* W. Furmanski and R. Petronzio, *Lepton-hadron processes beyond leading order in quantum
  chromodynamics*, Z. Phys. C 11 (1982) 293, for the moment-space singlet solution.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Filter Matrix QCD Particles.Parton Particles.Parton.Species

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor] {c : ColorFactors}
  {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ} {n : ℕ}

/-- **The singlet and gluon moments evolve by the singlet matrix.** Let `f` solve the generator
equation of `loKernelMatrix c` on a neighbourhood `T` of the log scale `τ`, let `n_f` be the number
of quark flavours, and let `n ≥ 1`. Suppose that the moment integrands `x ^ n f_j(x, e^s)` are
almost everywhere strongly measurable on `(0, 1]` at every scale `s` near `τ` and integrable at `τ`,
that the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t` at `n + 1` is absolutely integrable at `τ` for
every entry with a plus part, and that the moment integrand of the right-hand side is dominated, at
almost every `x ∈ (0, 1]`, by an integrable bound uniformly near `τ`. Then the pair of the `n`-th
quark singlet and gluon moments has at `τ` the derivative `αs(e^τ) / 2π` times `γ^S(n + 1)` applied
to itself. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_singletGluon_momentVector {T : Set ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) (hn : 1 ≤ n) {τ : ℝ} (hT : T ∈ nhds τ)
    (hmeas : ∀ j, ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun x => x ^ n * f j x (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : ∀ j, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    HasDerivAt (fun s => singletGluon (momentVector f n s))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) •
        (gammaS c (n + 1) *ᵥ singletGluon (momentVector f n τ))) τ := by
  have hN : 1 < ((n : ℂ) + 1).re := by
    simpa using Nat.succ_le_iff.1 hn
  have h := hf.hasDerivAt_momentVector hT hmeas hint hbound
    (funext fun s => mellinDis_dglapGenerator_loKernelMatrix c s (by linarith) (fun _ => hN)
      (fun t => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t)) (hplus s))
  rw [← singletGluon_flavorBlindMatrix_mulVec_eq_gammaS_mulVec c hnf, ← map_smul]
  exact ((LinearMap.toContinuousLinearMap (singletGluon (R := ℂ))).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt τ h

/-- **The singlet and gluon moments solve the two-component moment-space system.** Let `f` solve the
generator equation of `loKernelMatrix c` at all log scales, let `n_f` be the number of quark
flavours, and let `S` be a two-component moment-space system with log-scale coupling `τ ↦ αs(e^τ)`
whose matrix at the index `n ≥ 1` is `γ^S(n + 1)`. Under the integrability and domination hypotheses
of `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loKernelMatrix`, the pair of the
`n`-th quark singlet and gluon moments solves `S` at index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_singletGluon_momentVector
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs univ f)
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) (hn : 1 ≤ n) {S : DglapMomentSystem (Fin 2)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ)) (hS : S.gamma n = gammaS c (n + 1))
    (hint : ∀ j τ, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x) :
    IsMomentSolution S n fun τ => singletGluon (momentVector f n τ) := by
  refine isMomentSolution_iff.2 fun i τ => ?_
  rw [momentRhs_eq_smul_mulVec, hα, hS]
  exact hasDerivAt_pi.1 (hf.hasDerivAt_singletGluon_momentVector hnf hn univ_mem
    (fun j => .of_forall fun s => (hint j s).aestronglyMeasurable) (fun j => hint j τ)
    (fun s t => (hplus s t).imp_right fun h => h τ) (fun j => hbound j τ)) i

/-- **The singlet solution for densities.** Let `f` solve the generator equation of
`loKernelMatrix c` on an open interval `T` of log scales, stated as an open preconnected set, on
which the coupling is continuous, and let `n_f` be the number of quark flavours. Suppose that at
every log scale in `T` the moment integrands `x ^ n f_j(x)` are integrable on `(0, 1]`, the Mellin
integrand of `[1 / (1 - z)]₊ ⊗ f_t` converges absolutely at `n + 1` for every entry with a plus
part, and the moment integrand of the right-hand side is dominated, at almost every `x ∈ (0, 1]`, by
an integrable bound locally uniformly in the scale. Then for `τ₀, τ ∈ T` the pair of the `n`-th
quark singlet and gluon moments, `n ≥ 1`, at `τ` is `exp (t γ^S(n + 1))` applied to the pair at
`τ₀`, with `t = ∫_{τ₀}^{τ} αs(e^s) / 2π ds` the integrated coupling. The exponential is computed in
closed form by `exp_smul_gammaS` and `exp_smul_gammaS_of_discr_eq_zero`. -/
theorem IsDGLAPGeneratorLogScaleEquation.singletGluon_momentVector_eq_exp_mulVec {T : Set ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) (hn : 1 ≤ n) (hTo : IsOpen T)
    (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x ^ n * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T) :
    singletGluon (momentVector f n τ) =
      NormedSpace.exp ((integratedCouplingLogScale (fun s => αs (Real.exp s)) τ₀ τ : ℂ) •
        gammaS c (n + 1)) *ᵥ singletGluon (momentVector f n τ₀) := by
  rw [← momentFlow_def]
  exact IsMomentSolutionOn.eq_momentFlow_mulVec (F := fun s => singletGluon (momentVector f n s))
    (isMomentSolutionOn_iff.2 fun s hs => (hf.hasDerivAt_singletGluon_momentVector hnf hn
      (hTo.mem_nhds hs)
      (fun j => (hTo.eventually_mem hs).mono fun r hr => (hint j r hr).aestronglyMeasurable)
      (fun j => hint j s hs) (fun i j => (hplus i j).imp_right fun h => h s hs)
      fun i => hbound i s hs).hasDerivWithinAt) hTc.ordConnected hα hτ₀ hτ

/-- **The asymptotic momentum partition of a solution.** Let `f` solve the generator equation of
`loKernelMatrix c` on an open interval `T` of log scales that contains `[τ₀, ∞)` and on which the
coupling is continuous, let `n_f` be the number of quark flavours and `2 C_F + n_f T_F > 0`. Under
the hypotheses of `IsDGLAPGeneratorLogScaleEquation.singletGluon_momentVector_eq_exp_mulVec` at
`n = 1`, if the integrated coupling `∫_{τ₀}^{τ} αs(e^s) / 2π ds` tends to infinity with `τ`, the
momentum fractions carried by the quarks and antiquarks and by the gluon tend to the total momentum
at `τ₀` times `(1 - f_g, f_g)`, where `f_g` is the `asymptoticGluonFraction`. -/
theorem IsDGLAPGeneratorLogScaleEquation.tendsto_singletGluon_momentVector_one {T : Set ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) (hc : 0 < 2 * c.cF + c.nF * c.tF) (hTo : IsOpen T)
    (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hint : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨
      ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
        (fun z => (1 - z)⁻¹) (fun x => f t x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |x * dglapGeneratorRhsLogScale (loKernelMatrix c) αs f i x s| ≤ bound x)
    {τ₀ : ℝ} (hτ₀ : Ici τ₀ ⊆ T)
    (ht : Tendsto (integratedCouplingLogScale (fun s => αs (Real.exp s)) τ₀) atTop atTop) :
    Tendsto (fun τ => singletGluon (momentVector f 1 τ)) atTop
      (nhds ((singletGluon (momentVector f 1 τ₀) 0 + singletGluon (momentVector f 1 τ₀) 1) •
        ![1 - (asymptoticGluonFraction c : ℂ), asymptoticGluonFraction c])) := by
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  refine ((tendsto_exp_smul_gammaS_two_mulVec c hc _).comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop τ₀] with τ hτ
  rw [hf.singletGluon_momentVector_eq_exp_mulVec hnf le_rfl hTo hTc hα
    (by simpa only [pow_one] using hint) (by rwa [h2]) (by simpa only [pow_one] using hbound)
    (hτ₀ self_mem_Ici) (hτ₀ hτ), h2, Function.comp_apply]

end Evolution
end Factorization
end QFT
end EpsilonEridani
