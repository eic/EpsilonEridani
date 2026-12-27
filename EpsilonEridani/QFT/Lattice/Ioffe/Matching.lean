/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HarmonicSum.Basic
public import EpsilonEridani.QFT.Lattice.Ioffe.Evolution
import EpsilonEridani.Mathematics.Analysis.Semigroups.Generator.OrbitDerivativeExtensions
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.LogPower
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.OneSubPow
import EpsilonEridani.Mathematics.Distribution.PlusFunctional.Log

/-!
# One-loop matching in Ioffe time and its consistency with evolution

At a short spacelike separation the reduced Ioffe-time distribution of a hadron is related to the
light-cone Ioffe-time distribution `Q` of its quark density in the `MS-bar` scheme by a
perturbative kernel. For the unpolarised non-singlet density and the temporal Dirac structure the
relation at first order in `a = α_s / (2π)` is

  `Q ν - a C_F ∫₀¹ {l [(1 + w²) / (1 - w)]₊ + [4 log (1 - w) / (1 - w) - 2 (1 - w)]₊} Q (w ν) dw`,

with `l = log (-z² μ² e ^ (2 γ_E + 1) / 4)`, where `z² < 0` is the invariant separation and `μ` the
factorisation scale. This file defines the right-hand side, `oneLoopMatching`. It does not assert
that the reduced distribution of a hadron equals it: that is a separate statement, with corrections
of order `a²` and of order `z² Λ²`.

What is proved here is a constraint on the kernel. The separation is physical and `μ` is not, so the
`μ` dependence of the logarithm has to cancel against the evolution of the density up to the order
`a²` beyond the accuracy of the kernel. The evolution is the leading-order non-singlet semigroup of
`EpsilonEridani.QFT.Factorization.Evolution.Semigroup.NonSinglet`, with the coupling held fixed,
since its running is itself of second order. The cancellation is exact at order `a`, and the
remainder is given in closed form and bounded.

## Main definitions

* `matchingLog s μ2`: the logarithm `l` at `z² = s` and `μ² = μ2`.
* `oneLoopKernel c l`: the coefficient of `a` in the matching kernel, before the plus prescription.
* `oneLoopMatching c a l Q`: the matched distribution `Q + a [oneLoopKernel c l]₊ ⊗ Q`.

## Main results

* `integral_oneLoopKernel_mul_pow_sub_one`, `hasSum_oneLoopMatching`: the moments of the kernel and
  the expansion of the matched distribution in local operators, with the Wilson coefficients
  `1 - a (l γ_qq(n + 1) + C_F (4 S₁,₁(n) + 1 - 2 / ((n + 1) (n + 2))))`.
* `oneLoopMatching_apply_zero`: the matching preserves the value at `ν = 0`, the quark number.
* `oneLoopMatching_const_mul`, `oneLoopMatching_add`, `oneLoopMatching_sub`: the matching is linear
  in the light-cone distribution, additivity holding when the convolutions converge.
* `hasDerivAt_oneLoopMatching`, `hasDerivAt_oneLoopMatching_matchingLog_separation`: the derivative
  of the matched distribution in the logarithm of the separation is `-a` times the Ioffe-time
  distribution of the generator of the evolution applied to the density.
* `hasDerivWithinAt_oneLoopMatching_nonSingletSemigroup`: when the density evolves with the scale,
  the derivative of the matched distribution in `log μ²` has no term of order `a`.
* `norm_oneLoopMatching_matchingLog_sub_le`: matching at two scales gives the same distribution up
  to an explicit multiple of `a²`.

## References

* A. V. Radyushkin, *One-loop evolution of parton pseudo-distribution functions on the lattice*,
  Phys. Rev. D 98 (2018) 014019, arXiv:1801.02427, equation (17).
* T. Izubuchi, X. Ji, L. Jin, I. W. Stewart and Y. Zhao, *Factorization theorem relating Euclidean
  and light-cone parton distributions*, Phys. Rev. D 98 (2018) 056004.
* B. Joó, J. Karpie, K. Orginos, A. Radyushkin, D. Richards and S. Zafeiropoulos, *Parton
  distribution functions from Ioffe time pseudo-distributions*, JHEP 12 (2019) 081,
  arXiv:1908.09771, whose equations (2.20)–(2.22) are the Wilson coefficients of
  `hasSum_oneLoopMatching`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Nat
open Complex (I)

namespace EpsilonEridani.QFT.Lattice.Ioffe

open Factorization.Convolution Factorization.Evolution QCD

/-! ### The logarithm of the separation -/

/-- The logarithm `log (-z² μ² e ^ (2 γ_E + 1) / 4)` of the one-loop matching kernel, at the
spacelike invariant separation `s = z² < 0` and the squared factorisation scale `μ2 = μ² > 0`. -/
def matchingLog (s : Iio (0 : ℝ)) (μ2 : Ioi (0 : ℝ)) : ℝ :=
  Real.log (-s * μ2 * Real.exp (2 * Real.eulerMascheroniConstant + 1) / 4)

/-- Defining equation of `matchingLog`. -/
theorem matchingLog_def (s : Iio (0 : ℝ)) (μ2 : Ioi (0 : ℝ)) :
    matchingLog s μ2 =
      Real.log (-s * μ2 * Real.exp (2 * Real.eulerMascheroniConstant + 1) / 4) :=
  (rfl)

/-- Multiplying the squared scale by `e ^ t` shifts the logarithm by `t`. -/
theorem matchingLog_mul_exp (s : Iio (0 : ℝ)) (μ2 : Ioi (0 : ℝ)) (t : ℝ) :
    matchingLog s ⟨μ2 * Real.exp t, mul_pos μ2.property (Real.exp_pos t)⟩ =
      matchingLog s μ2 + t := by
  have hs : 0 < -(s : ℝ) := neg_pos.2 s.property
  have hμ : 0 < (μ2 : ℝ) := μ2.property
  rw [matchingLog_def, matchingLog_def, ← Real.log_exp t, ← Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_exp]
  congr 1
  ring

/-- Multiplying the separation `z²` by `e ^ t` shifts the logarithm by `t`. -/
theorem matchingLog_separation_mul_exp (s : Iio (0 : ℝ)) (μ2 : Ioi (0 : ℝ)) (t : ℝ) :
    matchingLog ⟨s * Real.exp t, mul_neg_of_neg_of_pos s.property (Real.exp_pos t)⟩ μ2 =
      matchingLog s μ2 + t := by
  rw [← matchingLog_mul_exp s μ2, matchingLog_def, matchingLog_def]
  congr 1
  ring

/-! ### The one-loop kernel -/

variable (c : ColorFactors)

/-- The coefficient of `α_s / (2π)` in the matching kernel of the reduced Ioffe-time distribution
to the unpolarised `MS-bar` density,
`-C_F {l (1 + w²) / (1 - w) + 4 log (1 - w) / (1 - w) - 2 (1 - w)}`, with `l` the logarithm
`matchingLog` of the separation. It acts through its plus distribution, as in `oneLoopMatching`. -/
def oneLoopKernel (l w : ℝ) : ℝ :=
  -(l * (c.cF * ((1 + w ^ 2) / (1 - w))) +
    c.cF * (4 * (Real.log (1 - w) / (1 - w)) - 2 * (1 - w)))

/-- Defining equation of `oneLoopKernel`. -/
theorem oneLoopKernel_def (l w : ℝ) :
    oneLoopKernel c l w = -(l * (c.cF * ((1 + w ^ 2) / (1 - w))) +
      c.cF * (4 * (Real.log (1 - w) / (1 - w)) - 2 * (1 - w))) :=
  (rfl)

/-- The kernel is affine in the logarithm, with slope minus the unregularised splitting kernel
`C_F (1 + w²) / (1 - w)`. -/
theorem oneLoopKernel_log_add (l t w : ℝ) :
    oneLoopKernel c (l + t) w = oneLoopKernel c l w - t * (c.cF * ((1 + w ^ 2) / (1 - w))) := by
  simp only [oneLoopKernel_def]
  ring

/-- The kernel times `1 - w` is integrable, so that its plus distribution acts on Lipschitz
functions. -/
theorem integrableOn_oneLoopKernel_mul_one_sub (l : ℝ) :
    IntegrableOn (fun w => oneLoopKernel c l w * (1 - w)) (Ioc 0 1) := by
  have h2 : IntegrableOn (fun w : ℝ => 2 * (1 - w) * (1 - w)) (Ioc 0 1) :=
    (by fun_prop : Continuous fun w : ℝ => 2 * (1 - w) * (1 - w)).integrableOn_Ioc
  have hlog := integrableOn_log_one_sub_pow_div_one_sub_mul_one_sub 1
  simp only [pow_one] at hlog
  refine ((((integrableOn_pqq_mul_one_sub c).const_mul l).add
    (((hlog.const_mul 4).sub h2).const_mul c.cF)).neg).congr
      (Filter.Eventually.of_forall fun w => ?_)
  simp only [oneLoopKernel_def, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- An explicit bound on the weighted integral that controls the plus distribution of the kernel. -/
theorem integral_abs_oneLoopKernel_mul_one_sub_le (l : ℝ) :
    ∫ w in Ioc (0 : ℝ) 1, |oneLoopKernel c l w| * (1 - w) ≤ |c.cF| * (4 / 3 * |l| + 14 / 3) := by
  have hlog : IntervalIntegrable (fun w : ℝ => -Real.log (1 - w)) volume 0 1 :=
    intervalIntegrable_log_one_sub.neg
  have hp : IntervalIntegrable (fun w : ℝ => |l| * (1 + w ^ 2) + 2 * (1 - w) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun w : ℝ =>
      |l| * (1 + w ^ 2) + 2 * (1 - w) ^ 2).intervalIntegrable _ _
  have hval : ∫ w in (0 : ℝ)..1, |c.cF| * (|l| * (1 + w ^ 2) + 2 * (1 - w) ^ 2 +
      4 * -Real.log (1 - w)) = |c.cF| * (4 / 3 * |l| + 14 / 3) := by
    have h1 : ∫ w in (0 : ℝ)..1, -Real.log (1 - w) = 1 := by
      simp
    have h2 : ∫ w in (0 : ℝ)..1, (|l| * (1 + w ^ 2) + 2 * (1 - w) ^ 2) = 4 / 3 * |l| + 2 / 3 := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun w : ℝ => |l| * (1 + w ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun w : ℝ => 2 * (1 - w) ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (by simp) (by simp),
        intervalIntegral.integral_comp_sub_left (fun w : ℝ => w ^ 2) 1]
      norm_num
      ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hp (hlog.const_mul 4),
      intervalIntegral.integral_const_mul, h1, h2]
    ring
  rw [← hval, intervalIntegral.integral_of_le zero_le_one]
  have hK := (integrableOn_oneLoopKernel_mul_one_sub c l).norm
  refine integral_mono_ae (hK.congr ?_)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((hp.add (hlog.const_mul 4)).const_mul |c.cF|)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hw.2)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with w hw hw1
  have h1w : 0 < 1 - w := sub_pos.2 (lt_of_le_of_ne hw.2 hw1)
  have hl : Real.log (1 - w) ≤ 0 := Real.log_nonpos h1w.le (by linarith [hw.1])
  have hKw : oneLoopKernel c l w * (1 - w) =
      c.cF * (-(l * (1 + w ^ 2)) + 2 * (1 - w) ^ 2 + 4 * -Real.log (1 - w)) := by
    rw [oneLoopKernel_def]
    field_simp
    ring
  have habs : |oneLoopKernel c l w| * (1 - w) = |oneLoopKernel c l w * (1 - w)| := by
    rw [abs_mul, abs_of_pos h1w]
  rw [habs, hKw, abs_mul]
  gcongr
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + w ^ 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 - w) ^ 2),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * -Real.log (1 - w))]

/-- **The moments of the one-loop kernel.** The part multiplying the logarithm is the anomalous
dimension `γ_qq(n + 1)`, and the finite part is `C_F (4 S₁,₁(n) + 1 - 2 / ((n + 1) (n + 2)))`, where
`2 S₁,₁(n) = (∑_{k ≤ n} 1 / k)² + ∑_{k ≤ n} 1 / k²`. -/
theorem integral_oneLoopKernel_mul_pow_sub_one (l : ℝ) (n : ℕ) :
    ∫ w in (0 : ℝ)..1, (oneLoopKernel c l w : ℂ) * ((w : ℂ) ^ n - 1) =
      -(l * gammaQQ c (n + 1) +
        c.cF * (4 * harmonicSum [1, 1] n + 1 - 2 / ((n + 1) * (n + 2)))) := by
  have hP := intervalIntegrable_mul_pow_sub_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_pqq_mul_one_sub c)) n
  have hL := intervalIntegrable_mul_pow_sub_one
    (intervalIntegrable_log_one_sub_pow_div_one_sub_mul_one_sub 1) n
  simp only [pow_one] at hL
  have hR : IntervalIntegrable (fun w : ℝ => (1 - w) * (w ^ n - 1)) volume 0 1 :=
    (by fun_prop : Continuous fun w : ℝ => (1 - w) * (w ^ n - 1)).intervalIntegrable _ _
  have hγ : ((∫ w in (0 : ℝ)..1, c.cF * ((1 + w ^ 2) / (1 - w)) * (w ^ n - 1) : ℝ) : ℂ) =
      gammaQQ c (n + 1) := by
    rw [← integral_pqq_mul_pow_sub_one, ← intervalIntegral.integral_ofReal]
    simp
  have hlog : ∫ w in (0 : ℝ)..1, Real.log (1 - w) / (1 - w) * (w ^ n - 1) =
      harmonicSum [1, 1] n := by
    have h := plusLogOneMinus_pow_eq_harmonicSum 1 n
    rw [plusLogOneMinus_def, plusFunctional_def] at h
    simpa using h
  have hreal : ∫ w in (0 : ℝ)..1, oneLoopKernel c l w * (w ^ n - 1) =
      -(l * ∫ w in (0 : ℝ)..1, c.cF * ((1 + w ^ 2) / (1 - w)) * (w ^ n - 1)) -
        c.cF * (4 * harmonicSum [1, 1] n + 1 - 2 / ((n + 1) * (n + 2))) := by
    have h (w : ℝ) : oneLoopKernel c l w * (w ^ n - 1) =
        -l * (c.cF * ((1 + w ^ 2) / (1 - w)) * (w ^ n - 1)) +
          (-(4 * c.cF) * (Real.log (1 - w) / (1 - w) * (w ^ n - 1)) +
            2 * c.cF * ((1 - w) * (w ^ n - 1))) := by
      rw [oneLoopKernel_def]
      ring
    simp only [h]
    rw [intervalIntegral.integral_add (hP.const_mul _) ((hL.const_mul _).add (hR.const_mul _)),
      intervalIntegral.integral_add (hL.const_mul _) (hR.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hlog, integral_one_sub_mul_pow_sub_one]
    ring
  rw [← hγ]
  have hcast := congrArg (Complex.ofReal) hreal
  rw [← intervalIntegral.integral_ofReal] at hcast
  push_cast at hcast ⊢
  rw [hcast]
  ring

/-! ### The matched Ioffe-time distribution -/

/-- The one-loop matching of a light-cone Ioffe-time distribution `Q` to the reduced distribution at
a spacelike separation, `Q + a [oneLoopKernel c l]₊ ⊗ Q`, where `a = α_s / (2π)` and `l` is the
logarithm `matchingLog` of the separation. This is the perturbative side of the matching relation
through first order in `a`. -/
def oneLoopMatching (a l : ℝ) (Q : ℝ → ℂ) (ν : ℝ) : ℂ :=
  Q ν + a * ioffePlusConvolve (oneLoopKernel c l) Q ν

/-- Defining equation of `oneLoopMatching`. -/
theorem oneLoopMatching_def (a l : ℝ) (Q : ℝ → ℂ) (ν : ℝ) :
    oneLoopMatching c a l Q ν = Q ν + a * ioffePlusConvolve (oneLoopKernel c l) Q ν :=
  (rfl)

/-- The matching preserves the value at zero Ioffe time, which for a quark density is the quark
number (`lightConeIoffeTimeDistributionL_zero_apply`): the matching kernel integrates to one. -/
@[simp]
theorem oneLoopMatching_apply_zero (a l : ℝ) (Q : ℝ → ℂ) : oneLoopMatching c a l Q 0 = Q 0 := by
  simp [oneLoopMatching_def]

/-- Scaling the light-cone distribution scales the matched one, for instance on dividing by the
value at zero Ioffe time. -/
@[simp]
theorem oneLoopMatching_const_mul (a l : ℝ) (z : ℂ) (Q : ℝ → ℂ) (ν : ℝ) :
    oneLoopMatching c a l (fun ν => z * Q ν) ν = z * oneLoopMatching c a l Q ν := by
  simp only [oneLoopMatching_def, ioffePlusConvolve_const_mul_right]
  ring

section Linearity

variable {Q R : ℝ → ℂ} {l ν : ℝ}

/-- The matching is additive in the light-cone distribution when both convolutions with the kernel
converge. For Lipschitz functions they do, by
`intervalIntegrable_ioffePlusConvolve_integrand_of_lipschitzWith`. -/
theorem oneLoopMatching_add (a : ℝ)
    (hQ : IntervalIntegrable (fun w => (oneLoopKernel c l w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (hR : IntervalIntegrable (fun w => (oneLoopKernel c l w : ℂ) * (R (w * ν) - R ν)) volume 0 1) :
    oneLoopMatching c a l (fun ν => Q ν + R ν) ν =
      oneLoopMatching c a l Q ν + oneLoopMatching c a l R ν := by
  simp only [oneLoopMatching_def, ioffePlusConvolve_add_right hQ hR]
  ring

/-- The matching of a difference of light-cone distributions is the difference of the matched
ones, when both convolutions with the kernel converge. -/
theorem oneLoopMatching_sub (a : ℝ)
    (hQ : IntervalIntegrable (fun w => (oneLoopKernel c l w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (hR : IntervalIntegrable (fun w => (oneLoopKernel c l w : ℂ) * (R (w * ν) - R ν)) volume 0 1) :
    oneLoopMatching c a l (fun ν => Q ν - R ν) ν =
      oneLoopMatching c a l Q ν - oneLoopMatching c a l R ν := by
  simp only [oneLoopMatching_def, ioffePlusConvolve_sub_right hQ hR]
  ring

end Linearity

/-- **The Wilson coefficients.** The matched distribution of a density is the sum of its expansion
in local operators, in which the moment `M[f](n + 1)` is multiplied by one plus `a` times the `n`-th
moment of the kernel. -/
theorem hasSum_oneLoopMatching (a l ν : ℝ) (f : DensitySpace 1) :
    HasSum (fun n : ℕ => (ν * I) ^ n / n ! *
      ((1 - a * (l * gammaQQ c (n + 1) +
        c.cF * (4 * harmonicSum [1, 1] n + 1 - 2 / ((n + 1) * (n + 2))))) *
          mellinDisL (N := n + 1) (by simp) f))
      (oneLoopMatching c a l (fun ν => lightConeIoffeTimeDistributionL ν f) ν) := by
  have h := (hasSum_lightConeIoffeTimeDistributionL ν f).add
    ((hasSum_ioffePlusConvolveL (integrableOn_oneLoopKernel_mul_one_sub c l) ν f).mul_left (a : ℂ))
  rw [ioffePlusConvolveL_apply] at h
  rw [oneLoopMatching_def]
  refine h.congr_fun fun n => ?_
  rw [integral_oneLoopKernel_mul_pow_sub_one]
  ring

/-- The matched distribution is affine in the logarithm, with slope `-a` times the convolution of
`Q` with the splitting kernel, when the convolutions of `Q` with the two kernels converge. -/
theorem oneLoopMatching_log_add {Q : ℝ → ℂ} {l ν : ℝ}
    (hK : IntervalIntegrable (fun w => (oneLoopKernel c l w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (hP : IntervalIntegrable
      (fun w => ((c.cF * ((1 + w ^ 2) / (1 - w)) : ℝ) : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (a t : ℝ) :
    oneLoopMatching c a (l + t) Q ν = oneLoopMatching c a l Q ν -
      a * t * ioffePlusConvolve (fun w => c.cF * ((1 + w ^ 2) / (1 - w))) Q ν := by
  rw [oneLoopMatching_def, oneLoopMatching_def, funext (oneLoopKernel_log_add c l t),
    ioffePlusConvolve_sub_left hK
      (by simpa only [Complex.ofReal_mul, mul_assoc] using hP.const_mul (t : ℂ)),
    ioffePlusConvolve_const_mul_left]
  ring

/-- The matched distribution of a Lipschitz function `Q` is affine in the logarithm, with slope `-a`
times the convolution of `Q` with the splitting kernel. -/
theorem oneLoopMatching_log_add_of_lipschitzWith {Q : ℝ → ℂ} {L : ℝ≥0} (hQ : LipschitzWith L Q)
    (a l t ν : ℝ) :
    oneLoopMatching c a (l + t) Q ν = oneLoopMatching c a l Q ν -
      a * t * ioffePlusConvolve (fun w => c.cF * ((1 + w ^ 2) / (1 - w))) Q ν :=
  oneLoopMatching_log_add c
    (intervalIntegrable_ioffePlusConvolve_integrand_of_lipschitzWith
      (integrableOn_oneLoopKernel_mul_one_sub c l) hQ ν)
    (intervalIntegrable_ioffePlusConvolve_integrand_of_lipschitzWith
      (integrableOn_pqq_mul_one_sub c) hQ ν) a t

/-! ### Consistency with the evolution of the density -/

variable (hc : 0 ≤ c.cF) {f h : DensitySpace 1}

/-- **The separation dependence of the matching is the evolution of the density.** At a fixed
density `f` in the domain of the generator, the derivative of the matched distribution in the
logarithm of the separation is `-a` times the Ioffe-time distribution of `h = P_qq ⊗ f`. -/
theorem hasDerivAt_oneLoopMatching
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) (a l ν : ℝ) :
    HasDerivAt (fun l => oneLoopMatching c a l (fun ν => lightConeIoffeTimeDistributionL ν f) ν)
      (-(a * lightConeIoffeTimeDistributionL ν h)) l := by
  have hl (l' : ℝ) : oneLoopMatching c a l' (fun ν => lightConeIoffeTimeDistributionL ν f) ν =
      oneLoopMatching c a 0 (fun ν => lightConeIoffeTimeDistributionL ν f) ν -
        l' * (a * lightConeIoffeTimeDistributionL ν h) := by
    rw [lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_nonSingletSemigroup c hc hfh,
      ← zero_add l',
      oneLoopMatching_log_add_of_lipschitzWith c
        (lipschitzWith_lightConeIoffeTimeDistributionL_apply f), zero_add]
    ring
  rw [funext hl]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := l)).mul_const
    (a * lightConeIoffeTimeDistributionL ν h)).const_sub
      (oneLoopMatching c a 0 (fun ν => lightConeIoffeTimeDistributionL ν f) ν)

/-- The dependence on `z²` itself: the derivative of the matched distribution in `log (-z²)`, at the
separation `z² = s e ^ t` and a fixed scale `μ²`, is `-a` times the Ioffe-time distribution of
`h = P_qq ⊗ f`. -/
theorem hasDerivAt_oneLoopMatching_matchingLog_separation
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) (a ν : ℝ)
    (s : Iio (0 : ℝ)) (μ2 : Ioi (0 : ℝ)) (t : ℝ) :
    HasDerivAt (fun t => oneLoopMatching c a
        (matchingLog ⟨s * Real.exp t, mul_neg_of_neg_of_pos s.property (Real.exp_pos t)⟩ μ2)
        (fun ν => lightConeIoffeTimeDistributionL ν f) ν)
      (-(a * lightConeIoffeTimeDistributionL ν h)) t := by
  simp only [matchingLog_separation_mul_exp s μ2]
  exact (hasDerivAt_oneLoopMatching c hc hfh a _ ν).comp_const_add (matchingLog s μ2) t

/-- **Consistency of the matching with evolution.** Raise the scale `μ²` by the factor `e ^ t` at a
fixed separation and coupling: the logarithm becomes `l + t`, and the density evolves by the time
`a t`. The derivative in `t` of the matched distribution has no term of first order in `a`. What
remains is `a²` times the convolution of the one-loop kernel with the Ioffe-time distribution of
the evolved `h = P_qq ⊗ f`, which is of the order neglected in the kernel. -/
theorem hasDerivWithinAt_oneLoopMatching_nonSingletSemigroup
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) {a : ℝ} (ha : 0 ≤ a)
    (l ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun t => oneLoopMatching c a (l + t)
        (fun ν => lightConeIoffeTimeDistributionL ν
          ((nonSingletSemigroup c hc le_rfl).realOperator (a * t) f)) ν)
      (a ^ 2 * ioffePlusConvolve (oneLoopKernel c (l + t))
        (fun ν => lightConeIoffeTimeDistributionL ν
          ((nonSingletSemigroup c hc le_rfl).realOperator (a * t) h)) ν)
      (Ici 0) t := by
  set S := (nonSingletSemigroup c hc le_rfl).toStronglyContinuousSemigroup with hS
  have hK := integrableOn_oneLoopKernel_mul_one_sub c l
  have hP := integrableOn_pqq_mul_one_sub c
  have hu : HasDerivWithinAt (fun t => S.realOperator (a * t) f) (a • S.realOperator (a * t) h)
      (Ici 0) t :=
    HasDerivWithinAt.scomp (h := fun t => a * t) t
      (S.hasDerivWithinAt_realOperator_of_mem_graph_generator hfh (mul_nonneg ha ht))
      (by simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul a)
      (fun _ hx => mul_nonneg ha hx)
  have hgen := lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_nonSingletSemigroup c hc
    (S.realOperator_mem_graph_generator hfh (a * t)) ν
  have hd (Λ : DensitySpace 1 →L[ℝ] ℂ) := Λ.hasFDerivAt.comp_hasDerivWithinAt t hu
  have ht' : HasDerivWithinAt (fun t : ℝ => (t : ℂ)) 1 (Ici 0) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).hasDerivWithinAt
  have hmain := (hd (lightConeIoffeTimeDistributionL ν)).add (((hd (ioffePlusConvolveL hK ν)).sub
    (ht'.mul (hd (ioffePlusConvolveL hP ν)))).const_mul (a : ℂ))
  convert hmain using 1
  · funext t
    rw [oneLoopMatching_log_add_of_lipschitzWith c
        (lipschitzWith_lightConeIoffeTimeDistributionL_apply _),
      oneLoopMatching_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
      ioffePlusConvolveL_apply]
    ring
  · have hadd := oneLoopMatching_log_add_of_lipschitzWith c
      (lipschitzWith_lightConeIoffeTimeDistributionL_apply (S.realOperator (a * t) h)) 1 l t ν
    simp only [oneLoopMatching_def, Complex.ofReal_one, one_mul] at hadd
    simp only [Function.comp_apply, ioffePlusConvolveL_apply, map_smul, Complex.real_smul, ← hgen]
    linear_combination (a : ℂ) ^ 2 * hadd

/-- The matched distribution changes by at most an explicit multiple of `a²` when the logarithm is
shifted by `t` and the density is evolved by the time `a t`. -/
theorem norm_oneLoopMatching_nonSingletSemigroup_sub_le
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) {a : ℝ} (ha : 0 ≤ a)
    (l ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖oneLoopMatching c a (l + t)
        (fun ν => lightConeIoffeTimeDistributionL ν
          ((nonSingletSemigroup c hc le_rfl).realOperator (a * t) f)) ν -
      oneLoopMatching c a l (fun ν => lightConeIoffeTimeDistributionL ν f) ν‖ ≤
        a ^ 2 * (c.cF * (4 / 3 * (|l| + t) + 14 / 3)) * |ν| * ‖h‖ * t := by
  set S := nonSingletSemigroup c hc le_rfl
  have hbound (t' : ℝ) (ht' : t' ∈ Ico 0 t) :
      ‖(a : ℂ) ^ 2 * ioffePlusConvolve (oneLoopKernel c (l + t'))
        (fun ν => lightConeIoffeTimeDistributionL ν (S.realOperator (a * t') h)) ν‖ ≤
          a ^ 2 * (c.cF * (4 / 3 * (|l| + t) + 14 / 3)) * |ν| * ‖h‖ := by
    have hS : ‖S.realOperator (a * t') h‖ ≤ ‖h‖ := by
      simpa using (S.realOperator (a * t')).le_of_opNorm_le (S.contracting_real (a * t')) h
    have hl : |l + t'| ≤ |l| + t :=
      (abs_add_le l t').trans (by rw [abs_of_nonneg ht'.1]; linarith [ht'.2])
    have hK := integrableOn_oneLoopKernel_mul_one_sub c (l + t')
    have hI := integral_abs_oneLoopKernel_mul_one_sub_le c (l + t')
    rw [abs_of_nonneg hc] at hI
    rw [← ioffePlusConvolveL_apply hK, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha]
    calc a ^ 2 * ‖ioffePlusConvolveL hK ν (S.realOperator (a * t') h)‖
        ≤ a ^ 2 * (|ν| * (c.cF * (4 / 3 * (|l| + t) + 14 / 3)) * ‖h‖) := by
          gcongr
          refine ((ioffePlusConvolveL hK ν).le_of_opNorm_le
            (norm_ioffePlusConvolveL_le hK ν) _).trans ?_
          gcongr
          exact hI.trans (by gcongr)
      _ = _ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t' ht' => (hasDerivWithinAt_oneLoopMatching_nonSingletSemigroup c hc hfh ha l ν
      ht'.1).mono Icc_subset_Ici_self) hbound t (right_mem_Icc.2 ht)
  simpa using hmv

/-- **The matched distribution is independent of the factorisation scale up to second order in the
coupling.** Matching at the scale `μ2₀` with the density `f`, and at a higher scale `μ2` with the
density evolved from `μ2₀` to `μ2` at fixed coupling, gives results at the same separation `z² = s`
which differ by at most `a²` times an explicit factor. The factor is proportional to `|ν|` and to
the norm of `h = P_qq ⊗ f`, and is quadratic in the logarithms: it is `L = log (μ2 / μ2₀)` times an
affine function of `|matchingLog s μ2₀| + L`. -/
theorem norm_oneLoopMatching_matchingLog_sub_le
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) {a : ℝ} (ha : 0 ≤ a)
    (s : Iio (0 : ℝ)) (ν : ℝ) {μ2₀ μ2 : Ioi (0 : ℝ)} (hμ : μ2₀ ≤ μ2) :
    ‖oneLoopMatching c a (matchingLog s μ2) (fun ν => lightConeIoffeTimeDistributionL ν
          ((nonSingletSemigroup c hc le_rfl).realOperator (a * Real.log ((μ2 : ℝ) / μ2₀)) f)) ν -
      oneLoopMatching c a (matchingLog s μ2₀) (fun ν => lightConeIoffeTimeDistributionL ν f) ν‖ ≤
        a ^ 2 * (c.cF * (4 / 3 * (|matchingLog s μ2₀| + Real.log ((μ2 : ℝ) / μ2₀)) + 14 / 3)) *
          |ν| * ‖h‖ * Real.log ((μ2 : ℝ) / μ2₀) := by
  have hμ₀ : 0 < (μ2₀ : ℝ) := μ2₀.property
  have hlog : matchingLog s μ2 = matchingLog s μ2₀ + Real.log ((μ2 : ℝ) / μ2₀) := by
    have hexp : (μ2 : ℝ) = μ2₀ * Real.exp (Real.log ((μ2 : ℝ) / μ2₀)) := by
      rw [Real.exp_log (div_pos μ2.property hμ₀), mul_div_cancel₀ _ hμ₀.ne']
    rw [← matchingLog_mul_exp]
    exact congrArg (matchingLog s) (Subtype.ext hexp)
  rw [hlog]
  exact norm_oneLoopMatching_nonSingletSemigroup_sub_le c hc hfh ha _ ν
    (Real.log_nonneg ((one_le_div hμ₀).2 hμ))

end EpsilonEridani.QFT.Lattice.Ioffe
