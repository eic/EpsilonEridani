/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Fracture.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Fracture.Source
public import EpsilonEridani.QFT.Factorization.Evolution.Uniqueness
import EpsilonEridani.Mathematics.TailIntegral

/-!
# The evolution of fracture functions and the momentum sum rule

The evolution equation of the fracture functions `M_h^i(x, ζ, Q²)`
(`IsFractureEvolutionLogScaleEquation`) has a source `S` that contains the hadrons from the partons
emitted in the evolution. This file proves that the leading-order source `fractureSource` is what
makes the equation compatible with the momentum sum rule
`∑_h ∫₀^{1-x} ζ M_h^i(x, ζ) dζ = (1 - x) f_i(x)`, by following the momentum defect, the left side
minus the right side. For an arbitrary source `S` the defect satisfies (`hasDerivAt_momentumDefect`)

`∂_τ Δ_i(x) = (α_s / 2π) (∑_j (P_ij ⊗ Δ_j)(x) + ∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ - W_i(x))`,

with `W_i(x)` the momentum of the partons emitted together with `i` (`splittingMomentum`).

* With the source `fractureSource c f D`, and fragmentation functions that satisfy their own
  momentum sum rule, the last two terms cancel. The defect is then a solution of the homogeneous
  evolution equation of the parton densities. On an open interval of log scales with a continuous
  coupling, if the defect is moment-regular, the Mellin integrand of its convolution with
  `[1 / (1 - z)]₊` is integrable, and it vanishes at one scale, then it vanishes at every scale of
  the interval.
* Without the source the last term remains. If the sum rule holds at one scale, for all partons and
  all momentum fractions in `[x, 1)`, and the coupling and `W_i(x)` do not vanish there, then the
  sum rule for `i` at `x` fails at every other nearby scale. For non-negative densities and colour
  factors `W_i(x)` is positive if the density of `i` is positive above `x`, with `C_F > 0` for a
  quark or an antiquark and `C_A > 0` for the gluon.

The sum rule is the one weighted by the momentum of the hadron. The solutions, their regularity and
that of the defect are hypotheses; existence of solutions is not proved here. The parton densities
and the fragmentation functions in the source are at the scale of the fracture functions.

## Main definitions

* `IsFractureEvolutionRegular c αs T S M`: the integrability and domination hypotheses.

## Main results

* `IsFractureEvolutionRegular.integral_mul_dglapGenerator`: the leading-order generator commutes
  with the momentum integral over the hadron.
* `IsFractureEvolutionLogScaleEquation.hasDerivAt_integral_mul`: the evolution of the momentum of
  one hadron species.
* `hasDerivAt_momentumDefect`: the evolution of the momentum defect, for any source.
* `isDGLAPGeneratorLogScaleEquation_momentumDefect`: with the source `fractureSource c f D` the
  momentum defect solves the leading-order evolution equation of the parton densities.
* `momentumDefect_eq_zero_of_eq_zero`: **the evolution preserves the momentum sum rule**, from one
  scale to every scale of an open interval.
* `eventually_momentumDefect_ne_zero_of_source_eq_zero`: **without the source it does not**, for a
  parton with `W_i(x) ≠ 0`. `eventually_momentumDefect_ne_zero_of_source_eq_zero_of_ne_gluon` and
  `eventually_momentumDefect_gluon_ne_zero_of_source_eq_zero` are the cases of a quark or an
  antiquark and of the gluon, with a positive density above `x`.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of target
  fragmentation in hard processes*, Phys. Lett. B323 (1994) 201.
* M. Grazzini, L. Trentadue and G. Veneziano, *Fracture functions from cut vertices*,
  Nucl. Phys. B519 (1998) 394.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Fragmentation
open Particles.Fragmentation.Fracture EpsilonEridani.QFT.Factorization.Convolution

variable {c : ColorFactors} {Hadron Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]
  {αs : RunningCoupling} {T : Set ℝ} {S M : Fracture Hadron (Species Flavor)}
  {f : PDF.Pdf (Species Flavor)}

/-! ### The evolution of the momentum defect -/

/-- The regularity under which the momentum integrals over the hadron of a solution `M` of the
fracture evolution equation with source `S` can be differentiated in the scale and convolved with
the leading-order kernels, on the set `T` of log scales. -/
structure IsFractureEvolutionRegular (c : ColorFactors) (αs : RunningCoupling) (T : Set ℝ)
    (S M : Fracture Hadron (Species Flavor)) : Prop where
  /-- The momentum integrands of the fracture functions are integrable. -/
  integrableOn : ∀ h j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T,
    IntegrableOn (fun ζ => ζ * M h j x ζ (Real.exp τ)) (Ioc 0 (1 - x))
  /-- The integrand of `[1 / (1 - z)]₊` in the convolution with `ζ M_h^j(·, ζ)` is integrable in
  `(ζ, z)`. -/
  integrableOn_plusOneMinus : ∀ h j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntegrableOn
    (fun p : ℝ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction
      (fun y => p.1 * M h j y p.1 (Real.exp τ)) x p.2 - p.1 * M h j x p.1 (Real.exp τ)))
    (Ioc 0 (1 - x) ×ˢ Ioc 0 1)
  /-- The momentum integrand of the right-hand side is dominated by an integrable function, locally
  uniformly in the scale. -/
  dominated : ∀ h i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ,
    IntegrableOn bound (Ioc 0 (1 - x)) ∧ ∀ᵐ ζ ∂volume.restrict (Ioc 0 (1 - x)),
      ∀ s ∈ Metric.ball τ ε,
        |ζ * fractureRhsLogScale (loKernelMatrix c) αs S M h i x ζ s| ≤ bound ζ

private theorem integrable_plus_prod (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T) (h : Hadron) (j : Species Flavor) :
    Integrable (fun p : ℝ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction
      (fun y => p.1 * M h j y p.1 (Real.exp τ)) x p.2 - p.1 * M h j x p.1 (Real.exp τ)))
      ((volume.restrict (Ioc 0 (1 - x))).prod (volume.restrict (Ioc 0 1))) := by
  have := hreg.integrableOn_plusOneMinus h j x hx τ hτ
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at this

private theorem commutesWithIntegral_mul (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T) (h : Hadron) (i j : Species Flavor) :
    CoefficientFunctional.CommutesWithIntegral (loKernelMatrix c i j)
      (volume.restrict (Ioc 0 (1 - x)))
      fun ζ => mellinTestFunction (fun y => ζ * M h j y ζ (Real.exp τ)) x :=
  commutesWithIntegral_loKernelMatrix c i j (g := fun ζ y => ζ * M h j y ζ (Real.exp τ)) hx
    (hreg.integrableOn h j x hx τ hτ) (integrable_plus_prod hreg hx hτ h j)

/-- The generator of the fracture functions at the hadron momentum `ζ`, times `ζ`, as a sum of
convolutions with the densities `ζ M_h^j(·, ζ)`. -/
private theorem mul_dglapGenerator_eq_sum (M : Fracture Hadron (Species Flavor)) (h : Hadron)
    (i : Species Flavor) (x ζ Q2 : ℝ) :
    ζ * dglapGenerator (loKernelMatrix c) (fun j y => M h j y ζ Q2) i x =
      ∑ j, CoefficientFunctional.convolve (loKernelMatrix c i j) (fun y => ζ * M h j y ζ Q2) x := by
  simp only [dglapGenerator_apply, Finset.mul_sum,
    ← CoefficientFunctional.convolve_const_mul_right (loKernelMatrix_apply_smul c i _ _)]

/-- The momentum integrand of the generator term of the fracture evolution equation is integrable
over the momentum fraction of the hadron. -/
theorem IsFractureEvolutionRegular.integrableOn_mul_dglapGenerator
    (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hτ : τ ∈ T) (h : Hadron) (i : Species Flavor) :
    IntegrableOn (fun ζ => ζ * dglapGenerator (loKernelMatrix c)
      (fun j y => M h j y ζ (Real.exp τ)) i x) (Ioc 0 (1 - x)) := by
  simp only [mul_dglapGenerator_eq_sum]
  exact integrable_finsetSum _ fun j _ =>
    (commutesWithIntegral_mul hreg hx hτ h i j).integrable_convolve

/-- **The leading-order generator commutes with the momentum integral over the hadron.** The
momentum integral of the generator term of the fracture evolution equation at `x` is the generator
applied to the momentum integrals `∫₀^{1-x} ζ M_h^j(y, ζ) dζ` as functions of `y`. -/
theorem IsFractureEvolutionRegular.integral_mul_dglapGenerator
    (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hτ : τ ∈ T) (h : Hadron) (i : Species Flavor) :
    ∫ ζ in 0..1 - x, ζ * dglapGenerator (loKernelMatrix c)
        (fun j y => M h j y ζ (Real.exp τ)) i x =
      dglapGenerator (loKernelMatrix c)
        (fun j y => ∫ ζ in 0..1 - x, ζ * M h j y ζ (Real.exp τ)) i x := by
  simp only [mul_dglapGenerator_eq_sum, intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le)]
  rw [integral_finsetSum _ fun j _ =>
    (commutesWithIntegral_mul hreg hx hτ h i j).integrable_convolve, dglapGenerator_apply]
  exact Finset.sum_congr rfl fun j _ =>
    (commutesWithIntegral_mul hreg hx hτ h i j).convolve_integral_right.symm

/-- **The evolution of the momentum of one hadron species.** Let `M` be a regular solution
(`IsFractureEvolutionRegular`) of the leading-order fracture evolution equation with source `S` on
an open set `T` of log scales, with `ζ S_h^i(x, ζ)` integrable over `(0, 1 - x]`. At `0 < x < 1` the
momentum `∫₀^{1-x} ζ M_h^i(x, ζ) dζ` evolves by the generator applied to these momentum integrals,
plus the momentum supplied by the source. -/
theorem IsFractureEvolutionLogScaleEquation.hasDerivAt_integral_mul
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S M) (hTo : IsOpen T)
    (hreg : IsFractureEvolutionRegular c αs T S M) (h : Hadron) (i : Species Flavor) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hS : IntegrableOn (fun ζ => ζ * S h i x ζ (Real.exp τ)) (Ioc 0 (1 - x))) :
    HasDerivAt (fun s => ∫ ζ in 0..1 - x, ζ * M h i x ζ (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (dglapGenerator (loKernelMatrix c)
            (fun j y => ∫ ζ in 0..1 - x, ζ * M h j y ζ (Real.exp τ)) i x +
          ∫ ζ in 0..1 - x, ζ * S h i x ζ (Real.exp τ))) τ := by
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated h i x hx τ hτ
  have hdiff : ∀ᵐ ζ ∂volume.restrict (Ioc 0 (1 - x)), ∀ s ∈ Metric.ball τ ε ∩ T,
      HasDerivAt (fun s => ζ * M h i x ζ (Real.exp s))
        (ζ * fractureRhsLogScale (loKernelMatrix c) αs S M h i x ζ s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 - x))] with ζ hζ hne s hs
    exact (hM.hasDerivAt h i hx.1 hζ.1 (by linarith [lt_of_le_of_ne hζ.2 hne])
      (hTo.mem_nhds hs.2)).const_mul ζ
  have hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun ζ => ζ * M h i x ζ (Real.exp s))
      (volume.restrict (Ioc 0 (1 - x))) :=
    Filter.eventually_of_mem (hTo.mem_nhds hτ) fun s hs =>
      (hreg.integrableOn h i x hx s hs).aestronglyMeasurable
  have hU : Metric.ball τ ε ∩ T ∈ nhds τ :=
    Filter.inter_mem (Metric.ball_mem_nhds τ hε) (hTo.mem_nhds hτ)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hmeas
    (hreg.integrableOn h i x hx τ hτ) (aestronglyMeasurable_of_hasDerivAt hmeas
      (hdiff.mono fun ζ hζ => hζ τ (mem_of_mem_nhds hU)))
    (hbd.mono fun ζ hζ s hs => hζ s hs.1) hb hdiff).2
  rw [← hreg.integral_mul_dglapGenerator hx hτ]
  simp only [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le)]
  rw [← integral_add (hreg.integrableOn_mul_dglapGenerator hx hτ h i) hS, ← integral_const_mul]
  refine key.congr_deriv (integral_congr_ae (.of_forall fun ζ => ?_))
  simp only [fractureRhsLogScale_def]
  ring

variable [Fintype Hadron]

omit [DecidableEq Flavor] [Fintype Flavor] in
/-- For `y ∈ [x, 1]` the momentum integral in the defect at `y` extends over `(0, 1 - x]`. -/
private theorem momentumDefect_eq_of_mem_Icc {Q2 : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) {x y : ℝ}
    (hy : y ∈ Icc x 1) (j : Species Flavor) :
    momentumDefect M f j y Q2 =
      (∑ h, ∫ ζ in 0..1 - x, ζ * M h j y ζ Q2) - (1 - y) * f j y Q2 := by
  rw [momentumDefect_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ => intervalIntegral_eq_of_forall_mem_Ioc_eq_zero
    (sub_nonneg.2 hy.2) (by linarith [hy.1]) fun ζ hζ => ?_
  have hn : ((y, ζ) : ℝ × ℝ) ∉ unitTriangle :=
    fun h => hζ.1.not_ge (by linarith [(mem_unitTriangle.1 h).2.2])
  rw [hsupp h j y ζ hn, mul_zero]

/-- The terms of the momentum defect: the momentum of each hadron species, and the momentum of the
remnant. -/
private noncomputable def defectPart (M : Fracture Hadron (Species Flavor))
    (f : PDF.Pdf (Species Flavor)) (x Q2 : ℝ) (j : Species Flavor) : Option Hadron → ℝ → ℝ
  | none => fun y => (1 - y) * f j y Q2
  | some h => fun y => ∫ ζ in 0..1 - x, ζ * M h j y ζ Q2

omit [DecidableEq Flavor] [Fintype Flavor] [Fintype Hadron] in
private theorem defectPart_none (M : Fracture Hadron (Species Flavor))
    (f : PDF.Pdf (Species Flavor)) (x Q2 : ℝ) (j : Species Flavor) :
    defectPart M f x Q2 j none = fun y => (1 - y) * f j y Q2 := rfl

omit [DecidableEq Flavor] [Fintype Flavor] [Fintype Hadron] in
private theorem defectPart_some (M : Fracture Hadron (Species Flavor))
    (f : PDF.Pdf (Species Flavor)) (x Q2 : ℝ) (j : Species Flavor) (h : Hadron) :
    defectPart M f x Q2 j (some h) = fun y => ∫ ζ in 0..1 - x, ζ * M h j y ζ Q2 := rfl

/-- The signs of the terms of the momentum defect. -/
private def defectWeight : Option Hadron → ℝ
  | none => -1
  | some _ => 1

private theorem defectWeight_dotProduct (F : Option Hadron → ℝ) :
    (defectWeight ⬝ᵥ F) = ∑ h, F (some h) - F none := by
  simp only [dotProduct, Fintype.sum_option, defectWeight, one_mul]
  ring

omit [DecidableEq Flavor] [Fintype Flavor] in
private theorem momentumDefect_eq_dotProduct {Q2 : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) {x y : ℝ}
    (hy : y ∈ Icc x 1) (j : Species Flavor) :
    momentumDefect M f j y Q2 = defectWeight ⬝ᵥ fun r => defectPart M f x Q2 j r y := by
  rw [momentumDefect_eq_of_mem_Icc hsupp hy, defectWeight_dotProduct]
  simp only [defectPart_none, defectPart_some]

omit [Fintype Hadron] in
private theorem intervalIntegrable_plus_defectPart
    (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (j : Species Flavor) (r : Option Hadron) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (defectPart M f x (Real.exp τ) j r) x z -
        defectPart M f x (Real.exp τ) j r x)) volume 0 1 := by
  cases r with
  | none =>
    simp only [defectPart_none]
    exact intervalIntegrable_plusOneMinus_integrand_one_sub_mul hx (hfp j)
  | some h =>
    simp only [defectPart_some, intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le)]
    exact CoefficientFunctional.intervalIntegrable_plusOneMinus_integrand_integral
      (g := fun ζ y => ζ * M h j y ζ (Real.exp τ)) hx (hreg.integrableOn h j x hx τ hτ)
      (integrable_plus_prod hreg hx hτ h j)

/-- The integral of `[1 / (1 - z)]₊` in the convolution with the momentum defect converges at every
`0 < x < 1` at which it converges for each parton density. -/
theorem IsFractureEvolutionRegular.intervalIntegrable_plusOneMinus_momentumDefect
    (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (j : Species Flavor) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => momentumDefect M f j y (Real.exp τ)) x z -
        momentumDefect M f j x (Real.exp τ))) volume 0 1 := by
  have h := IntervalIntegrable.sum Finset.univ fun r (_ : r ∈ Finset.univ) =>
    (intervalIntegrable_plus_defectPart hreg hx hτ hfp j r).const_mul (defectWeight r)
  refine h.congr fun z hz => ?_
  rw [uIoc_of_le zero_le_one] at hz
  have hmTF : mellinTestFunction (fun y => momentumDefect M f j y (Real.exp τ)) x z =
      defectWeight ⬝ᵥ fun r => mellinTestFunction (defectPart M f x (Real.exp τ) j r) x z := by
    rcases le_or_gt x z with hxz | hzx
    · simp only [mellinTestFunction_of_le _ hxz]
      rw [momentumDefect_eq_dotProduct hsupp
        ⟨le_div_self hx.1.le hz.1 hz.2, (div_le_one hz.1).2 hxz⟩]
      simp only [dotProduct, Finset.sum_div, mul_div_assoc]
    · simp [mellinTestFunction_of_lt _ hzx, dotProduct]
  rw [hmTF, momentumDefect_eq_dotProduct hsupp (left_mem_Icc.2 hx.2.le)]
  simp only [Finset.sum_apply, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The leading-order generator of the momentum defect, from those of its terms. -/
private theorem dglapGenerator_momentumDefect (hreg : IsFractureEvolutionRegular c αs T S M)
    {x τ : ℝ} (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (i : Species Flavor) :
    dglapGenerator (loKernelMatrix c) (fun j y => momentumDefect M f j y (Real.exp τ)) i x =
      (∑ h, dglapGenerator (loKernelMatrix c)
        (fun j y => ∫ ζ in 0..1 - x, ζ * M h j y ζ (Real.exp τ)) i x) -
      dglapGenerator (loKernelMatrix c) (fun j y => (1 - y) * f j y (Real.exp τ)) i x := by
  simp only [dglapGenerator_apply]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CoefficientFunctional.convolve_congr_of_eqOn_Icc (dependsOn_loKernelMatrix c i j) hx.1
      fun y hy => momentumDefect_eq_dotProduct hsupp hy j,
    convolve_loKernelMatrix_dotProduct c i j _ _ hx
      (intervalIntegrable_plus_defectPart hreg hx hτ hfp j), defectWeight_dotProduct]
  simp only [defectPart_none, defectPart_some]

/-- **The evolution of the momentum defect.** Let `f` solve the leading-order evolution equation and
`M` the evolution equation of the fracture functions with an arbitrary source `S`, on an open set
`T` of log scales. Suppose that at the scale `e^τ` `M` vanishes outside the unit triangle, that
`IsFractureEvolutionRegular` holds, that the integral of `[1 / (1 - z)]₊` in the convolution with
each parton density converges at `x`, and that `ζ S_h^i(x, ζ)` is integrable over `(0, 1 - x]`. At
`0 < x < 1` the momentum defect evolves by the leading-order generator, with the inhomogeneous term
`∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ - W_i(x)`: the momentum the source provides, minus the momentum
`W_i(x)` of the partons emitted together with `i`. -/
theorem hasDerivAt_momentumDefect (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S M)
    (hreg : IsFractureEvolutionRegular c αs T S M) (i : Species Flavor) {x τ : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hS : ∀ h, IntegrableOn (fun ζ => ζ * S h i x ζ (Real.exp τ)) (Ioc 0 (1 - x))) :
    HasDerivAt (fun s => momentumDefect M f i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (dglapGenerator (loKernelMatrix c) (fun j y => momentumDefect M f j y (Real.exp τ)) i x +
          ((∑ h, ∫ ζ in 0..1 - x, ζ * S h i x ζ (Real.exp τ)) -
            splittingMomentum c (fun j y => f j y (Real.exp τ)) i x))) τ := by
  have hf' := (hf.hasDerivAt i ⟨hx.1, hx.2.le⟩ (hTo.mem_nhds hτ)).const_mul (1 - x)
  rw [show (fun s => momentumDefect M f i x (Real.exp s)) = _ from
    funext fun s => momentumDefect_apply M f i x (Real.exp s)]
  refine ((HasDerivAt.fun_sum fun h (_ : h ∈ Finset.univ) =>
    hM.hasDerivAt_integral_mul hTo hreg h i hx hτ (hS h)).fun_sub hf').congr_deriv ?_
  rw [dglapGenerator_momentumDefect hreg hsupp hx hτ hfp, splittingMomentum_eq_sub c i hx hfp,
    dglapGeneratorRhsLogScale_def, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-! ### Preservation of the momentum sum rule -/

omit [DecidableEq Flavor] [Fintype Flavor] in
/-- The momentum defect always vanishes at `y = 1`, so at `y ≤ 1` the sum rule is needed only for
`y < 1`. -/
private theorem momentumDefect_eq_zero_of_le_one {Q2 y : ℝ} {j : Species Flavor} (hy : y ≤ 1)
    (h : y < 1 → momentumDefect M f j y Q2 = 0) : momentumDefect M f j y Q2 = 0 := by
  rcases hy.lt_or_eq with hy1 | rfl
  · exact h hy1
  · exact momentumDefect_one M f j Q2

/-- **The momentum defect solves the evolution equation of the parton densities.** Let `f` solve the
leading-order evolution equation, and `M` the evolution equation of the fracture functions with the
source `fractureSource c f D`, where the fragmentation functions `D` satisfy at every scale in `T`
the momentum sum rule stated for all scales in `Fragmentation.MomentumSumRule`, with `z D_h^k(z)`
integrable on `[0, 1]`. Suppose further that `IsFractureEvolutionRegular` holds, that the integral
of `[1 / (1 - z)]₊` in the convolution with each parton density converges at every `0 < x < 1`, that
`f_j(y) = 0` for `y > 1`, and that `M` vanishes outside the unit triangle, as in the field `support`
of `Fracture.Assumptions`, at every scale in `T`. Then the inhomogeneous terms cancel in the
evolution of the momentum defect. -/
theorem isDGLAPGeneratorLogScaleEquation_momentumDefect (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hsupp : ∀ τ ∈ T, ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hreg : IsFractureEvolutionRegular c αs T (fractureSource c f D) M)
    (hfp : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hf1 : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0)
    (hD : ∀ h k, ∀ τ ∈ T, IntegrableOn (fun z => z * D h k z (Real.exp τ)) (Icc 0 1))
    (hD1 : ∀ k, ∀ τ ∈ T, ∑ h, zMoment D 1 h k (Real.exp τ) = 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T (momentumDefect M f) := by
  refine isDGLAPGeneratorLogScaleEquation_iff.2 fun i x hx τ hτ => ?_
  rw [dglapGeneratorRhsLogScale_def]
  rcases hx.2.lt_or_eq with hx1 | rfl
  · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx1⟩
    have hp := fun j => hfp j x hx' τ hτ
    have h := hasDerivAt_momentumDefect hTo hf hM hreg i (hsupp τ hτ) hx' hτ hp fun h =>
      (integrableOn_mul_fractureSource c h i hx' (hf1 τ hτ) hp
        fun k => hD h k τ hτ).mono_set (Ioc_subset_Ioc_right (by linarith [hx.1]))
    rw [sum_integral_mul_fractureSource c i hx' (hf1 τ hτ) hp (fun h k => hD h k τ hτ)
      fun k => hD1 k τ hτ, sub_self, add_zero] at h
    exact h.hasDerivWithinAt
  · rw [dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc c
      (g := fun j y => momentumDefect M f j y (Real.exp τ)) one_pos fun j y hy => by
        rw [le_antisymm hy.2 hy.1, momentumDefect_one], mul_zero]
    simpa only [momentumDefect_one] using hasDerivWithinAt_const τ T (0 : ℝ)

/-- **The inhomogeneous evolution preserves the momentum sum rule.** Under the hypotheses of
`isDGLAPGeneratorLogScaleEquation_momentumDefect`, on an open interval `T` of log scales on which
the coupling is continuous, and if the momentum defect is itself moment-regular (`IsMomentRegular`)
and the Mellin integrand of its convolution with `[1 / (1 - z)]₊` at index two is integrable on the
unit square: if `∑_h ∫₀^{1-x} ζ M_h^i(x, ζ) dζ = (1 - x) f_i(x)` for all `i` and
`0 < x < 1` at one scale, then the same holds at every scale in `T`. -/
theorem momentumDefect_eq_zero_of_eq_zero (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hsupp : ∀ τ ∈ T, ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hreg : IsFractureEvolutionRegular c αs T (fractureSource c f D) M)
    (hfp : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hf1 : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0)
    (hD : ∀ h k, ∀ τ ∈ T, IntegrableOn (fun z => z * D h k z (Real.exp τ)) (Icc 0 1))
    (hD1 : ∀ k, ∀ τ ∈ T, ∑ h, zMoment D 1 h k (Real.exp τ) = 1)
    (hreg' : IsMomentRegular (loKernelMatrix c) αs T (momentumDefect M f))
    (hplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => momentumDefect M f j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ x ∈ Ioo (0 : ℝ) 1, momentumDefect M f i x (Real.exp τ₀) = 0)
    (i : Species Flavor) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    momentumDefect M f i x (Real.exp τ) = 0 := by
  refine eq_zero_of_ae_eq_zero_of_intervalIntegrable_plusOneMinus
    (g := fun y => momentumDefect M f i y (Real.exp τ)) hx ?_
    (hreg.intervalIntegrable_plusOneMinus_momentumDefect (hsupp τ hτ) hx hτ
      (fun j => hfp j x hx τ hτ) i)
  refine (isDGLAPGeneratorLogScaleEquation_momentumDefect hTo hf hM hsupp hreg hfp hf1 hD
    hD1).ae_eq_zero_of_loKernelMatrix hTo hTc hα hreg' hplus hτ₀ hτ (fun j => ?_) i
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact momentumDefect_eq_zero_of_le_one hy.2 fun hy1 => h₀ j y ⟨hy.1, hy1⟩

/-! ### Failure without the source -/

/-- For a regular solution (`IsFractureEvolutionRegular`) of the equation without the source that
vanishes outside the unit triangle, at a scale at which the momentum sum rule holds on `[x, 1)` and
the integral of `[1 / (1 - z)]₊` in the convolution with each parton density converges at `x`, the
momentum defect has at `x` the derivative `-(α_s / 2π) W_i(x)`, with `W_i(x)` the momentum of the
partons emitted together with `i`. -/
theorem hasDerivAt_momentumDefect_of_source_eq_zero (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hreg : IsFractureEvolutionRegular c αs T 0 M) {x τ : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (h₀ : ∀ j, ∀ y ∈ Ico x 1, momentumDefect M f j y (Real.exp τ) = 0)
    (i : Species Flavor) :
    HasDerivAt (fun s => momentumDefect M f i x (Real.exp s))
      (-(αs (Real.exp τ) / (2 * Real.pi) * splittingMomentum c (fun j y => f j y (Real.exp τ)) i x))
      τ := by
  have hgen := dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc c
    (g := fun j y => momentumDefect M f j y (Real.exp τ)) hx.1
    (fun j y hy => momentumDefect_eq_zero_of_le_one hy.2 fun hy1 => h₀ j y ⟨hy.1, hy1⟩) i
  refine (hasDerivAt_momentumDefect hTo hf hM hreg i hsupp hx hτ hfp fun h => ?_).congr_deriv ?_
  · simp
  · simp [hgen]

/-- **Without the source the evolution violates the momentum sum rule.** Let `M` be a regular
solution (`IsFractureEvolutionRegular`) of the homogeneous equation that vanishes outside the unit
triangle, for parton densities `f` that solve the leading-order evolution equation. At the scale
`e^τ` let the integral of `[1 / (1 - z)]₊` in the convolution with each density converge at `x`, let
the coupling not vanish, and let the momentum sum rule hold on `[x, 1)`. If the momentum `W_i(x)` of
the partons emitted together with `i` is not zero at that scale, then the sum rule for `i` at `x`
fails at every other scale near `e^τ`. -/
theorem eventually_momentumDefect_ne_zero_of_source_eq_zero (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hreg : IsFractureEvolutionRegular c αs T 0 M) {x τ : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hα : αs (Real.exp τ) ≠ 0)
    (h₀ : ∀ j, ∀ y ∈ Ico x 1, momentumDefect M f j y (Real.exp τ) = 0)
    (i : Species Flavor) (hW : splittingMomentum c (fun j y => f j y (Real.exp τ)) i x ≠ 0) :
    ∀ᶠ s in nhdsWithin τ {τ}ᶜ, momentumDefect M f i x (Real.exp s) ≠ 0 :=
  (hasDerivAt_momentumDefect_of_source_eq_zero hTo hf hM hreg hsupp hx hτ hfp h₀ i).eventually_ne
    (neg_ne_zero.2 (mul_ne_zero (div_ne_zero hα (by positivity)) hW))

/-- **Without the source the evolution violates the momentum sum rule of the quarks.** For `C_F > 0`
and `C_A, T_F ≥ 0`, under the hypotheses of `eventually_momentumDefect_ne_zero_of_source_eq_zero` on
the solution and the scale: if the densities are non-negative above `x` and that of the quark or
antiquark `i` is positive there, then the sum rule for `i` at `x` fails at every other scale near
`e^τ`. -/
theorem eventually_momentumDefect_ne_zero_of_source_eq_zero_of_ne_gluon (hTo : IsOpen T)
    (hF : 0 < c.cF) (hA : 0 ≤ c.cA) (hTF : 0 ≤ c.tF)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hreg : IsFractureEvolutionRegular c αs T 0 M) {x τ : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hα : αs (Real.exp τ) ≠ 0)
    (h₀ : ∀ j, ∀ y ∈ Ico x 1, momentumDefect M f j y (Real.exp τ) = 0)
    (hf0 : ∀ j, ∀ y ∈ Ioo x 1, 0 ≤ f j y (Real.exp τ)) {i : Species Flavor} (hi : i ≠ .gluon)
    (hfi : ∀ y ∈ Ioo x 1, 0 < f i y (Real.exp τ)) :
    ∀ᶠ s in nhdsWithin τ {τ}ᶜ, momentumDefect M f i x (Real.exp s) ≠ 0 :=
  eventually_momentumDefect_ne_zero_of_source_eq_zero hTo hf hM hreg hsupp hx hτ hfp hα h₀ i
    (splittingMomentum_pos_of_ne_gluon c hF hA hTF hx hfp hf0 hi hfi).ne'

/-- **Without the source the evolution violates the momentum sum rule of the gluon.** For `C_A > 0`
and `C_F, T_F ≥ 0`, under the hypotheses of `eventually_momentumDefect_ne_zero_of_source_eq_zero` on
the solution and the scale: if the densities are non-negative above `x` and that of the gluon is
positive there, then the sum rule for the gluon at `x` fails at every other scale near `e^τ`. -/
theorem eventually_momentumDefect_gluon_ne_zero_of_source_eq_zero (hTo : IsOpen T)
    (hF : 0 ≤ c.cF) (hA : 0 < c.cA) (hTF : 0 ≤ c.tF)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hreg : IsFractureEvolutionRegular c αs T 0 M) {x τ : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ (Real.exp τ) = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hfp : ∀ j, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hα : αs (Real.exp τ) ≠ 0)
    (h₀ : ∀ j, ∀ y ∈ Ico x 1, momentumDefect M f j y (Real.exp τ) = 0)
    (hf0 : ∀ j, ∀ y ∈ Ioo x 1, 0 ≤ f j y (Real.exp τ))
    (hfg : ∀ y ∈ Ioo x 1, 0 < f .gluon y (Real.exp τ)) :
    ∀ᶠ s in nhdsWithin τ {τ}ᶜ, momentumDefect M f .gluon x (Real.exp s) ≠ 0 :=
  eventually_momentumDefect_ne_zero_of_source_eq_zero hTo hf hM hreg hsupp hx hτ hfp hα h₀ .gluon
    (splittingMomentum_gluon_pos c hF hA hTF hx hfp hf0 hfg).ne'

end Evolution
end Factorization
end QFT
end EpsilonEridani
