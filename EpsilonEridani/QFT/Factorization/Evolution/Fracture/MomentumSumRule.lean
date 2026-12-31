/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Fracture.Source
public import EpsilonEridani.QFT.Factorization.Evolution.Uniqueness

/-!
# The evolution of fracture functions and the momentum sum rule

The fracture functions `M_h^i(x, ζ, Q²)` evolve in the log scale `τ = log Q²` by the inhomogeneous
equation of Trentadue and Veneziano,

`∂_τ M_h^i(x, ζ) = (α_s / 2π) (∑_j (P_ij ⊗ M_h^j(·, ζ))(x) + S_h^i(x, ζ))`,

on `x, ζ > 0`, `x + ζ < 1`. The first term is the spacelike evolution of the parton `i` at a fixed
hadron. The source `S` (`fractureSource`) contains the hadrons from the partons emitted in the
evolution.

This file proves that the source is what makes the equation compatible with the momentum sum rule
`∑_h ∫₀^{1-x} ζ M_h^i(x, ζ) dζ = (1 - x) f_i(x)`, by following the momentum defect, the left side
minus the right side. For an arbitrary source `S` the defect satisfies (`hasDerivAt_momentumDefect`)

`∂_τ Δ_i(x) = (α_s / 2π) (∑_j (P_ij ⊗ Δ_j)(x) + ∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ - W_i(x))`,

with `W_i(x)` the momentum of the partons emitted together with `i` (`splittingMomentum`).

* With the source `fractureSource c f D`, and fragmentation functions that satisfy their own
  momentum sum rule, the last two terms cancel. The defect is then a solution of the homogeneous
  evolution equation of the parton densities, so if it vanishes at one scale it vanishes at every
  scale.
* Without the source the last term remains. If the sum rule holds at one scale, it fails at all
  nearby ones, wherever partons are emitted.

The sum rule is the one weighted by the momentum of the hadron. The solutions, their regularity and
that of the defect are hypotheses; existence of solutions is not proved here. The parton densities
and the fragmentation functions in the source are at the scale of the fracture functions.

## Main definitions

* `IsFractureEvolutionLogScaleEquation C αs T S M`: the fracture functions `M` solve the evolution
  equation with kernel matrix `C` and source `S` on the set `T` of log scales.
* `IsFractureEvolutionRegular c αs T S M f`: the integrability and domination hypotheses.

## Main results

* `hasDerivAt_momentumDefect`: the evolution of the momentum defect, for any source.
* `isDGLAPGeneratorLogScaleEquation_momentumDefect`: with the source `fractureSource c f D` the
  momentum defect solves the leading-order evolution equation of the parton densities.
* `momentumDefect_eq_zero_of_eq_zero`: **the evolution preserves the momentum sum rule**, from one
  scale to every scale of an open interval.
* `eventually_momentumDefect_ne_zero_of_source_eq_zero`: **without the source it does not**.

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

/-! ### The evolution equation -/

section Equation

variable {Hadron ι : Type} [Fintype ι]

/-- The right-hand side `(α_s(e^τ) / 2π) (∑_j (C_ij ⊗ M_h^j(·, ζ, e^τ))(x) + S_h^i(x, ζ, e^τ))` of
the evolution equation of the fracture functions `M` with kernel matrix `C` and source `S`. -/
noncomputable def fractureRhsLogScale (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling)
    (S M : Fracture Hadron ι) (h : Hadron) (i : ι) (x ζ τ : ℝ) : ℝ :=
  αs (Real.exp τ) / (2 * Real.pi) *
    (dglapGenerator C (fun j y => M h j y ζ (Real.exp τ)) i x + S h i x ζ (Real.exp τ))

/-- Unfolding lemma for `fractureRhsLogScale`, whose body is not exposed. -/
theorem fractureRhsLogScale_def (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling)
    (S M : Fracture Hadron ι) (h : Hadron) (i : ι) (x ζ τ : ℝ) :
    fractureRhsLogScale C αs S M h i x ζ τ = αs (Real.exp τ) / (2 * Real.pi) *
      (dglapGenerator C (fun j y => M h j y ζ (Real.exp τ)) i x + S h i x ζ (Real.exp τ)) :=
  (rfl)

/-- The fracture functions `M` solve the evolution equation with kernel matrix `C`, coupling `αs`
and source `S` at the log scales in `T`: `∂_τ M_h^i(x, ζ, e^τ)` is `fractureRhsLogScale` at every
interior point `x, ζ > 0`, `x + ζ < 1` of the unit triangle. -/
def IsFractureEvolutionLogScaleEquation (C : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (T : Set ℝ) (S M : Fracture Hadron ι) : Prop :=
  ∀ h i x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    HasDerivWithinAt (fun s => M h i x ζ (Real.exp s)) (fractureRhsLogScale C αs S M h i x ζ τ) T τ

/-- Unfolding lemma for `IsFractureEvolutionLogScaleEquation`. -/
theorem isFractureEvolutionLogScaleEquation_iff {C : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {T : Set ℝ} {S M : Fracture Hadron ι} :
    IsFractureEvolutionLogScaleEquation C αs T S M ↔
      ∀ h i x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
        HasDerivWithinAt (fun s => M h i x ζ (Real.exp s))
          (fractureRhsLogScale C αs S M h i x ζ τ) T τ :=
  Iff.rfl

end Equation

variable {c : ColorFactors} {Hadron Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]
  {αs : RunningCoupling} {T : Set ℝ} {S M : Fracture Hadron (Species Flavor)}
  {f : PDF.Pdf (Species Flavor)}

/-! ### The evolution of the momentum defect -/

/-- The regularity under which the momentum defect of a solution `M` of the fracture evolution
equation with source `S`, against the parton densities `f`, can be differentiated in the scale and
convolved with the leading-order kernels, on the set `T` of log scales. -/
structure IsFractureEvolutionRegular (c : ColorFactors) (αs : RunningCoupling) (T : Set ℝ)
    (S M : Fracture Hadron (Species Flavor)) (f : PDF.Pdf (Species Flavor)) : Prop where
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
  /-- The integral of `[1 / (1 - z)]₊` in the convolution with the parton densities converges. -/
  intervalIntegrable_plusOneMinus : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
    (fun z => (1 - z)⁻¹ * (mellinTestFunction (fun y => f j y (Real.exp τ)) x z -
      f j x (Real.exp τ))) volume 0 1

private theorem integrable_plus_prod (hreg : IsFractureEvolutionRegular c αs T S M f) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T) (h : Hadron) (j : Species Flavor) :
    Integrable (fun p : ℝ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction
      (fun y => p.1 * M h j y p.1 (Real.exp τ)) x p.2 - p.1 * M h j x p.1 (Real.exp τ)))
      ((volume.restrict (Ioc 0 (1 - x))).prod (volume.restrict (Ioc 0 1))) := by
  have := hreg.integrableOn_plusOneMinus h j x hx τ hτ
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at this

variable [Fintype Hadron]

omit [DecidableEq Flavor] [Fintype Flavor] in
/-- For `y ∈ [x, 1]` the momentum integral in the defect at `y` extends over `(0, 1 - x]`. -/
private theorem momentumDefect_eq_of_mem_Icc (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle →
    M h i x ζ Q2 = 0) {x y : ℝ} (hy : y ∈ Icc x 1) (j : Species Flavor) (Q2 : ℝ) :
    momentumDefect M f j y Q2 =
      (∑ h, ∫ ζ in Ioc 0 (1 - x), ζ * M h j y ζ Q2) - (1 - y) * f j y Q2 := by
  rw [momentumDefect_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [intervalIntegral.integral_of_le (sub_nonneg.2 hy.2)]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right (by linarith [hy.1])) fun ζ hζ => ?_).symm
  have hn : ((y, ζ) : ℝ × ℝ) ∉ unitTriangle :=
    fun h => hζ.2 ⟨hζ.1.1, by linarith [(mem_unitTriangle.1 h).2.2]⟩
  rw [hsupp h j y ζ Q2 hn, mul_zero]

/-- The terms of the momentum defect: the momentum of each hadron species, and the momentum of the
remnant. -/
private noncomputable def defectPart (M : Fracture Hadron (Species Flavor))
    (f : PDF.Pdf (Species Flavor)) (x Q2 : ℝ) (j : Species Flavor) : Option Hadron → ℝ → ℝ
  | none => fun y => (1 - y) * f j y Q2
  | some h => fun y => ∫ ζ in Ioc 0 (1 - x), ζ * M h j y ζ Q2

/-- The signs of the terms of the momentum defect. -/
private def defectWeight : Option Hadron → ℝ
  | none => -1
  | some _ => 1

private theorem defectWeight_dotProduct (F : Option Hadron → ℝ) :
    (defectWeight ⬝ᵥ F) = ∑ h, F (some h) - F none := by
  simp only [dotProduct, Fintype.sum_option, defectWeight, one_mul]
  ring

omit [DecidableEq Flavor] [Fintype Flavor] in
private theorem momentumDefect_eq_dotProduct (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle →
    M h i x ζ Q2 = 0) {x y : ℝ} (hy : y ∈ Icc x 1) (j : Species Flavor) (Q2 : ℝ) :
    momentumDefect M f j y Q2 = defectWeight ⬝ᵥ fun r => defectPart M f x Q2 j r y := by
  rw [momentumDefect_eq_of_mem_Icc hsupp hy, defectWeight_dotProduct]
  simp only [defectPart]

omit [Fintype Hadron] in
private theorem intervalIntegrable_plus_defectPart
    (hreg : IsFractureEvolutionRegular c αs T S M f) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T) (j : Species Flavor) (r : Option Hadron) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (defectPart M f x (Real.exp τ) j r) x z -
        defectPart M f x (Real.exp τ) j r x)) volume 0 1 := by
  cases r with
  | none =>
    exact intervalIntegrable_plusOneMinus_integrand_one_sub_mul hx
      (hreg.intervalIntegrable_plusOneMinus j x hx τ hτ)
  | some h =>
    exact CoefficientFunctional.intervalIntegrable_plusOneMinus_integrand_integral
      (g := fun ζ y => ζ * M h j y ζ (Real.exp τ)) hx (hreg.integrableOn h j x hx τ hτ)
      (integrable_plus_prod hreg hx hτ h j)

/-- The integral of `[1 / (1 - z)]₊` in the convolution with the momentum defect converges at every
`0 < x < 1`. -/
theorem IsFractureEvolutionRegular.intervalIntegrable_plusOneMinus_momentumDefect
    (hreg : IsFractureEvolutionRegular c αs T S M f)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T) (j : Species Flavor) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => momentumDefect M f j y (Real.exp τ)) x z -
        momentumDefect M f j x (Real.exp τ))) volume 0 1 := by
  have h := IntervalIntegrable.sum Finset.univ fun r (_ : r ∈ Finset.univ) =>
    (intervalIntegrable_plus_defectPart hreg hx hτ j r).const_mul (defectWeight r)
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

private theorem dglapGenerator_momentumDefect (hreg : IsFractureEvolutionRegular c αs T S M f)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T) (i : Species Flavor) :
    dglapGenerator (loKernelMatrix c) (fun j y => momentumDefect M f j y (Real.exp τ)) i x =
      (∑ h, ∫ ζ in Ioc 0 (1 - x), ζ * dglapGenerator (loKernelMatrix c)
        (fun j y => M h j y ζ (Real.exp τ)) i x) -
      dglapGenerator (loKernelMatrix c) (fun j y => (1 - y) * f j y (Real.exp τ)) i x := by
  have hcomm (h : Hadron) (j : Species Flavor) := commutesWithIntegral_loKernelMatrix c i j
    (g := fun ζ y => ζ * M h j y ζ (Real.exp τ)) hx (hreg.integrableOn h j x hx τ hτ)
    (integrable_plus_prod hreg hx hτ h j)
  have h1 (h : Hadron) : ∫ ζ in Ioc 0 (1 - x), ζ * dglapGenerator (loKernelMatrix c)
      (fun j y => M h j y ζ (Real.exp τ)) i x =
      ∑ j, CoefficientFunctional.convolve (loKernelMatrix c i j)
        (defectPart M f x (Real.exp τ) j (some h)) x := by
    simp only [dglapGenerator_apply, Finset.mul_sum,
      ← CoefficientFunctional.convolve_const_mul_right (loKernelMatrix_apply_smul c i _ _)]
    rw [integral_finsetSum _ fun j _ => (hcomm h j).integrable_convolve]
    exact Finset.sum_congr rfl fun j _ => (hcomm h j).convolve_integral_right.symm
  rw [Finset.sum_congr rfl fun h _ => h1 h, Finset.sum_comm, dglapGenerator_apply,
    dglapGenerator_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convolve_loKernelMatrix_congr_of_eqOn_Icc c i j hx.1 fun y hy =>
      momentumDefect_eq_dotProduct hsupp hy j _,
    convolve_loKernelMatrix_dotProduct c i j _ _ hx
      (intervalIntegrable_plus_defectPart hreg hx hτ j), defectWeight_dotProduct]
  rfl

/-- **The evolution of the momentum defect.** Let `f` solve the leading-order evolution equation and
`M` the evolution equation of the fracture functions with an arbitrary source `S`. At `0 < x < 1`
the momentum defect evolves by the leading-order generator, with the inhomogeneous term
`∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ - W_i(x)`: the momentum the source provides, minus the momentum
`W_i(x)` of the partons emitted together with `i`. -/
theorem hasDerivAt_momentumDefect (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S M)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0)
    (hreg : IsFractureEvolutionRegular c αs T S M f) (i : Species Flavor) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ T)
    (hS : ∀ h, IntegrableOn (fun ζ => ζ * S h i x ζ (Real.exp τ)) (Ioc 0 (1 - x))) :
    HasDerivAt (fun s => momentumDefect M f i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (dglapGenerator (loKernelMatrix c) (fun j y => momentumDefect M f j y (Real.exp τ)) i x +
          ((∑ h, ∫ ζ in 0..1 - x, ζ * S h i x ζ (Real.exp τ)) -
            splittingMomentum c (fun j y => f j y (Real.exp τ)) i x))) τ := by
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2.le
  have hPint (h : Hadron) : IntegrableOn (fun ζ => ζ * dglapGenerator (loKernelMatrix c)
      (fun j y => M h j y ζ (Real.exp τ)) i x) (Ioc 0 (1 - x)) := by
    simp only [dglapGenerator_apply, Finset.mul_sum,
      ← CoefficientFunctional.convolve_const_mul_right (loKernelMatrix_apply_smul c i _ _)]
    exact integrable_finsetSum _ fun j _ => (commutesWithIntegral_loKernelMatrix c i j
      (g := fun ζ y => ζ * M h j y ζ (Real.exp τ)) hx (hreg.integrableOn h j x hx τ hτ)
      (integrable_plus_prod hreg hx hτ h j)).integrable_convolve
  -- Differentiate the momentum of each hadron species under the integral sign.
  have hM' (h : Hadron) : HasDerivAt (fun s => ∫ ζ in 0..1 - x, ζ * M h i x ζ (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) * ((∫ ζ in Ioc 0 (1 - x), ζ * dglapGenerator
        (loKernelMatrix c) (fun j y => M h j y ζ (Real.exp τ)) i x) +
          ∫ ζ in 0..1 - x, ζ * S h i x ζ (Real.exp τ))) τ := by
    obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated h i x hx τ hτ
    have hdiff : ∀ᵐ ζ ∂volume.restrict (Ioc 0 (1 - x)), ∀ s ∈ Metric.ball τ ε ∩ T,
        HasDerivAt (fun s => ζ * M h i x ζ (Real.exp s))
          (ζ * fractureRhsLogScale (loKernelMatrix c) αs S M h i x ζ s) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume (1 - x))] with ζ hζ hne s hs
      exact ((hM h i x ζ hx.1 hζ.1 (by linarith [lt_of_le_of_ne hζ.2 hne]) s hs.2).hasDerivAt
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
    simp only [intervalIntegral.integral_of_le hx1]
    rw [← integral_add (hPint h) (hS h), ← integral_const_mul]
    refine key.congr_deriv (integral_congr_ae (.of_forall fun ζ => ?_))
    simp only [fractureRhsLogScale_def]
    ring
  have hf' := (hf.hasDerivAt i ⟨hx.1, hx.2.le⟩ (hTo.mem_nhds hτ)).const_mul (1 - x)
  rw [show (fun s => momentumDefect M f i x (Real.exp s)) = _ from
    funext fun s => momentumDefect_apply M f i x (Real.exp s)]
  refine ((HasDerivAt.fun_sum fun h (_ : h ∈ Finset.univ) => hM' h).fun_sub hf').congr_deriv ?_
  rw [dglapGenerator_momentumDefect hreg hsupp hx hτ, splittingMomentum_eq_sub c i hx
    fun j => hreg.intervalIntegrable_plusOneMinus j x hx τ hτ, dglapGeneratorRhsLogScale_def,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-! ### Preservation of the momentum sum rule -/

variable {D : Frag Hadron (Species Flavor)}

/-- **The momentum defect solves the evolution equation of the parton densities.** Let `f` solve the
leading-order evolution equation, and `M` the evolution equation of the fracture functions with the
source `fractureSource c f D`, where the fragmentation functions `D` satisfy at every scale in `T`
the momentum sum rule stated for all scales in `Fragmentation.MomentumSumRule`. Then the
inhomogeneous terms cancel in the evolution of the momentum defect. The support hypothesis on `M` is
the field `support` of `Fracture.Assumptions`. -/
theorem isDGLAPGeneratorLogScaleEquation_momentumDefect (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0)
    (hreg : IsFractureEvolutionRegular c αs T (fractureSource c f D) M f)
    (hf1 : ∀ j y Q2, 1 < y → f j y Q2 = 0)
    (hD : ∀ h k, ∀ τ ∈ T, IntegrableOn (fun z => z * D h k z (Real.exp τ)) (Icc 0 1))
    (hD1 : ∀ k, ∀ τ ∈ T, ∑ h, zMoment D 1 h k (Real.exp τ) = 1) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T (momentumDefect M f) := by
  refine isDGLAPGeneratorLogScaleEquation_iff.2 fun i x hx τ hτ => ?_
  rw [dglapGeneratorRhsLogScale_def]
  rcases hx.2.lt_or_eq with hx1 | rfl
  · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx1⟩
    have hp := fun j => hreg.intervalIntegrable_plusOneMinus j x hx' τ hτ
    have h := hasDerivAt_momentumDefect hTo hf hM hsupp hreg i hx' hτ fun h =>
      (integrableOn_mul_fractureSource c h i hx' (fun j y => hf1 j y _) hp
        fun k => hD h k τ hτ).mono_set (Ioc_subset_Ioc_right (by linarith [hx.1]))
    rw [sum_integral_mul_fractureSource c i hx' (fun j y => hf1 j y _) hp (fun h k => hD h k τ hτ)
      fun k => hD1 k τ hτ, sub_self, add_zero] at h
    exact h.hasDerivWithinAt
  · rw [dglapGenerator_loKernelMatrix_apply_one_eq_zero c
      (g := fun j y => momentumDefect M f j y (Real.exp τ)) (fun j => momentumDefect_one M f j _),
      mul_zero]
    simpa only [momentumDefect_one] using hasDerivWithinAt_const τ T (0 : ℝ)

/-- **The inhomogeneous evolution preserves the momentum sum rule.** Under the hypotheses of
`isDGLAPGeneratorLogScaleEquation_momentumDefect`, on an open interval `T` of log scales on which
the coupling is continuous: if `∑_h ∫₀^{1-x} ζ M_h^i(x, ζ) dζ = (1 - x) f_i(x)` for all `i` and
`0 < x < 1` at one scale, then the same holds at every scale in `T`. -/
theorem momentumDefect_eq_zero_of_eq_zero (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0)
    (hreg : IsFractureEvolutionRegular c αs T (fractureSource c f D) M f)
    (hf1 : ∀ j y Q2, 1 < y → f j y Q2 = 0)
    (hD : ∀ h k, ∀ τ ∈ T, IntegrableOn (fun z => z * D h k z (Real.exp τ)) (Icc 0 1))
    (hD1 : ∀ k, ∀ τ ∈ T, ∑ h, zMoment D 1 h k (Real.exp τ) = 1)
    (hreg' : IsLOMomentRegular c αs T (momentumDefect M f))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ x ∈ Ioo (0 : ℝ) 1, momentumDefect M f i x (Real.exp τ₀) = 0)
    (i : Species Flavor) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    momentumDefect M f i x (Real.exp τ) = 0 := by
  refine eq_zero_of_ae_eq_zero_of_intervalIntegrable_plusOneMinus
    (g := fun y => momentumDefect M f i y (Real.exp τ)) hx ?_
    (hreg.intervalIntegrable_plusOneMinus_momentumDefect hsupp hx hτ i)
  refine (isDGLAPGeneratorLogScaleEquation_momentumDefect hTo hf hM hsupp hreg hf1 hD
    hD1).ae_eq_zero_of_loKernelMatrix hTo hTc hα hreg' hτ₀ hτ (fun j => ?_) i
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rcases hy.2.lt_or_eq with hy1 | rfl
  · exact h₀ j y ⟨hy.1, hy1⟩
  · exact momentumDefect_one M f j _

/-! ### Failure without the source -/

/-- Without the source, at a scale at which the momentum sum rule holds, the momentum defect has the
derivative `-(α_s / 2π) W_i(x)`, with `W_i(x)` the momentum of the partons emitted together with
`i`. -/
theorem hasDerivAt_momentumDefect_of_source_eq_zero (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0)
    (hreg : IsFractureEvolutionRegular c αs T 0 M f) {τ : ℝ} (hτ : τ ∈ T)
    (h₀ : ∀ j, ∀ y ∈ Ioo (0 : ℝ) 1, momentumDefect M f j y (Real.exp τ) = 0)
    (i : Species Flavor) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => momentumDefect M f i x (Real.exp s))
      (-(αs (Real.exp τ) / (2 * Real.pi) * splittingMomentum c (fun j y => f j y (Real.exp τ)) i x))
      τ := by
  have hgen : dglapGenerator (loKernelMatrix c)
      (fun j y => momentumDefect M f j y (Real.exp τ)) i x = 0 := by
    rw [dglapGenerator_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [convolve_loKernelMatrix_congr_of_eqOn_Icc c i j (g := fun y => (0 : ℝ) * 0) hx.1
      fun y hy => ?_, CoefficientFunctional.convolve_const_mul_right
        (loKernelMatrix_apply_smul c i j _), zero_mul]
    rw [zero_mul]
    rcases hy.2.lt_or_eq with hy1 | rfl
    · exact h₀ j y ⟨hx.1.trans_le hy.1, hy1⟩
    · exact momentumDefect_one M f j _
  refine (hasDerivAt_momentumDefect hTo hf hM hsupp hreg i hx hτ fun h => ?_).congr_deriv ?_
  · simp
  · simp [hgen]

/-- **Without the source the evolution violates the momentum sum rule.** Let `M` solve the
homogeneous equation, and let the momentum sum rule hold at the scale `e^τ`, at which the coupling
does not vanish. If the densities are non-negative above `x` and that of the quark `q` is positive
there, then the sum rule for `q` at `x` fails at every other scale near `e^τ`. -/
theorem eventually_momentumDefect_ne_zero_of_source_eq_zero (hTo : IsOpen T)
    (hF : 0 < c.cF) (hA : 0 ≤ c.cA) (hTF : 0 ≤ c.tF)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hsupp : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0)
    (hreg : IsFractureEvolutionRegular c αs T 0 M f) {τ : ℝ} (hτ : τ ∈ T)
    (hα : αs (Real.exp τ) ≠ 0)
    (h₀ : ∀ j, ∀ y ∈ Ioo (0 : ℝ) 1, momentumDefect M f j y (Real.exp τ) = 0)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hf0 : ∀ j, ∀ y ∈ Ioo x 1, 0 ≤ f j y (Real.exp τ))
    (q : Flavor) (hq : ∀ y ∈ Ioo x 1, 0 < f (.quark q) y (Real.exp τ)) :
    ∀ᶠ s in nhdsWithin τ {τ}ᶜ, momentumDefect M f (.quark q) x (Real.exp s) ≠ 0 := by
  have hpos := splittingMomentum_quark_pos c hF hA hTF hx
    (fun j => hreg.intervalIntegrable_plusOneMinus j x hx τ hτ) hf0 q hq
  exact (hasDerivAt_momentumDefect_of_source_eq_zero hTo hf hM hsupp hreg hτ h₀ (.quark q)
    hx).eventually_ne (neg_ne_zero.2 (mul_ne_zero (div_ne_zero hα (by positivity)) hpos.ne'))

end Evolution
end Factorization
end QFT
end EpsilonEridani
