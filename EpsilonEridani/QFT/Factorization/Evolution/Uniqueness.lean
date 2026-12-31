/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# A solution of the evolution equation that vanishes at one scale vanishes at every scale

The evolution equation is linear, so two solutions that agree at one scale differ by a solution that
vanishes there. This file shows that such a solution vanishes at every scale of an open interval on
which the coupling is continuous, if it satisfies the regularity hypotheses `IsMomentRegular` and
the Mellin transform intertwines the generator with a matrix at every moment `n ≥ 1`. For the
leading-order kernels the matrix is that of the anomalous dimensions, and the intertwining follows
from the convergence of the Mellin integral of the plus distribution.

The moments `n ≥ 1` of a solution satisfy linear ordinary differential equations, whose solution
with zero initial value is zero. The moment `n = 0` is not available, because `P_gq` and `P_gg`
behave as `1 / z` at small `z`; it is not needed, because the moments `n ≥ 1` of `f_i(x)` are all
the moments of `x f_i(x)`, and an integrable function on a bounded interval is determined by its
moments. The conclusion is therefore one for almost every `x`. At a point `x` at which the integral
of the plus distribution in the convolution converges it holds without exception, by
`Convolution.eq_zero_of_ae_eq_zero_of_intervalIntegrable_plusOneMinus`.

## Main definitions

* `IsMomentRegular C αs T f`: the integrability and domination hypotheses under which the moments
  `n ≥ 1` can be differentiated in the scale.

## Main results

* `IsMomentRegular.hasDerivAt_momentVector`: the moments `n ≥ 1` of a regular solution follow the
  moment equation.
* `IsDGLAPGeneratorLogScaleEquation.ae_eq_zero`: a regular solution that vanishes for almost every
  `x` at one scale does so at every scale.
* `IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_loKernelMatrix`: the case of the leading-order
  kernels.
* `IsMomentRegular.sub`: the difference of two moment-regular families is moment-regular, where the
  kernels act linearly.
* `IsDGLAPGeneratorLogScaleEquation.ae_eq_of_loKernelMatrix`: **uniqueness**, two regular
  leading-order solutions that agree for almost every `x` at one scale do so at every scale.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix QCD Particles.Parton EpsilonEridani.QFT.Factorization.Convolution

variable {αs : RunningCoupling} {T : Set ℝ}

section General

variable {ι : Type} [Fintype ι] {C : Matrix ι ι CoefficientFunctional} {f : PDF.Pdf ι}

/-- The regularity under which the first and higher moments of a family `f` of densities can be
differentiated in the scale under the integral, on the set `T` of log scales, when `f` solves the
evolution equation with the matrix `C` of coefficient functionals. -/
structure IsMomentRegular (C : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling) (T : Set ℝ)
    (f : PDF.Pdf ι) : Prop where
  /-- The first-moment integrands are integrable on `(0, 1]`. -/
  integrableOn : ∀ j, ∀ τ ∈ T, IntegrableOn (fun x => x * f j x (Real.exp τ)) (Ioc 0 1)
  /-- The first-moment integrand of the right-hand side is dominated by an integrable function,
  locally uniformly in the scale. -/
  dominated : ∀ i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |x * dglapGeneratorRhsLogScale C αs f i x s| ≤ bound x

/-- The difference of two moment-regular families on an open set `T` of log scales is
moment-regular, provided that every entry of `C` is subtractive on their test functions at every
`0 < x ≤ 1` and every log scale in `T`. -/
theorem IsMomentRegular.sub {g : PDF.Pdf ι} (hf : IsMomentRegular C αs T f)
    (hg : IsMomentRegular C αs T g) (hTo : IsOpen T)
    (hC : ∀ i j, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ T,
      C i j (mellinTestFunction (fun y => f j y (Real.exp τ)) x -
          mellinTestFunction (fun y => g j y (Real.exp τ)) x) =
        C i j (mellinTestFunction (fun y => f j y (Real.exp τ)) x) -
          C i j (mellinTestFunction (fun y => g j y (Real.exp τ)) x)) :
    IsMomentRegular C αs T (f - g) where
  integrableOn j τ hτ := Integrable.congr
    ((hf.integrableOn j τ hτ).sub (hg.integrableOn j τ hτ))
    (.of_forall fun x => (mul_sub x _ _).symm)
  dominated i τ hτ := by
    obtain ⟨ε, hε, bf, hbf, hf'⟩ := hf.dominated i τ hτ
    obtain ⟨δ, hδ, bg, hbg, hg'⟩ := hg.dominated i τ hτ
    obtain ⟨η, hη, hηT⟩ := Metric.isOpen_iff.1 hTo τ hτ
    refine ⟨min ε (min δ η), lt_min hε (lt_min hδ hη), fun x => bf x + bg x, hbf.add hbg, ?_⟩
    filter_upwards [hf', hg', ae_restrict_mem measurableSet_Ioc] with x hfx hgx hx s hs
    simp only [Metric.mem_ball, lt_min_iff] at hs
    have hrhs : dglapGeneratorRhsLogScale C αs (f - g) i x s =
        dglapGeneratorRhsLogScale C αs f i x s - dglapGeneratorRhsLogScale C αs g i x s := by
      simp only [dglapGeneratorRhsLogScale_def, Pi.sub_apply]
      rw [dglapGenerator_sub_right fun j => hC i j x hx s (hηT hs.2.2), mul_sub]
    rw [hrhs, mul_sub]
    exact (abs_sub _ _).trans (add_le_add (hfx s hs.1) (hgx s hs.2.1))

/-- For a moment-regular family all the moment integrands with `n ≥ 1` are integrable. -/
theorem IsMomentRegular.integrableOn_pow_mul (hreg : IsMomentRegular C αs T f) {n : ℕ}
    (hn : 1 ≤ n) (j : ι) {τ : ℝ} (hτ : τ ∈ T) :
    IntegrableOn (fun x => x ^ n * f j x (Real.exp τ)) (Ioc 0 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← integrableOn_Icc_iff_integrableOn_Ioc]
  simpa only [pow_succ, mul_assoc] using integrableOn_Icc_pow_mul
    ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).2 (hreg.integrableOn j τ hτ)) m

/-- **The moments `n ≥ 1` of a moment-regular solution follow the moment equation** at a log scale
`τ` of the open set `T`, with a matrix `γ` with which the Mellin transform at `n + 1` intertwines
the generator at `τ`. -/
theorem IsMomentRegular.hasDerivAt_momentVector (hreg : IsMomentRegular C αs T f)
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) (hTo : IsOpen T) {n : ℕ} (hn : 1 ≤ n)
    {γ : Matrix ι ι ℂ} {τ : ℝ} (hτ : τ ∈ T)
    (hγ : (fun i => mellinDis (dglapGenerator C (fun j y => f j y (Real.exp τ)) i) ((n : ℂ) + 1)) =
      γ *ᵥ fun j => mellinDis (fun y => f j y (Real.exp τ)) ((n : ℂ) + 1)) :
    HasDerivAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector f n τ)) τ := by
  refine hf.hasDerivAt_momentVector (hTo.mem_nhds hτ)
    (fun j => Filter.eventually_of_mem (hTo.mem_nhds hτ) fun s hs =>
      (hreg.integrableOn_pow_mul hn j hs).aestronglyMeasurable)
    (fun j => hreg.integrableOn_pow_mul hn j hτ) (fun j => ?_) hγ
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated j τ hτ
  refine ⟨ε, hε, bound, hb, ?_⟩
  filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with x hx hx01 s hs
  refine le_trans ?_ (hx s hs)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx01.1.le n), abs_of_pos hx01.1]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hx01.1.le hx01.2 (by lia)) (abs_nonneg _)

/-- **A moment-regular solution that vanishes at one scale vanishes at every scale**, for almost
every `x`. The set `T` of log scales is an open interval, stated as an open preconnected set, on
which the coupling is continuous, the solution satisfies the regularity hypotheses
`IsMomentRegular`, and at every `n ≥ 1` the Mellin transform at `n + 1` intertwines the generator
with a matrix `γ n` that does not depend on the scale. -/
theorem IsDGLAPGeneratorLogScaleEquation.ae_eq_zero
    (hf : IsDGLAPGeneratorLogScaleEquation C αs T f) (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T) (hreg : IsMomentRegular C αs T f)
    {γ : ℕ → Matrix ι ι ℂ}
    (hγ : ∀ n : ℕ, 1 ≤ n → ∀ τ ∈ T,
      (fun i => mellinDis (dglapGenerator C (fun j y => f j y (Real.exp τ)) i) ((n : ℂ) + 1)) =
        γ n *ᵥ fun j => mellinDis (fun y => f j y (Real.exp τ)) ((n : ℂ) + 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ₀) = 0) (i : ι) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ) = 0 := by
  -- All moments with `n ≥ 1` solve a linear system with zero initial value.
  have hmom (n : ℕ) (hn : 1 ≤ n) : momentVector f n τ = 0 := by
    have h0 : momentVector f n τ₀ = 0 := by
      funext j
      rw [momentVector_apply, PDF.mellinMoment_eq_intervalIntegral,
        intervalIntegral.integral_of_le zero_le_one, integral_eq_zero_of_ae, Complex.ofReal_zero,
        Pi.zero_apply]
      filter_upwards [h₀ j] with x hx
      rw [hx, mul_zero, Pi.zero_apply]
    simpa using sum_eq_of_hasDerivAt_smul_mulVec_of_mulVec_eq_zero (H := Unit) hTo hTc
      (hα.div_const (2 * Real.pi)) (F := fun _ => momentVector f n)
      (fun _ s hs => hreg.hasDerivAt_momentVector hf hTo hn hs (hγ n hn s hs))
      (Matrix.mulVec_zero _) hτ₀ hτ (by simpa using h0)
  -- So `x f_i(x)` has only vanishing moments.
  have hae := ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero (μ := volume) (a := 0) (b := 1)
    (f := fun x => x * f i x (Real.exp τ))
    ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).2 (hreg.integrableOn i τ hτ)) fun n => by
      have h := congrFun (hmom (n + 1) (Nat.le_add_left 1 n)) i
      rw [momentVector_apply, Pi.zero_apply, Complex.ofReal_eq_zero,
        PDF.mellinMoment_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc] at h
      simpa only [pow_succ, mul_assoc] using h
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hx hx01
  exact (mul_eq_zero.1 hx).resolve_left hx01.1.ne'

end General

/-- **A leading-order solution that vanishes at one scale vanishes at every scale**, for almost
every `x`, on an open interval `T` of log scales on which the coupling is continuous. The solution
satisfies the regularity hypotheses `IsMomentRegular`, and the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_j` at index two is integrable on the unit square at every scale in `T`. -/
theorem IsDGLAPGeneratorLogScaleEquation.ae_eq_zero_of_loKernelMatrix {c : ColorFactors}
    {Flavor : Type} [DecidableEq Flavor] [Fintype Flavor] {f : PDF.Pdf (Species Flavor)}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f) (hTo : IsOpen T)
    (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hreg : IsMomentRegular (loKernelMatrix c) αs T f)
    (hplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ₀) = 0) (i : Species Flavor) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ) = 0 := by
  have hre {n : ℕ} (hn : 1 ≤ n) : 1 < ((n : ℂ) + 1).re ∧ (2 : ℂ).re ≤ ((n : ℂ) + 1).re := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.re_ofNat]
    constructor <;> linarith
  exact hf.ae_eq_zero hTo hTc hα hreg (fun n hn s hs =>
    mellinDis_dglapGenerator_loKernelMatrix c (hre hn).1
      (fun j => mellinDisConvergent_natCast_add_one_iff.2 (hreg.integrableOn_pow_mul hn j hs))
      fun _ j => Or.inr (CoefficientFunctional.integrableOn_plusConvolveIntegrand_of_re_le_re
        (hplus j s hs) (hre hn).2)) hτ₀ hτ h₀ i

/-- **Uniqueness of the leading-order evolution.** Let `f` and `g` solve the leading-order evolution
equation on an open interval `T` of log scales on which the coupling is continuous. Both satisfy the
regularity hypotheses `IsMomentRegular`, the integral of `[1 / (1 - z)]₊` in the convolution with
each of their components converges at every `0 < x < 1`, and its Mellin integrand at index two is
integrable on the unit square, at every scale in `T`. If `f` and `g` agree for almost every `x` at
one scale, they do so at every scale in `T`. -/
theorem IsDGLAPGeneratorLogScaleEquation.ae_eq_of_loKernelMatrix {c : ColorFactors}
    {Flavor : Type} [DecidableEq Flavor] [Fintype Flavor] {f g : PDF.Pdf (Species Flavor)}
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hg : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T g) (hTo : IsOpen T)
    (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hfreg : IsMomentRegular (loKernelMatrix c) αs T f)
    (hgreg : IsMomentRegular (loKernelMatrix c) αs T g)
    (hfi : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hgi : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => g j y (Real.exp τ)) x z - g j x (Real.exp τ))) volume 0 1)
    (hfplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => f j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hgplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => g j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ₀) = g i x (Real.exp τ₀))
    (i : Species Flavor) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), f i x (Real.exp τ) = g i x (Real.exp τ) := by
  have h := (hf.sub_of_loKernelMatrix c hg hfi hgi).ae_eq_zero_of_loKernelMatrix hTo hTc hα
    (hfreg.sub hgreg hTo fun i j x hx τ hτ =>
      loKernelMatrix_apply_mellinTestFunction_sub c i j hx
        (fun hx1 => hfi j x ⟨hx.1, hx1⟩ τ hτ) fun hx1 => hgi j x ⟨hx.1, hx1⟩ τ hτ)
    (fun j s hs => by
      simp only [Pi.sub_apply, CoefficientFunctional.plusConvolveIntegrand_sub_right]
      exact (hfplus j s hs).sub (hgplus j s hs)) hτ₀ hτ
    (fun j => (h₀ j).mono fun x hx => sub_eq_zero.2 hx) i
  exact h.mono fun x hx => sub_eq_zero.1 hx

end Evolution
end Factorization
end QFT
end EpsilonEridani
