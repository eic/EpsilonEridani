/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Collinear
public import EpsilonEridani.Particles.Parton.PDF.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!

# DGLAP Evolution Core

## i. Overview

This module introduces the collinear splitting kernels, the DGLAP evolution operator, and
the DGLAP evolution equation in the logarithmic scale variable `τ = log Q2`.

The equation formalized here is

`∂ f i x τ / ∂ τ = (αs (exp τ) / (2 * π)) * ∑ j, ∫_x^1 (dz / z) * P i j (x / z) (exp τ)
  * f j z (exp τ)`,

a coupled system of integro-differential equations, one per flavor channel.

## ii. Key results

- `Convolution.collinearKernel` turns a one-variable splitting function into a `Convolution.Kernel`,
  supplying the collinear Jacobian `1 / z` and the support restriction `x ≤ z`.
- `dglapOperator` is the flavor-summed collinear convolution of the splitting kernels with
  the parton densities.
- `dglapOperator_add` and `dglapOperator_const_mul` are its linearity in the densities.
- `IsDGLAPLogScaleEquation` is the DGLAP evolution equation, stated with `HasDerivAt` in
  `τ = log Q2`.
- `integratedCouplingLogScale` is the integral of the prefactor `a τ / (2 * π)` of a log-scale
  coupling `a` (for a running coupling `αs`, `a τ = αs (exp τ)`) between two log scales; for a
  continuous, positive `a` it is strictly increasing (`strictMono_integratedCouplingLogScale`),
  hence injective, so it can serve as an evolution variable on its range.
  `hasDerivWithinAt_integratedCouplingLogScale` is its derivative within an interval of log scales
  on which `a` is continuous, one-sided at an endpoint.
- `IsDGLAPFixedPoint` is the scale-local fixed-point condition that
  `IsDGLAPLogScaleEquation` used to assert before this module was corrected; it is retained
  under a name that describes it.

## iii. Conventions

- `αs` is the standard strong coupling, as constructed by
  `EpsilonEridani.QFT.QCD.oneLoopAlphaS`, whose one-loop normalization uses
  `β₀ = 11 / 3 * C_A - 4 / 3 * T_F * n_F` (`EpsilonEridani.QFT.QCD.beta0`). The conventional
  prefactor `αs / (2 * π)` of the DGLAP equation is carried by `dglapRhsLogScale`. Before
  this module was corrected the factor `1 / (2 * π)` was absent altogether.
- The last two real arguments of `SplittingKernel` are the momentum-fraction ratio
  `y = x / z` and the scale `Q2`; they are *not* the pair `(x, z)`. The collinear structure
  in `(x, z)` — the Jacobian and the support restriction — is supplied by
  `Convolution.collinearKernel`,
  not by the kernel data. This differs from the earlier reading of the same type, under
  which `dglapOperator` was the general integral operator on `[0, 1]` with no Jacobian and
  no support restriction.
- Splitting kernels here are ordinary functions. The physical leading-order kernels contain
  a `1 / (1 - y)` plus-distribution and a `δ (1 - y)` term, which `Convolution.convolveAt`
  cannot represent, since it integrates an ordinary function against Lebesgue measure.
  Every statement in this module is therefore about integrable kernels. The distributional
  kernels live in `EpsilonEridani.QFT.Factorization.Evolution.KernelForm`
  (`Evolution/Kernel/NormalForm.lean`), which pairs a kernel in normal form with test
  functions. They act on densities through `dglapGenerator` (`Evolution/Generator.lean`), the
  generator of a matrix of coefficient functionals, which agrees with `dglapOperator` on
  integrable kernels (`dglapGenerator_ofRegular_eq_dglapOperator`).

## iv. Table of contents

- A. Splitting kernels and the collinear convolution kernel
- B. The DGLAP operator
  - B.1. Definition and the zero-kernel case
  - B.2. Linearity in the parton densities
- C. The running coupling and the right-hand side
- D. The evolution equation
- E. A general analysis input

-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

variable {Flavor : Type}

/-! ## A. Splitting kernels and the collinear convolution kernel -/

/-- Splitting kernels `P i j y Q2` for DGLAP evolution.

`P i j` is the splitting function for the transition `j → i`, evaluated at the
momentum-fraction ratio `y = x / z` of the daughter to the parent parton and at the scale
`Q2` (the scale dependence is the perturbative expansion in `αs (Q2)`). The collinear
convolution structure is not part of this datum; it is supplied by `Convolution.collinearKernel`. -/
abbrev SplittingKernel (Flavor : Type) : Type := Flavor → Flavor → ℝ → ℝ → ℝ

/-! ## B. The DGLAP operator -/

/-! ### B.1. Definition and the zero-kernel case -/

/-- The integrand of the `j → i` channel of `dglapOperator`, as a function of the
integration variable `z`.

Naming this integrand keeps the integrability hypotheses of the linearity lemmas readable;
`dglapOperator` is a Bochner integral, so its linearity in the densities is conditional on
integrability of exactly this function. -/
def dglapIntegrand
    (P : SplittingKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i j : Flavor) (x Q2 z : ℝ) : ℝ :=
  Convolution.integrand (Convolution.collinearKernel (fun y => P i j y Q2))
    (fun z' => f j z' Q2) x z

/-- The DGLAP convolution operator acting on flavor channel `i`:

`dglapOperator P f i x Q2 = ∑ j, ∫_x^1 (dz / z) * P i j (x / z) Q2 * f j z Q2`,

the flavor-summed collinear convolution of the splitting kernels with the parton densities,
including the Jacobian `1 / z` and the support restriction `x ≤ z` carried by
`Convolution.collinearKernel`.

The conventional prefactor `αs / (2 * π)` is *not* included here; it is supplied by
`dglapRhsLogScale`. -/
def dglapOperator [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ) : ℝ :=
  ∑ j, Convolution.convolveAt (Convolution.collinearKernel (fun y => P i j y Q2))
    (fun z => f j z Q2) x

/-- The DGLAP operator in terms of its named integrand. -/
lemma dglapOperator_eq_sum_integral [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ) :
    dglapOperator P f i x Q2
      = ∑ j, ∫ z in Set.Icc (0 : ℝ) 1, dglapIntegrand P f i j x Q2 z :=
  rfl

/-- The operator vanishes for identically zero splitting kernels. -/
lemma dglapOperator_zero_kernel [Fintype Flavor]
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ) :
    dglapOperator (fun _ _ _ _ => 0) f i x Q2 = 0 := by
  have h : ∀ j : Flavor,
      Convolution.convolveAt (Convolution.collinearKernel (fun _ => (0 : ℝ)))
        (fun z => f j z Q2) x = 0 := by
    intro j
    refine Convolution.convolveAt_eq_zero_of_integrand_zero _ _ _ ?_
    intro z
    simp [Convolution.integrand, Convolution.collinearKernel]
  simp [dglapOperator, h]

/-! ### B.2. Linearity in the parton densities

Linearity of `dglapOperator` in the densities is the hypothesis every later proof needs
(it is what makes the moment-space system linear, hence globally well posed). Additivity
carries integrability hypotheses because `Convolution.convolveAt` is a Bochner integral and
`∫ (g₁ + g₂) = ∫ g₁ + ∫ g₂` fails without them; scalar multiplication does not. -/

/-- Additivity of the DGLAP operator in the parton densities. -/
lemma dglapOperator_add [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (f g : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ)
    (hf : ∀ j, MeasureTheory.IntegrableOn
      (fun z => dglapIntegrand P f i j x Q2 z) (Set.Icc (0 : ℝ) 1))
    (hg : ∀ j, MeasureTheory.IntegrableOn
      (fun z => dglapIntegrand P g i j x Q2 z) (Set.Icc (0 : ℝ) 1)) :
    dglapOperator P (fun j y Q => f j y Q + g j y Q) i x Q2
      = dglapOperator P f i x Q2 + dglapOperator P g i x Q2 := by
  have hchan : ∀ j : Flavor,
      Convolution.convolveAt (Convolution.collinearKernel (fun y => P i j y Q2))
          (fun z => f j z Q2 + g j z Q2) x
        = Convolution.convolveAt (Convolution.collinearKernel (fun y => P i j y Q2))
            (fun z => f j z Q2) x
          + Convolution.convolveAt (Convolution.collinearKernel (fun y => P i j y Q2))
            (fun z => g j z Q2) x := by
    intro j
    have hpt : ∀ z : ℝ,
        Convolution.integrand (Convolution.collinearKernel (fun y => P i j y Q2))
            (fun z' => f j z' Q2 + g j z' Q2) x z
          = dglapIntegrand P f i j x Q2 z + dglapIntegrand P g i j x Q2 z := by
      intro z
      simp [dglapIntegrand, Convolution.integrand, mul_add]
    simp only [Convolution.convolveAt, hpt]
    exact MeasureTheory.integral_add (hf j) (hg j)
  simp only [dglapOperator, hchan, Finset.sum_add_distrib]

/-- Homogeneity of the DGLAP operator in the parton densities. -/
lemma dglapOperator_const_mul [Fintype Flavor]
    (P : SplittingKernel Flavor) (c : ℝ)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ) :
    dglapOperator P (fun j y Q => c * f j y Q) i x Q2 = c * dglapOperator P f i x Q2 := by
  have hchan : ∀ j : Flavor,
      Convolution.convolveAt (Convolution.collinearKernel (fun y => P i j y Q2))
          (fun z => c * f j z Q2) x
        = c * Convolution.convolveAt (Convolution.collinearKernel (fun y => P i j y Q2))
            (fun z => f j z Q2) x := by
    intro j
    have hpt : ∀ z : ℝ,
        Convolution.integrand (Convolution.collinearKernel (fun y => P i j y Q2))
            (fun z' => c * f j z' Q2) x z
          = c • dglapIntegrand P f i j x Q2 z := by
      intro z
      simp [dglapIntegrand, Convolution.integrand, smul_eq_mul]
      ring
    have hsmul : ∫ z in Set.Icc (0 : ℝ) 1, c • dglapIntegrand P f i j x Q2 z
        = c • ∫ z in Set.Icc (0 : ℝ) 1, dglapIntegrand P f i j x Q2 z :=
      MeasureTheory.integral_smul _ _
    simp only [Convolution.convolveAt, hpt]
    -- The preceding `simp only` unfolds `convolveAt`, so the goal now speaks of
    -- `Convolution.integrand (Convolution.collinearKernel ...) ...`, whereas `hsmul` is stated in
    -- terms of `dglapIntegrand`. Those are the same by definition of `dglapIntegrand`,
    -- so unfold it here too and the two sides meet.
    simpa [smul_eq_mul, dglapIntegrand] using hsmul
  simp only [dglapOperator, hchan]
  rw [Finset.mul_sum]

/-! ## C. The running coupling and the right-hand side -/

/-- Running coupling profile used by the evolution equation, as a function of `Q2`. -/
abbrev RunningCoupling : Type := ℝ → ℝ

/-- The right-hand side of the DGLAP equation in the log-scale variable `τ = log Q2`:

`dglapRhsLogScale P αs f i x τ = (αs (exp τ) / (2 * π)) * dglapOperator P f i x (exp τ)`.

The prefactor `1 / (2 * π)` is the conventional one, paired with `αs` normalized as the
standard strong coupling (`EpsilonEridani.QFT.QCD.oneLoopAlphaS`, one-loop coefficient
`EpsilonEridani.QFT.QCD.beta0`). The literature also uses `αs / (4 * π)` and
`a_s = αs / (4 * π)`, which rescale the splitting kernels by factors of two; the choice
here must be respected by any concrete kernel supplied for `P`. -/
def dglapRhsLogScale [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (αs : RunningCoupling)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x τ : ℝ) : ℝ :=
  αs (Real.exp τ) / (2 * Real.pi) * dglapOperator P f i x (Real.exp τ)

/-- The right-hand side vanishes for identically zero splitting kernels. -/
lemma dglapRhsLogScale_zero_kernel [Fintype Flavor]
    (αs : RunningCoupling)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x τ : ℝ) :
    dglapRhsLogScale (fun _ _ _ _ => 0) αs f i x τ = 0 := by
  simp [dglapRhsLogScale, dglapOperator_zero_kernel]

/-- The right-hand side vanishes for identically zero coupling. -/
lemma dglapRhsLogScale_zero_coupling [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (i : Flavor) (x τ : ℝ) :
    dglapRhsLogScale P (fun _ => 0) f i x τ = 0 := by
  simp [dglapRhsLogScale]

/-- The integrated coupling from log scale `τ₀` to log scale `τ` of a coupling `a` given as a
function of the log scale `τ = log Q2`,

`integratedCouplingLogScale a τ₀ τ = ∫ s in τ₀..τ, a s / (2π)`.

For a running coupling `αs` of `Q2` the log-scale coupling is `a = fun τ => αs (exp τ)`. It is the
evolution variable of DGLAP evolution in moment space: in it the coefficient matrix of the
moment-space system becomes the constant anomalous-dimension matrix.

The definition is opaque outside this module; unfold it with `integratedCouplingLogScale_def`. -/
@[no_expose] def integratedCouplingLogScale (a : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ :=
  ∫ s in τ₀..τ, a s / (2 * Real.pi)

/-- The integrated coupling unfolded to its defining interval integral. -/
lemma integratedCouplingLogScale_def (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    integratedCouplingLogScale a τ₀ τ = ∫ s in τ₀..τ, a s / (2 * Real.pi) := (rfl)

/-- The integrated coupling over an empty scale interval vanishes. -/
@[simp]
lemma integratedCouplingLogScale_self (a : ℝ → ℝ) (τ : ℝ) :
    integratedCouplingLogScale a τ τ = 0 := by
  rw [integratedCouplingLogScale_def, intervalIntegral.integral_same]

/-- The integrated coupling of a continuous log-scale coupling is additive over adjacent scale
intervals. -/
lemma integratedCouplingLogScale_add_adjacent {a : ℝ → ℝ} (ha : Continuous a) (τ₀ τ₁ τ₂ : ℝ) :
    integratedCouplingLogScale a τ₀ τ₁ + integratedCouplingLogScale a τ₁ τ₂ =
      integratedCouplingLogScale a τ₀ τ₂ := by
  have h := ha.div_const (2 * Real.pi)
  simp only [integratedCouplingLogScale_def]
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
    (h.intervalIntegrable _ _)

/-- Reversing the scale interval reverses the sign of the integrated coupling. -/
lemma integratedCouplingLogScale_swap (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    integratedCouplingLogScale a τ τ₀ = -integratedCouplingLogScale a τ₀ τ := by
  simp only [integratedCouplingLogScale_def]
  exact intervalIntegral.integral_symm τ₀ τ

/-- For a log-scale coupling continuous on an interval `T` of log scales, stated as an
order-connected set, such as the scales above a Landau pole or those on one side of a flavour
threshold, the integrated coupling from `τ₀ ∈ T` has derivative `a τ / (2π)` in its upper limit
within `T` at every `τ ∈ T`. At an endpoint of `T` the derivative is one-sided. -/
lemma hasDerivWithinAt_integratedCouplingLogScale {a : ℝ → ℝ} {T : Set ℝ} (hT : T.OrdConnected)
    (ha : ContinuousOn a T) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T) :
    HasDerivWithinAt (integratedCouplingLogScale a τ₀) (a τ / (2 * Real.pi)) T τ := by
  have ha' : ContinuousOn (fun s => a s / (2 * Real.pi)) T := ha.div_const _
  have hi : IntervalIntegrable (fun s => a s / (2 * Real.pi)) MeasureTheory.volume τ₀ τ :=
    (ha'.mono (hT.uIcc_subset hτ₀ hτ)).intervalIntegrable
  rw [funext (integratedCouplingLogScale_def a τ₀)]
  -- The fundamental theorem of calculus applies on either side of `τ`; a side on which `T` has no
  -- other point contributes nothing.
  have hr : HasDerivWithinAt (fun u => ∫ s in τ₀..u, a s / (2 * Real.pi)) (a τ / (2 * Real.pi))
      (T ∩ Set.Ici τ) τ := by
    by_cases h : ∃ r ∈ T, τ < r
    · obtain ⟨r, hr, hτr⟩ := h
      have hle : nhdsWithin τ (Set.Ioi τ) ≤ nhdsWithin τ T :=
        (nhdsWithin_Ioc_eq_nhdsGT hτr).symm.trans_le
          (nhdsWithin_mono _ (Set.Ioc_subset_Icc_self.trans (hT.out hτ hr)))
      exact (intervalIntegral.integral_hasDerivWithinAt_right hi
        ((ha'.stronglyMeasurableAtFilter_nhdsWithin hT.measurableSet τ).filter_mono hle)
        ((ha' τ hτ).mono_left hle)).mono Set.inter_subset_right
    · have hs : T ∩ Set.Ici τ ⊆ {τ} := fun r hr =>
        le_antisymm (not_lt.1 fun hlt => h ⟨r, hr.1, hlt⟩) hr.2
      exact HasFDerivWithinAt.singleton.mono hs
  have hl : HasDerivWithinAt (fun u => ∫ s in τ₀..u, a s / (2 * Real.pi)) (a τ / (2 * Real.pi))
      (T ∩ Set.Iic τ) τ := by
    by_cases h : ∃ r ∈ T, r < τ
    · obtain ⟨r, hr, hrτ⟩ := h
      have hle : nhdsWithin τ (Set.Iic τ) ≤ nhdsWithin τ T :=
        (nhdsWithin_Icc_eq_nhdsLE hrτ).symm.trans_le (nhdsWithin_mono _ (hT.out hr hτ))
      exact (intervalIntegral.integral_hasDerivWithinAt_right hi
        ((ha'.stronglyMeasurableAtFilter_nhdsWithin hT.measurableSet τ).filter_mono hle)
        ((ha' τ hτ).mono_left hle)).mono Set.inter_subset_right
    · have hs : T ∩ Set.Iic τ ⊆ {τ} := fun r hr =>
        le_antisymm hr.2 (not_lt.1 fun hlt => h ⟨r, hr.1, hlt⟩)
      exact HasFDerivWithinAt.singleton.mono hs
  refine (hr.union hl).mono fun s hs => ?_
  exact (le_total τ s).imp (fun h => ⟨hs, h⟩) fun h => ⟨hs, h⟩

/-- The integrated coupling of a continuous log-scale coupling has derivative `a τ / (2π)` in
its upper limit. -/
lemma hasDerivAt_integratedCouplingLogScale {a : ℝ → ℝ} (ha : Continuous a) (τ₀ τ : ℝ) :
    HasDerivAt (fun τ => integratedCouplingLogScale a τ₀ τ) (a τ / (2 * Real.pi)) τ := by
  simpa only [integratedCouplingLogScale_def] using
    ((ha.div_const (2 * Real.pi)).integral_hasStrictDerivAt τ₀ τ).hasDerivAt

/-- For a continuous, everywhere positive log-scale coupling, the integrated coupling is
strictly increasing in its upper limit, hence injective, so it can serve as an evolution
variable on its range. -/
lemma strictMono_integratedCouplingLogScale {a : ℝ → ℝ} (ha : Continuous a) (hpos : ∀ τ, 0 < a τ)
    (τ₀ : ℝ) : StrictMono (integratedCouplingLogScale a τ₀) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_integratedCouplingLogScale ha τ₀) fun τ =>
    div_pos (hpos τ) (by positivity)

/-! ## D. The evolution equation -/

/-- The DGLAP *fixed-point* condition: at every scale the parton densities equal their own
convolution against the splitting kernels,

`f i x (exp τ) = dglapRhsLogScale P αs f i x τ`.

This is the predicate that carried the name `IsDGLAPLogScaleEquation` before this module was
corrected. It contains no derivative and is **not** the DGLAP evolution equation: it is a
scale-local fixed-point condition, with a much smaller solution set. It is retained under a
name that describes it because it is the statement the pre-existing zero-density example was
actually about. New developments should use `IsDGLAPLogScaleEquation`. -/
def IsDGLAPFixedPoint [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (αs : RunningCoupling)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) : Prop :=
  ∀ i x τ, f i x (Real.exp τ) = dglapRhsLogScale P αs f i x τ

/-- The DGLAP evolution equation in the log-scale variable `τ = log Q2`: for every flavor
`i` and momentum fraction `x`, the function `s ↦ f i x (exp s)` is differentiable at every
`τ` with derivative the convolution right-hand side,

`∂ f i x τ / ∂ τ = (αs (exp τ) / (2 * π)) * ∑ j, ∫_x^1 (dz / z) * P i j (x / z) (exp τ)
  * f j z (exp τ)`.

The derivative is taken with respect to `τ = log Q2`, matching the name: the density
`EpsilonEridani.Particles.Parton.PDF.Pdf` carries `Q2`, so the composition with `Real.exp` is the
function that has the derivative, and the `exp` is kept explicit rather than introducing a
second density type. -/
def IsDGLAPLogScaleEquation [Fintype Flavor]
    (P : SplittingKernel Flavor)
    (αs : RunningCoupling)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) : Prop :=
  ∀ i x τ, HasDerivAt (fun s => f i x (Real.exp s)) (dglapRhsLogScale P αs f i x τ) τ

/-- A solution of the DGLAP equation is differentiable in `τ = log Q2`. -/
lemma differentiable_of_isDGLAPLogScaleEquation [Fintype Flavor]
    {P : SplittingKernel Flavor} {αs : RunningCoupling}
    {f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor}
    (h : IsDGLAPLogScaleEquation P αs f) (i : Flavor) (x : ℝ) :
    Differentiable ℝ (fun s => f i x (Real.exp s)) :=
  fun τ => (h i x τ).differentiableAt

/-- The `deriv` form of the DGLAP equation. -/
lemma deriv_of_isDGLAPLogScaleEquation [Fintype Flavor]
    {P : SplittingKernel Flavor} {αs : RunningCoupling}
    {f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor}
    (h : IsDGLAPLogScaleEquation P αs f) (i : Flavor) (x τ : ℝ) :
    deriv (fun s => f i x (Real.exp s)) τ = dglapRhsLogScale P αs f i x τ :=
  (h i x τ).deriv

/-! ## E. A general analysis input

The results below need one standard consequence of the mean value theorem: a function on
`ℝ` with vanishing derivative everywhere is constant. It is stated here rather than used
inline so that there is a single place to substitute the mathlib lemma. -/

/-- A function on `ℝ` with values in a real normed space and vanishing derivative
everywhere is constant.

This is `is_const_of_deriv_eq_zero` (`Mathlib/Analysis/Calculus/MeanValue.lean`), whose
ambient context is `[RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]`; with `𝕜 = ℝ` that
matches the generality stated here, so no separate normed-space argument via
`constant_of_has_deriv_right_zero` is needed. Differentiability comes from
`HasDerivAt.differentiableAt` and the vanishing derivative from `HasDerivAt.deriv`. -/
lemma eq_of_hasDerivAt_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (h : ∀ t : ℝ, HasDerivAt g 0 t) (τ₁ τ₂ : ℝ) :
    g τ₁ = g τ₂ :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) τ₁ τ₂

end Evolution
end Factorization
end QFT
end EpsilonEridani
