/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Fourier transform on `L²` and linear isometries

The Fourier transform on `L²` of a finite-dimensional real inner product space commutes with the
composition with a linear isometry equivalence, as `Real.fourier_comp_linearIsometry` says for the
Fourier integral. In particular, the Fourier transform of a square-integrable function that is
even almost everywhere is even almost everywhere.

## Main statements

* `MeasureTheory.Lp.fourier_compMeasurePreserving_linearIsometryEquiv`: the Fourier transform on
  `L²` commutes with linear isometry equivalences.
* `MeasureTheory.Lp.fourier_apply_neg_ae_eq_of_even`: the Fourier transform on `L²` preserves
  evenness.
-/

public section

open scoped FourierTransform SchwartzMap

namespace MeasureTheory.Lp

variable {V W F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier transform on `L²` commutes with the composition with a linear isometry
equivalence. -/
theorem fourier_compMeasurePreserving_linearIsometryEquiv (A : W ≃ₗᵢ[ℝ] V)
    (f : Lp F 2 (volume : Measure V)) :
    𝓕 (compMeasurePreserving A A.measurePreserving f) =
      compMeasurePreserving A A.measurePreserving (𝓕 f) := by
  have hcomp : Continuous
      (compMeasurePreserving A A.measurePreserving : Lp F 2 (volume : Measure V) → Lp F 2 volume) :=
    (isometry_compMeasurePreserving A.measurePreserving).continuous
  -- Both sides are continuous in `f`, so it suffices to compare them on Schwartz functions.
  refine DenseRange.induction_on
    (p := fun f : Lp F 2 (volume : Measure V) ↦
      𝓕 (compMeasurePreserving A A.measurePreserving f) =
        compMeasurePreserving A A.measurePreserving (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((fourierTransformₗᵢ W F).continuous.comp hcomp)
      (hcomp.comp (fourierTransformₗᵢ V F).continuous)) fun φ ↦ ?_
  have hψ (ψ : 𝓢(V, F)) : ∀ᵐ x : V, ψ.toLp 2 volume x = ψ x := ψ.coeFn_toLp two_ne_zero volume
  have h (ψ : 𝓢(V, F)) : compMeasurePreserving A A.measurePreserving (ψ.toLp 2 volume) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv ψ).toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [coeFn_compMeasurePreserving (ψ.toLp 2 volume) A.measurePreserving,
      A.measurePreserving.quasiMeasurePreserving.ae (hψ ψ),
      SchwartzMap.coeFn_toLp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        A.toContinuousLinearEquiv ψ) two_ne_zero volume] with w h₁ h₂ h₃
    rw [h₁, h₃, Function.comp_apply, h₂]
    simp
  rw [SchwartzMap.toLpCLM_apply, h, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, h]
  congr 1
  ext w
  simp only [SchwartzMap.fourier_coe, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply]
  exact Real.fourier_comp_linearIsometry A φ w

/-- The Fourier transform on `L²` of a function that is even almost everywhere is even almost
everywhere. -/
theorem fourier_apply_neg_ae_eq_of_even {f : Lp F 2 (volume : Measure V)}
    (hf : (fun x ↦ f (-x)) =ᵐ[volume] f) :
    (fun ξ ↦ (𝓕 f : Lp F 2 (volume : Measure V)) (-ξ)) =ᵐ[volume]
      (𝓕 f : Lp F 2 (volume : Measure V)) := by
  have hN := (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving
  have hcoe (g : Lp F 2 (volume : Measure V)) :
      compMeasurePreserving _ hN g =ᵐ[volume] fun x ↦ g (-x) := by
    simpa only [LinearIsometryEquiv.coe_neg, Function.comp_def] using
      coeFn_compMeasurePreserving g hN
  have hfN : compMeasurePreserving _ hN f = f := Lp.ext ((hcoe f).trans hf)
  have h := fourier_compMeasurePreserving_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) f
  rw [hfN] at h
  exact (hcoe (𝓕 f)).symm.trans (by rw [← h])

end MeasureTheory.Lp
