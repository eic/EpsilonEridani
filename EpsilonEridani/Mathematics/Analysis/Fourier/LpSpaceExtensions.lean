/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform on `L²` and linear maps

The Fourier transform on `L²` of a finite-dimensional real inner product space commutes with the
composition with a linear isometry equivalence, as `Real.fourier_comp_linearIsometry` says for the
Fourier integral. In particular, the Fourier transform of a square-integrable function that is
even almost everywhere is even almost everywhere. It also commutes with a continuous linear map
applied to the values of the function.

## Main statements

* `MeasureTheory.Lp.fourier_compMeasurePreserving_linearIsometryEquiv`: the Fourier transform on
  `L²` commutes with linear isometry equivalences.
* `MeasureTheory.Lp.fourier_apply_neg_ae_eq_of_even`: the Fourier transform on `L²` preserves
  evenness.
* `MeasureTheory.Lp.fourier_compLpL`: the Fourier transform on `L²` commutes with a continuous
  linear map applied to the values.

## Implementation notes

`MeasureTheory.Lp.fourier_compLpL` is also in TauCeti, as `MeasureTheory.Lp.fourier_compLp` in
`TauCeti.Analysis.Fourier.Postcomposition`. That module cannot be imported together with
`Physlib.Mathematics.ForMathlib.HasTemperateGrowth`, because its dependency
`TauCeti.Analysis.Distribution.TemperateGrowth` declares `Function.HasTemperateGrowth.prod` too.
The Schwartz-level step of its proof is `ContinuousLinearMap.fourier_comp`, imported from
`TauCeti.Analysis.Fourier.Continuous`, which has no such dependency.

`MeasureTheory.Lp.fourier_compLpL` is not a `simp` lemma: its left-hand side is not in
`simp`-normal form, because `ContinuousLinearMap.compLpL_apply`, a `simp` lemma of TauCeti, rewrites
`L.compLpL p μ f` to `L.compLp f`. -/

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
    (isClosed_eq (FourierTransform.continuous_fourier.comp hcomp)
      (hcomp.comp FourierTransform.continuous_fourier)) fun φ ↦ ?_
  have h (ψ : 𝓢(V, F)) : compMeasurePreserving A A.measurePreserving (ψ.toLp 2 volume) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv ψ).toLp 2 volume := by
    rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero, SchwartzMap.toLp_of_ne_zero _ two_ne_zero,
      Lp.toLp_compMeasurePreserving]
    exact MemLp.toLp_congr _ _ (.of_forall fun w ↦ by simp)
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

/-- The Fourier transform on `L²` commutes with a continuous linear map applied to the values. -/
theorem fourier_compLpL {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure V)) :
    𝓕 (L.compLpL 2 volume f) = L.compLpL 2 volume (𝓕 f) := by
  -- Both sides are continuous in `f`, so it suffices to compare them on Schwartz functions.
  refine DenseRange.induction_on
    (p := fun f : Lp F 2 (volume : Measure V) ↦
      𝓕 (L.compLpL 2 volume f) = L.compLpL 2 volume (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (FourierTransform.continuous_fourier.comp (L.compLpL 2 volume).continuous)
      ((L.compLpL 2 volume).continuous.comp FourierTransform.continuous_fourier)) fun φ ↦ ?_
  have h (ψ : 𝓢(V, F)) : L.compLpL 2 volume (ψ.toLp 2 volume) =
      (ψ.postcompCLM L).toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [L.coeFn_compLpL (ψ.toLp 2 volume), ψ.coeFn_toLp two_ne_zero volume,
      (ψ.postcompCLM L).coeFn_toLp two_ne_zero volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, SchwartzMap.postcompCLM_apply]
  rw [SchwartzMap.toLpCLM_apply, h, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, h]
  congr 1
  ext w
  simp only [SchwartzMap.fourier_coe, SchwartzMap.postcompCLM_apply]
  exact L.fourier_comp φ.integrable w

end MeasureTheory.Lp
