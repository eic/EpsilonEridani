/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise expansion of orthogonal projections in L²

On a compact space with a finite measure positive on nonempty open sets, a continuous
representative of an `L²` class is unique. This lets us evaluate an orthogonal projection
pointwise using continuous representatives of the vectors of a finite orthonormal basis.
-/

public section

open MeasureTheory

namespace EpsilonEridani

/-- If `g` represents the orthogonal projection of `f` onto `K`, its value at `x` is the
sum of the Fourier coefficients of `f` times the continuous basis representatives at `x`. -/
theorem sum_mul_integral_eq_of_eq_starProjection
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {K : Submodule ℝ (Lp ℝ 2 ν)} [K.HasOrthogonalProjection]
    {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ K}
    (Y : ι → C(X, ℝ)) (hY : ∀ i, ContinuousMap.toLp 2 ν ℝ (Y i) = b i)
    {f g : C(X, ℝ)} (hg : ContinuousMap.toLp 2 ν ℝ g =
      K.starProjection (ContinuousMap.toLp 2 ν ℝ f)) (x : X) :
    ∑ i, Y i x * ∫ y, Y i y * f y ∂ν = g x := by
  have he : ∑ i, (∫ y, Y i y * f y ∂ν) • Y i = g := by
    apply ContinuousMap.toLp_injective ν (p := 2) (𝕜 := ℝ)
    rw [hg, Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
    simp [map_sum, ← hY, ContinuousMap.inner_toLp, mul_comm]
  simpa [ContinuousMap.sum_apply, mul_comm] using DFunLike.congr_fun he x

end EpsilonEridani
