/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Geometry.PathLength.Distribution
public import Physlib.SpaceAndTime.Space.Module
import EpsilonEridani.Mathematics.Geometry.Sphere.PolarExtensions
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions
import EpsilonEridani.SpaceAndTime.Space.SliceExtensions
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The path-length distribution of the uniform hard sphere

Take a nucleus to be a uniform hard sphere of radius `R`. Partons are produced uniformly in the
ball, `x ∼ volume[|closedBall 0 R]`, and move off in directions `v` drawn independently from a
law `ν` of unit vectors. This file computes the moments of the path length `ℓ` that a parton
travels to the surface:

`⟨ℓⁿ⟩ = 3 · 2ⁿ Rⁿ / ((n + 1)(n + 3))`,

so `⟨ℓ⟩ = 3R/4`, `⟨ℓ²⟩ = 4R²/5`, and the shape ratio is `⟨ℓ²⟩ / ⟨ℓ⟩² = 64/45`. This is the
three-dimensional counterpart of the uniform slab at normal incidence in
`EpsilonEridani.Nuclear.Medium.Geometry.PathLength.Distribution`, which has `⟨ℓ⟩ = L/2`,
`⟨ℓ²⟩ = L²/3` and shape ratio `4/3`. For a nuclear radius `R = r₀ A^(1/3)` it makes the
constants of the mass-number laws explicit: `⟨ℓ⟩ = (3 r₀ / 4) A^(1/3)` and
`⟨ℓ²⟩ = (4 r₀² / 5) A^(2/3)`.

The direction law does not matter. A reflection of the ball takes any direction to any other of
the same length and preserves any law of production points invariant under the linear isometries,
such as the uniform measure on the ball, so the law of the path length is the same in every
direction, and averaging over directions, isotropically or otherwise, gives the distribution of a
single fixed direction (`pathLengthDistribution_closedBall_eq_pathLengthDistribution_dirac`).

## Main results

* `map_geometricPathLength_closedBall_eq_of_norm_eq`: for a law of production points invariant
  under the linear isometries, the law of the path length through a ball about the origin in a
  direction `v` depends only on `‖v‖`.
* `pathLengthDistribution_closedBall_eq_pathLengthDistribution_dirac`: for a law of production
  points invariant under the linear isometries of a second-countable real inner product space,
  the path-length distribution through a ball about the origin for any probability law of
  directions of a common length is that of a single direction of that length.
* `pathLengthDistribution_closedBall_cond_eq_pathLengthDistribution_dirac`: the same for
  production points uniform in a ball of a finite-dimensional real inner product space.
* `moment_id_pathLengthDistribution_closedBall_cond`: for the uniform ball of radius `R` in
  `Space`, and any probability law of unit directions,
  `⟨ℓⁿ⟩ = 3 · 2ⁿ Rⁿ / ((n + 1)(n + 3))`.
* `moment_id_one_pathLengthDistribution_closedBall_cond`,
  `moment_id_two_pathLengthDistribution_closedBall_cond`: in particular `⟨ℓ⟩ = 3R/4` and
  `⟨ℓ²⟩ = 4R²/5`.
* `pathLengthShapeRatio_closedBall_cond`: its shape ratio is `⟨ℓ²⟩ / ⟨ℓ⟩² = 64/45`.

## Implementation notes

The moments are computed in the direction of the third axis of `Space`, slicing the ball into
chords parallel to it. On the chord through the point `b` of the transverse plane, of half-length
`h = √(R² - ‖b‖²)`, the path length from the point at height `z` is `h - z`. So the chord
contributes `∫_{-h}^{h} (h - z)ⁿ dz = (2h)ⁿ⁺¹ / (n + 1)`, and the plane integral of `hⁿ⁺¹` is
`Space.integral_sqrt_sq_sub_norm_sq_pow`.

## References

* A. Accardi, F. Arleo, W. K. Brooks, D. D'Enterria, V. Muccifora, *Parton propagation and
  fragmentation in QCD matter*, Riv. Nuovo Cim. 32 (2009) 439, §6.3.1, which uses the mean
  path length `3R_A/4` of a uniform nucleus of radius `R_A`.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Real

namespace EpsilonEridani
namespace Nuclear
namespace Medium
namespace Geometry

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]

section SecondCountable

variable [SecondCountableTopology F]

/-- For production points drawn from a law `μ` invariant under the linear isometries of `F`, the
law of the path length through a ball about the origin in a direction `v` depends only on `‖v‖`.
The reflection exchanging `w` and `v` preserves the ball and `μ`. -/
theorem map_geometricPathLength_closedBall_eq_of_norm_eq {μ : Measure F}
    (hμ : ∀ T : F ≃ₗᵢ[ℝ] F, μ.map T = μ) {v w : F} (h : ‖v‖ = ‖w‖) (R : ℝ) :
    μ.map (geometricPathLength (closedBall 0 R) · v) =
      μ.map (geometricPathLength (closedBall 0 R) · w) := by
  set T := (ℝ ∙ (w - v))ᗮ.reflection
  have hT : T w = v := Submodule.reflection_sub h.symm
  have hB : T ⁻¹' closedBall 0 R = closedBall 0 R := by
    rw [LinearIsometryEquiv.preimage_closedBall, map_zero]
  have hmp : MeasurePreserving T μ μ := ⟨T.continuous.measurable, hμ T⟩
  -- The path length from `T x` in direction `v = T w` through the ball is the path length from
  -- `x` in direction `w` through `T ⁻¹' closedBall 0 R = closedBall 0 R`.
  have hfun : (geometricPathLength (closedBall (0 : F) R) · v) ∘ T =
      (geometricPathLength (closedBall 0 R) · w) := by
    funext x
    rw [Function.comp_apply, ← hT]
    simpa [hB] using
      (geometricPathLength_preimage T.toLinearEquiv.toLinearMap (closedBall (0 : F) R) x w).symm
  have hm : Measurable fun x => geometricPathLength (closedBall (0 : F) R) x v :=
    measurable_id.geometricPathLength measurable_const measurableSet_closedBall
  rw [← hfun, ← Measure.map_map hm T.continuous.measurable, hmp.map_eq]

/-- For production points drawn from a law `μ` invariant under the linear isometries of `F`, the
direction law is immaterial for the path length through a ball about the origin: for any
probability law `ν` of directions of length `‖v‖`, such as the isotropic law of unit directions
when `‖v‖ = 1`, the path-length distribution is that of the single direction `v`. -/
theorem pathLengthDistribution_closedBall_eq_pathLengthDistribution_dirac {μ : Measure F}
    [SFinite μ] (hμ : ∀ T : F ≃ₗᵢ[ℝ] F, μ.map T = μ) {ν : Measure F} [IsProbabilityMeasure ν]
    {v : F} (hν : ∀ᵐ w ∂ν, ‖w‖ = ‖v‖) (R : ℝ) :
    pathLengthDistribution (closedBall 0 R) μ ν =
      pathLengthDistribution (closedBall 0 R) μ (Measure.dirac v) := by
  rw [pathLengthDistribution_dirac measurableSet_closedBall]
  exact pathLengthDistribution_eq_of_ae_map_eq measurableSet_closedBall
    (hν.mono fun w hw => map_geometricPathLength_closedBall_eq_of_norm_eq hμ hw R)

end SecondCountable

variable [FiniteDimensional ℝ F]

/-- For production points uniform in a ball about the origin, the direction law is immaterial:
for any probability law `ν` of directions of length `‖v‖`, the path-length distribution is that
of the single direction `v`. The uniform measure on the ball is invariant under the linear
isometries, which preserve the ball and the volume. -/
theorem pathLengthDistribution_closedBall_cond_eq_pathLengthDistribution_dirac {ν : Measure F}
    [IsProbabilityMeasure ν] {v : F} (hν : ∀ᵐ w ∂ν, ‖w‖ = ‖v‖) (R : ℝ) :
    pathLengthDistribution (closedBall 0 R) (volume[|closedBall (0 : F) R]) ν =
      pathLengthDistribution (closedBall 0 R) (volume[|closedBall (0 : F) R])
        (Measure.dirac v) := by
  refine pathLengthDistribution_closedBall_eq_pathLengthDistribution_dirac (fun T => ?_) hν R
  have h1 := T.measurePreserving.restrict_preimage (μa := volume) (μb := volume)
    (measurableSet_closedBall (x := (0 : F)) (ε := R))
  rw [LinearIsometryEquiv.preimage_closedBall, map_zero] at h1
  rw [ProbabilityTheory.cond]
  exact (h1.smul_measure (volume (closedBall (0 : F) R))⁻¹).map_eq

end InnerProductSpace

section Space

/-- Along the third axis of `Space`, the path length through the ball of radius `R` from the
point at height `z` on the chord through `b` is `√(R² - ‖b‖²) - z`. -/
private theorem geometricPathLength_closedBall_slice_symm {R z : ℝ} {b : Space 2}
    (hx : (Space.slice 2).symm (z, b) ∈ closedBall (0 : Space) R) :
    geometricPathLength (closedBall 0 R) ((Space.slice 2).symm (z, b)) (Space.basis 2) =
      √(R ^ 2 - ‖b‖ ^ 2) - z := by
  rw [geometricPathLength_closedBall hx (by simp)]
  simp [Space.inner_basis, Space.slice_symm_apply_self, Space.norm_slice_symm_eq,
    sq_sqrt (by positivity : 0 ≤ z ^ 2 + ‖b‖ ^ 2)]

/-- The chord through `b` parallel to the third axis contributes
`∫_{-h}^{h} (h - z)ⁿ dz = (2h)ⁿ⁺¹ / (n + 1)`, `h = √(R² - ‖b‖²)`, to the `n`-th power of the path
length integrated over the ball; this vanishes when the line misses the ball. -/
private theorem integral_indicator_geometricPathLength_slice_symm {R : ℝ} (hR : 0 ≤ R) (n : ℕ)
    (b : Space 2) :
    ∫ z, (closedBall (0 : Space) R).indicator
        (fun x => geometricPathLength (closedBall 0 R) x (Space.basis 2) ^ n)
        ((Space.slice 2).symm (z, b)) =
      2 ^ (n + 1) * √(R ^ 2 - ‖b‖ ^ 2) ^ (n + 1) / (n + 1) := by
  rcases le_or_gt ‖b‖ R with hb | hb
  · set h := √(R ^ 2 - ‖b‖ ^ 2)
    have hh : -h ≤ h := by linarith [sqrt_nonneg (R ^ 2 - ‖b‖ ^ 2)]
    -- The line meets the ball in the chord `|z| ≤ h`, where the path length is `h - z`.
    have hchord : EqOn (fun z => geometricPathLength (closedBall 0 R)
        ((Space.slice 2).symm (z, b)) (Space.basis 2) ^ n) (fun z => (h - z) ^ n) (Icc (-h) h) :=
      fun z hz => by
        dsimp only
        rw [geometricPathLength_closedBall_slice_symm
          (mem_closedBall_zero_iff.2 ((Space.norm_slice_symm_le_iff 2 hb z).2 hz))]
    rw [Space.indicator_closedBall_slice_symm 2 hb, integral_indicator measurableSet_Icc,
      setIntegral_congr_fun measurableSet_Icc hchord, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_comp_sub_left
      (fun z => z ^ n)]
    simp [integral_pow]
    ring
  · -- The line misses the ball, and the half-chord `√(R² - ‖b‖²)` is `0`.
    have hmiss (z : ℝ) : (Space.slice 2).symm (z, b) ∉ closedBall (0 : Space) R := by
      rw [mem_closedBall_zero_iff, not_le]
      exact hb.trans_le (Space.norm_left_le_norm_slice_symm 2 z b)
    have hrad : R ^ 2 - ‖b‖ ^ 2 ≤ 0 := by nlinarith
    simp [indicator_of_notMem (hmiss _), sqrt_eq_zero'.2 hrad]

/-- The integral over the ball of radius `R` of the `n`-th power of the path length along the
third axis, `2ⁿ⁺² π Rⁿ⁺³ / ((n + 1)(n + 3))`: Fubini over the chords parallel to that axis. -/
private theorem setIntegral_closedBall_geometricPathLength_pow {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∫ x in closedBall (0 : Space) R, geometricPathLength (closedBall 0 R) x (Space.basis 2) ^ n =
      2 ^ (n + 2) * π * R ^ (n + 3) / ((n + 1) * (n + 3)) := by
  -- The integrand is bounded by `(diam B)ⁿ` on the ball, hence integrable.
  have hint : Integrable ((closedBall (0 : Space) R).indicator
      fun x => geometricPathLength (closedBall 0 R) x (Space.basis 2) ^ n) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    refine Measure.integrableOn_of_bounded (M := diam (closedBall (0 : Space) R) ^ n)
      measure_closedBall_lt_top.ne ?_ (ae_of_all _ fun x => ?_)
    · exact ((measurable_id.geometricPathLength measurable_const
        measurableSet_closedBall).pow_const n).aestronglyMeasurable
    · rw [norm_pow, Real.norm_of_nonneg (geometricPathLength_nonneg _ _ _)]
      exact pow_le_pow_left₀ (geometricPathLength_nonneg _ _ _)
        (geometricPathLength_le_diam isBounded_closedBall (by simp)) n
  rw [← integral_indicator measurableSet_closedBall, ← Space.integral_integral_slice_symm hint 2]
  simp_rw [integral_indicator_geometricPathLength_slice_symm hR n]
  rw [integral_div, integral_const_mul, Space.integral_sqrt_sq_sub_norm_sq_pow hR n]
  field_simp
  ring

/-- The moments of the path length through the uniform hard sphere of radius `R > 0`, for
production points uniform in the ball and any probability law `ν` of unit directions (for
instance the isotropic one): `⟨ℓⁿ⟩ = 3 · 2ⁿ Rⁿ / ((n + 1)(n + 3))`. -/
theorem moment_id_pathLengthDistribution_closedBall_cond {R : ℝ} (hR : 0 < R)
    {ν : Measure Space} [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (n : ℕ) :
    moment id n (pathLengthDistribution (closedBall (0 : Space) R)
      (volume[|closedBall (0 : Space) R]) ν) = 3 * 2 ^ n * R ^ n / ((n + 1) * (n + 3)) := by
  have he : ‖Space.basis (d := 3) 2‖ = 1 := by simp
  have hm : Measurable fun x => geometricPathLength (closedBall (0 : Space) R) x (Space.basis 2) :=
    measurable_id.geometricPathLength measurable_const measurableSet_closedBall
  rw [pathLengthDistribution_closedBall_cond_eq_pathLengthDistribution_dirac
      (hν.mono fun v hv => hv.trans he.symm),
    pathLengthDistribution_dirac measurableSet_closedBall, moment_def]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_map hm.aemeasurable (by fun_prop), ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_closedBall_geometricPathLength_pow hR.le, ENNReal.toReal_inv, ← measureReal_def,
    Space.volume_real_closedBall_three _ hR.le, smul_eq_mul]
  field_simp
  ring

/-- The mean path length through the uniform hard sphere of radius `R > 0`, for production points
uniform in the ball and any probability law `ν` of unit directions: `⟨ℓ⟩ = 3R/4`. -/
theorem moment_id_one_pathLengthDistribution_closedBall_cond {R : ℝ} (hR : 0 < R)
    {ν : Measure Space} [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    moment id 1 (pathLengthDistribution (closedBall (0 : Space) R)
      (volume[|closedBall (0 : Space) R]) ν) = 3 * R / 4 := by
  rw [moment_id_pathLengthDistribution_closedBall_cond hR hν]
  norm_num
  ring

/-- The mean squared path length through the uniform hard sphere of radius `R > 0`, for
production points uniform in the ball and any probability law `ν` of unit directions:
`⟨ℓ²⟩ = 4R²/5`. -/
theorem moment_id_two_pathLengthDistribution_closedBall_cond {R : ℝ} (hR : 0 < R)
    {ν : Measure Space} [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    moment id 2 (pathLengthDistribution (closedBall (0 : Space) R)
      (volume[|closedBall (0 : Space) R]) ν) = 4 * R ^ 2 / 5 := by
  rw [moment_id_pathLengthDistribution_closedBall_cond hR hν]
  norm_num
  ring

/-- The shape ratio of the uniform hard sphere, for production points uniform in the ball and any
probability law of unit directions, is `⟨ℓ²⟩ / ⟨ℓ⟩² = (4R²/5) / (3R/4)² = 64/45`. -/
theorem pathLengthShapeRatio_closedBall_cond {R : ℝ} (hR : 0 < R) {ν : Measure Space}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    pathLengthShapeRatio (closedBall (0 : Space) R) (volume[|closedBall (0 : Space) R]) ν =
      64 / 45 := by
  rw [pathLengthShapeRatio_def, moment_id_two_pathLengthDistribution_closedBall_cond hR hν,
    moment_id_one_pathLengthDistribution_closedBall_cond hR hν]
  field_simp
  norm_num

end Space

end Geometry
end Medium
end Nuclear
end EpsilonEridani
