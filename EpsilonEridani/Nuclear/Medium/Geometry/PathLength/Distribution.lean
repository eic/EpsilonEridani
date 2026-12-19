/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Probability.Moments.Variance
public import EpsilonEridani.Nuclear.Medium.Geometry.PathLength.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Probability.Distributions.Uniform.Affine
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The path-length distribution of a medium

A parton produced in a nucleus at a random point `x`, drawn from a production-point measure `μ`,
and moving in a random direction `v`, drawn independently from a direction measure `ν`, traverses
the random geometric path length `geometricPathLength S x v` through the support `S` of the
nuclear density. Its law, the push-forward of `μ.prod ν` under the path-length functional, is the
*path-length distribution* `pathLengthDistribution S μ ν`. For semi-inclusive deep inelastic
scattering `μ` is the nuclear density weighted by the flux of the probe, which is uniform to
leading order, and `ν` is the uniform measure on unit directions.

A path-length-dependent quantity is averaged over the geometry by integrating it against this
distribution, its *geometry average* (`integral_pathLengthDistribution`); the first two moments of
the distribution are `⟨ℓ⟩ = moment id 1 _` and `⟨ℓ²⟩ = moment id 2 _`. Geometry averaging does not
commute with a nonlinear function of the path length: when the path-length distribution is a
probability measure, for a quadratic `a ℓ² + b ℓ + c` the discrepancy is exactly `a` times the
variance `⟨ℓ²⟩ - ⟨ℓ⟩²` (`integral_quadratic_pathLengthDistribution_sub_eq_mul_moment_two_sub`),
which is the general fact `EpsilonEridani.ProbabilityTheory.integral_quadratic_sub_eq_mul_variance`
applied to the law `pathLengthDistribution S μ ν` and the random variable `id`. The dimensionless
ratio `⟨ℓ²⟩ / ⟨ℓ⟩²`, `pathLengthShapeRatio`, depends on the geometry only through its shape:
dilating the nucleus and the production points by `r > 0` multiplies the `n`-th moment by `rⁿ`
(`moment_id_pathLengthDistribution_smul`) and leaves the ratio unchanged
(`pathLengthShapeRatio_smul`). With the nuclear radius `R ∝ A^(1/3)` this gives `⟨ℓ⟩ ∝ A^(1/3)`
and `⟨ℓ²⟩ ∝ A^(2/3)` for nuclei of a common shape, which is what makes the mass-number dependence
of a nuclear modification a probe of the path-length dependence of the underlying mechanism.

## Main definitions

* `pathLengthDistribution S μ ν`: the law of `geometricPathLength S x v` for `(x, v) ∼ μ.prod ν`.
* `pathLengthShapeRatio S μ ν`: the dimensionless ratio `⟨ℓ²⟩ / ⟨ℓ⟩²` of its moments.

## Main results

* The path-length distribution is a finite measure for finite `μ` and `ν`, and a probability
  measure for probability measures `μ` and `ν` (instances).
* `ae_nonneg_pathLengthDistribution`: for a measurable support, the path-length distribution
  lives on `[0, ∞)`.
* `ae_mem_Icc_pathLengthDistribution`: for a bounded support and almost surely unit directions,
  the path-length distribution is supported in `[0, diam S]`, so that every moment exists
  (`memLp_id_pathLengthDistribution`, `integrable_pow_pathLengthDistribution`).
* `pathLengthDistribution_dirac`: for a deterministic direction `v`, the path-length distribution
  is the law of `geometricPathLength S x v` for `x ∼ μ`.
* `pathLengthDistribution_eq_of_ae_map_eq`: if that law is the same for almost every direction of
  a probability measure `ν`, it is the path-length distribution.
* `integral_pathLengthDistribution`, `moment_id_pathLengthDistribution`: the geometry average of
  a function of the path length, and in particular each moment, is the integral of that function
  of `geometricPathLength S x v` over production points and directions.
* `integral_quadratic_pathLengthDistribution_sub_eq_mul_moment_two_sub`: when the path-length
  distribution is a probability measure and the path length has a finite second moment, the
  geometry average of `a ℓ² + b ℓ + c` minus its value at `⟨ℓ⟩` is `a (⟨ℓ²⟩ - ⟨ℓ⟩²)`.
* `pathLengthShapeRatio_eq_one_add`, `one_le_pathLengthShapeRatio`: when the path-length
  distribution is a probability measure and the path length has a finite second moment and a
  nonzero mean, the shape ratio is `1 + Var[ℓ] / ⟨ℓ⟩²`, hence at least `1`.
* `pathLengthDistribution_smul`, `moment_id_pathLengthDistribution_smul`,
  `pathLengthShapeRatio_smul`: the behaviour under a dilation of the geometry, and
  `moment_id_pathLengthDistribution_closedBall` its form for the hard sphere of radius `R`.
* `pathLengthDistribution_empty`: in the empty medium the path-length distribution is `δ₀`, so
  that geometry averaging is evaluation at zero, whenever `μ.prod ν` is a probability measure.
* `pathLengthDistribution_Icc_uniformMeasure_dirac_one`,
  `moment_id_pathLengthDistribution_Icc_uniformMeasure_dirac_one`,
  `pathLengthShapeRatio_Icc_uniformMeasure_dirac_one`: the uniform slab `[0, L]` along its
  normal, with production points uniform in the slab and normal incidence, has the uniform
  path-length distribution on `[0, L]`, moments `⟨ℓⁿ⟩ = Lⁿ / (n + 1)` (so `⟨ℓ⟩ = L / 2` and
  `⟨ℓ²⟩ = L² / 3`) and shape ratio `4 / 3`.

## References

* A. Accardi, F. Arleo, W. K. Brooks, D. D'Enterria, V. Muccifora, *Parton propagation and
  fragmentation in QCD matter*, Riv. Nuovo Cim. 32 (2009) 439, §2.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set TauCeti.Probability
open scoped Pointwise

namespace EpsilonEridani
namespace Nuclear
namespace Medium
namespace Geometry

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The path-length distribution of the support `S` of a nuclear density, for production points
drawn from `μ` and directions drawn independently from `ν`: the law of the geometric path length
`geometricPathLength S x v` under `(x, v) ∼ μ.prod ν`. It is a probability measure for
probability measures `μ` and `ν`, supported in `[0, diam S]` for a bounded `S` and unit directions
(`ae_mem_Icc_pathLengthDistribution`). -/
noncomputable def pathLengthDistribution (S : Set E) (μ ν : Measure E) : Measure ℝ :=
  (μ.prod ν).map fun p => geometricPathLength S p.1 p.2

theorem pathLengthDistribution_def (S : Set E) (μ ν : Measure E) :
    pathLengthDistribution S μ ν = (μ.prod ν).map fun p => geometricPathLength S p.1 p.2 :=
  (rfl)

/-- The shape ratio `⟨ℓ²⟩ / ⟨ℓ⟩²` of the path-length distribution: a dimensionless parameter of
the geometry, unchanged when the nucleus and the production points are dilated
(`pathLengthShapeRatio_smul`), and equal to `1 + Var[ℓ] / ⟨ℓ⟩²` when the path-length distribution
is a probability measure, the path length has a finite second moment and the mean path length is
nonzero (`pathLengthShapeRatio_eq_one_add`). When the mean path length vanishes the value is `0`. -/
noncomputable def pathLengthShapeRatio (S : Set E) (μ ν : Measure E) : ℝ :=
  moment id 2 (pathLengthDistribution S μ ν) / moment id 1 (pathLengthDistribution S μ ν) ^ 2

theorem pathLengthShapeRatio_def (S : Set E) (μ ν : Measure E) :
    pathLengthShapeRatio S μ ν =
      moment id 2 (pathLengthDistribution S μ ν) /
        moment id 1 (pathLengthDistribution S μ ν) ^ 2 :=
  (rfl)

variable {S : Set E} {μ ν : Measure E}

/-- For finite measures of production points and of directions, the path-length distribution is
a finite measure. -/
instance [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (pathLengthDistribution S μ ν) := by
  rw [pathLengthDistribution_def]
  infer_instance

/-- For probability measures of production points and of directions, the path-length
distribution is a probability measure. -/
instance [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (pathLengthDistribution S μ ν) := by
  rw [pathLengthDistribution_def]
  infer_instance

/-- In the empty medium every path length vanishes, so the path-length distribution is the point
mass at `0` and geometry averaging is evaluation at zero. -/
@[simp]
theorem pathLengthDistribution_empty [IsProbabilityMeasure (μ.prod ν)] :
    pathLengthDistribution (∅ : Set E) μ ν = Measure.dirac 0 := by
  simp [pathLengthDistribution_def, Measure.map_const]

/-- Geometry averaging does not commute with a nonlinear function of the path length: when the
path-length distribution is a probability measure and the path length has a finite second moment,
the geometry average of the quadratic `a ℓ² + b ℓ + c` differs from its value at the mean path
length `⟨ℓ⟩` by exactly `a (⟨ℓ²⟩ - ⟨ℓ⟩²)`. -/
theorem integral_quadratic_pathLengthDistribution_sub_eq_mul_moment_two_sub
    [IsProbabilityMeasure (pathLengthDistribution S μ ν)]
    (h : MemLp id 2 (pathLengthDistribution S μ ν)) (a b c : ℝ) :
    (∫ ℓ, (a * ℓ ^ 2 + b * ℓ + c) ∂pathLengthDistribution S μ ν) -
        (a * moment id 1 (pathLengthDistribution S μ ν) ^ 2 +
          b * moment id 1 (pathLengthDistribution S μ ν) + c) =
      a * (moment id 2 (pathLengthDistribution S μ ν) -
        moment id 1 (pathLengthDistribution S μ ν) ^ 2) := by
  have h' := ProbabilityTheory.integral_quadratic_sub_eq_mul_variance h a b c
  rw [variance_eq_sub h] at h'
  simpa [moment_def] using h'

/-- The shape ratio `⟨ℓ²⟩ / ⟨ℓ⟩²` is `1 + Var[ℓ] / ⟨ℓ⟩²` whenever the path-length distribution
is a probability measure, the path length has a finite second moment and the mean path length
`⟨ℓ⟩` is nonzero. -/
theorem pathLengthShapeRatio_eq_one_add [IsProbabilityMeasure (pathLengthDistribution S μ ν)]
    (h : MemLp id 2 (pathLengthDistribution S μ ν))
    (h1 : moment id 1 (pathLengthDistribution S μ ν) ≠ 0) :
    pathLengthShapeRatio S μ ν = 1 +
      Var[id; pathLengthDistribution S μ ν] / moment id 1 (pathLengthDistribution S μ ν) ^ 2 := by
  rw [pathLengthShapeRatio_def]
  exact ProbabilityTheory.moment_two_div_moment_one_sq_eq_one_add h h1

/-- The shape ratio `⟨ℓ²⟩ / ⟨ℓ⟩²` is at least `1` whenever the path-length distribution is a
probability measure, the path length has a finite second moment and the mean path length is
nonzero: the mean square path length is at least the square of the mean path length. -/
theorem one_le_pathLengthShapeRatio [IsProbabilityMeasure (pathLengthDistribution S μ ν)]
    (h : MemLp id 2 (pathLengthDistribution S μ ν))
    (h1 : moment id 1 (pathLengthDistribution S μ ν) ≠ 0) :
    1 ≤ pathLengthShapeRatio S μ ν := by
  rw [pathLengthShapeRatio_def]
  exact ProbabilityTheory.one_le_moment_two_div_moment_one_sq h h1

variable [BorelSpace E] [SecondCountableTopology E]

/-- The path-length distribution of a measurable set evaluated on a measurable set `s` of lengths
is the `μ.prod ν`-measure of the production points and directions whose path length lies in `s`
(the probability of that event when `μ` and `ν` are probability measures). -/
theorem pathLengthDistribution_apply (hS : MeasurableSet S) {s : Set ℝ} (hs : MeasurableSet s) :
    pathLengthDistribution S μ ν s = μ.prod ν {p | geometricPathLength S p.1 p.2 ∈ s} :=
  Measure.map_apply (measurable_geometricPathLength hS) hs

/-- The geometry average of a function `f` of the path length, its integral against the
path-length distribution, is the integral of `f (geometricPathLength S x v)` over production
points and directions. -/
theorem integral_pathLengthDistribution {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hS : MeasurableSet S) {f : ℝ → G}
    (hf : AEStronglyMeasurable f (pathLengthDistribution S μ ν)) :
    ∫ ℓ, f ℓ ∂pathLengthDistribution S μ ν =
      ∫ p, f (geometricPathLength S p.1 p.2) ∂μ.prod ν :=
  integral_map (measurable_geometricPathLength hS).aemeasurable hf

/-- The `n`-th moment `⟨ℓⁿ⟩` of the path-length distribution is the integral of
`geometricPathLength S x v ^ n` over production points and directions. -/
theorem moment_id_pathLengthDistribution (hS : MeasurableSet S) (n : ℕ) :
    moment id n (pathLengthDistribution S μ ν) =
      ∫ p, geometricPathLength S p.1 p.2 ^ n ∂μ.prod ν := by
  rw [moment_def]
  simp only [Pi.pow_apply, id_eq]
  exact integral_pathLengthDistribution hS (by fun_prop)

/-- For a measurable support, the path-length distribution lives on `[0, ∞)`: path lengths are
nonnegative. -/
theorem ae_nonneg_pathLengthDistribution (hS : MeasurableSet S) :
    ∀ᵐ ℓ ∂pathLengthDistribution S μ ν, 0 ≤ ℓ := by
  rw [pathLengthDistribution_def,
    ae_map_iff (measurable_geometricPathLength hS).aemeasurable measurableSet_Ici]
  exact ae_of_all _ fun p => geometricPathLength_nonneg _ _ _

/-- For a deterministic direction `v`, the path-length distribution is the law of the path length
`geometricPathLength S x v` for production points `x ∼ μ`. -/
theorem pathLengthDistribution_dirac [SFinite μ] (hS : MeasurableSet S) (v : E) :
    pathLengthDistribution S μ (Measure.dirac v) = μ.map (geometricPathLength S · v) := by
  rw [pathLengthDistribution_def, Measure.prod_dirac,
    Measure.map_map (measurable_geometricPathLength hS) measurable_prodMk_right, Function.comp_def]

/-- If, for almost every direction `v` drawn from a probability measure `ν`, the law of the path
length `geometricPathLength S x v` under `x ∼ μ` is one and the same measure `ρ`, then the
path-length distribution is `ρ`: averaging over the direction changes nothing. -/
theorem pathLengthDistribution_eq_of_ae_map_eq [SFinite μ] [IsProbabilityMeasure ν]
    (hS : MeasurableSet S) {ρ : Measure ℝ}
    (h : ∀ᵐ v ∂ν, μ.map (geometricPathLength S · v) = ρ) :
    pathLengthDistribution S μ ν = ρ := by
  -- Swapping the factors, the path-length distribution is the `ν`-mixture of the laws
  -- `μ.map (geometricPathLength S · v)`, which are `ρ` for almost every `v`.
  -- Both sides unfold to `fun p => geometricPathLength S p.2 p.1`.
  have hswap : (fun p : E × E => geometricPathLength S p.1 p.2) ∘ Prod.swap =
      Function.uncurry fun v x => geometricPathLength S x v := rfl
  rw [pathLengthDistribution_def, ← Measure.prod_swap,
    Measure.map_map (measurable_geometricPathLength hS) measurable_swap, hswap,
    Measure.map_uncurry_prod_eq_bind_map ν μ
      (hswap ▸ (measurable_geometricPathLength hS).comp measurable_swap).aemeasurable,
    Measure.bind_congr_right h, Measure.bind_const]
  simp

/-- For a bounded support and almost surely unit directions, the path-length distribution is
supported in `[0, diam S]`. -/
theorem ae_mem_Icc_pathLengthDistribution (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    ∀ᵐ ℓ ∂pathLengthDistribution S μ ν, ℓ ∈ Icc 0 (diam S) := by
  have hle : ∀ᵐ ℓ ∂pathLengthDistribution S μ ν, ℓ ≤ diam S := by
    rw [pathLengthDistribution_def,
      ae_map_iff (measurable_geometricPathLength hS).aemeasurable measurableSet_Iic]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hν] with p hp
    exact geometricPathLength_le_diam hSb hp
  filter_upwards [ae_nonneg_pathLengthDistribution hS, hle] with ℓ h0 hl using ⟨h0, hl⟩

/-- For finite measures of production points and of directions, a bounded support and almost
surely unit directions, the path length is in every `Lᵖ` of the path-length distribution. -/
theorem memLp_id_pathLengthDistribution [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1)
    (p : ENNReal) : MemLp id p (pathLengthDistribution S μ ν) :=
  memLp_of_bounded (ae_mem_Icc_pathLengthDistribution hS hSb hν) aestronglyMeasurable_id p

/-- For finite measures of production points and of directions, a bounded support and almost
surely unit directions, every moment `⟨ℓⁿ⟩` of the path-length distribution exists. -/
theorem integrable_pow_pathLengthDistribution [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (n : ℕ) :
    Integrable (fun ℓ => ℓ ^ n) (pathLengthDistribution S μ ν) := by
  refine (memLp_id_pathLengthDistribution hS hSb hν n).integrable_norm_pow'.congr ?_
  filter_upwards [ae_nonneg_pathLengthDistribution hS] with ℓ hℓ
  rw [id_eq, Real.norm_of_nonneg hℓ]

/-- Dilating the support and the production points by `r > 0` dilates the path-length
distribution by `r`. -/
theorem pathLengthDistribution_smul [SFinite ν] (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) :
    pathLengthDistribution (r • S) (μ.map (r • ·)) ν =
      (pathLengthDistribution S μ ν).map (r * ·) := by
  have hsmul : Measurable fun x : E => r • x := measurable_const_smul r
  have hrS : MeasurableSet (r • S) := hS.const_smul_of_ne_zero hr.ne'
  -- `ν = ν.map id` puts `(μ.map (r • ·)).prod ν` in the shape `Measure.map_prod_map` wants; the
  -- `← Measure.map_id` also rewrites the `ν` on the right-hand side, which the trailing
  -- `Measure.map_id` restores.
  rw [pathLengthDistribution_def, pathLengthDistribution_def, ← Measure.map_id (μ := ν),
    Measure.map_prod_map μ ν hsmul measurable_id, Measure.map_id,
    Measure.map_map (measurable_geometricPathLength hrS) (hsmul.prodMap measurable_id),
    Measure.map_map (measurable_const_mul r) (measurable_geometricPathLength hS)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  exact geometricPathLength_smul hr

/-- Dilating the support and the production points by `r > 0` multiplies the `n`-th moment
`⟨ℓⁿ⟩` of the path-length distribution by `rⁿ`: for nuclei of a common shape, `⟨ℓ⟩` scales with
the nuclear radius and `⟨ℓ²⟩` with its square. -/
theorem moment_id_pathLengthDistribution_smul [SFinite ν] (hS : MeasurableSet S) {r : ℝ}
    (hr : 0 < r) (n : ℕ) :
    moment id n (pathLengthDistribution (r • S) (μ.map (r • ·)) ν) =
      r ^ n * moment id n (pathLengthDistribution S μ ν) := by
  rw [pathLengthDistribution_smul hS hr, moment_def, moment_def,
    integral_map (measurable_const_mul r).aemeasurable (by fun_prop), ← integral_const_mul]
  simp [mul_pow]

/-- The shape ratio `⟨ℓ²⟩ / ⟨ℓ⟩²` is unchanged when the support and the production points are
dilated by `r > 0`: it depends on the geometry only through its shape, not its size. -/
theorem pathLengthShapeRatio_smul [SFinite ν] (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) :
    pathLengthShapeRatio (r • S) (μ.map (r • ·)) ν = pathLengthShapeRatio S μ ν := by
  rw [pathLengthShapeRatio_def, pathLengthShapeRatio_def,
    moment_id_pathLengthDistribution_smul hS hr, moment_id_pathLengthDistribution_smul hS hr,
    pow_one, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]

/-- The hard sphere of radius `R > 0` about the origin, with production points obtained by
dilating those `μ` of the unit ball: the `n`-th moment of the path length is `Rⁿ` times that of
the unit ball. With `R ∝ A^(1/3)`, `⟨ℓ⟩ ∝ A^(1/3)` and `⟨ℓ²⟩ ∝ A^(2/3)`. -/
theorem moment_id_pathLengthDistribution_closedBall [SFinite ν] {R : ℝ} (hR : 0 < R) (n : ℕ) :
    moment id n (pathLengthDistribution (closedBall 0 R) (μ.map (R • ·)) ν) =
      R ^ n * moment id n (pathLengthDistribution (closedBall 0 1) μ ν) := by
  rw [← moment_id_pathLengthDistribution_smul measurableSet_closedBall hR, smul_closedBall _ _
    zero_le_one, smul_zero, Real.norm_of_nonneg hR.le, mul_one]

end NormedSpace

section Slab

/-! ### The uniform slab at normal incidence

Along the normal of a slab of thickness `L`, the support is `[0, L] ⊆ ℝ`, the production points
are uniform in it and every parton moves along the normal direction `1`. -/

/-- The uniform slab `[0, L]` at normal incidence, with production points uniform in the slab,
has the uniform path-length distribution on `[0, L]`. -/
@[simp]
theorem pathLengthDistribution_Icc_uniformMeasure_dirac_one (L : ℝ) :
    pathLengthDistribution (Icc 0 L) (uniformMeasure 0 L) (Measure.dirac 1) =
      uniformMeasure 0 L := by
  -- Almost every production point lies in the slab, where the path length is `L - x`.
  have hae : (geometricPathLength (Icc 0 L) · 1) =ᵐ[uniformMeasure 0 L] fun x => L + (-1) * x := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
    rw [geometricPathLength_Icc_one (Ioc_subset_Icc_self hx)]
    ring
  rw [pathLengthDistribution_dirac measurableSet_Icc, Measure.map_congr hae,
    uniformMeasure_map_affine_neg 0 L L neg_one_lt_zero]
  simp

/-- The moments of the path length through the uniform slab `[0, L]` at normal incidence are
`⟨ℓⁿ⟩ = Lⁿ / (n + 1)`; in particular `⟨ℓ⟩ = L / 2` and `⟨ℓ²⟩ = L² / 3`. -/
theorem moment_id_pathLengthDistribution_Icc_uniformMeasure_dirac_one {L : ℝ} (hL : 0 < L) (n : ℕ) :
    moment id n (pathLengthDistribution (Icc 0 L) (uniformMeasure 0 L) (Measure.dirac 1)) =
      L ^ n / (n + 1) := by
  rw [pathLengthDistribution_Icc_uniformMeasure_dirac_one, moment_def,
    integral_uniformMeasure hL.le]
  simp only [Pi.pow_apply, id_eq, integral_pow, smul_eq_mul]
  field_simp
  ring

/-- The shape ratio of the uniform slab at normal incidence is `⟨ℓ²⟩ / ⟨ℓ⟩² = 4 / 3`. -/
theorem pathLengthShapeRatio_Icc_uniformMeasure_dirac_one {L : ℝ} (hL : 0 < L) :
    pathLengthShapeRatio (Icc 0 L) (uniformMeasure 0 L) (Measure.dirac 1) = 4 / 3 := by
  rw [pathLengthShapeRatio_def, moment_id_pathLengthDistribution_Icc_uniformMeasure_dirac_one hL,
    moment_id_pathLengthDistribution_Icc_uniformMeasure_dirac_one hL]
  field_simp
  norm_num

end Slab

end Geometry
end Medium
end Nuclear
end EpsilonEridani
