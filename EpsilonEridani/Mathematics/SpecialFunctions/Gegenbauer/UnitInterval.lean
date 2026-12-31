/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.HilbertBasis
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
public import EpsilonEridani.Mathematics.Probability.Distributions.BetaExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Typeclasses.NullSingletonClassExtensions
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# The Gegenbauer polynomials of index `3/2` on the unit interval

The Gegenbauer polynomials `C_n^{(3/2)}` are orthogonal on `[-1, 1]` for the weight `1 - x²`
(`EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Measure`). A light-cone distribution
amplitude is instead a function of a light-cone fraction `u ∈ [0, 1]`, and is expanded as
`6 u (1 - u) ∑ₙ aₙ C_n^{(3/2)}(2u - 1)`. The two are related by the affine change of variable
`x = 2u - 1`, under which `1 - x² = 4 u (1 - u)` and `dx = 2 du`. This file makes that change of
variable once, so that no later statement about functions of the fraction carries its Jacobian by
hand.

The weight on the unit interval is `u (1 - u)`, the measure `u (1 - u) du` on `(0, 1]`; it has
total mass `1 / 6`, so that `6 u (1 - u)` has unit integral. The affine map `u ↦ 2u - 1` carries
`8` times this measure onto `gegenbauerThreeHalvesMeasure`, with inverse `x ↦ (x + 1) / 2`. The
constant `8 = 4 · 2` is the product of the rescaling of the weight and the Jacobian; it is absorbed
once into the integral identities
`integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure`
and
`integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_smul_integral_gegenbauerThreeHalvesMeasure`,
and into the `L²` isometry `gegenbauerThreeHalvesUnitIntervalL2Equiv`, which sends `f` to
`√8 f(2u - 1)`. Transporting the Hilbert basis along that isometry makes the modes
`√8 normalizedGegenbauerThreeHalves n (2u - 1)`, with `normalizedGegenbauerThreeHalves` the
normalized Gegenbauer mode, a Hilbert basis of the weighted space on the unit interval, so the
Gegenbauer coefficients of a function of the fraction are a complete invariant of it.

## Main definitions

* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalMeasure`: the measure `u (1 - u) du` on
  `(0, 1]`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalL2Equiv`: the linear isometric equivalence
  `L²(gegenbauerThreeHalvesMeasure) ≃ₗᵢ L²(gegenbauerThreeHalvesUnitIntervalMeasure)`,
  `f ↦ √8 f(2u - 1)`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalHilbertBasis`: the Hilbert basis of
  `L²(gegenbauerThreeHalvesUnitIntervalMeasure)` formed by the modes
  `√8 normalizedGegenbauerThreeHalves n (2u - 1)`.

## Main statements

* `EpsilonEridani.integral_gegenbauerThreeHalvesUnitIntervalMeasure`: integrals against the
  measure are weighted interval integrals over `[0, 1]`.
* `EpsilonEridani.setIntegral_Icc_six_mul_mul_one_sub_smul`: a set integral over `[0, 1]` against
  `6 u (1 - u)` is six times the integral against the measure.
* `EpsilonEridani.integral_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure`,
  `EpsilonEridani.integrable_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure_iff`:
  dividing by `u (1 - u)` turns integrals and integrability for the measure into those for Lebesgue
  measure on `[0, 1]`.
* `EpsilonEridani.integral_mul_toLp_div_gegenbauerThreeHalvesUnitIntervalMeasure`: the same for the
  `Lᵖ` class of `f / (u (1 - u))`, integrated against any function.
* `EpsilonEridani.smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure`: six times the
  measure is Mathlib's beta distribution `ProbabilityTheory.betaMeasure 2 2`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalMeasure_univ`: the total mass is `1 / 6`.
* `ContinuousOn.integrable_gegenbauerThreeHalvesUnitIntervalMeasure`,
  `ContinuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure`: a function continuous on `[0, 1]`
  is integrable for the measure, and in `Lᵖ` for every `p`.
* `EpsilonEridani.measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure`,
  `EpsilonEridani.integral_gegenbauerThreeHalves_two_mul_sub_one_smul_comp_one_sub`: the reflection
  `u ↦ 1 - u` preserves the measure and multiplies the `n`-th Gegenbauer moment by `(-1)ⁿ`.
* `EpsilonEridani.integral_eval_mul_self_gegenbauerThreeHalvesUnitIntervalMeasure_eq_zero_iff`: the
  weighted pairing is definite on polynomials.
* `integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure`:
  the change of variable `∫ f(x) (1 - x²) dx = 8 ∫ f(2u - 1) u (1 - u) du`, for every function,
  with its inverse
  `integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_smul_integral_gegenbauerThreeHalvesMeasure`,
  `∫ g(u) u (1 - u) du = (1 / 8) ∫ g((x + 1) / 2) (1 - x²) dx`.
* `EpsilonEridani.measurePreserving_two_mul_sub_one_gegenbauerThreeHalves`,
  `EpsilonEridani.measurePreserving_add_one_div_two_gegenbauerThreeHalves`: the same statement at
  the level of measures, in both directions.
* `integral_gegenbauerThreeHalves_two_mul_sub_one_mul_gegenbauerThreeHalves_two_mul_sub_one`:
  the orthogonality relation of the polynomials `C_n^{(3/2)}(2u - 1)` on the unit interval.
* `EpsilonEridani.coeFn_gegenbauerThreeHalvesUnitIntervalL2Equiv`,
  `EpsilonEridani.coeFn_gegenbauerThreeHalvesUnitIntervalL2Equiv_symm`: the isometry and its
  inverse are `f ↦ √8 f(2u - 1)` and `g ↦ g((x + 1) / 2) / √8`.
* `EpsilonEridani.coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis`: the basis vectors are the
  modes `√8 normalizedGegenbauerThreeHalves n (2u - 1)`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_inner`: the `n`-th
  coordinate is the inner product with the transported normalized mode.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply`: the `n`-th
  coordinate of a function of the fraction is the weighted integral
  `∫ √8 normalizedGegenbauerThreeHalves n (2u - 1) f(u) u (1 - u) du`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_integral`: it is a
  positive multiple of the unnormalised moment `∫ C_n^{(3/2)}(2u - 1) f(u) u (1 - u) du`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_iff`,
  `EpsilonEridani.eq_of_forall_integral_gegenbauerThreeHalves_two_mul_sub_one_mul_eq`: the `n`-th
  coordinate of `f` is `a` times that of `g` exactly when the same holds for their unnormalised
  `n`-th moments, and an element of the weighted `L²` space is determined by its unnormalised
  moments.

## References

* V. L. Chernyak and A. R. Zhitnitsky, *Asymptotic behavior of exclusive processes in QCD*,
  Phys. Rep. **112** (1984) 173, §3, for the expansion of a light-cone distribution amplitude in
  `C_n^{(3/2)}(2u - 1)`.
* NIST Digital Library of Mathematical Functions, §18.3.
* The change of variable on `L²` follows the cosine transfer of the Chebyshev family,
  `TauCeti.chebyshevCosineL2Equiv` in the TauCeti library
  (`TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer`): a pair of
  almost-everywhere inverse measure-preserving maps assembled by
  `MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv`.
* The measure-preserving change of variable is the centering `x = 2u - 1` of the beta law with
  shape parameters `2` and `2`, `TauCeti.Probability.betaMeasure_map_centered_eq_withDensity`, with
  its normalising constant from Legendre's duplication formula
  `ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self`, both in the TauCeti library.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped NNReal ENNReal

/-! ### The weight measure on the unit interval -/

/-- The measure `u (1 - u) du` on `(0, 1]`, the image of the Gegenbauer weight `(1 - x²) dx`
under the change of variable `x = 2u - 1`, up to the constant `8`. -/
noncomputable def gegenbauerThreeHalvesUnitIntervalMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity fun u => ENNReal.ofReal (u * (1 - u))

/-- `gegenbauerThreeHalvesUnitIntervalMeasure` is Lebesgue measure on `(0, 1]` with density
`u (1 - u)`. -/
theorem gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity :
    gegenbauerThreeHalvesUnitIntervalMeasure =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity fun u => ENNReal.ofReal (u * (1 - u)) :=
  (rfl)

/-- The unit-interval Gegenbauer weight and Lebesgue measure on `(0, 1]` have the same null sets. -/
theorem ae_gegenbauerThreeHalvesUnitIntervalMeasure :
    ae gegenbauerThreeHalvesUnitIntervalMeasure = ae (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity]
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' (by fun_prop) ?_).ae_le
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_Icc_mem_Ioo] with u hu
  exact (ENNReal.ofReal_pos.2 (mul_pos hu.1 (sub_pos.2 hu.2))).ne'

/-- Integration against `gegenbauerThreeHalvesUnitIntervalMeasure` is integration over `(0, 1]`
for Lebesgue measure against the weight `u (1 - u)`. -/
theorem integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u, f u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u in Set.Ioc (0 : ℝ) 1, (u * (1 - u)) • f u := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg hu.1.le (sub_nonneg.2 hu.2))]

/-- Integration against `gegenbauerThreeHalvesUnitIntervalMeasure` is integration over `[0, 1]`
against the weight `u (1 - u)`. -/
theorem integral_gegenbauerThreeHalvesUnitIntervalMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u, f u ∂gegenbauerThreeHalvesUnitIntervalMeasure = ∫ u in 0..1, (u * (1 - u)) • f u := by
  rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le zero_le_one]

/-- A set integral over `[0, 1]` against the weight `6 u (1 - u)` is six times the integral
against `gegenbauerThreeHalvesUnitIntervalMeasure`. -/
theorem setIntegral_Icc_six_mul_mul_one_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u in Set.Icc (0 : ℝ) 1, (6 * u * (1 - u)) • f u =
      (6 : ℝ) • ∫ u, f u ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral,
    ← integral_Icc_eq_integral_Ioc, ← integral_smul]
  simp_rw [smul_smul, mul_assoc]

/-- Dividing by the weight `u (1 - u)` turns an integral against
`gegenbauerThreeHalvesUnitIntervalMeasure` into one for Lebesgue measure on `[0, 1]`. -/
theorem integral_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u, (u * (1 - u))⁻¹ • f u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u in Set.Icc (0 : ℝ) 1, f u := by
  rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_Icc_mem_Ioo] with u hu
  rw [smul_inv_smul₀ (mul_pos hu.1 (sub_pos.2 hu.2)).ne']

/-- The integral of `q` against the `Lᵖ` class of `f / (u (1 - u))` for
`gegenbauerThreeHalvesUnitIntervalMeasure` is the integral of `q f` for Lebesgue measure on
`[0, 1]`: the weight cancels the denominator. -/
theorem integral_mul_toLp_div_gegenbauerThreeHalvesUnitIntervalMeasure {p : ENNReal} {f : ℝ → ℝ}
    (hf : MemLp (fun u => f u / (u * (1 - u))) p gegenbauerThreeHalvesUnitIntervalMeasure)
    (q : ℝ → ℝ) :
    ∫ u, q u * hf.toLp _ u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u in Set.Icc (0 : ℝ) 1, q u * f u := by
  rw [← integral_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with u hu
  rw [hu, smul_eq_mul, div_eq_inv_mul, mul_left_comm]

/-- A function divided by the weight `u (1 - u)` is integrable for
`gegenbauerThreeHalvesUnitIntervalMeasure` exactly when the function is integrable for Lebesgue
measure on `[0, 1]`. -/
theorem integrable_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    Integrable (fun u => (u * (1 - u))⁻¹ • f u) gegenbauerThreeHalvesUnitIntervalMeasure ↔
      IntegrableOn f (Set.Icc 0 1) := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← IntegrableOn,
    integrableOn_Ioc_iff_integrableOn_Ioo, integrableOn_Icc_iff_integrableOn_Ioo]
  refine integrableOn_congr_fun (fun u hu => ?_) measurableSet_Ioo
  have h : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu.2)
  rw [ENNReal.toReal_ofReal h.le, smul_inv_smul₀ h.ne']

/-- The weight `u (1 - u)` is nonzero almost everywhere for
`gegenbauerThreeHalvesUnitIntervalMeasure`. -/
theorem ae_mul_one_sub_ne_zero_gegenbauerThreeHalvesUnitIntervalMeasure :
    ∀ᵐ u ∂gegenbauerThreeHalvesUnitIntervalMeasure, u * (1 - u) ≠ 0 := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity, ae_withDensity_iff (by fun_prop)]
  exact ae_of_all _ fun u hu h => hu (by simp [h])

/-- Multiplying by the weight `u (1 - u)` turns an integral for Lebesgue measure on `[0, 1]`
into one against `gegenbauerThreeHalvesUnitIntervalMeasure`: the integral of `q` times the weight
times `f` over the unit interval is the integral of `q f` against the measure. This is the
counterpart, in the opposite direction, of
`integral_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure`. -/
theorem setIntegral_Icc_mul_mul_one_sub_mul_gegenbauerThreeHalvesUnitIntervalMeasure
    (q f : ℝ → ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, q u * (u * (1 - u) * f u) =
      ∫ u, q u * f u ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral,
    ← integral_Icc_eq_integral_Ioc]
  simp only [smul_eq_mul, mul_left_comm (q _)]

/-- A function integrable for `gegenbauerThreeHalvesUnitIntervalMeasure` remains integrable
for Lebesgue measure on `[0, 1]` after multiplication by the weight `u (1 - u)`. This is the
counterpart of `integrable_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure_iff`,
which divides by the weight instead. -/
theorem integrable_mul_one_sub_mul_of_integrable_gegenbauerThreeHalvesUnitIntervalMeasure
    {f : ℝ → ℝ} (hf : Integrable f gegenbauerThreeHalvesUnitIntervalMeasure) :
    IntegrableOn (fun u => u * (1 - u) * f u) (Set.Icc (0 : ℝ) 1) :=
  integrable_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure_iff.1
    (hf.congr (by
      filter_upwards [ae_mul_one_sub_ne_zero_gegenbauerThreeHalvesUnitIntervalMeasure] with u hu
      rw [smul_eq_mul, inv_mul_cancel_left₀ hu]))

/-- Six times `gegenbauerThreeHalvesUnitIntervalMeasure`, the measure `6 u (1 - u) du`, is the
beta distribution with shape parameters `2` and `2`. -/
theorem smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure :
    (6 : ℝ≥0∞) • gegenbauerThreeHalvesUnitIntervalMeasure = ProbabilityTheory.betaMeasure 2 2 := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← withDensity_smul' _ _ ENNReal.ofNat_ne_top,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ProbabilityTheory.betaPDF_of_pos_lt_one hu.1 hu.2,
    ProbabilityTheory.beta_two_two, ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num [mul_assoc]

/-- `gegenbauerThreeHalvesUnitIntervalMeasure` has total mass `∫₀¹ u (1 - u) du = 1 / 6`, so that
`6 u (1 - u)` has unit integral. -/
@[simp]
theorem gegenbauerThreeHalvesUnitIntervalMeasure_univ :
    gegenbauerThreeHalvesUnitIntervalMeasure Set.univ = 1 / 6 := by
  have := ProbabilityTheory.isProbabilityMeasureBeta (two_pos (α := ℝ)) two_pos
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ)
    smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure
  rw [smul_apply, measure_univ (μ := ProbabilityTheory.betaMeasure 2 2), smul_eq_mul] at h
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), h]

/-- The total mass of `gegenbauerThreeHalvesUnitIntervalMeasure`, as a real number. -/
@[simp]
theorem gegenbauerThreeHalvesUnitIntervalMeasure_real_univ :
    gegenbauerThreeHalvesUnitIntervalMeasure.real Set.univ = 1 / 6 := by
  rw [measureReal_def, gegenbauerThreeHalvesUnitIntervalMeasure_univ]
  norm_num

instance : IsFiniteMeasure gegenbauerThreeHalvesUnitIntervalMeasure where
  measure_univ_lt_top := by
    rw [gegenbauerThreeHalvesUnitIntervalMeasure_univ]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)

/-- A function continuous on `[0, 1]` is in `Lᵖ` of `gegenbauerThreeHalvesUnitIntervalMeasure` for
every exponent `p`. -/
theorem _root_.ContinuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1)) (p : ℝ≥0∞) :
    MemLp f p gegenbauerThreeHalvesUnitIntervalMeasure := by
  have hac : gegenbauerThreeHalvesUnitIntervalMeasure ≪ volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    withDensity_absolutelyContinuous _ _
  exact ((hf.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
    Set.Ioc_subset_Icc_self).mono_ac_top hac).mono_exponent le_top

/-- A function continuous on `[0, 1]` is integrable for `gegenbauerThreeHalvesUnitIntervalMeasure`.
-/
theorem _root_.ContinuousOn.integrable_gegenbauerThreeHalvesUnitIntervalMeasure {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Integrable f gegenbauerThreeHalvesUnitIntervalMeasure :=
  memLp_one_iff_integrable.1 (hf.memLp_gegenbauerThreeHalvesUnitIntervalMeasure 1)

/-- The reflection `u ↦ 1 - u` preserves `gegenbauerThreeHalvesUnitIntervalMeasure`. -/
theorem measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure :
    MeasurePreserving (fun u : ℝ => 1 - u) gegenbauerThreeHalvesUnitIntervalMeasure
      gegenbauerThreeHalvesUnitIntervalMeasure := by
  refine ⟨by fun_prop, ?_⟩
  have h := TauCeti.Probability.betaMeasure_map_one_sub 2 2
  rw [← smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure,
    Measure.map_smul _ (by fun_prop)] at h
  simpa only [smul_smul, ENNReal.inv_mul_cancel (by norm_num : (6 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top, one_smul] using congrArg ((6 : ℝ≥0∞)⁻¹ • ·) h

open Polynomial in
/-- **The pairing is definite on polynomials**: a polynomial whose square integrates to zero
against `gegenbauerThreeHalvesUnitIntervalMeasure` is zero, the weight `u (1 - u)` being positive
on `(0, 1)` and a non-zero polynomial having finitely many roots. -/
theorem integral_eval_mul_self_gegenbauerThreeHalvesUnitIntervalMeasure_eq_zero_iff {r : ℝ[X]} :
    ∫ u, r.eval u * r.eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  set P : ℝ[X] := X * (1 - X) * r * r
  have hP : ∀ u, (u * (1 - u)) • (r.eval u * r.eval u) = P.eval u := fun u => by
    simp only [P, smul_eq_mul, eval_mul, eval_sub, eval_one, eval_X]
    ring
  rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral] at h
  simp_rw [hP] at h
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun u => P.eval u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [← hP, Pi.zero_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2)) (mul_self_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn
    (P.continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).1 h
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  by_contra hr
  have h1X : (1 - X : ℝ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  exact not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero zero_lt_one
    (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero h1X) hr) hr) hae

/-! ### The change of variable `x = 2u - 1` -/

/-- `x ↦ (x + 1) / 2` undoes `u ↦ 2u - 1`. -/
private theorem add_one_div_two_comp_two_mul_sub_one :
    (fun x : ℝ => (x + 1) / 2) ∘ (fun u : ℝ => 2 * u - 1) = id := by
  funext u
  simp only [Function.comp_apply, id_eq]
  ring

/-- `u ↦ 2u - 1` undoes `x ↦ (x + 1) / 2`. -/
private theorem two_mul_sub_one_comp_add_one_div_two :
    (fun u : ℝ => 2 * u - 1) ∘ (fun x : ℝ => (x + 1) / 2) = id := by
  funext x
  simp only [Function.comp_apply, id_eq]
  ring

/-- `u ↦ 2u - 1` undoes `x ↦ (x + 1) / 2` almost everywhere for `gegenbauerThreeHalvesMeasure`,
the form in which the `L²` transfer consumes the inverse. -/
private theorem two_mul_sub_one_comp_add_one_div_two_ae :
    (fun u : ℝ => 2 * u - 1) ∘ (fun x : ℝ => (x + 1) / 2) =ᵐ[gegenbauerThreeHalvesMeasure] id :=
  ae_of_all _ (congrFun two_mul_sub_one_comp_add_one_div_two)

/-- Eight times `gegenbauerThreeHalvesUnitIntervalMeasure` is `4 / 3` times the beta
distribution with shape parameters `2` and `2`. -/
private theorem eight_smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_smul_betaMeasure :
    (8 : ℝ≥0) • gegenbauerThreeHalvesUnitIntervalMeasure =
      ENNReal.ofReal (4 / 3) • ProbabilityTheory.betaMeasure 2 2 := by
  rw [← smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure, smul_smul,
    ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num), ENNReal.smul_def]
  norm_num

/-- `4 / 3` times the density of the centered beta law with shape parameters `2` and `2`,
`(1 - x²) / B(1 / 2, 2)` on `(-1, 1)`, is the Gegenbauer weight `1 - x²` on `(-1, 1]`. -/
private theorem ofReal_mul_indicator_centered_betaDensity_two (x : ℝ) :
    ENNReal.ofReal (4 / 3) * (Set.Ioo (-1 : ℝ) 1).indicator
        (fun z => ENNReal.ofReal ((1 - z ^ 2) ^ ((2 : ℝ) - 1) / ProbabilityTheory.beta (1 / 2) 2))
        x =
      (Set.Ioc (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x ^ 2)) x := by
  rw [ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self,
    ProbabilityTheory.beta_two_two]
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hx),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num [mul_div_cancel₀]
  -- off `(-1, 1)` both densities vanish; the weight `1 - x²` is `0` at the endpoint `x = 1`
  rw [Set.indicator_of_notMem hx, mul_zero, eq_comm]
  refine Set.indicator_apply_eq_zero.2 fun hx' => ENNReal.ofReal_eq_zero.2 ?_
  rw [show x = 1 from le_antisymm hx'.2 (not_lt.1 fun h => hx ⟨hx'.1, h⟩)]
  norm_num

/-- **The change of variable as a measure-preserving map.** The affine map `u ↦ 2u - 1` carries
`8 u (1 - u) du` on `(0, 1]` onto `(1 - x²) dx` on `(-1, 1]`. It is the centering of the beta
distribution with shape parameters `2` and `2`, whose image has density
`(1 - x²) / B(1 / 2, 2) = 3 (1 - x²) / 4` on `(-1, 1)`. -/
theorem measurePreserving_two_mul_sub_one_gegenbauerThreeHalves :
    MeasurePreserving (fun u : ℝ => 2 * u - 1)
      ((8 : ℝ≥0) • gegenbauerThreeHalvesUnitIntervalMeasure) gegenbauerThreeHalvesMeasure := by
  refine ⟨by fun_prop, ?_⟩
  have hmap : (fun u : ℝ => 2 * u - 1) = fun u => -1 + 2 * u := by
    funext u
    ring
  rw [eight_smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_smul_betaMeasure,
    Measure.map_smul _ (by fun_prop), hmap,
    TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, gegenbauerThreeHalvesMeasure_eq_withDensity,
    ← withDensity_indicator measurableSet_Ioc]
  exact congrArg _ (funext ofReal_mul_indicator_centered_betaDensity_two)

/-- The inverse change of variable `x ↦ (x + 1) / 2` carries `(1 - x²) dx` on `(-1, 1]` onto
`8 u (1 - u) du` on `(0, 1]`. -/
theorem measurePreserving_add_one_div_two_gegenbauerThreeHalves :
    MeasurePreserving (fun x : ℝ => (x + 1) / 2) gegenbauerThreeHalvesMeasure
      ((8 : ℝ≥0) • gegenbauerThreeHalvesUnitIntervalMeasure) where
  measurable := by fun_prop
  map_eq := by
    rw [← measurePreserving_two_mul_sub_one_gegenbauerThreeHalves.map_eq,
      Measure.map_map (by fun_prop) (by fun_prop), add_one_div_two_comp_two_mul_sub_one,
      Measure.map_id]

/-- **The change of variable `x = 2u - 1`.** For every function `f`,
`∫₋₁¹ f(x) (1 - x²) dx = 8 ∫₀¹ f(2u - 1) u (1 - u) du`: the weight becomes `4 u (1 - u)` and the
Jacobian is `2`. No integrability is needed, the map being a measurable embedding. -/
theorem
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂gegenbauerThreeHalvesMeasure =
      (8 : ℝ) • ∫ u, f (2 * u - 1) ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  have hemb : MeasurableEmbedding fun u : ℝ => 2 * u - 1 :=
    (by fun_prop : Measurable fun u : ℝ => 2 * u - 1).measurableEmbedding fun a b h => by
      simp only at h
      linarith
  rw [← measurePreserving_two_mul_sub_one_gegenbauerThreeHalves.integral_comp hemb,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_ofNat]

/-- **The inverse change of variable `u = (x + 1) / 2`.** For every function `g` of the fraction,
`∫₀¹ g(u) u (1 - u) du = (1 / 8) ∫₋₁¹ g((x + 1) / 2) (1 - x²) dx`. -/
theorem
    integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_smul_integral_gegenbauerThreeHalvesMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ u, g u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      (8 : ℝ)⁻¹ • ∫ x, g ((x + 1) / 2) ∂gegenbauerThreeHalvesMeasure := by
  rw [
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure,
    inv_smul_smul₀ (by norm_num)]
  exact integral_congr_ae (ae_of_all _ fun u =>
    congrArg g (congrFun add_one_div_two_comp_two_mul_sub_one u).symm)

/-- **Orthogonality on the unit interval.**
`∫₀¹ u (1 - u) C_m^{(3/2)}(2u - 1) C_n^{(3/2)}(2u - 1) du = δ_{mn} (n + 1) (n + 2) / (4 (2n + 3))`,
the squared norm of `EpsilonEridani.integral_gegenbauerThreeHalves_mul_gegenbauerThreeHalves`
divided by `8`. -/
@[simp]
theorem integral_gegenbauerThreeHalves_two_mul_sub_one_mul_gegenbauerThreeHalves_two_mul_sub_one
    (m n : ℕ) :
    ∫ u, (gegenbauerThreeHalves ℝ m).eval (2 * u - 1) * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)
      ∂gegenbauerThreeHalvesUnitIntervalMeasure =
        if m = n then gegenbauerThreeHalvesNormSq n / 8 else 0 := by
  have h :=
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
      fun x => (gegenbauerThreeHalves ℝ m).eval x * (gegenbauerThreeHalves ℝ n).eval x
  rw [integral_gegenbauerThreeHalves_mul_gegenbauerThreeHalves, smul_eq_mul] at h
  split_ifs at h ⊢ <;> linarith

/-- **Reflection of the fraction multiplies the `n`-th Gegenbauer moment by `(-1)ⁿ`**, by the parity
of `C_n^{(3/2)}`. -/
theorem integral_gegenbauerThreeHalves_two_mul_sub_one_smul_comp_one_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (f : ℝ → E) :
    ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) • f (1 - u)
        ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      (-1 : ℝ) ^ n • ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) • f u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [← measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure.integral_comp
    (measurableEmbedding_subLeft (1 : ℝ))
    fun u => (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) • f u, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [show 2 * u - 1 = -(2 * (1 - u) - 1) by ring, gegenbauerThreeHalves_eval_neg, smul_smul]

/-! ### The isometry of the weighted `L²` spaces -/

/-- An almost-everywhere equality for `gegenbauerThreeHalvesMeasure` pulls back along
`u ↦ 2u - 1` to one for `gegenbauerThreeHalvesUnitIntervalMeasure`. -/
private theorem ae_eq_comp_two_mul_sub_one {β : Type*} {g g' : ℝ → β}
    (h : g =ᵐ[gegenbauerThreeHalvesMeasure] g') :
    (fun u => g (2 * u - 1)) =ᵐ[gegenbauerThreeHalvesUnitIntervalMeasure]
      fun u => g' (2 * u - 1) :=
  (Measure.ae_smul_measure_iff (by norm_num : (8 : ℝ≥0) ≠ 0)).1
    (measurePreserving_two_mul_sub_one_gegenbauerThreeHalves.quasiMeasurePreserving.ae_eq_comp h)

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **The `L²` isometry of the change of variable.** It sends a function `f` of `x ∈ [-1, 1]` to
the function `√8 f(2u - 1)` of the fraction `u ∈ [0, 1]`; the factor `√8` makes it an isometry
from `L²((1 - x²) dx)` onto `L²(u (1 - u) du)`. -/
noncomputable def gegenbauerThreeHalvesUnitIntervalL2Equiv :
    Lp 𝕜 2 gegenbauerThreeHalvesMeasure ≃ₗᵢ[𝕜] Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure :=
  (Lp.compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_two_mul_sub_one_gegenbauerThreeHalves
    measurePreserving_add_one_div_two_gegenbauerThreeHalves
    two_mul_sub_one_comp_add_one_div_two_ae).trans
    (Lp.smulMeasureₗᵢ gegenbauerThreeHalvesUnitIntervalMeasure 2 𝕜 (by norm_num))

variable {𝕜}

/-- The isometry `gegenbauerThreeHalvesUnitIntervalL2Equiv` is `f ↦ √8 f(2u - 1)`. -/
theorem coeFn_gegenbauerThreeHalvesUnitIntervalL2Equiv (f : Lp 𝕜 2 gegenbauerThreeHalvesMeasure) :
    ⇑(gegenbauerThreeHalvesUnitIntervalL2Equiv 𝕜 f) =ᵐ[gegenbauerThreeHalvesUnitIntervalMeasure]
      fun u => Real.sqrt 8 • f (2 * u - 1) := by
  filter_upwards [Lp.coeFn_smulMeasureₗᵢ (μ := gegenbauerThreeHalvesUnitIntervalMeasure) (p := 2)
      (E := 𝕜) (𝕜 := 𝕜) (by norm_num : (8 : ℝ≥0) ≠ 0) _,
    (Measure.ae_smul_measure_iff (by norm_num : (8 : ℝ≥0) ≠ 0)).1
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜
        measurePreserving_two_mul_sub_one_gegenbauerThreeHalves
        measurePreserving_add_one_div_two_gegenbauerThreeHalves
        two_mul_sub_one_comp_add_one_div_two_ae f)] with u h₁ h₂
  rw [gegenbauerThreeHalvesUnitIntervalL2Equiv, LinearIsometryEquiv.trans_apply, h₁, h₂,
    Real.sqrt_eq_rpow]
  norm_num

/-- The inverse isometry is `g ↦ g((x + 1) / 2) / √8`. -/
theorem coeFn_gegenbauerThreeHalvesUnitIntervalL2Equiv_symm
    (g : Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure) :
    ⇑((gegenbauerThreeHalvesUnitIntervalL2Equiv 𝕜).symm g) =ᵐ[gegenbauerThreeHalvesMeasure]
      fun x => (Real.sqrt 8)⁻¹ • g ((x + 1) / 2) := by
  have hcomp := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜
    measurePreserving_two_mul_sub_one_gegenbauerThreeHalves
    measurePreserving_add_one_div_two_gegenbauerThreeHalves
    two_mul_sub_one_comp_add_one_div_two_ae
    ((Lp.smulMeasureₗᵢ gegenbauerThreeHalvesUnitIntervalMeasure 2 𝕜
      (by norm_num : (8 : ℝ≥0) ≠ 0)).symm g)
  have hscale :=
    measurePreserving_add_one_div_two_gegenbauerThreeHalves.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smulMeasureₗᵢ_symm (𝕜 := 𝕜) (by norm_num : (8 : ℝ≥0) ≠ 0) g)
  filter_upwards [hcomp, hscale] with x h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [gegenbauerThreeHalvesUnitIntervalL2Equiv, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, h₁, h₂, Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num)]
  norm_num

/-! ### The Hilbert basis on the unit interval -/

variable (𝕜) in
/-- **The Gegenbauer polynomials of index `3/2` on the unit interval are a Hilbert basis of
`L²(u (1 - u) du)`.** It is `EpsilonEridani.gegenbauerThreeHalvesHilbertBasis` transported along
the isometry `gegenbauerThreeHalvesUnitIntervalL2Equiv` of the change of variable `x = 2u - 1`. -/
noncomputable def gegenbauerThreeHalvesUnitIntervalHilbertBasis :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure) :=
  (gegenbauerThreeHalvesHilbertBasis 𝕜).mapₗᵢ (gegenbauerThreeHalvesUnitIntervalL2Equiv 𝕜)

/-- The basis vectors are the image of the normalized Gegenbauer modes under the change of
variable. -/
@[simp]
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_apply (n : ℕ) :
    gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜 n =
      gegenbauerThreeHalvesUnitIntervalL2Equiv 𝕜 (normalizedGegenbauerThreeHalvesLp 𝕜 n) := by
  rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis, HilbertBasis.mapₗᵢ_apply,
    coe_gegenbauerThreeHalvesHilbertBasis]

/-- The `n`-th basis vector is the mode `√8 normalizedGegenbauerThreeHalves n (2u - 1)` of the
fraction `u`, with `normalizedGegenbauerThreeHalves` the normalized Gegenbauer mode. This pins
the basis to the family. -/
theorem coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis (n : ℕ) :
    ⇑(gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜 n)
      =ᵐ[gegenbauerThreeHalvesUnitIntervalMeasure]
      fun u => (algebraMap ℝ 𝕜) (Real.sqrt 8 * normalizedGegenbauerThreeHalves n (2 * u - 1)) := by
  rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis_apply]
  filter_upwards [coeFn_gegenbauerThreeHalvesUnitIntervalL2Equiv
      (normalizedGegenbauerThreeHalvesLp 𝕜 n),
    ae_eq_comp_two_mul_sub_one (coeFn_normalizedGegenbauerThreeHalvesLp (𝕜 := 𝕜) n)] with u h₁ h₂
  rw [h₁, h₂, map_mul, RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]

/-- The `n`-th coordinate of `f` under the Hilbert basis on the unit interval is its inner product
with the image of the `n`-th normalized Gegenbauer mode under the change of variable. -/
@[simp]
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_inner
    (f : Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure) (n : ℕ) :
    (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr f n =
      inner 𝕜 (gegenbauerThreeHalvesUnitIntervalL2Equiv 𝕜 (normalizedGegenbauerThreeHalvesLp 𝕜 n))
        f := by
  rw [HilbertBasis.repr_apply_apply, gegenbauerThreeHalvesUnitIntervalHilbertBasis_apply]

/-- **The `n`-th Gegenbauer coefficient of a function of the fraction.** The `n`-th coordinate of
`f` under the Hilbert basis on the unit interval is
`∫₀¹ √8 normalizedGegenbauerThreeHalves n (2u - 1) f(u) u (1 - u) du`. -/
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply
    (f : Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure) (n : ℕ) :
    (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr f n =
      ∫ u, (algebraMap ℝ 𝕜) (Real.sqrt 8 * normalizedGegenbauerThreeHalves n (2 * u - 1)) * f u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis (𝕜 := 𝕜) n] with u hu
  rw [hu, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  exact mul_comm _ _

/-- The factor `√8 / √h_n` between the `n`-th coordinate under the Hilbert basis on the unit
interval and the unnormalised `n`-th Gegenbauer moment is positive; here `h_n` is the squared norm
`gegenbauerThreeHalvesNormSq n`. -/
theorem sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_pos (n : ℕ) :
    0 < Real.sqrt 8 / Real.sqrt (gegenbauerThreeHalvesNormSq n) :=
  div_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (gegenbauerThreeHalvesNormSq_pos n))

/-- The normalization factor of the constant Gegenbauer mode on the unit interval is `√6`. -/
@[simp]
theorem sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_zero :
    Real.sqrt 8 / Real.sqrt (gegenbauerThreeHalvesNormSq 0) = Real.sqrt 6 := by
  rw [← Real.sqrt_div (by norm_num)]
  norm_num [gegenbauerThreeHalvesNormSq_def]

/-- The zeroth normalized Gegenbauer basis vector on the unit interval is `√6` almost
everywhere. -/
theorem coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero :
    ⇑(gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜 0)
      =ᵐ[gegenbauerThreeHalvesUnitIntervalMeasure] fun _ => (Real.sqrt 6 : 𝕜) := by
  simpa only [normalizedGegenbauerThreeHalves_def, gegenbauerThreeHalves_zero, Polynomial.eval_one,
    mul_one_div, sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_zero, RCLike.algebraMap_eq_ofReal]
    using coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis (𝕜 := 𝕜) 0

/-- The `n`-th coordinate of `f` under the Hilbert basis on the unit interval is a positive multiple
(`sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_pos`) of its unnormalised Gegenbauer moment
`∫₀¹ C_n^{(3/2)}(2u - 1) f(u) u (1 - u) du`. -/
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_integral
    (f : Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure) (n : ℕ) :
    (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr f n =
      (algebraMap ℝ 𝕜) (Real.sqrt 8 / Real.sqrt (gegenbauerThreeHalvesNormSq n)) *
        ∫ u, (algebraMap ℝ 𝕜) ((gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) * f u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [normalizedGegenbauerThreeHalves_def, map_mul, map_div₀]
  ring

/-- The `n`-th coordinate of `f` under the Hilbert basis on the unit interval is `a` times that of
`g` exactly when the same holds for their unnormalised `n`-th Gegenbauer moments. -/
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_iff
    {f g : Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure} {n : ℕ} {a : 𝕜} :
    (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr f n =
        a * (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr g n ↔
      ∫ u, (algebraMap ℝ 𝕜) ((gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) * f u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure =
        a * ∫ u, (algebraMap ℝ 𝕜) ((gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) * g u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_integral,
    gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_integral, mul_left_comm a,
    mul_right_inj'
      ((map_ne_zero _).2 (sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_pos n).ne')]

/-- **An element of `L²(u (1 - u) du)` is determined by its Gegenbauer moments**
`∫₀¹ C_n^{(3/2)}(2u - 1) f(u) u (1 - u) du`. -/
theorem eq_of_forall_integral_gegenbauerThreeHalves_two_mul_sub_one_mul_eq
    {f g : Lp 𝕜 2 gegenbauerThreeHalvesUnitIntervalMeasure}
    (h : ∀ n, ∫ u, (algebraMap ℝ 𝕜) ((gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) * f u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u, (algebraMap ℝ 𝕜) ((gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) * g u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure) : f = g := by
  refine (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr.injective
    (lp.ext (funext fun n => ?_))
  simpa only [one_mul] using
    gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_iff.2
      ((h n).trans (one_mul _).symm)

end EpsilonEridani
