/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.HilbertBasis
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
public import EpsilonEridani.Mathematics.Probability.Distributions.BetaExtensions
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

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
* `EpsilonEridani.smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure`: six times the
  measure is Mathlib's beta distribution `ProbabilityTheory.betaMeasure 2 2`.
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalMeasure_univ`: the total mass is `1 / 6`.
* `ContinuousOn.integrable_gegenbauerThreeHalvesUnitIntervalMeasure`: a function continuous on
  `[0, 1]` is integrable for the measure.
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
* `EpsilonEridani.gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply`: the `n`-th
  coordinate of a function of the fraction is the weighted integral
  `∫ √8 normalizedGegenbauerThreeHalves n (2u - 1) f(u) u (1 - u) du`.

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

/-- Six times `gegenbauerThreeHalvesUnitIntervalMeasure`, the measure `6 u (1 - u) du`, is the
beta distribution with shape parameters `2` and `2`. -/
theorem smul_gegenbauerThreeHalvesUnitIntervalMeasure_eq_betaMeasure :
    (6 : ℝ≥0∞) • gegenbauerThreeHalvesUnitIntervalMeasure = ProbabilityTheory.betaMeasure 2 2 := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity,
    ← withDensity_indicator measurableSet_Ioc, ← withDensity_smul' _ _ ENNReal.ofNat_ne_top,
    ProbabilityTheory.betaMeasure]
  congr 1
  funext u
  rw [Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt u 0 with h₀ | h₀
  · rw [ProbabilityTheory.betaPDF_eq_zero_of_nonpos h₀,
      Set.indicator_of_notMem fun h : u ∈ Set.Ioc (0 : ℝ) 1 => h₀.not_gt h.1,
      mul_zero]
  rcases lt_or_ge u 1 with h₁ | h₁
  · rw [ProbabilityTheory.betaPDF_of_pos_lt_one h₀ h₁,
      Set.indicator_of_mem (⟨h₀, h₁.le⟩ : u ∈ Set.Ioc (0 : ℝ) 1), ProbabilityTheory.beta_two_two,
      ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    congr 1
    ring
  -- for `1 ≤ u` both densities vanish; the weight `u (1 - u)` is `0` at the endpoint `u = 1`
  rw [ProbabilityTheory.betaPDF_eq_zero_of_one_le h₁]
  exact mul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun _ => ENNReal.ofReal_eq_zero.2
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))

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

/-- A function continuous on `[0, 1]` is integrable for `gegenbauerThreeHalvesUnitIntervalMeasure`.
-/
theorem _root_.ContinuousOn.integrable_gegenbauerThreeHalvesUnitIntervalMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Integrable f gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
  simp_rw [ENNReal.toReal_ofReal']
  exact (by fun_prop : Continuous fun u : ℝ => max (u * (1 - u)) 0).continuousOn.smul hf

/-! ### The change of variable `x = 2u - 1` -/

/-- **The change of variable `x = 2u - 1`.** For every function `f`,
`∫₋₁¹ f(x) (1 - x²) dx = 8 ∫₀¹ f(2u - 1) u (1 - u) du`: the weight becomes `4 u (1 - u)` and the
Jacobian is `2`. No integrability is needed, the map being affine. -/
theorem
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂gegenbauerThreeHalvesMeasure =
      (8 : ℝ) • ∫ u, f (2 * u - 1) ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  have hw (u : ℝ) : (1 - (2 * u - 1) ^ 2) • f (2 * u - 1) =
      (4 : ℝ) • ((u * (1 - u)) • f (2 * u - 1)) := by
    rw [smul_smul]
    congr 1
    ring
  have h : ∫ x in -1..1, (1 - x ^ 2) • f x =
      (2 : ℝ) • ∫ u in 0..1, (1 - (2 * u - 1) ^ 2) • f (2 * u - 1) := by
    rw [intervalIntegral.integral_comp_mul_sub (fun x : ℝ => (1 - x ^ 2) • f x) two_ne_zero,
      smul_inv_smul₀ two_ne_zero]
    norm_num
  rw [integral_gegenbauerThreeHalvesMeasure, integral_gegenbauerThreeHalvesUnitIntervalMeasure, h]
  simp only [hw]
  rw [intervalIntegral.integral_smul, smul_smul]
  norm_num

/-- **The inverse change of variable `u = (x + 1) / 2`.** For every function `g` of the fraction,
`∫₀¹ g(u) u (1 - u) du = (1 / 8) ∫₋₁¹ g((x + 1) / 2) (1 - x²) dx`. -/
theorem
    integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_smul_integral_gegenbauerThreeHalvesMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ u, g u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      (8 : ℝ)⁻¹ • ∫ x, g ((x + 1) / 2) ∂gegenbauerThreeHalvesMeasure := by
  have h (u : ℝ) : (2 * u - 1 + 1) / 2 = u := by ring
  rw [
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure,
    inv_smul_smul₀ (by norm_num)]
  simp only [h]

/-- **The change of variable as a measure-preserving map.** The affine map `u ↦ 2u - 1` carries
`8 u (1 - u) du` on `(0, 1]` onto `(1 - x²) dx` on `(-1, 1]`. -/
theorem measurePreserving_two_mul_sub_one_gegenbauerThreeHalves :
    MeasurePreserving (fun u : ℝ => 2 * u - 1)
      ((8 : ℝ≥0) • gegenbauerThreeHalvesUnitIntervalMeasure) gegenbauerThreeHalvesMeasure := by
  refine ⟨by fun_prop, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable, integral_smul_nnreal_measure,
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure,
    NNReal.smul_def]
  norm_num

/-- The inverse change of variable `x ↦ (x + 1) / 2` carries `(1 - x²) dx` on `(-1, 1]` onto
`8 u (1 - u) du` on `(0, 1]`. -/
theorem measurePreserving_add_one_div_two_gegenbauerThreeHalves :
    MeasurePreserving (fun x : ℝ => (x + 1) / 2) gegenbauerThreeHalvesMeasure
      ((8 : ℝ≥0) • gegenbauerThreeHalvesUnitIntervalMeasure) where
  measurable := by fun_prop
  map_eq := by
    have h : (fun x : ℝ => (x + 1) / 2) ∘ (fun u : ℝ => 2 * u - 1) = id := by
      funext u
      simp only [Function.comp_apply, id_eq]
      ring
    rw [← measurePreserving_two_mul_sub_one_gegenbauerThreeHalves.map_eq,
      Measure.map_map (by fun_prop) (by fun_prop), h, Measure.map_id]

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

/-! ### The isometry of the weighted `L²` spaces -/

/-- `u ↦ 2u - 1` undoes `x ↦ (x + 1) / 2`. -/
private theorem two_mul_sub_one_comp_add_one_div_two :
    (fun u : ℝ => 2 * u - 1) ∘ (fun x : ℝ => (x + 1) / 2) = id := by
  funext x
  simp only [Function.comp_apply, id_eq]
  ring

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
    (ae_of_all _ (congrFun two_mul_sub_one_comp_add_one_div_two))).trans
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
        (ae_of_all _ (congrFun two_mul_sub_one_comp_add_one_div_two)) f)] with u h₁ h₂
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
    (ae_of_all _ (congrFun two_mul_sub_one_comp_add_one_div_two))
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

end EpsilonEridani
