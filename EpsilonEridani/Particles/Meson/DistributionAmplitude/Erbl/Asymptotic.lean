/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Semigroup
import EpsilonEridani.Mathematics.Analysis.Semigroups.CauchyProblem.EigenbasisExtensions
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The asymptotic distribution amplitude under ERBL evolution

In the reduced-amplitude space `L²(u (1 - u) du)`, the constant function `6` represents the
unit-integral amplitude `6 u (1 - u)`. It spans the kernel of the ERBL generator when the
colour factor is positive, which makes it the unique stationary amplitude with unit integral.
The gap between the zeroth and first anomalous dimensions gives an exponential bound on the
distance to the stationary amplitude of the same integral.

The asymptotic form of the amplitude follows the leading-order treatment of
Efremov and Radyushkin, Phys. Lett. B **94** (1980) 245, and
Lepage and Brodsky, Phys. Rev. D **22** (1980) 2157.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Meson

open Filter MeasureTheory QFT.QCD
open scoped NNReal Topology

local notation "μ" => gegenbauerThreeHalvesUnitIntervalMeasure
local notation "B" => gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ

namespace DistributionAmplitude

/-- The reduced form of the asymptotic distribution amplitude in the ERBL space.
Multiplying this constant function by `u (1 - u)` recovers the amplitude on `[0, 1]`. -/
def reducedAsymptoticLp : Lp ℝ 2 μ :=
  Lp.const 2 μ 6

/-- The reduced asymptotic distribution amplitude is the constant `6` almost everywhere. -/
theorem coeFn_reducedAsymptoticLp : ⇑reducedAsymptoticLp =ᵐ[μ] fun _ => 6 :=
  Lp.coeFn_const ..

/-- Reinstating the weight and extending by zero outside `[0, 1]` recovers the asymptotic
distribution amplitude Lebesgue-almost everywhere at every scale. -/
theorem indicator_mul_reducedAsymptoticLp_ae_eq_asymptotic (Q2 : ℝ) :
    (Set.Icc (0 : ℝ) 1).indicator (fun u => u * (1 - u) * reducedAsymptoticLp u) =ᵐ[volume]
      fun u => asymptotic u Q2 := by
  have hac : volume.restrict (Set.Ioo (0 : ℝ) 1) ≪ μ := by
    rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (ENNReal.ofReal_pos.2 (mul_pos hu.1 (sub_pos.2 hu.2))).ne'
  simp only [asymptotic_apply]
  rw [← ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [hac.ae_eq coeFn_reducedAsymptoticLp] with u hu
  rw [hu]
  ring

/-- The reduced asymptotic distribution amplitude has unit integral against the weight. -/
@[simp]
theorem integral_reducedAsymptoticLp : ∫ u, reducedAsymptoticLp u ∂μ = 1 := by
  rw [integral_congr_ae coeFn_reducedAsymptoticLp, integral_const]
  norm_num

/-- The reduced asymptotic amplitude is `√6` times the constant Gegenbauer basis vector. -/
theorem reducedAsymptoticLp_eq_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero :
    reducedAsymptoticLp = Real.sqrt 6 • B 0 := by
  apply Lp.ext
  filter_upwards [coeFn_reducedAsymptoticLp, Lp.coeFn_smul (Real.sqrt 6) (B 0),
    coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero (𝕜 := ℝ)] with u hu hs hb
  rw [hu, hs, Pi.smul_apply, smul_eq_mul, hb, RCLike.ofReal_real_eq_id, id_eq,
    Real.mul_self_sqrt (by norm_num)]

/-- The reduced asymptotic amplitude has only a zeroth Gegenbauer coordinate, equal to `√6`. -/
@[simp↓]
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_reducedAsymptoticLp (n : ℕ) :
    (B).repr reducedAsymptoticLp n = if n = 0 then Real.sqrt 6 else 0 := by
  rw [reducedAsymptoticLp_eq_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero, map_smul,
    HilbertBasis.repr_self, FunLike.coe_smul, Pi.smul_apply]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, lp.single_apply_ne _ _ _ hn]

end DistributionAmplitude

open DistributionAmplitude
  (reducedAsymptoticLp
    reducedAsymptoticLp_eq_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero)

variable (c : ColorFactors) (hc : 0 ≤ c.cF)

/-- The asymptotic amplitude is stationary under ERBL evolution. -/
@[simp]
theorem erblSemigroup_reducedAsymptoticLp (τ : ℝ≥0) :
    erblSemigroup c hc τ reducedAsymptoticLp = reducedAsymptoticLp := by
  rw [reducedAsymptoticLp_eq_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero, map_smul,
    erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis]
  simp

/-- For a positive colour factor, the kernel of the ERBL generator is the line spanned by the
reduced asymptotic amplitude. -/
theorem ker_generator_erblSemigroup (hcF : 0 < c.cF) :
    (erblSemigroup c hcF.le).toStronglyContinuousSemigroup.generator.ker =
      ℝ ∙ reducedAsymptoticLp := by
  have hzeros : {n | -erblAnomalousDimension c n = 0} = ({0} : Set ℕ) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [(erblAnomalousDimension_add_one_pos hcF n).ne']
  have hfinite : {n | -erblAnomalousDimension c n = 0}.Finite := hzeros ▸ Set.finite_singleton 0
  -- TauCeti identifies the kernel of the diagonal generator with the span of its zero modes.
  rw [generator_erblSemigroup, HilbertBasis.ker_diagonalPMap_eq_span B _ hfinite, hzeros,
    Set.image_singleton,
    reducedAsymptoticLp_eq_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_zero,
    Submodule.span_singleton_smul_eq]
  exact isUnit_iff_ne_zero.mpr (by positivity)

/-- For a positive colour factor, the asymptotic amplitude is the unique zero mode of the ERBL
generator with unit integral. Membership in the kernel includes membership in the domain of the
generator. -/
@[simp↓]
theorem mem_ker_generator_erblSemigroup_and_integral_eq_one_iff (hcF : 0 < c.cF) (g : Lp ℝ 2 μ) :
    (g ∈ (erblSemigroup c hcF.le).toStronglyContinuousSemigroup.generator.ker ∧
      (∫ u, g u ∂μ) = 1) ↔ g = reducedAsymptoticLp := by
  rw [ker_generator_erblSemigroup c hcF, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, rfl⟩, ha⟩
    rw [← Lp.integralPositiveLinearMap_apply, map_smul, Lp.integralPositiveLinearMap_apply,
      smul_eq_mul, DistributionAmplitude.integral_reducedAsymptoticLp, mul_one] at ha
    simp [ha]
  · rintro rfl
    exact ⟨⟨1, one_smul _ _⟩, DistributionAmplitude.integral_reducedAsymptoticLp⟩

private theorem norm_erblSemigroup_le_of_integral_eq_zero (τ : ℝ≥0) (g : Lp ℝ 2 μ)
    (hg : ∫ u, g u ∂μ = 0) :
    ‖erblSemigroup c hc τ g‖ ≤ Real.exp (-erblAnomalousDimension c 1 * τ) * ‖g‖ := by
  apply norm_apply_le_of_generator_eq_smul
    (S := (erblSemigroup c hc).toStronglyContinuousSemigroup)
    (generator_erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis c hc) _ τ
  intro n hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [integral_eq_inv_sqrt_six_mul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_zero,
      mul_eq_zero] at hg
    exact hn (hg.resolve_left (by positivity))
  exact neg_le_neg (erblAnomalousDimension_monotone hc (by omega))

/-- The distance to the stationary amplitude of the same integral is at most `exp (-γ₁ τ)` times
its initial value, where `γ₁` is the anomalous dimension of the degree-one Gegenbauer mode. For a
positive colour factor this is an exponential decay bound. -/
theorem norm_erblSemigroup_sub_integral_smul_reducedAsymptoticLp_le
    (τ : ℝ≥0) (g : Lp ℝ 2 μ) :
    ‖erblSemigroup c hc τ g - (∫ u, g u ∂μ) • reducedAsymptoticLp‖ ≤
      Real.exp (-erblAnomalousDimension c 1 * τ) *
        ‖g - (∫ u, g u ∂μ) • reducedAsymptoticLp‖ := by
  let a := (∫ u, g u ∂μ) • reducedAsymptoticLp
  have ha : erblSemigroup c hc τ a = a := by
    simp [a, map_smul]
  have hga : ∫ u, (g - a) u ∂μ = 0 := by
    simp only [a, ← Lp.integralPositiveLinearMap_apply, map_sub, map_smul]
    simp only [Lp.integralPositiveLinearMap_apply, smul_eq_mul,
      DistributionAmplitude.integral_reducedAsymptoticLp, mul_one, sub_self]
  simpa only [map_sub, ha, a] using norm_erblSemigroup_le_of_integral_eq_zero c hc τ (g - a) hga

/-- When the colour factor is positive, every ERBL orbit converges in the weighted norm to the
constant reduced amplitude of the same integral. -/
theorem tendsto_erblSemigroup (hcF : 0 < c.cF) (g : Lp ℝ 2 μ) :
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ g) atTop
      (𝓝 ((∫ u, g u ∂μ) • reducedAsymptoticLp)) := by
  have hγ : 0 < erblAnomalousDimension c 1 := erblAnomalousDimension_add_one_pos hcF 0
  have htime : Tendsto (fun τ : ℝ≥0 => erblAnomalousDimension c 1 * τ) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hγ
  have hexp : Tendsto (fun τ : ℝ≥0 => Real.exp (-erblAnomalousDimension c 1 * τ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact tendsto_const_nhds.squeeze (by
    simpa only [zero_mul] using hexp.mul_const ‖g - (∫ u, g u ∂μ) • reducedAsymptoticLp‖)
      (fun _ => norm_nonneg _)
      (fun τ => norm_erblSemigroup_sub_integral_smul_reducedAsymptoticLp_le c hcF.le τ g)

/-- For a positive colour factor, the ERBL orbit of every unit-integral initial amplitude
converges in the weighted norm to the reduced asymptotic amplitude. -/
theorem tendsto_erblSemigroup_of_integral_eq_one (hcF : 0 < c.cF) {g : Lp ℝ 2 μ}
    (hg : ∫ u, g u ∂μ = 1) :
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ g) atTop (𝓝 reducedAsymptoticLp) := by
  simpa only [hg, one_smul] using tendsto_erblSemigroup c hcF g

/-! ### A two-term amplitude -/

/-- ERBL evolution scales a normalized Gegenbauer perturbation of the asymptotic amplitude
by the exponential of its negative anomalous dimension times the evolution time. -/
theorem erblSemigroup_reducedAsymptoticLp_add_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis
    (n : ℕ) (a : ℝ) (τ : ℝ≥0) :
    erblSemigroup c hc τ (reducedAsymptoticLp + a • B n) =
      reducedAsymptoticLp + (a * Real.exp (-erblAnomalousDimension c n * τ)) • B n := by
  rw [map_add, map_smul, erblSemigroup_reducedAsymptoticLp,
    erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis, smul_smul]

/-- For a positive colour factor, the ERBL orbit of the asymptotic amplitude with a
positive-degree Gegenbauer perturbation converges to the asymptotic amplitude in the weighted norm.
The degree-two example is the case `n = 2`. -/
theorem
    tendsto_erblSemigroup_reducedAsymptoticLp_add_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis
    (hcF : 0 < c.cF) {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ (reducedAsymptoticLp + a • B n)) atTop
      (𝓝 reducedAsymptoticLp) := by
  apply tendsto_erblSemigroup_of_integral_eq_one c hcF
  simp only [← Lp.integralPositiveLinearMap_apply, map_add, map_smul]
  simp only [Lp.integralPositiveLinearMap_apply, smul_eq_mul,
    DistributionAmplitude.integral_reducedAsymptoticLp,
    integral_gegenbauerThreeHalvesUnitIntervalHilbertBasis, ite_eq_right hn, mul_zero, add_zero]

example (hcF : 0 < c.cF) (a : ℝ) :
    (∀ τ : ℝ≥0, erblSemigroup c hcF.le τ (reducedAsymptoticLp + a • B 2) =
      reducedAsymptoticLp + (a * Real.exp (-erblAnomalousDimension c 2 * τ)) • B 2) ∧
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ (reducedAsymptoticLp + a • B 2)) atTop
      (𝓝 reducedAsymptoticLp) :=
  ⟨erblSemigroup_reducedAsymptoticLp_add_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis
    c hcF.le 2 a,
    tendsto_erblSemigroup_reducedAsymptoticLp_add_smul_gegenbauerThreeHalvesUnitIntervalHilbertBasis
      c hcF (by decide : 2 ≠ 0) a⟩

end EpsilonEridani.Particles.Meson
