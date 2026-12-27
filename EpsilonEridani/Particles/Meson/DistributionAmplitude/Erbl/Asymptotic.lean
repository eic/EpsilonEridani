/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Semigroup

/-!
# The asymptotic distribution amplitude under ERBL evolution

In the reduced-amplitude space `L²(u (1 - u) du)`, the constant function `6` represents the
unit-integral amplitude `6 u (1 - u)`. It spans the kernel of the ERBL generator when the
colour factor is positive. The gap between the zeroth and first anomalous dimensions gives
an exponential bound on the distance to the stationary amplitude of the same integral.

The asymptotic form of the amplitude follows the leading-order treatment of
Efremov and Radyushkin, Phys. Lett. B **94** (1980) 245, and
Lepage and Brodsky, Phys. Rev. D **22** (1980) 2157. The kernel computation uses TauCeti's
`HilbertBasis.ker_diagonalPMap_eq_span`.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Meson

open Filter MeasureTheory Polynomial QFT.QCD
open scoped NNReal Topology

local notation "μ" => gegenbauerThreeHalvesUnitIntervalMeasure
local notation "B" => gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ

namespace DistributionAmplitude

/-- The reduced form of the asymptotic distribution amplitude in the ERBL space.
Multiplying this constant function by `u (1 - u)` recovers the amplitude on `[0, 1]`. -/
def asymptoticLp : Lp ℝ 2 μ :=
  (memLp_const (6 : ℝ)).toLp (fun _ => 6)

/-- The reduced asymptotic distribution amplitude is the constant `6` almost everywhere. -/
theorem coeFn_asymptoticLp : ⇑asymptoticLp =ᵐ[μ] fun _ => 6 :=
  MemLp.coeFn_toLp _

/-- Reinstating the weight gives the existing asymptotic distribution amplitude at every scale. -/
theorem mul_asymptoticLp_ae_eq_asymptotic (Q2 : ℝ) :
    (fun u => u * (1 - u) * asymptoticLp u) =ᵐ[μ] fun u => asymptotic u Q2 := by
  have hIoc : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [gegenbauerThreeHalvesUnitIntervalMeasure_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hIoc, coeFn_asymptoticLp] with u hu h
  rw [h, asymptotic_apply_of_mem ⟨hu.1.le, hu.2⟩]
  ring

/-- The reduced asymptotic distribution amplitude has unit integral against the weight. -/
@[simp]
theorem integral_asymptoticLp : ∫ u, asymptoticLp u ∂μ = 1 := by
  rw [integral_congr_ae coeFn_asymptoticLp, integral_const]
  norm_num

end DistributionAmplitude

open DistributionAmplitude (asymptoticLp)

private theorem asymptoticLp_eq_smul_basis_zero :
    asymptoticLp = (6 / (Real.sqrt 8 / Real.sqrt (gegenbauerThreeHalvesNormSq 0))) • B 0 := by
  apply Lp.ext
  filter_upwards [DistributionAmplitude.coeFn_asymptoticLp,
    Lp.coeFn_smul (6 / (Real.sqrt 8 / Real.sqrt (gegenbauerThreeHalvesNormSq 0))) (B 0),
    coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis (𝕜 := ℝ) 0] with u hu hs hb
  rw [hu, hs, Pi.smul_apply, smul_eq_mul, hb, Algebra.algebraMap_self_apply,
    normalizedGegenbauerThreeHalves_def]
  simp only [gegenbauerThreeHalves_zero, eval_one, mul_one_div]
  exact (div_mul_cancel₀ _ (sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_pos 0).ne').symm

variable (c : ColorFactors) (hc : 0 ≤ c.cF)

/-- The asymptotic amplitude is stationary under ERBL evolution. -/
@[simp]
theorem erblSemigroup_asymptoticLp (τ : ℝ≥0) :
    erblSemigroup c hc τ asymptoticLp = asymptoticLp := by
  rw [asymptoticLp_eq_smul_basis_zero, map_smul,
    erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis]
  simp

/-- For a positive colour factor, the kernel of the ERBL generator is the line spanned by the
reduced asymptotic amplitude. -/
theorem ker_generator_erblSemigroup (hcF : 0 < c.cF) :
    (erblSemigroup c hcF.le).toStronglyContinuousSemigroup.generator.ker =
      ℝ ∙ asymptoticLp := by
  have hzeros : {n | -erblAnomalousDimension c n = 0} = ({0} : Set ℕ) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [(erblAnomalousDimension_add_one_pos hcF n).ne']
  have hfinite : {n | -erblAnomalousDimension c n = 0}.Finite := hzeros ▸ Set.finite_singleton 0
  rw [generator_erblSemigroup, HilbertBasis.ker_diagonalPMap_eq_span B _ hfinite,
    hzeros, Set.image_singleton,
    asymptoticLp_eq_smul_basis_zero, Submodule.span_singleton_smul_eq]
  exact isUnit_iff_ne_zero.mpr
    (div_ne_zero (by norm_num) (sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_pos 0).ne')

/-- The asymptotic amplitude is the unique zero mode with unit integral. Membership in the
kernel includes membership in the domain of the generator. -/
theorem mem_ker_generator_erblSemigroup_and_integral_eq_one_iff (hcF : 0 < c.cF) (g : Lp ℝ 2 μ) :
    (g ∈ (erblSemigroup c hcF.le).toStronglyContinuousSemigroup.generator.ker ∧
      (∫ u, g u ∂μ) = 1) ↔ g = asymptoticLp := by
  rw [ker_generator_erblSemigroup c hcF, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, rfl⟩, ha⟩
    rw [integral_congr_ae (Lp.coeFn_smul a asymptoticLp)] at ha
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
      DistributionAmplitude.integral_asymptoticLp, mul_one] at ha
    simp [ha]
  · rintro rfl
    exact ⟨⟨1, one_smul _ _⟩, DistributionAmplitude.integral_asymptoticLp⟩

private theorem norm_erblSemigroup_le_of_integral_eq_zero (τ : ℝ≥0) (g : Lp ℝ 2 μ)
    (hg : ∫ u, g u ∂μ = 0) :
    ‖erblSemigroup c hc τ g‖ ≤ Real.exp (-erblAnomalousDimension c 1 * τ) * ‖g‖ := by
  have hzero : (B).repr g 0 = 0 := by
    rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_integral]
    simp [hg]
  rw [← (B).repr.norm_map (erblSemigroup c hc τ g), ← (B).repr.norm_map g,
    ← Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_erblSemigroup, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero => simp [hzero]
  | succ n =>
    simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (erblAnomalousDimension_monotone hc (by omega))) τ.coe_nonneg)) (norm_nonneg _)

/-- The distance to the stationary amplitude of the same integral decays at the rate set by
the anomalous dimension of the degree-one Gegenbauer mode. -/
theorem norm_erblSemigroup_sub_asymptoticLp_le (τ : ℝ≥0) (g : Lp ℝ 2 μ) :
    ‖erblSemigroup c hc τ g - (∫ u, g u ∂μ) • asymptoticLp‖ ≤
      Real.exp (-erblAnomalousDimension c 1 * τ) * ‖g - (∫ u, g u ∂μ) • asymptoticLp‖ := by
  let a := (∫ u, g u ∂μ) • asymptoticLp
  have ha : erblSemigroup c hc τ a = a := by
    simp [a, map_smul]
  have hga : ∫ u, (g - a) u ∂μ = 0 := by
    simp only [integral_congr_ae (Lp.coeFn_sub g a), Pi.sub_apply,
      integral_sub ((Lp.memLp g).integrable (by norm_num)) ((Lp.memLp a).integrable (by norm_num))]
    dsimp only [a]
    rw [integral_congr_ae (Lp.coeFn_smul _ _)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
      DistributionAmplitude.integral_asymptoticLp, mul_one, sub_self]
  simpa only [map_sub, ha, a] using norm_erblSemigroup_le_of_integral_eq_zero c hc τ (g - a) hga

/-- When the colour factor is positive, every ERBL orbit converges in the weighted norm to the
constant reduced amplitude of the same integral. -/
theorem tendsto_erblSemigroup (hcF : 0 < c.cF) (g : Lp ℝ 2 μ) :
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ g) atTop
      (𝓝 ((∫ u, g u ∂μ) • asymptoticLp)) := by
  have hγ : 0 < erblAnomalousDimension c 1 := erblAnomalousDimension_add_one_pos hcF 0
  have htime : Tendsto (fun τ : ℝ≥0 => erblAnomalousDimension c 1 * τ) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hγ
  have hexp : Tendsto (fun τ : ℝ≥0 => Real.exp (-erblAnomalousDimension c 1 * τ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact tendsto_const_nhds.squeeze (by
    simpa only [zero_mul] using hexp.mul_const ‖g - (∫ u, g u ∂μ) • asymptoticLp‖)
      (fun _ => norm_nonneg _)
      (fun τ => norm_erblSemigroup_sub_asymptoticLp_le c hcF.le τ g)

/-- A unit-integral initial amplitude converges to the asymptotic distribution amplitude. -/
theorem tendsto_erblSemigroup_asymptoticLp (hcF : 0 < c.cF) {g : Lp ℝ 2 μ}
    (hg : ∫ u, g u ∂μ = 1) :
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ g) atTop (𝓝 asymptoticLp) := by
  simpa only [hg, one_smul] using tendsto_erblSemigroup c hcF g

/-! ### A two-term amplitude -/

/-- Under ERBL evolution, the degree-two Gegenbauer perturbation of the asymptotic amplitude is
scaled by the exponential of its negative anomalous dimension times the evolution time. -/
theorem erblSemigroup_asymptoticLp_add_smul_gegenbauer_two (a : ℝ) (τ : ℝ≥0) :
    erblSemigroup c hc τ (asymptoticLp + a • B 2) =
      asymptoticLp + (a * Real.exp (-erblAnomalousDimension c 2 * τ)) • B 2 := by
  rw [map_add, map_smul, erblSemigroup_asymptoticLp,
    erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis, smul_smul]

/-- For a positive colour factor, the ERBL orbit of the asymptotic amplitude with a degree-two
Gegenbauer perturbation converges to the asymptotic amplitude in the weighted norm. -/
theorem tendsto_erblSemigroup_asymptoticLp_add_smul_gegenbauer_two (hcF : 0 < c.cF) (a : ℝ) :
    Tendsto (fun τ : ℝ≥0 => erblSemigroup c hcF.le τ (asymptoticLp + a • B 2)) atTop
      (𝓝 asymptoticLp) := by
  have hm : ∫ u, (B 2) u ∂μ = 0 := by
    have h : (B).repr (B 2) 0 = (0 : ℝ) * (B).repr 0 0 := by
      rw [HilbertBasis.repr_self, lp.single_apply]
      simp
    simpa using gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_iff.mp h
  apply tendsto_erblSemigroup_asymptoticLp c hcF
  simp only [integral_congr_ae (Lp.coeFn_add _ _), Pi.add_apply,
    integral_add ((Lp.memLp asymptoticLp).integrable (by norm_num))
      ((Lp.memLp (a • B 2)).integrable (by norm_num))]
  rw [integral_congr_ae (Lp.coeFn_smul a (B 2))]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hm, mul_zero, add_zero,
    DistributionAmplitude.integral_asymptoticLp]

end EpsilonEridani.Particles.Meson
