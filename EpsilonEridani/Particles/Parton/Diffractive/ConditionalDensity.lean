/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional parton density in diffractive scattering

For a fixed parton amplitude and target selection, the extended nonnegative integral of the
joint diffractive density in β gives the target-survival marginal density in (ξ, t). The
physical-region spectrum must be σ-finite and absolutely continuous, as in the reduction
theorem. The marginal density may be infinite even for a σ-finite joint spectrum.

The conditional-density statement of Diffraction §2.2 needs a slice-finiteness condition.
By `ae_isProbabilityMeasure_conditionalBetaKernel_iff`, the quotient kernel is a probability
law for marginal-almost every (ξ, t) exactly when β-slice mass is finite for Lebesgue-almost
every (ξ, t). In that case the marginal is σ-finite and composition with the quotient kernel
reconstructs the joint spectrum.

Reduction to a σ-finite inclusive spectrum and positivity permit divergent β-slices. Take
the joint density `1 / β` on `0 < β ≤ 1`, `1/2 ≤ ξ ≤ 1`, `-1 ≤ t ≤ 0`, and zero elsewhere.
At `x = ξ β > 0` the change of variables gives density `1 / x` integrated over the part of
the conditioning rectangle with `ξ ≥ x`. The resulting inclusive density is bounded by
`1 / (2 * x)` and has finite mass on each `1 / k ≤ x ≤ 1` for positive integers `k`.
Each β-slice on the rectangle has infinite mass, so the real Bochner integral and the
quotient kernel vanish there while the extended marginal gives the rectangle infinite mass.

A σ-finite marginal suffices to compare the quotient with Tau Ceti's
`Measure.sigmaFiniteCondKernel`. Finite joint mass implies this hypothesis and permits
comparison with Mathlib's `Measure.condKernel`. Global probability normalization requires
finite nonzero selected mass. The joint and marginal densities then share a normalization factor,
which cancels in the conditional quotient.

These are squared-matrix-element densities at a fixed flavour and scale in the physical scheme.
Their conditional-probability interpretation uses positivity in that scheme. The marginal
formula uses Tau Ceti's `Measure.fst_withDensity_prod`. Tau Ceti previously formalized the finite
product-density formula in `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`.
Reconstruction uses Mathlib's `Measure.withDensity_compProd_withDensity`.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section ProductDensity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℝ≥0∞}
  {κ : Kernel α β}

local notation "Z" => fun x => ∫⁻ y, f (x, y) ∂ν

/-- A kernel given by normalized slices reconstructs the joint law when the slices have
finite mass almost everywhere. -/
private theorem compProd_eq_withDensity_prod [SFinite m] [IsFiniteKernel κ] (hf : Measurable f)
    (hκ : ∀ x, κ x = ν.withDensity fun y => f (x, y) / Z x)
    (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ κ = (m.prod ν).withDensity f := by
  let d (x : α) (y : β) := f (x, y) / Z x
  have hd : Measurable (Function.uncurry d) :=
    hf.div (hf.lintegral_prod_right'.comp measurable_fst)
  have heq : κ = (Kernel.const α ν).withDensity d := Kernel.ext fun x => by
    rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]
    exact hκ x
  have : IsSFiniteKernel ((Kernel.const α ν).withDensity d) := heq ▸ inferInstance
  rw [heq, Measure.withDensity_compProd_withDensity hf.lintegral_prod_right' hd,
    Measure.compProd_const]
  apply withDensity_congr_ae
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((hf.lintegral_prod_right'.comp measurable_fst).mul hd) hf)).2 ?_
  filter_upwards [hfin] with x hx
  by_cases hz : Z x = 0
  · have hzero := (lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).1 hz
    filter_upwards [hzero] with y hy
    change f (x, y) = 0 at hy
    change Z x * d x y = f (x, y)
    rw [hz, zero_mul, hy]
  · exact .of_forall fun y => ENNReal.mul_div_cancel hz hx

/-- The normalized sections are probability laws almost everywhere for the marginal precisely
when the slice masses are finite almost everywhere for the reference measure. -/
private theorem ae_isProbabilityMeasure_iff_ae_lintegral_ne_top (hf : Measurable f)
    (hκ : ∀ x, κ x = ν.withDensity fun y => f (x, y) / Z x) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (κ x)) ↔ ∀ᵐ x ∂m, Z x ≠ ∞ := by
  have hmass (x : α) : κ x univ = Z x / Z x := by
    rw [hκ, withDensity_apply _ .univ, Measure.restrict_univ, div_eq_mul_inv]
    exact lintegral_mul_const _ (hf.comp measurable_prodMk_left)
  rw [ae_withDensity_iff hf.lintegral_prod_right']
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  rw [isProbabilityMeasure_iff, hmass]
  change (Z x ≠ 0 → Z x / Z x = 1) ↔ Z x ≠ ∞
  constructor
  · intro h htop
    rw [htop] at h
    simpa using h ENNReal.top_ne_zero
  · exact fun htop hzero => ENNReal.div_self hzero htop

end ProductDensity

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  {P : Lorentz.Vector} {maxSqMass : ℝ} {μ : Measure Ω} {p : Ω → Lorentz.Vector}
  (n : Lorentz.Vector) (a : Ω → E) (T : TargetSelection P maxSqMass μ p)

/-- The real-valued target-survival density at `q = (ξ, t)`, obtained by integrating the
joint diffractive density in β. This agrees with the extended marginal density on integrable
slices. The Bochner integral is zero on nonintegrable slices. -/
def targetSurvivalDensity (q : ℝ × ℝ) : ℝ :=
  ∫ β : ℝ, diffractiveDensity n a T (β, q)

theorem targetSurvivalDensity_def (q : ℝ × ℝ) :
    targetSurvivalDensity n a T q = ∫ β : ℝ, diffractiveDensity n a T (β, q) := by rfl

/-- The target-survival density is non-negative. -/
theorem targetSurvivalDensity_nonneg (q : ℝ × ℝ) : 0 ≤ targetSurvivalDensity n a T q :=
  integral_nonneg fun _ => diffractiveDensity_nonneg n a T _

/-- Integrating out the parton fraction gives a measurable function of the conditioning pair. -/
@[fun_prop]
theorem measurable_targetSurvivalDensity : Measurable (targetSurvivalDensity n a T) :=
  (measurable_diffractiveDensity n a T).stronglyMeasurable.integral_prod_left'.measurable

/-- The conditional density of the parton fraction `β` given `q = (ξ, t)` in the physical
scheme. The formula gives zero when the target-survival density vanishes. -/
def conditionalBetaDensity (q : ℝ × ℝ) (β : ℝ) : ℝ :=
  diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q

theorem conditionalBetaDensity_def (q : ℝ × ℝ) (β : ℝ) :
    conditionalBetaDensity n a T q β =
      diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q := by rfl

/-- The density of the conditional parton fraction is non-negative. -/
theorem conditionalBetaDensity_nonneg (q : ℝ × ℝ) (β : ℝ) :
    0 ≤ conditionalBetaDensity n a T q β :=
  div_nonneg (diffractiveDensity_nonneg n a T _) (targetSurvivalDensity_nonneg n a T q)

/-- A zero target-survival density gives a zero conditional density. -/
@[simp]
theorem conditionalBetaDensity_of_targetSurvivalDensity_eq_zero {q : ℝ × ℝ}
    (hq : targetSurvivalDensity n a T q = 0) (β : ℝ) :
    conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_def, hq, div_zero]

/-- The conditional density vanishes outside the physical diffractive region. -/
@[simp]
theorem conditionalBetaDensity_of_notMem {q : ℝ × ℝ} {β : ℝ}
    (h : (β, q) ∉ diffractiveRegion) : conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_def, diffractiveDensity_of_notMem n a T h, zero_div]

/-- The conditional density is jointly measurable in the conditioning pair and parton fraction. -/
@[fun_prop]
theorem measurable_uncurry_conditionalBetaDensity :
    Measurable (Function.uncurry (conditionalBetaDensity n a T)) :=
  ((measurable_diffractiveDensity n a T).comp measurable_swap).div
    ((measurable_targetSurvivalDensity n a T).comp measurable_fst)

/-- At positive target-survival density, the conditional density integrates to one. -/
theorem integral_conditionalBetaDensity_eq_one {q : ℝ × ℝ}
    (hq : 0 < targetSurvivalDensity n a T q) :
    ∫ β, conditionalBetaDensity n a T q β = 1 := by
  simp_rw [conditionalBetaDensity_def]
  rw [integral_div, ← targetSurvivalDensity_def, div_self hq.ne']

/-- At positive target-survival density, the conditional parton fraction has a probability law. -/
theorem isProbabilityMeasure_withDensity_conditionalBetaDensity {q : ℝ × ℝ}
    (hq : 0 < targetSurvivalDensity n a T q) :
    IsProbabilityMeasure (volume.withDensity fun β => ENNReal.ofReal
      (conditionalBetaDensity n a T q β)) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (.of_forall (conditionalBetaDensity_nonneg n a T q))
    (integral_conditionalBetaDensity_eq_one n a T hq)

local notation "D" => fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diffractiveDensity n a T r.swap)
local notation "Z" => fun q : ℝ × ℝ => ∫⁻ β : ℝ, D (q, β)

private theorem measurable_swapped_density : Measurable D := by fun_prop

private theorem targetSurvivalDensity_eq_toReal (q : ℝ × ℝ) :
    targetSurvivalDensity n a T q = (Z q).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))
    (measurable_diffractiveDensity n a T |>.comp measurable_prodMk_right).aestronglyMeasurable

private theorem lintegral_diffractiveDensity_slice_ne_top_iff (q : ℝ × ℝ) :
    Z q ≠ ∞ ↔ Integrable (fun β => diffractiveDensity n a T (β, q)) :=
  lintegral_ofReal_ne_top_iff_integrable
    ((measurable_diffractiveDensity n a T).comp measurable_prodMk_right).aestronglyMeasurable
    (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))

/-- The kernel with the conditional β density. It is the zero measure on slices with
zero or infinite mass. -/
def conditionalBetaKernel : Kernel (ℝ × ℝ) ℝ where
  toFun q := volume.weighted (fun β => (diffractiveDensity n a T (β, q)).toNNReal)
  measurable' := Measure.measurable_weighted_const volume (by fun_prop)

private theorem conditionalBetaKernel_eq_withDensity_div (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q = volume.withDensity fun β => D (q, β) / Z q := by
  change (volume : Measure ℝ).weighted (fun β => (diffractiveDensity n a T (β, q)).toNNReal) = _
  rw [Measure.weighted_eq_withDensity volume (Measurable.aemeasurable (by fun_prop))]
  simp only [ENNReal.div_eq_inv_mul]
  rfl

/-- The conditional kernel has the real quotient density against Lebesgue measure. -/
theorem conditionalBetaKernel_apply (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  rw [conditionalBetaKernel_eq_withDensity_div]
  rcases eq_or_ne (Z q) 0 with hz | hz
  · have hq : targetSurvivalDensity n a T q = 0 := by
      rw [targetSurvivalDensity_eq_toReal, hz, ENNReal.toReal_zero]
    have hzero := (lintegral_eq_zero_iff
      ((measurable_swapped_density n a T).comp measurable_prodMk_left)).1 hz
    apply withDensity_congr_ae
    filter_upwards [hzero] with β hβ
    change D (q, β) = 0 at hβ
    change D (q, β) / Z q = _
    rw [hz, hβ, ENNReal.zero_div, conditionalBetaDensity_of_targetSurvivalDensity_eq_zero n a T hq,
      ENNReal.ofReal_zero]
  rcases eq_or_ne (Z q) ∞ with ht | ht
  · have hq : targetSurvivalDensity n a T q = 0 := by
      rw [targetSurvivalDensity_eq_toReal, ht, ENNReal.toReal_top]
    rw [ht]
    simp [hq]
  simp_rw [conditionalBetaDensity_def, targetSurvivalDensity_eq_toReal,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hz ht), ENNReal.ofReal_toReal ht]
  rfl

/-- The conditional kernel vanishes when the real target-survival density is zero. -/
@[simp]
theorem conditionalBetaKernel_of_targetSurvivalDensity_eq_zero {q : ℝ × ℝ}
    (hq : targetSurvivalDensity n a T q = 0) : conditionalBetaKernel n a T q = 0 := by
  simp [conditionalBetaKernel_apply, hq]

/-- A slice of the kernel is a probability law exactly when its real marginal density
is positive. -/
theorem isProbabilityMeasure_conditionalBetaKernel_iff (q : ℝ × ℝ) :
    IsProbabilityMeasure (conditionalBetaKernel n a T q) ↔ 0 < targetSurvivalDensity n a T q := by
  change IsProbabilityMeasure ((volume : Measure ℝ).weighted
    (fun β => (diffractiveDensity n a T (β, q)).toNNReal)) ↔ _
  rw [Measure.isProbabilityMeasure_weighted_iff, targetSurvivalDensity_eq_toReal,
    ENNReal.toReal_pos_iff, lt_top_iff_ne_top]
  rfl

instance : IsFiniteKernel (conditionalBetaKernel n a T) :=
  ⟨1, ENNReal.one_lt_top, fun q => by
    change (volume : Measure ℝ).weighted _ univ ≤ 1
    exact prob_le_one⟩

section Spectrum

local notation "ρ" => Measure.restrict (diffractiveSpectrum n a T) diffractiveRegion

private theorem map_swap_eq_withDensity_diffractiveDensity
    [SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map Prod.swap =
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity
        (fun r => ENNReal.ofReal (diffractiveDensity n a T r.swap)) := by
  rw [← withDensity_diffractiveDensity n a T hac]
  calc
    _ = ((volume : Measure (ℝ × ℝ × ℝ)).map Prod.swap).withDensity
        (fun r => ENNReal.ofReal (diffractiveDensity n a T r.swap)) :=
      MeasurableEquiv.prodComm.measurableEmbedding.map_withDensity_comp _
    _ = _ := by
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_swap]

/-- Finite joint mass implies integrability of almost every β-slice of the diffractive density. -/
theorem ae_integrable_diffractiveDensity_slice [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  have hInt := TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (withDensity_diffractiveDensity n a T hac).symm
    (measurable_diffractiveDensity n a T).aemeasurable
    (.of_forall (diffractiveDensity_nonneg n a T))
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hInt
  exact hInt.prod_left_ae

/-- The (ξ, t) marginal of the σ-finite, absolutely continuous physical-region spectrum has
density given by the extended nonnegative integral in β, including on slices of infinite mass. -/
theorem snd_restrict_diffractiveSpectrum [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (ρ).snd = volume.withDensity fun q =>
      ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q)) := by
  rw [← Measure.fst_map_swap, map_swap_eq_withDensity_diffractiveDensity n a T hac,
    Measure.fst_withDensity_prod (by fun_prop)]
  rfl

/-- When almost every β-slice is integrable, the marginal is given by the real
target-survival density. -/
theorem snd_restrict_diffractiveSpectrum_of_ae_integrable [SigmaFinite ρ]
    (hac : ρ ≪ volume) (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd = volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensity n a T q) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  apply withDensity_congr_ae
  filter_upwards [hSlice] with q hq
  rw [targetSurvivalDensity_eq_toReal, ENNReal.ofReal_toReal
    ((lintegral_diffractiveDensity_slice_ne_top_iff n a T q).2 hq)]
  rfl

/-- The quotient kernel reconstructs the physical-region spectrum from its σ-finite
target-survival marginal. Swapping the coordinates puts the conditioning pair (ξ, t) first.
The integrability assumption rules out divergent β-slices up to a Lebesgue-null set. -/
theorem compProd_conditionalBetaKernel [SigmaFinite ρ] (hac : ρ ≪ volume)
    (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd ⊗ₘ conditionalBetaKernel n a T = (ρ).map Prod.swap := by
  rw [snd_restrict_diffractiveSpectrum n a T hac,
    map_swap_eq_withDensity_diffractiveDensity n a T hac]
  exact compProd_eq_withDensity_prod (measurable_swapped_density n a T)
    (conditionalBetaKernel_eq_withDensity_div n a T)
    (hSlice.mono fun q => (lintegral_diffractiveDensity_slice_ne_top_iff n a T q).2)

/-- The quotient kernel is a probability law for marginal-almost every conditioning pair exactly
when the joint density is integrable in β for Lebesgue-almost every conditioning pair. -/
theorem ae_isProbabilityMeasure_conditionalBetaKernel_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (∀ᵐ q ∂(ρ).snd, IsProbabilityMeasure (conditionalBetaKernel n a T q)) ↔
      ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  exact (ae_isProbabilityMeasure_iff_ae_lintegral_ne_top (m := volume)
    (measurable_swapped_density n a T) (conditionalBetaKernel_eq_withDensity_div n a T)).trans
    (Filter.eventually_congr (.of_forall (lintegral_diffractiveDensity_slice_ne_top_iff n a T)))

local instance [SigmaFinite (ρ).snd] : SigmaFinite ((ρ).map Prod.swap).fst := by
  rw [Measure.fst_map_swap]
  infer_instance

/-- For a σ-finite target-survival marginal, the disintegration has the conditional β density
almost everywhere for that marginal. The swap puts the conditioning coordinates first. -/
theorem sigmaFiniteCondKernel_ae_eq_withDensity_conditionalBetaDensity [SigmaFinite (ρ).snd]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(ρ).snd, ((ρ).map Prod.swap).sigmaFiniteCondKernel q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have : SigmaFinite ρ := SigmaFinite.of_map ρ measurable_snd.aemeasurable
    (inferInstanceAs (SigmaFinite (ρ).snd))
  have hm := snd_restrict_diffractiveSpectrum n a T hac
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity Z) :=
    hm ▸ inferInstanceAs (SigmaFinite (ρ).snd)
  have hfin : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Z q ≠ ∞ := by
    apply ae_of_forall_lintegral_ne_top_ae_restrict (w := Z)
    exact fun _ _ h => (ae_lt_top ((measurable_swapped_density n a T).lintegral_prod_right') h).mono
      fun _ hq => hq.ne
  have h := compProd_conditionalBetaKernel n a T hac
    (hfin.mono fun q => (lintegral_diffractiveDensity_slice_ne_top_iff n a T q).1)
  rw [← Measure.fst_map_swap] at h
  have heq := Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd _ _ h
  have hae : ae (ρ).snd ≤ ae ((ρ).map Prod.swap).fst := by rw [Measure.fst_map_swap]
  filter_upwards [heq.filter_mono hae] with q hq using
    hq.symm.trans (conditionalBetaKernel_apply n a T q)

/-- In the finite, absolutely continuous case, Mathlib's conditional law of β has the
conditional β density almost everywhere for the target-survival marginal. -/
theorem condKernel_ae_eq_withDensity_conditionalBetaDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(ρ).snd, ((ρ).map Prod.swap).condKernel q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have heq := Measure.sigmaFiniteCondKernel_ae_eq_condKernel ((ρ).map Prod.swap)
  have hae : ae (ρ).snd ≤ ae ((ρ).map Prod.swap).fst := by rw [Measure.fst_map_swap]
  have hd := sigmaFiniteCondKernel_ae_eq_withDensity_conditionalBetaDensity n a T hac
  filter_upwards [heq.filter_mono hae, hd] with q hq hqd using hq.symm.trans hqd

section Normalization

/-- The physical-region joint density divided by the total selected weight. It is a joint
probability density when the spectrum has this density and the total weight is finite and
nonzero. -/
def diffractiveProbabilityDensity (r : ℝ × ℝ × ℝ) : ℝ :=
  diffractiveDensity n a T r / (ρ univ).toReal

/-- The target-survival marginal density divided by the same selected weight as the joint
probability density. The probability interpretation requires finite nonzero total weight. -/
def targetSurvivalProbabilityDensity (q : ℝ × ℝ) : ℝ :=
  targetSurvivalDensity n a T q / (ρ univ).toReal

theorem diffractiveProbabilityDensity_def (r : ℝ × ℝ × ℝ) :
    diffractiveProbabilityDensity n a T r = diffractiveDensity n a T r / (ρ univ).toReal := by rfl

theorem targetSurvivalProbabilityDensity_def (q : ℝ × ℝ) :
    targetSurvivalProbabilityDensity n a T q =
      targetSurvivalDensity n a T q / (ρ univ).toReal := by rfl

/-- The normalized marginal density integrates the normalized joint density over β. -/
theorem targetSurvivalProbabilityDensity_eq_integral (q : ℝ × ℝ) :
    targetSurvivalProbabilityDensity n a T q =
      ∫ β : ℝ, diffractiveProbabilityDensity n a T (β, q) := by
  simp_rw [targetSurvivalProbabilityDensity_def, diffractiveProbabilityDensity_def,
    integral_div, targetSurvivalDensity_def]

/-- The normalized density represents the selected spectrum scaled by its inverse mass.
If the mass is zero or infinite, this is the zero measure. -/
theorem withDensity_diffractiveProbabilityDensity [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (volume.withDensity fun r => ENNReal.ofReal (diffractiveProbabilityDensity n a T r)) =
      (ρ univ)⁻¹ • ρ := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · have hz := Measure.measure_univ_eq_zero.mp h0
    simp [diffractiveProbabilityDensity_def, hz]
  rcases eq_or_ne (ρ univ) ∞ with ht | ht
  · simp [diffractiveProbabilityDensity_def, ht]
  simp_rw [diffractiveProbabilityDensity_def, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 ht),
    ENNReal.ofReal_toReal ht, ENNReal.div_eq_inv_mul]
  rw [← withDensity_diffractiveDensity n a T hac]
  exact withDensity_smul _ (measurable_diffractiveDensity n a T).ennreal_ofReal

/-- The normalized target-survival density represents the marginal of the scaled spectrum,
including the zero measure when total selected mass is zero or infinite. -/
theorem withDensity_targetSurvivalProbabilityDensity [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) =
      ((ρ univ)⁻¹ • ρ).snd := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · have hz := Measure.measure_univ_eq_zero.mp h0
    simp [targetSurvivalProbabilityDensity_def, hz]
  rcases eq_or_ne (ρ univ) ∞ with ht | ht
  · simp [targetSurvivalProbabilityDensity_def, ht]
  have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr ht⟩
  simp_rw [targetSurvivalProbabilityDensity_def,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht,
    ENNReal.div_eq_inv_mul]
  change _ = ((ρ univ)⁻¹ • ρ).map Prod.snd
  rw [Measure.map_smul _ measurable_snd.aemeasurable]
  change _ = (ρ univ)⁻¹ • (ρ).snd
  rw [snd_restrict_diffractiveSpectrum_of_ae_integrable n a T hac
    (ae_integrable_diffractiveDensity_slice n a T hac)]
  exact withDensity_smul _ (measurable_targetSurvivalDensity n a T).ennreal_ofReal

/-- The normalized target-survival marginal has total mass one. -/
theorem isProbabilityMeasure_withDensity_targetSurvivalProbabilityDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) := by
  rw [withDensity_targetSurvivalProbabilityDensity n a T hac]
  have : NeZero ρ := ⟨fun h => h0 (Measure.measure_univ_eq_zero.mpr h)⟩
  infer_instance

/-- Dividing the probability densities cancels their common normalization and recovers
the conditional β density. -/
theorem diffractiveProbabilityDensity_div_targetSurvivalProbabilityDensity_eq_conditionalBetaDensity
    [IsFiniteMeasure ρ]
    (h0 : ρ univ ≠ 0) (q : ℝ × ℝ) (β : ℝ) :
    diffractiveProbabilityDensity n a T (β, q) / targetSurvivalProbabilityDensity n a T q =
      conditionalBetaDensity n a T q β := by
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos h0 (measure_ne_top ρ univ)).ne' _ _

end Normalization

end Spectrum

end EpsilonEridani.Particles.Parton.Diffractive
