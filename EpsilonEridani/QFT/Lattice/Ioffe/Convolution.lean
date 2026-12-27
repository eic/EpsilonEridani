/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.DensitySpace
public import EpsilonEridani.QFT.Factorization.Convolution.Functional
public import EpsilonEridani.QFT.Lattice.Ioffe.LightCone
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.RealExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurableExtensions

/-!
# Convolution with a plus distribution in Ioffe time

The Ioffe-time distribution `Q ν = ∫₀¹ exp (i ν x) f x dx` of a density `f` on the
momentum-fraction interval turns the collinear convolution `K ⊗ f` into the average
`∫₀¹ K w Q (w ν) dw` over smaller Ioffe times. A kernel singular at `w = 1`, regulated by the plus
prescription, becomes `∫₀¹ K w (Q (w ν) - Q ν) dw`, which converges when `K w (1 - w)` is
integrable because `Q` is Lipschitz. Matching relations between Euclidean matrix elements and
collinear densities at fixed separation, and the evolution of the densities, are both written with
this operation.

The link between the two forms is the expansion in local operators,
`Q ν = ∑ₙ (i ν) ^ n / n! M[f](n + 1)`, whose coefficients are the Mellin moments of the density. The
convolution multiplies the `n`-th term by the moment `∫₀¹ K w (w ^ n - 1) dw` of the plus
distribution, so two densities whose moments are related by these factors have Ioffe-time
distributions related by the convolution.

Densities are taken in the Banach space `DensitySpace 1 = L¹((0, 1], dx)`, on which the Ioffe-time
distribution and its convolution at a fixed `ν` are bounded functionals.

## Main definitions

* `lightConeIoffeTimeDistributionL ν`: the Ioffe-time distribution at `ν` as a bounded functional of
  the density.
* `ioffePlusConvolve K Q ν`: the convolution `∫₀¹ K w (Q (w ν) - Q ν) dw`.
* `ioffePlusConvolveL hK ν`: the convolution of the Ioffe-time distribution of a density, as a
  bounded functional of the density.

## Main results

* `lightConeIoffeTimeDistributionL_zero_apply`: `Q 0 = M[f](1)`.
* `ext_lightConeIoffeTimeDistributionL`: a density is determined by its Ioffe-time distribution.
* `norm_lightConeIoffeTimeDistributionL_sub_le`: `‖Q ν - Q ν'‖ ≤ |ν - ν'| ‖f‖`.
* `ioffePlusConvolve_const_mul_left`, `ioffePlusConvolve_const_mul_right`,
  `ioffePlusConvolve_add_left`, `ioffePlusConvolve_sub_left`, `ioffePlusConvolve_add_right`: the
  convolution is linear in the kernel and in `Q`, additivity holding when the integrals converge.
* `hasSum_lightConeIoffeTimeDistributionL`, `hasSum_ioffePlusConvolveL`: the expansions of `Q ν` and
  of its convolution in the Mellin moments of the density.
* `intervalIntegrable_ioffePlusConvolve_integrand`, `norm_ioffePlusConvolve_le`: the convolution of
  a function with Lipschitz constant `L` converges, and is at most `|ν| L ∫₀¹ |K w| (1 - w) dw`.
* `norm_ioffePlusConvolveL_le`: the convolution is at most `|ν| ‖f‖ ∫₀¹ |K w| (1 - w) dw`.
* `lightConeIoffeTimeDistributionL_eq_ioffePlusConvolve_of_mellinDisL_eq`: if
  `M[h](n + 1) = κₙ M[f](n + 1)` for every `n`, with `κₙ` the moments of `[K]₊`, then the Ioffe-time
  distribution of `h` is the convolution of that of `f`.
* `lightConeIoffeTimeDistribution_convolve_plusFunctional`: the Ioffe-time distribution of
  `[K]₊ ⊗ f` is the convolution of that of `f`.

## References

* V. Braun, P. Górnicki and L. Mankiewicz, *Ioffe-time distributions instead of parton momentum
  distributions in description of deep inelastic scattering*, Phys. Rev. D 51 (1995) 6036.
* A. V. Radyushkin, *Quasi-parton distribution functions, momentum distributions, and
  pseudo-parton distribution functions*, Phys. Rev. D 96 (2017) 034025.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Nat
open Complex (I)

namespace EpsilonEridani.QFT.Lattice.Ioffe

open Factorization Factorization.Convolution CoefficientFunctional

variable {K : ℝ → ℝ} {f g : ℝ → ℝ}

/-! ### The Ioffe-time distribution as a bounded functional -/

private theorem integrable_indicator_coeFn (f : DensitySpace 1) :
    Integrable ((Ioc 0 1).indicator f) :=
  f.integrableOn_coeFn.integrable_indicator measurableSet_Ioc

private theorem indicator_ae_eq (h : f =ᵐ[volume.restrict (Ioc 0 1)] g) :
    (Ioc 0 1).indicator f =ᵐ[volume] (Ioc 0 1).indicator g :=
  (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 h

/-- The light-cone Ioffe-time distribution `∫₀¹ exp (i ν x) f x dx` at the Ioffe time `ν`, as a
bounded real-linear functional of the density `f` on `(0, 1]`. -/
def lightConeIoffeTimeDistributionL (ν : ℝ) : DensitySpace 1 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν
      map_add' := fun f g => by
        rw [lightConeIoffeTimeDistribution_congr_ae
          (indicator_ae_eq (ae_momentMeasure 1 ▸ Lp.coeFn_add f g)), indicator_add',
          lightConeIoffeTimeDistribution_add (integrable_indicator_coeFn f)
            (integrable_indicator_coeFn g), Pi.add_apply]
      map_smul' := fun c f => by
        have hc : (Ioc 0 1).indicator (c • ⇑f) = c • (Ioc 0 1).indicator f :=
          indicator_const_smul _ c f
        rw [lightConeIoffeTimeDistribution_congr_ae
          (indicator_ae_eq (ae_momentMeasure 1 ▸ Lp.coeFn_smul c f)), hc,
          lightConeIoffeTimeDistribution_smul, Pi.smul_apply, RingHom.id_apply] }
    1 fun f => by
      refine (norm_lightConeIoffeTimeDistribution_le _ ν).trans_eq ?_
      simp only [norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioc,
        f.norm_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs]

/-- The functional `lightConeIoffeTimeDistributionL ν` is the Ioffe-time distribution of the
representative `⇑f`, extended by zero outside `(0, 1]`. For an arbitrary convergent density see
`lightConeIoffeTimeDistributionL_toDensitySpace`. -/
theorem lightConeIoffeTimeDistributionL_apply (ν : ℝ) (f : DensitySpace 1) :
    lightConeIoffeTimeDistributionL ν f =
      lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν :=
  (rfl)

/-- The functional `lightConeIoffeTimeDistributionL ν` on the class of `f` is the Ioffe-time
distribution of `f`, restricted to `(0, 1]`. -/
@[simp]
theorem lightConeIoffeTimeDistributionL_toDensitySpace (ν : ℝ)
    (hf : MellinDisConvergent f (1 : ℝ)) :
    lightConeIoffeTimeDistributionL ν hf.toDensitySpace =
      lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν := by
  rw [lightConeIoffeTimeDistributionL_apply,
    lightConeIoffeTimeDistribution_congr_ae (indicator_ae_eq hf.coeFn_toDensitySpace)]

/-- The functional `lightConeIoffeTimeDistributionL ν` has norm at most `1`. -/
theorem norm_lightConeIoffeTimeDistributionL_le (ν : ℝ) : ‖lightConeIoffeTimeDistributionL ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- An element of `DensitySpace 1` is determined by its Ioffe-time distribution. -/
theorem ext_lightConeIoffeTimeDistributionL {f g : DensitySpace 1}
    (h : ∀ ν, lightConeIoffeTimeDistributionL ν f = lightConeIoffeTimeDistributionL ν g) :
    f = g := by
  have hfg := (lightConeIoffeTimeDistribution_eq_iff (integrable_indicator_coeFn f)
    (integrable_indicator_coeFn g)).1
      (funext fun ν => by simpa only [lightConeIoffeTimeDistributionL_apply] using h ν)
  exact Lp.ext (ae_momentMeasure 1 ▸ (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).2 hfg)

/-- The physical Fourier integral over the momentum-fraction interval. -/
theorem lightConeIoffeTimeDistributionL_eq_integral (ν : ℝ) (f : DensitySpace 1) :
    lightConeIoffeTimeDistributionL ν f =
      ∫ x in Ioc (0 : ℝ) 1, Complex.exp (↑(ν * x) * I) * (f x : ℂ) := by
  rw [lightConeIoffeTimeDistributionL_apply, lightConeIoffeTimeDistribution_eq_integral,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]

/-- At zero Ioffe time the distribution is the first Mellin moment `∫₀¹ f x dx` of the density,
for a quark density the quark number. -/
@[simp]
theorem lightConeIoffeTimeDistributionL_zero_apply (f : DensitySpace 1) :
    lightConeIoffeTimeDistributionL 0 f = mellinDisL (N := 1) (by simp) f := by
  simp [lightConeIoffeTimeDistributionL_eq_integral, mellinDisL_apply, mellinDis_def]

/-- The Ioffe-time distribution of a density is continuous in Ioffe time. -/
@[fun_prop]
theorem continuous_lightConeIoffeTimeDistributionL_apply (f : DensitySpace 1) :
    Continuous fun ν => lightConeIoffeTimeDistributionL ν f := by
  simp only [lightConeIoffeTimeDistributionL_apply]
  fun_prop

/-- The Ioffe-time distribution of a density on `(0, 1]` is Lipschitz in Ioffe time, with the
norm of the density as constant, since `|x| ≤ 1` there. -/
theorem norm_lightConeIoffeTimeDistributionL_sub_le (ν ν' : ℝ) (f : DensitySpace 1) :
    ‖lightConeIoffeTimeDistributionL ν f - lightConeIoffeTimeDistributionL ν' f‖ ≤
      |ν - ν'| * ‖f‖ := by
  have hf := (integrable_indicator_coeFn f).norm
  have hle (x : ℝ) : ‖x‖ * ‖(Ioc 0 1).indicator f x‖ ≤ ‖(Ioc 0 1).indicator f x‖ := by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [abs_of_pos hx.1] using hx.2)
    · simp [hx]
  have hq : Integrable fun x => ‖x‖ * ‖(Ioc 0 1).indicator f x‖ :=
    hf.mono' (continuous_norm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by simpa using hle x)
  rw [lightConeIoffeTimeDistributionL_apply, lightConeIoffeTimeDistributionL_apply]
  refine (norm_lightConeIoffeTimeDistribution_sub_le hq ν ν').trans
    (mul_le_mul_of_nonneg_left ((integral_mono hq hf hle).trans_eq ?_) (abs_nonneg _))
  simp only [f.norm_eq_integral_norm, norm_indicator_eq_indicator_norm,
    integral_indicator measurableSet_Ioc]

/-- The bound `norm_lightConeIoffeTimeDistributionL_sub_le` as a Lipschitz condition. -/
theorem lipschitzWith_lightConeIoffeTimeDistributionL_apply (f : DensitySpace 1) :
    LipschitzWith ‖f‖₊ fun ν => lightConeIoffeTimeDistributionL ν f :=
  LipschitzWith.of_dist_le_mul fun ν ν' => by
    rw [dist_eq_norm, Real.dist_eq, coe_nnNorm, mul_comm]
    exact norm_lightConeIoffeTimeDistributionL_sub_le ν ν' f

/-- **The expansion in local operators.** The Ioffe-time distribution is the sum of its Taylor
series at `ν = 0`, `Q ν = ∑ₙ (i ν) ^ n / n! M[f](n + 1)`, whose coefficients are the Mellin moments
of the density. -/
theorem hasSum_lightConeIoffeTimeDistributionL (ν : ℝ) (f : DensitySpace 1) :
    HasSum (fun n : ℕ => (ν * I) ^ n / n ! * mellinDisL (N := n + 1) (by simp) f)
      (lightConeIoffeTimeDistributionL ν f) := by
  have hb (n : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
      ‖(↑(ν * x) * I) ^ n / (n ! : ℂ)‖ ≤ |ν| ^ n / n ! := by
    have hx0 := hx.1
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hx.1]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  have hint (n : ℕ) : IntegrableOn (fun x : ℝ => (↑(ν * x) * I) ^ n / n ! * (f x : ℂ))
      (Ioc 0 1) :=
    f.integrableOn_coeFn.ofReal.bdd_mul (c := |ν| ^ n / n !) (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => hb n hx)
  have hsum : Summable fun n : ℕ =>
      ∫ x in Ioc (0 : ℝ) 1, ‖(↑(ν * x) * I) ^ n / n ! * (f x : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial |ν|).mul_right ‖f‖)
    rw [f.norm_eq_integral_norm, ← integral_const_mul]
    refine setIntegral_mono_on (hint n).norm (f.integrableOn_coeFn.norm.const_mul _)
      measurableSet_Ioc fun x hx => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb n hx) (norm_nonneg _)
  convert hasSum_integral_of_summable_integral_norm hint hsum using 1
  · funext n
    rw [mellinDisL_apply, mellinDis_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    ring
  · rw [lightConeIoffeTimeDistributionL_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [tsum_mul_right]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-! ### Convolution with a plus distribution in Ioffe time -/

/-- The convolution in Ioffe time of a function `Q` with the plus distribution of a kernel `K`,
`∫₀¹ K w (Q (w ν) - Q ν) dw`: the pairing of `[K]₊` with `w ↦ Q (w ν)`, for complex-valued `Q`
(`ioffePlusConvolve_ofReal`). It converges for Lipschitz `Q`, in particular for the
Ioffe-time distribution of a density, when `K w (1 - w)` is integrable
(`intervalIntegrable_ioffePlusConvolve_integrand`), and is otherwise the
default value of the Bochner integral. -/
def ioffePlusConvolve (K : ℝ → ℝ) (Q : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ∫ w in (0 : ℝ)..1, (K w : ℂ) * (Q (w * ν) - Q ν)

/-- Defining equation of `ioffePlusConvolve`. -/
theorem ioffePlusConvolve_def (K : ℝ → ℝ) (Q : ℝ → ℂ) (ν : ℝ) :
    ioffePlusConvolve K Q ν = ∫ w in (0 : ℝ)..1, (K w : ℂ) * (Q (w * ν) - Q ν) :=
  (rfl)

/-- For a real function the convolution is the plus functional paired with `w ↦ q (w ν)`. -/
theorem ioffePlusConvolve_ofReal (K q : ℝ → ℝ) (ν : ℝ) :
    ioffePlusConvolve K (fun ν => (q ν : ℂ)) ν = (plusFunctional K fun w => q (w * ν) : ℝ) := by
  rw [ioffePlusConvolve_def, plusFunctional_def, ← intervalIntegral.integral_ofReal]
  simp only [one_mul, Complex.ofReal_mul, Complex.ofReal_sub]

/-- At zero Ioffe time the convolution vanishes: a plus distribution annihilates constants. -/
@[simp]
theorem ioffePlusConvolve_apply_zero (K : ℝ → ℝ) (Q : ℝ → ℂ) : ioffePlusConvolve K Q 0 = 0 := by
  simp [ioffePlusConvolve_def]

/-- The convolution depends only on the almost-everywhere class of the kernel on `(0, 1]`. -/
theorem ioffePlusConvolve_congr_ae_left {K' : ℝ → ℝ} (Q : ℝ → ℂ) (ν : ℝ)
    (h : K =ᵐ[volume.restrict (Ioc 0 1)] K') :
    ioffePlusConvolve K Q ν = ioffePlusConvolve K' Q ν := by
  rw [ioffePlusConvolve_def, ioffePlusConvolve_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  exact h.mono fun w hw => by simp [hw]

/-- Scaling the kernel scales the convolution, with no integrability hypothesis. -/
@[simp]
theorem ioffePlusConvolve_const_mul_left (c : ℝ) (K : ℝ → ℝ) (Q : ℝ → ℂ) (ν : ℝ) :
    ioffePlusConvolve (fun w => c * K w) Q ν = c * ioffePlusConvolve K Q ν := by
  simp only [ioffePlusConvolve_def, Complex.ofReal_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- Scaling the Ioffe-time function scales the convolution, with no integrability hypothesis. -/
@[simp]
theorem ioffePlusConvolve_const_mul_right (c : ℂ) (K : ℝ → ℝ) (Q : ℝ → ℂ) (ν : ℝ) :
    ioffePlusConvolve K (fun ν => c * Q ν) ν = c * ioffePlusConvolve K Q ν := by
  simp only [ioffePlusConvolve_def, ← mul_sub, mul_left_comm _ c,
    intervalIntegral.integral_const_mul]

section Additivity

variable {K' : ℝ → ℝ} {Q R : ℝ → ℂ} {ν : ℝ}

/-- The convolution is additive in the kernel when both integrals converge. -/
theorem ioffePlusConvolve_add_left
    (hK : IntervalIntegrable (fun w => (K w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (hK' : IntervalIntegrable (fun w => (K' w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1) :
    ioffePlusConvolve (fun w => K w + K' w) Q ν =
      ioffePlusConvolve K Q ν + ioffePlusConvolve K' Q ν := by
  simp only [ioffePlusConvolve_def, ← intervalIntegral.integral_add hK hK', Complex.ofReal_add,
    add_mul]

/-- The convolution of a difference of kernels is the difference of the convolutions, when both
integrals converge. -/
theorem ioffePlusConvolve_sub_left
    (hK : IntervalIntegrable (fun w => (K w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (hK' : IntervalIntegrable (fun w => (K' w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1) :
    ioffePlusConvolve (fun w => K w - K' w) Q ν =
      ioffePlusConvolve K Q ν - ioffePlusConvolve K' Q ν := by
  simp only [ioffePlusConvolve_def, ← intervalIntegral.integral_sub hK hK', Complex.ofReal_sub,
    sub_mul]

/-- The convolution is additive in the Ioffe-time function when both integrals converge. -/
theorem ioffePlusConvolve_add_right
    (hQ : IntervalIntegrable (fun w => (K w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1)
    (hR : IntervalIntegrable (fun w => (K w : ℂ) * (R (w * ν) - R ν)) volume 0 1) :
    ioffePlusConvolve K (fun ν => Q ν + R ν) ν =
      ioffePlusConvolve K Q ν + ioffePlusConvolve K R ν := by
  simp only [ioffePlusConvolve_def, ← intervalIntegral.integral_add hQ hR, add_sub_add_comm,
    mul_add]

end Additivity

section Lipschitz

variable {Q : ℝ → ℂ} {L : ℝ≥0}

private theorem norm_ioffePlusConvolve_integrand_le (hQ : LipschitzWith L Q) (ν : ℝ) {w : ℝ}
    (hw : w ∈ Ioc (0 : ℝ) 1) :
    ‖(K w : ℂ) * (Q (w * ν) - Q ν)‖ ≤ |ν| * L * ‖K w * (1 - w)‖ := by
  have h1w : 0 ≤ 1 - w := sub_nonneg.2 hw.2
  have h := hQ.norm_sub_le (w * ν) ν
  rw [show w * ν - ν = -((1 - w) * ν) by ring, norm_neg, norm_mul, Real.norm_of_nonneg h1w,
    Real.norm_eq_abs] at h
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1w]
  calc ‖K w‖ * ‖Q (w * ν) - Q ν‖ ≤ ‖K w‖ * (L * ((1 - w) * |ν|)) := by gcongr
    _ = _ := by ring

/-- The convolution integral of a Lipschitz function converges when `K w (1 - w)` is integrable,
even if `K` is not. For the Ioffe-time distribution of a density use
`lipschitzWith_lightConeIoffeTimeDistributionL_apply`. -/
theorem intervalIntegrable_ioffePlusConvolve_integrand
    (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1)) (hQ : LipschitzWith L Q) (ν : ℝ) :
    IntervalIntegrable (fun w => (K w : ℂ) * (Q (w * ν) - Q ν)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 1)) :=
    hK.aestronglyMeasurable.of_mul_const_sub
  refine (hK.norm.const_mul (|ν| * L)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hKm).mul
      ((hQ.continuous.comp (continuous_mul_const ν)).sub
        continuous_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  exact norm_ioffePlusConvolve_integrand_le hQ ν hw

/-- The convolution at `ν` of a function with Lipschitz constant `L` is at most
`|ν| L ∫₀¹ |K w| (1 - w) dw`. -/
theorem norm_ioffePlusConvolve_le (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1))
    (hQ : LipschitzWith L Q) (ν : ℝ) :
    ‖ioffePlusConvolve K Q ν‖ ≤ |ν| * L * ∫ w in Ioc (0 : ℝ) 1, |K w| * (1 - w) := by
  rw [ioffePlusConvolve_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun w => |ν| * L * ‖K w * (1 - w)‖)
    (Filter.Eventually.of_forall fun w hw => norm_ioffePlusConvolve_integrand_le hQ ν hw)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (hK.norm.const_mul _))).trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioc (g := fun w => |K w| * (1 - w)) fun w hw => by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hw.2)]]

end Lipschitz

/-- The convolution of the Ioffe-time distribution of a density with the plus distribution of `K`,
at the Ioffe time `ν`, as a bounded real-linear functional of the density. -/
def ioffePlusConvolveL (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1)) (ν : ℝ) :
    DensitySpace 1 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ioffePlusConvolve K (fun ν => lightConeIoffeTimeDistributionL ν f) ν
      map_add' := fun f g => by
        simp only [map_add]
        exact ioffePlusConvolve_add_right
          (intervalIntegrable_ioffePlusConvolve_integrand hK
            (lipschitzWith_lightConeIoffeTimeDistributionL_apply f) ν)
          (intervalIntegrable_ioffePlusConvolve_integrand hK
            (lipschitzWith_lightConeIoffeTimeDistributionL_apply g) ν)
      map_smul' := fun c f => by
        simp only [map_smul, Complex.real_smul, ioffePlusConvolve_const_mul_right,
          RingHom.id_apply] }
    (|ν| * ∫ w in Ioc (0 : ℝ) 1, |K w| * (1 - w)) fun f =>
      (norm_ioffePlusConvolve_le hK
        (lipschitzWith_lightConeIoffeTimeDistributionL_apply f) ν).trans_eq
          (by rw [coe_nnNorm]; ring)

variable (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1))

/-- The functional `ioffePlusConvolveL hK ν` is the convolution of the Ioffe-time distribution. -/
theorem ioffePlusConvolveL_apply (ν : ℝ) (f : DensitySpace 1) :
    ioffePlusConvolveL hK ν f =
      ioffePlusConvolve K (fun ν => lightConeIoffeTimeDistributionL ν f) ν :=
  (rfl)

/-- The convolution at `ν` has norm at most `|ν| ∫₀¹ |K w| (1 - w) dw`. -/
theorem norm_ioffePlusConvolveL_le (ν : ℝ) :
    ‖ioffePlusConvolveL hK ν‖ ≤ |ν| * ∫ w in Ioc (0 : ℝ) 1, |K w| * (1 - w) :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (abs_nonneg _) <|
    setIntegral_nonneg measurableSet_Ioc fun _ hw =>
      mul_nonneg (abs_nonneg _) (sub_nonneg.2 hw.2)) _

/-- **The convolution multiplies the local-operator expansion by the moments of the kernel**: the
`n`-th term of `hasSum_lightConeIoffeTimeDistributionL` acquires the factor
`∫₀¹ K w (w ^ n - 1) dw`. -/
theorem hasSum_ioffePlusConvolveL (ν : ℝ) (f : DensitySpace 1) :
    HasSum (fun n : ℕ => (ν * I) ^ n / n ! *
      ((∫ w in (0 : ℝ)..1, (K w : ℂ) * ((w : ℂ) ^ n - 1)) * mellinDisL (N := n + 1) (by simp) f))
      (ioffePlusConvolveL hK ν f) := by
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 1)) :=
    hK.aestronglyMeasurable.of_mul_const_sub
  set M : ℕ → ℂ := fun n => mellinDisL (N := n + 1) (by simp) f
  set F : ℕ → ℝ → ℂ := fun n w => (ν * I) ^ n / n ! * ((K w : ℂ) * ((w : ℂ) ^ n - 1) * M n)
  have hF (n : ℕ) : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
      ‖F n w‖ ≤ |ν| ^ n / n ! * (n * ‖f‖) * ‖K w * (1 - w)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hM : ‖M n‖ ≤ ‖f‖ := norm_mellinDisL_apply_le _ f
    have hp := norm_ofReal_pow_sub_one_le_mul_one_sub hw.1.le hw.2 n
    have h1w : 0 ≤ 1 - w := sub_nonneg.2 hw.2
    calc ‖F n w‖ = |ν| ^ n / n ! * (‖K w‖ * ‖(w : ℂ) ^ n - 1‖ * ‖M n‖) := by
          simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
            Complex.norm_natCast, Real.norm_eq_abs]
      _ ≤ |ν| ^ n / n ! * (‖K w‖ * (n * (1 - w)) * ‖f‖) := by gcongr
      _ = _ := by rw [norm_mul, Real.norm_of_nonneg h1w]; ring
  have hint (n : ℕ) : IntegrableOn (F n) (Ioc 0 1) :=
    (hK.norm.const_mul _).mono' (((Complex.continuous_ofReal.comp_aestronglyMeasurable hKm).mul
      (by fun_prop : Continuous fun w : ℝ => (w : ℂ) ^ n - 1).aestronglyMeasurable).mul_const
        _ |>.const_mul _) (hF n)
  have hsum : Summable fun n : ℕ => ∫ w in Ioc (0 : ℝ) 1, ‖F n w‖ := by
    -- `n |ν| ^ n / n! ≤ (2 |ν|) ^ n / n!`.
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun w => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial (2 * |ν|)).mul_right
        (‖f‖ * ∫ w in Ioc (0 : ℝ) 1, ‖K w * (1 - w)‖))
    refine (integral_mono_ae (hint n).norm (hK.norm.const_mul _) (hF n)).trans ?_
    have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    rw [integral_const_mul, mul_pow]
    calc |ν| ^ n / n ! * (n * ‖f‖) * ∫ w in Ioc (0 : ℝ) 1, ‖K w * (1 - w)‖
        ≤ |ν| ^ n / n ! * (2 ^ n * ‖f‖) * ∫ w in Ioc (0 : ℝ) 1, ‖K w * (1 - w)‖ := by gcongr
      _ = _ := by ring
  convert hasSum_integral_of_summable_integral_norm hint hsum using 1
  · funext n
    simp only [F, integral_const_mul, integral_mul_const,
      intervalIntegral.integral_of_le zero_le_one, M]
  · rw [ioffePlusConvolveL_apply, ioffePlusConvolve_def,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
    have h := ((hasSum_lightConeIoffeTimeDistributionL (w * ν) f).sub
      (hasSum_lightConeIoffeTimeDistributionL ν f)).mul_left (K w : ℂ)
    refine h.tsum_eq.symm.trans (tsum_congr fun n => ?_)
    simp only [F, M]
    push_cast
    ring

include hK

/-- **From moments to Ioffe time.** If the Mellin moments of two densities are related by the
moments of the plus distribution, `M[h](n + 1) = (∫₀¹ K w (w ^ n - 1) dw) M[f](n + 1)` for every
`n`, then the Ioffe-time distribution of `h` is the convolution of that of `f` with `[K]₊`. -/
theorem lightConeIoffeTimeDistributionL_eq_ioffePlusConvolve_of_mellinDisL_eq {f h : DensitySpace 1}
    (hfh : ∀ n : ℕ, mellinDisL (N := n + 1) (by simp) h =
      (∫ w in (0 : ℝ)..1, (K w : ℂ) * ((w : ℂ) ^ n - 1)) * mellinDisL (N := n + 1) (by simp) f)
    (ν : ℝ) :
    lightConeIoffeTimeDistributionL ν h =
      ioffePlusConvolve K (fun ν => lightConeIoffeTimeDistributionL ν f) ν := by
  rw [← ioffePlusConvolveL_apply hK]
  exact (hasSum_lightConeIoffeTimeDistributionL ν h).unique
    (by simpa only [hfh] using hasSum_ioffePlusConvolveL hK ν f)

/-- **The convolution theorem in Ioffe time.** The Ioffe-time distribution of the collinear
convolution `[K]₊ ⊗ f` is the convolution in Ioffe time of that of `f`, when the double integral of
`[K]₊ ⊗ f` converges absolutely. -/
theorem lightConeIoffeTimeDistribution_convolve_plusFunctional
    (hf : MellinDisConvergent f (1 : ℝ))
    (hint : IntegrableOn (plusConvolveIntegrand K f (1 : ℝ)) (Ioc 0 1 ×ˢ Ioc 0 1)) (ν : ℝ) :
    lightConeIoffeTimeDistribution ((Ioc 0 1).indicator (convolve (plusFunctional K) f)) ν =
      ioffePlusConvolve K (lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f)) ν := by
  have h := lightConeIoffeTimeDistributionL_eq_ioffePlusConvolve_of_mellinDisL_eq hK
    (f := hf.toDensitySpace)
    (h := (mellinDisConvergent_convolve_plusFunctional hint).toDensitySpace) (fun n => ?_) ν
  · simpa only [lightConeIoffeTimeDistributionL_toDensitySpace] using h
  · have hn : ((1 : ℝ) : ℂ).re ≤ ((n : ℂ) + 1).re := by simp
    rw [mellinDisL_toDensitySpace, mellinDisL_toDensitySpace,
      mellinDis_convolve_plusFunctional (hf.of_re_le_re hn)
        (integrableOn_plusConvolveIntegrand_of_re_le_re hint hn)]
    simp only [add_sub_cancel_right, Complex.cpow_natCast]

end EpsilonEridani.QFT.Lattice.Ioffe
