/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.DensitySpace
public import EpsilonEridani.QFT.Factorization.Convolution.Functional
public import EpsilonEridani.QFT.Lattice.Ioffe.LightCone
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

* `ioffeTimeL ν`: the Ioffe-time distribution at `ν` as a bounded functional of the density.
* `plusConvolve K Q ν`: the convolution `∫₀¹ K w (Q (w ν) - Q ν) dw`.
* `plusConvolveL hK ν`: the convolution of the Ioffe-time distribution of a density, as a bounded
  functional of the density.

## Main results

* `norm_ioffeTimeL_sub_le`: `‖Q ν - Q ν'‖ ≤ |ν - ν'| ‖f‖`.
* `hasSum_ioffeTimeL`, `hasSum_plusConvolveL`: the expansions of `Q ν` and of its convolution in the
  Mellin moments of the density.
* `norm_plusConvolveL_le`: the convolution is at most `|ν| ‖f‖ ∫₀¹ |K w| (1 - w) dw`.
* `ioffeTimeL_eq_plusConvolve_of_mellinDisL_eq`: if `M[h](n + 1) = κₙ M[f](n + 1)` for every `n`,
  with `κₙ` the moments of `[K]₊`, then the Ioffe-time distribution of `h` is the convolution of
  that of `f`.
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

private theorem integrable_indicator_of_mellinDisConvergent
    (hf : MellinDisConvergent f (1 : ℝ)) : Integrable ((Ioc 0 1).indicator f) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  simpa using mellinDisConvergent_iff_integrableOn_rpow_mul.1 hf

private theorem integrable_indicator_coeFn (f : DensitySpace 1) :
    Integrable ((Ioc 0 1).indicator f) :=
  integrable_indicator_of_mellinDisConvergent (f.mellinDisConvergent (by simp))

private theorem indicator_ae_eq (h : f =ᵐ[volume.restrict (Ioc 0 1)] g) :
    (Ioc 0 1).indicator f =ᵐ[volume] (Ioc 0 1).indicator g :=
  (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 h

/-- The light-cone Ioffe-time distribution `∫₀¹ exp (i ν x) f x dx` at the Ioffe time `ν`, as a
bounded real-linear functional of the density `f` on `(0, 1]`. -/
def ioffeTimeL (ν : ℝ) : DensitySpace 1 →L[ℝ] ℂ :=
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

/-- The functional `ioffeTimeL ν` is the Ioffe-time distribution of any representative. -/
theorem ioffeTimeL_apply (ν : ℝ) (f : DensitySpace 1) :
    ioffeTimeL ν f = lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν :=
  (rfl)

/-- The functional `ioffeTimeL ν` on the class of `f` is the Ioffe-time distribution of `f`,
restricted to `(0, 1]`. -/
@[simp]
theorem ioffeTimeL_toDensitySpace (ν : ℝ) (hf : MellinDisConvergent f (1 : ℝ)) :
    ioffeTimeL ν hf.toDensitySpace = lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f) ν := by
  rw [ioffeTimeL_apply,
    lightConeIoffeTimeDistribution_congr_ae (indicator_ae_eq hf.coeFn_toDensitySpace)]

/-- The functional `ioffeTimeL ν` has norm at most `1`. -/
theorem norm_ioffeTimeL_le (ν : ℝ) : ‖ioffeTimeL ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The physical Fourier integral over the momentum-fraction interval. -/
theorem ioffeTimeL_eq_integral (ν : ℝ) (f : DensitySpace 1) :
    ioffeTimeL ν f = ∫ x in Ioc (0 : ℝ) 1, Complex.exp (↑(ν * x) * I) * (f x : ℂ) := by
  rw [ioffeTimeL_apply, lightConeIoffeTimeDistribution_eq_integral,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]

private theorem integrableOn_coeFn (f : DensitySpace 1) : IntegrableOn (fun x => f x) (Ioc 0 1) :=
  (integrable_indicator_iff measurableSet_Ioc).1 (integrable_indicator_coeFn f)

private theorem norm_eq_integral_norm (f : DensitySpace 1) :
    ‖f‖ = ∫ x in Ioc (0 : ℝ) 1, ‖f x‖ := by
  simp only [f.norm_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs]

private theorem integrableOn_exp_mul_coeFn (ν : ℝ) (f : DensitySpace 1) :
    IntegrableOn (fun x : ℝ => Complex.exp (↑(ν * x) * I) * (f x : ℂ)) (Ioc 0 1) :=
  (integrableOn_coeFn f).ofReal.bdd_mul (c := 1) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)

/-- The Ioffe-time distribution of a density on `(0, 1]` is Lipschitz in Ioffe time, with the
norm of the density as constant, since `|x| ≤ 1` there. -/
theorem norm_ioffeTimeL_sub_le (ν ν' : ℝ) (f : DensitySpace 1) :
    ‖ioffeTimeL ν f - ioffeTimeL ν' f‖ ≤ |ν - ν'| * ‖f‖ := by
  rw [ioffeTimeL_eq_integral, ioffeTimeL_eq_integral,
    ← integral_sub (integrableOn_exp_mul_coeFn ν f) (integrableOn_exp_mul_coeFn ν' f),
    norm_eq_integral_norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_coeFn f).norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hexp : Complex.exp (↑(ν * x) * I) - Complex.exp (↑(ν' * x) * I) =
      Complex.exp (↑(ν' * x) * I) * (Complex.exp (I * ↑((ν - ν') * x)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [← sub_mul, norm_mul, Complex.norm_real, hexp, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul]
  refine mul_le_mul_of_nonneg_right (Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_)
    (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hx.2

private theorem norm_mellinDisL_apply_le {N : ℂ} (hN : 1 ≤ N.re) (f : DensitySpace 1) :
    ‖mellinDisL hN f‖ ≤ ‖f‖ := by
  simpa using (mellinDisL hN).le_of_opNorm_le (norm_mellinDisL_le hN) f

/-- **The expansion in local operators.** The Ioffe-time distribution is the sum of its Taylor
series at `ν = 0`, `Q ν = ∑ₙ (i ν) ^ n / n! M[f](n + 1)`, whose coefficients are the Mellin moments
of the density. -/
theorem hasSum_ioffeTimeL (ν : ℝ) (f : DensitySpace 1) :
    HasSum (fun n : ℕ => (ν * I) ^ n / n ! * mellinDisL (N := n + 1) (by simp) f)
      (ioffeTimeL ν f) := by
  have hint (n : ℕ) : IntegrableOn (fun x : ℝ => (↑(ν * x) * I) ^ n / n ! * (f x : ℂ))
      (Ioc 0 1) := by
    refine (integrableOn_coeFn f).ofReal.bdd_mul (c := |ν| ^ n / n !) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 := hx.1
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hx.1]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  have hsum : Summable fun n : ℕ =>
      ∫ x in Ioc (0 : ℝ) 1, ‖(↑(ν * x) * I) ^ n / n ! * (f x : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial |ν|).mul_right ‖f‖)
    rw [norm_eq_integral_norm, ← integral_const_mul]
    refine setIntegral_mono_on (hint n).norm ((integrableOn_coeFn f).norm.const_mul _)
      measurableSet_Ioc fun x hx => ?_
    have hx0 := hx.1
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hx.1]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  convert hasSum_integral_of_summable_integral_norm hint hsum using 1
  · funext n
    rw [mellinDisL_apply, mellinDis_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    ring
  · rw [ioffeTimeL_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [tsum_mul_right]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-! ### Convolution with a plus distribution in Ioffe time -/

/-- The convolution in Ioffe time of a function `Q` with the plus distribution of a kernel `K`,
`∫₀¹ K w (Q (w ν) - Q ν) dw`: the pairing of `[K]₊` with `w ↦ Q (w ν)`, for complex-valued `Q`
(`plusConvolve_ofReal`). It converges for the Ioffe-time distribution of a density when
`K w (1 - w)` is integrable (`intervalIntegrable_plusConvolve_integrand`), and is otherwise the
default value of the Bochner integral. -/
def plusConvolve (K : ℝ → ℝ) (Q : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ∫ w in (0 : ℝ)..1, (K w : ℂ) * (Q (w * ν) - Q ν)

/-- Defining equation of `plusConvolve`. -/
theorem plusConvolve_def (K : ℝ → ℝ) (Q : ℝ → ℂ) (ν : ℝ) :
    plusConvolve K Q ν = ∫ w in (0 : ℝ)..1, (K w : ℂ) * (Q (w * ν) - Q ν) :=
  (rfl)

/-- For a real function the convolution is the plus functional paired with `w ↦ q (w ν)`. -/
theorem plusConvolve_ofReal (K q : ℝ → ℝ) (ν : ℝ) :
    plusConvolve K (fun ν => (q ν : ℂ)) ν = (plusFunctional K fun w => q (w * ν) : ℝ) := by
  rw [plusConvolve_def, plusFunctional_def, ← intervalIntegral.integral_ofReal]
  simp only [one_mul, Complex.ofReal_mul, Complex.ofReal_sub]

/-- At zero Ioffe time the convolution vanishes: a plus distribution annihilates constants. -/
@[simp]
theorem plusConvolve_apply_zero (K : ℝ → ℝ) (Q : ℝ → ℂ) : plusConvolve K Q 0 = 0 := by
  simp [plusConvolve_def]

private theorem norm_plusConvolve_integrand_le (ν : ℝ) (f : DensitySpace 1) {w : ℝ}
    (hw : w ∈ Ioc (0 : ℝ) 1) :
    ‖(K w : ℂ) * (ioffeTimeL (w * ν) f - ioffeTimeL ν f)‖ ≤ |ν| * ‖f‖ * ‖K w * (1 - w)‖ := by
  have h1w : 0 ≤ 1 - w := sub_nonneg.2 hw.2
  have h := norm_ioffeTimeL_sub_le (w * ν) ν f
  rw [show w * ν - ν = -((1 - w) * ν) by ring, abs_neg, abs_mul, abs_of_nonneg h1w] at h
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1w]
  calc ‖K w‖ * ‖ioffeTimeL (w * ν) f - ioffeTimeL ν f‖
      ≤ ‖K w‖ * ((1 - w) * |ν| * ‖f‖) := by gcongr
    _ = _ := by ring

/-- The convolution integral of the Ioffe-time distribution of a density converges when
`K w (1 - w)` is integrable, even if `K` is not. -/
theorem intervalIntegrable_plusConvolve_integrand
    (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1)) (ν : ℝ) (f : DensitySpace 1) :
    IntervalIntegrable (fun w => (K w : ℂ) * (ioffeTimeL (w * ν) f - ioffeTimeL ν f))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 1)) :=
    hK.aestronglyMeasurable.of_mul_const_sub
  have hQ : Continuous fun w : ℝ => ioffeTimeL (w * ν) f := by
    simp only [ioffeTimeL_apply]
    fun_prop
  refine (hK.norm.const_mul (|ν| * ‖f‖)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hKm).mul
      (hQ.sub continuous_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  exact norm_plusConvolve_integrand_le ν f hw

/-- The convolution of the Ioffe-time distribution of a density with the plus distribution of `K`,
at the Ioffe time `ν`, as a bounded real-linear functional of the density. -/
def plusConvolveL (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1)) (ν : ℝ) :
    DensitySpace 1 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => plusConvolve K (fun ν => ioffeTimeL ν f) ν
      map_add' := fun f g => by
        simp only [plusConvolve_def]
        rw [← intervalIntegral.integral_add (intervalIntegrable_plusConvolve_integrand hK ν f)
          (intervalIntegrable_plusConvolve_integrand hK ν g)]
        congr 1 with w
        simp only [map_add]
        ring
      map_smul' := fun c f => by
        simp only [plusConvolve_def, map_smul, RingHom.id_apply, ← intervalIntegral.integral_smul]
        congr 1 with w
        simp only [Complex.real_smul]
        ring }
    (|ν| * ∫ w in Ioc (0 : ℝ) 1, |K w| * (1 - w)) fun f => by
      refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (g := fun w => |ν| * ‖f‖ * ‖K w * (1 - w)‖)
        (Filter.Eventually.of_forall fun w hw => norm_plusConvolve_integrand_le ν f hw)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
          (hK.norm.const_mul _))).trans_eq ?_
      rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul,
        setIntegral_congr_fun measurableSet_Ioc (g := fun w => |K w| * (1 - w)) fun w hw => by
          simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hw.2)]]
      ring

variable (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1))

/-- The functional `plusConvolveL hK ν` is the convolution of the Ioffe-time distribution. -/
theorem plusConvolveL_apply (ν : ℝ) (f : DensitySpace 1) :
    plusConvolveL hK ν f = plusConvolve K (fun ν => ioffeTimeL ν f) ν :=
  (rfl)

/-- The convolution at `ν` has norm at most `|ν| ∫₀¹ |K w| (1 - w) dw`. -/
theorem norm_plusConvolveL_le (ν : ℝ) :
    ‖plusConvolveL hK ν‖ ≤ |ν| * ∫ w in Ioc (0 : ℝ) 1, |K w| * (1 - w) :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (abs_nonneg _) <|
    setIntegral_nonneg measurableSet_Ioc fun _ hw =>
      mul_nonneg (abs_nonneg _) (sub_nonneg.2 hw.2)) _

private theorem norm_pow_sub_one_le {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
    ‖(w : ℂ) ^ n - 1‖ ≤ n * (1 - w) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  exact abs_pow_sub_one_le_mul_one_sub hw.1.le hw.2 n

/-- **The convolution multiplies the local-operator expansion by the moments of the kernel**: the
`n`-th term of `hasSum_ioffeTimeL` acquires the factor `∫₀¹ K w (w ^ n - 1) dw`. -/
theorem hasSum_plusConvolveL (ν : ℝ) (f : DensitySpace 1) :
    HasSum (fun n : ℕ => (ν * I) ^ n / n ! *
      ((∫ w in (0 : ℝ)..1, (K w : ℂ) * ((w : ℂ) ^ n - 1)) * mellinDisL (N := n + 1) (by simp) f))
      (plusConvolveL hK ν f) := by
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 1)) :=
    hK.aestronglyMeasurable.of_mul_const_sub
  set M : ℕ → ℂ := fun n => mellinDisL (N := n + 1) (by simp) f
  set F : ℕ → ℝ → ℂ := fun n w => (ν * I) ^ n / n ! * ((K w : ℂ) * ((w : ℂ) ^ n - 1) * M n)
  have hF (n : ℕ) : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
      ‖F n w‖ ≤ |ν| ^ n / n ! * (n * ‖f‖) * ‖K w * (1 - w)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hM : ‖M n‖ ≤ ‖f‖ := norm_mellinDisL_apply_le _ f
    have hp := norm_pow_sub_one_le hw n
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
  · rw [plusConvolveL_apply, plusConvolve_def, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
    have h := ((hasSum_ioffeTimeL (w * ν) f).sub (hasSum_ioffeTimeL ν f)).mul_left (K w : ℂ)
    refine h.tsum_eq.symm.trans (tsum_congr fun n => ?_)
    simp only [F, M]
    push_cast
    ring

include hK

/-- **From moments to Ioffe time.** If the Mellin moments of two densities are related by the
moments of the plus distribution, `M[h](n + 1) = (∫₀¹ K w (w ^ n - 1) dw) M[f](n + 1)` for every
`n`, then the Ioffe-time distribution of `h` is the convolution of that of `f` with `[K]₊`. -/
theorem ioffeTimeL_eq_plusConvolve_of_mellinDisL_eq {f h : DensitySpace 1}
    (hfh : ∀ n : ℕ, mellinDisL (N := n + 1) (by simp) h =
      (∫ w in (0 : ℝ)..1, (K w : ℂ) * ((w : ℂ) ^ n - 1)) * mellinDisL (N := n + 1) (by simp) f)
    (ν : ℝ) : ioffeTimeL ν h = plusConvolve K (fun ν => ioffeTimeL ν f) ν := by
  rw [← plusConvolveL_apply hK]
  exact (hasSum_ioffeTimeL ν h).unique (by simpa only [hfh] using hasSum_plusConvolveL hK ν f)

/-- **The convolution theorem in Ioffe time.** The Ioffe-time distribution of the collinear
convolution `[K]₊ ⊗ f` is the convolution in Ioffe time of that of `f`, when the double integral of
`[K]₊ ⊗ f` converges absolutely. -/
theorem lightConeIoffeTimeDistribution_convolve_plusFunctional
    (hf : MellinDisConvergent f (1 : ℝ))
    (hint : IntegrableOn (plusConvolveIntegrand K f (1 : ℝ)) (Ioc 0 1 ×ˢ Ioc 0 1)) (ν : ℝ) :
    lightConeIoffeTimeDistribution ((Ioc 0 1).indicator (convolve (plusFunctional K) f)) ν =
      plusConvolve K (lightConeIoffeTimeDistribution ((Ioc 0 1).indicator f)) ν := by
  have h := ioffeTimeL_eq_plusConvolve_of_mellinDisL_eq hK (f := hf.toDensitySpace)
    (h := (mellinDisConvergent_convolve_plusFunctional hint).toDensitySpace) (fun n => ?_) ν
  · simpa only [ioffeTimeL_toDensitySpace] using h
  · have hn : ((1 : ℝ) : ℂ).re ≤ ((n : ℂ) + 1).re := by simp
    rw [mellinDisL_toDensitySpace, mellinDisL_toDensitySpace,
      mellinDis_convolve_plusFunctional (hf.of_re_le_re hn)
        (integrableOn_plusConvolveIntegrand_of_re_le_re hint hn)]
    simp only [add_sub_cancel_right, Complex.cpow_natCast]

end EpsilonEridani.QFT.Lattice.Ioffe
