/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Exclusive.Deconvolution.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Covering.DensityTheoremExtensions
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The leading-order DVCS hard kernel and the imaginary part of a Compton form factor

At leading order in the strong coupling, the deeply virtual Compton amplitude convolves a
generalized parton distribution `H(x, ξ, t)` with the hard kernel coming from the two photon
attachments to the struck quark line,

  `ℋ(ξ, t) = ∫_{-1}^{1} dx [1 / (ξ - x - i0) - 1 / (ξ + x - i0)] H(x, ξ, t)`

(Belitsky, Müller and Kirchner 2002; Diehl 2003), per quark flavour; the flavour sum weighted by
the squared quark charges is taken afterwards and is not part of this file. The `-i0` is the
Feynman prescription of the two hard quark propagators, and it is a limit, not a number: the
kernel is singular on the cross-over lines `x = ±ξ`. This file keeps the prescription explicit.
`regulatedHardKernelLO ε x ξ` is the kernel at finite `ε`, and `regulatedCffLO ε H i ξ t` the
corresponding Compton form factor; the leading-order Compton form factor is the limit `ε → 0⁺`.

## Main results

* `regulatedHardKernelLO_neg_momentumFraction`: the kernel is odd in `x`. Hence
  `regulatedCffLO_eq_of_forall_sub_neg_eq`: the Compton form factor sees `H` only through the
  combination `H(x, ξ, t) - H(-x, ξ, t)`, odd in `x`, which for `x > 0` is the quark plus
  antiquark distribution; the valence combination, even in `x`, drops out
  (`regulatedCffLO_eq_zero_of_forall_neg_eq`).
* `regulatedHardKernelLO_neg_skewness`: reversing the skewness conjugates the kernel.
* `im_regulatedHardKernelLO`: the imaginary part of the kernel is `π` times a difference of
  upper half-plane Poisson kernels with poles at `±ξ + iε`.
* `tendsto_im_regulatedCffLO` and its Lebesgue-point form
  `tendsto_im_regulatedCffLO_of_tendsto_lintegral`: for `H` integrable on `[-1, 1]` and `|ξ| < 1`,
  `Im ℋ_ε(ξ, t) → π (H(ξ, ξ, t) - H(-ξ, ξ, t))` as `ε → 0⁺`, provided `x ↦ H(x, ξ, t)` is
  continuous at `x = ±ξ` (or merely has Lebesgue points there). The imaginary part of the
  leading-order Compton form factor samples the distribution on the cross-over line only.

The integrability hypothesis on `[-1, 1]` is what allows the small-`x` growth of realistic
distributions; boundedness is not assumed. The proof is Fatou's theorem for Poisson integrals
over `[-1, 1]` (`TauCeti.tendsto_setIntegral_upperHalfPlanePoissonKernel_mul_of_tendsto`) along
the vertical approach `±ξ + iε`.

The real part, the principal-value integral of the same kernel, is not treated here.

## References

* A. V. Belitsky, D. Müller and A. Kirchner, *Theory of deeply virtual Compton scattering on the
  nucleon*, Nucl. Phys. B **629** (2002) 323, arXiv:hep-ph/0112108.
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  arXiv:hep-ph/0307382.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Exclusive
namespace DVCS

open Complex MeasureTheory Filter Metric Set Topology TauCeti
open scoped Real ComplexConjugate
open EpsilonEridani.Particles.Parton.GPD (Gpd)

variable {Flavor : Type}

/-! ## The regulated hard kernel -/

/-- The leading-order DVCS hard kernel `1 / (ξ - x - iε) - 1 / (ξ + x - iε)` with the Feynman
prescription of the two hard quark propagators kept at finite regulator `ε`. The physical kernel
is its limit `ε → 0⁺`. -/
def regulatedHardKernelLO (ε x ξ : ℝ) : ℂ :=
  ((ξ - x : ℝ) - ε * I)⁻¹ - ((ξ + x : ℝ) - ε * I)⁻¹

theorem regulatedHardKernelLO_def (ε x ξ : ℝ) :
    regulatedHardKernelLO ε x ξ = ((ξ - x : ℝ) - ε * I)⁻¹ - ((ξ + x : ℝ) - ε * I)⁻¹ := (rfl)

/-- The hard kernel is odd in the momentum fraction. -/
@[simp]
theorem regulatedHardKernelLO_neg_momentumFraction (ε x ξ : ℝ) :
    regulatedHardKernelLO ε (-x) ξ = -regulatedHardKernelLO ε x ξ := by
  simp only [regulatedHardKernelLO_def, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]

/-- **Crossing.** Reversing the skewness complex-conjugates the hard kernel. -/
@[simp]
theorem regulatedHardKernelLO_neg_skewness (ε x ξ : ℝ) :
    regulatedHardKernelLO ε x (-ξ) = conj (regulatedHardKernelLO ε x ξ) := by
  have h₁ : (((-ξ - x : ℝ) : ℂ) - ε * I) = -(((ξ + x : ℝ) : ℂ) + ε * I) := by
    push_cast; ring
  have h₂ : (((-ξ + x : ℝ) : ℂ) - ε * I) = -(((ξ - x : ℝ) : ℂ) + ε * I) := by
    push_cast; ring
  simp only [regulatedHardKernelLO_def, map_sub, map_inv₀, map_mul, conj_ofReal, conj_I, h₁, h₂,
    inv_neg]
  ring

/-- The imaginary part of the hard kernel in closed form: two Lorentzians of width `ε` centred on
the cross-over lines `x = ξ` and `x = -ξ`. -/
theorem im_regulatedHardKernelLO_eq (ε x ξ : ℝ) :
    (regulatedHardKernelLO ε x ξ).im = ε / ((ξ - x) ^ 2 + ε ^ 2) - ε / ((ξ + x) ^ 2 + ε ^ 2) := by
  simp [regulatedHardKernelLO_def, inv_im, normSq_apply, sq]

/-- The imaginary part of the hard kernel is `π` times the difference of the upper half-plane
Poisson kernels with poles at `ξ + iε` and `-ξ + iε`. -/
theorem im_regulatedHardKernelLO (ε x ξ : ℝ) :
    (regulatedHardKernelLO ε x ξ).im =
      π * (upperHalfPlanePoissonKernel (ξ + ε * I) x -
        upperHalfPlanePoissonKernel (-ξ + ε * I) x) := by
  rw [im_regulatedHardKernelLO_eq, upperHalfPlanePoissonKernel_eq,
    upperHalfPlanePoissonKernel_eq, normSq_ofReal_sub, normSq_ofReal_sub]
  simp only [add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im, neg_zero,
    add_zero, zero_add]
  field_simp
  ring

/-- For `ε ≠ 0` the hard kernel is bounded by `2 / |ε|`. -/
theorem norm_regulatedHardKernelLO_le {ε : ℝ} (hε : ε ≠ 0) (x ξ : ℝ) :
    ‖regulatedHardKernelLO ε x ξ‖ ≤ 2 / |ε| := by
  have hinv (a : ℝ) : ‖((a : ℂ) - ε * I)⁻¹‖ ≤ |ε|⁻¹ := by
    rw [norm_inv]
    refine inv_anti₀ (abs_pos.2 hε) ?_
    simpa using abs_im_le_norm ((a : ℂ) - ε * I)
  rw [regulatedHardKernelLO_def, div_eq_mul_inv, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hinv _) (hinv _))

/-- For `ε ≠ 0` the hard kernel is continuous in the momentum fraction. -/
theorem continuous_regulatedHardKernelLO {ε : ℝ} (hε : ε ≠ 0) (ξ : ℝ) :
    Continuous fun x => regulatedHardKernelLO ε x ξ := by
  have hne (a : ℝ) : (a : ℂ) - ε * I ≠ 0 := fun h => hε (by simpa using congrArg im h)
  simp only [regulatedHardKernelLO_def]
  exact (Continuous.inv₀ (by fun_prop) fun x => hne _).sub
    (Continuous.inv₀ (by fun_prop) fun x => hne _)

/-! ## The regulated Compton form factor -/

/-- The leading-order Compton form factor of the flavour-`i` distribution `H` at regulator `ε`:
`∫_{-1}^{1} dx [1 / (ξ - x - iε) - 1 / (ξ + x - iε)] H(x, ξ, t)`. The integral runs over the
full support `|x| ≤ 1`, antiquark region included.

This is `Deconvolution.cffOfGpd` for the coefficient function `regulatedHardKernelLO ε`
(`cffOfGpd_eq_regulatedCffLO`). It is not stated through a `Deconvolution.ComptonCoefficient`
because at finite `ε` the regulated kernel is not the leading-order coefficient function: it is
not homogeneous in `(x, ξ)` (compare `Deconvolution.IsLeadingOrderDvcs`). Only its `ε → 0⁺` limit
is. -/
def regulatedCffLO (ε : ℝ) (H : Gpd Flavor) (i : Flavor) (ξ t : ℝ) : ℂ :=
  ∫ x in Icc (-1 : ℝ) 1, regulatedHardKernelLO ε x ξ * H i x ξ t

theorem regulatedCffLO_def (ε : ℝ) (H : Gpd Flavor) (i : Flavor) (ξ t : ℝ) :
    regulatedCffLO ε H i ξ t = ∫ x in Icc (-1 : ℝ) 1, regulatedHardKernelLO ε x ξ * H i x ξ t :=
  (rfl)

/-- The Compton map of `Deconvolution` at a coefficient function equal to the regulated hard
kernel is the regulated Compton form factor. -/
theorem cffOfGpd_eq_regulatedCffLO {K : Deconvolution.ComptonCoefficient} {ε : ℝ}
    (hK : ∀ x ξ t, K.C x ξ t = regulatedHardKernelLO ε x ξ) (H : Gpd Flavor) (i : Flavor)
    (ξ t : ℝ) : Deconvolution.cffOfGpd K H i ξ t = regulatedCffLO ε H i ξ t := by
  simp only [Deconvolution.cffOfGpd, regulatedCffLO_def, hK]

/-- For `ε ≠ 0` the hard kernel times a function integrable on a set `s` is integrable on `s`;
for `s = [-1, 1]` this is the integrand of the regulated Compton form factor. -/
theorem integrableOn_regulatedHardKernelLO_mul {ε : ℝ} (hε : ε ≠ 0) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (ξ : ℝ) :
    IntegrableOn (fun x => regulatedHardKernelLO ε x ξ * f x) s :=
  hf.ofReal.bdd_mul (continuous_regulatedHardKernelLO hε ξ).aestronglyMeasurable
    (.of_forall fun x => norm_regulatedHardKernelLO_le hε x ξ)

open scoped Pointwise in
/-- A distribution even in the momentum fraction on `[-1, 1]` has vanishing Compton form
factor. -/
theorem regulatedCffLO_eq_zero_of_forall_neg_eq {ε : ℝ} {H : Gpd Flavor} {i : Flavor} {ξ t : ℝ}
    (hH : ∀ x ∈ Icc (-1 : ℝ) 1, H i (-x) ξ t = H i x ξ t) : regulatedCffLO ε H i ξ t = 0 := by
  have hsymm : -Icc (-1 : ℝ) 1 = Icc (-1) 1 := by simp
  have := Measure.isNegInvariant_restrict (μ := (volume : Measure ℝ)) hsymm
  rw [regulatedCffLO_def]
  refine integral_eq_zero_of_odd ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
  simp [hH x hx]

/-- The regulated Compton form factor is additive on integrable distributions. -/
theorem regulatedCffLO_sub {ε : ℝ} (hε : ε ≠ 0) {H₁ H₂ : Gpd Flavor} {i : Flavor} {ξ t : ℝ}
    (h₁ : IntegrableOn (fun x => H₁ i x ξ t) (Icc (-1) 1))
    (h₂ : IntegrableOn (fun x => H₂ i x ξ t) (Icc (-1) 1)) :
    regulatedCffLO ε (H₁ - H₂) i ξ t = regulatedCffLO ε H₁ i ξ t - regulatedCffLO ε H₂ i ξ t := by
  simp only [regulatedCffLO_def, Pi.sub_apply, ofReal_sub, mul_sub]
  exact integral_sub (integrableOn_regulatedHardKernelLO_mul hε h₁ ξ)
    (integrableOn_regulatedHardKernelLO_mul hε h₂ ξ)

/-- **Only the `x`-odd combination enters.** Two integrable distributions with the same
`H(x, ξ, t) - H(-x, ξ, t)` have the same regulated Compton form factor. -/
theorem regulatedCffLO_eq_of_forall_sub_neg_eq {ε : ℝ} (hε : ε ≠ 0) {H₁ H₂ : Gpd Flavor}
    {i : Flavor} {ξ t : ℝ} (h₁ : IntegrableOn (fun x => H₁ i x ξ t) (Icc (-1) 1))
    (h₂ : IntegrableOn (fun x => H₂ i x ξ t) (Icc (-1) 1))
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, H₁ i x ξ t - H₁ i (-x) ξ t = H₂ i x ξ t - H₂ i (-x) ξ t) :
    regulatedCffLO ε H₁ i ξ t = regulatedCffLO ε H₂ i ξ t := by
  rw [← sub_eq_zero, ← regulatedCffLO_sub hε h₁ h₂]
  refine regulatedCffLO_eq_zero_of_forall_neg_eq fun x hx => ?_
  simp only [Pi.sub_apply]
  linarith [h x hx]

/-! ## The imaginary part -/

/-- For `ε ≠ 0`, the imaginary part of the regulated Compton form factor is `π` times the
difference of the Poisson integrals of `x ↦ H(x, ξ, t)` over `[-1, 1]` at `ξ + iε` and
`-ξ + iε`. -/
theorem im_regulatedCffLO {ε : ℝ} (hε : ε ≠ 0) {H : Gpd Flavor} {i : Flavor} {ξ t : ℝ}
    (hH : IntegrableOn (fun x => H i x ξ t) (Icc (-1) 1)) :
    (regulatedCffLO ε H i ξ t).im =
      π * ((∫ x in Icc (-1 : ℝ) 1, upperHalfPlanePoissonKernel (ξ + ε * I) x * H i x ξ t) -
        ∫ x in Icc (-1 : ℝ) 1, upperHalfPlanePoissonKernel (-ξ + ε * I) x * H i x ξ t) := by
  have hP (z : ℂ) :
      IntegrableOn (fun x => upperHalfPlanePoissonKernel z x * H i x ξ t) (Icc (-1) 1) := by
    have hg := integrable_upperHalfPlanePoissonMeasure_of_integrable
      (hH.integrable_indicator measurableSet_Icc)
    exact (integrable_upperHalfPlanePoissonKernel_smul hg z).integrableOn.congr_fun
      (fun x hx => by simp [indicator_of_mem hx]) measurableSet_Icc
  rw [regulatedCffLO_def, ← RCLike.im_to_complex,
    ← integral_im (integrableOn_regulatedHardKernelLO_mul hε hH ξ),
    ← integral_sub (hP _) (hP _), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [RCLike.im_to_complex, im_mul_ofReal, im_regulatedHardKernelLO]
  ring

/-- **The imaginary part of the leading-order Compton form factor, at Lebesgue points.** Let
`x ↦ H(x, ξ, t)` be integrable on `[-1, 1]`, with `|ξ| < 1`, and let `ξ` and `-ξ` be Lebesgue
points of it. Then `Im ℋ_ε(ξ, t) → π (H(ξ, ξ, t) - H(-ξ, ξ, t))` as `ε → 0⁺`. -/
theorem tendsto_im_regulatedCffLO_of_tendsto_lintegral {H : Gpd Flavor} {i : Flavor} {ξ t : ℝ}
    (hH : IntegrableOn (fun x => H i x ξ t) (Icc (-1) 1)) (hξ : |ξ| < 1)
    (hpos : Tendsto (fun r => (∫⁻ y in closedBall ξ r, ‖H i y ξ t - H i ξ ξ t‖ₑ) /
      volume (closedBall ξ r)) (𝓝[>] 0) (𝓝 0))
    (hneg : Tendsto (fun r => (∫⁻ y in closedBall (-ξ) r, ‖H i y ξ t - H i (-ξ) ξ t‖ₑ) /
      volume (closedBall (-ξ) r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => (regulatedCffLO ε H i ξ t).im) (𝓝[>] 0)
      (𝓝 (π * (H i ξ ξ t - H i (-ξ) ξ t))) := by
  have hξ' : ξ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
  have hnξ' : -ξ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [le_abs_self ξ], by linarith [neg_abs_le ξ]⟩
  have hlim (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :=
    tendsto_setIntegral_upperHalfPlanePoissonKernel_mul_of_tendsto (f := fun x => H i x ξ t)
      measurableSet_Icc hH (Icc_mem_nhds hx₀.1 hx₀.2)
  have hlim₂ := ((hlim ξ hξ' hpos).sub (hlim (-ξ) hnξ' hneg)).const_mul π
  -- The second pole is `↑(-ξ) + iε`; `push_cast` writes it as `-↑ξ + iε`, as in the goal.
  push_cast at hlim₂
  exact hlim₂.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
    (im_regulatedCffLO hε.ne' hH).symm)

/-- **The imaginary part of the leading-order Compton form factor.** Let `x ↦ H(x, ξ, t)` be
integrable on `[-1, 1]` and continuous at `x = ξ` and `x = -ξ`, with `|ξ| < 1`. Then
`Im ℋ_ε(ξ, t) → π (H(ξ, ξ, t) - H(-ξ, ξ, t))` as `ε → 0⁺`: the imaginary part of the
leading-order Compton form factor is `π` times the `x`-odd combination `H(x) - H(-x)` of the
distribution, evaluated on the cross-over line `x = ξ`. -/
theorem tendsto_im_regulatedCffLO {H : Gpd Flavor} {i : Flavor} {ξ t : ℝ}
    (hH : IntegrableOn (fun x => H i x ξ t) (Icc (-1) 1)) (hξ : |ξ| < 1)
    (hpos : ContinuousAt (fun x => H i x ξ t) ξ) (hneg : ContinuousAt (fun x => H i x ξ t) (-ξ)) :
    Tendsto (fun ε => (regulatedCffLO ε H i ξ t).im) (𝓝[>] 0)
      (𝓝 (π * (H i ξ ξ t - H i (-ξ) ξ t))) :=
  tendsto_im_regulatedCffLO_of_tendsto_lintegral hH hξ
    (hpos.tendsto_lintegral_closedBall_eNorm_sub_div volume)
    (hneg.tendsto_lintegral_closedBall_eNorm_sub_div volume)

end DVCS
end Exclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
