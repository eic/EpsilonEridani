/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.SlitPlaneExtensions
public import EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic
public import EpsilonEridani.QFT.Scattering.Amplitude.Analyticity
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import EpsilonEridani.Mathematics.Analysis.Asymptotics.Cocompact
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.SlopeExtensions
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Cpow
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Dispersion
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrability.BasicExtensions
import EpsilonEridani.Mathematics.Topology.Separation.HausdorffExtensions
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The spectral representation of the electromagnetic form factor

The elastic electromagnetic form factor `f` of a hadron, for a spin-zero hadron the function of
`EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero.HasFormFactor`, is defined at
spacelike momentum transfer `t ≤ 0`. Suppose it is the restriction of a function `F` holomorphic in
the complex plane with a cut `[t₀, ∞)` along the real axis, where `t₀ > 0` is the lowest threshold
for producing hadrons from the virtual photon. For the pion this is the two-pion threshold
`t₀ = 4 m_π²`. Suppose also that `F` has boundary values `A` on the cut from above, that `F z` grows
more slowly than `z` in the upper half-plane, and that `∫ Im A(s) / s² ds` converges absolutely over
the cut. Then the *spectral function* `Im A`, which is the discontinuity of `F` across the cut
divided by `2 i`, determines `F` up to the constant `F 0`:

  `F w = F 0 + (w / π) ∫_{t₀}^∞ Im A(s) / (s (s - w)) ds`.

The constant `F 0 = f 0` is the charge of the hadron, when the form factor is normalised by the Ward
identity. The formula holds for `w` outside the cut, where the integral converges absolutely. At a
point `w = x > t₀` of the cut the right-hand side with a principal-value integral, where this
exists, is only the real part of the boundary value from above: `A(x)` is that expression plus
`i Im A(x)`. The principal-value formula is not proved here.

The slope at `t = 0` then exists, and gives the squared charge radius
`6 df/dt (0) = (6 / π) ∫_{t₀}^∞ Im A(s) / s² ds`. This needs only the representation at spacelike
`t` and the convergence of the last integral, not the continuation `F`. The squared charge radius is
not divided by the charge `f 0`, so it is the mean squared radius `⟨r²⟩` when `f 0 = 1`.

If the spectral function is nonnegative, `f 0 - f (-Q²)` is a complete Bernstein function of
`Q² = -t ≥ 0`: it is nonnegative and nondecreasing, and its successive derivatives in `Q²` alternate
in sign for `Q² > 0`. Equivalently, all derivatives of `f` in `t` are nonnegative for `t < 0`. This
also follows from the representation at spacelike `t` alone.

The analytic properties and the bound at infinity are **hypotheses, not results**: they are not
derived here from properties of the current matrix element. Nonnegativity of the spectral function
is a further hypothesis. The single-pole form factor `singlePole` of nonzero charge, with a pole at
`Λ² > 0`, does not satisfy the hypotheses, which exclude poles.

## Main definitions

* `HasElasticCut t₀ f F`: `F` is holomorphic outside the cut `[t₀, ∞)` and equals the form factor
  `f` in the spacelike region.
* `HasSpectralFunction t₀ f F A`: in addition, `F` has the boundary value `A` on the cut and
  satisfies the two conditions on growth and convergence above.
* `subtractedSpectralMeasure t₀ ρ`: for a real spectral function `ρ`, such as `Im A`, the positive
  part of the measure `ρ(s) / (π s) ds` on the cut, pushed forward to `ℝ≥0` along `Real.toNNReal`.

## Main results

* `HasElasticCut.eqOn_of_frequently_eq`: the form factor on an arbitrarily short spacelike interval
  determines its continuation.
* `HasElasticCut.boundaryValue_eq_of_frequently_eq`: it also determines the boundary value on the
  cut.
* `HasElasticCut.tendsto_discontinuity`: the discontinuity across the cut is `2 i Im A`.
* `HasSpectralFunction.eq_add_integral`: the once-subtracted spectral representation.
* `HasSpectralFunction.forall_sub_apply_zero_eq_iff`: two form factors agree up to their charges
  exactly when their spectral functions agree on the cut.
* `hasDerivWithinAt_zero_of_eq_add_integral` and `chargeRadiusSq_of_eq_add_integral`: the slope at
  zero and the squared charge radius of any form factor with the spectral representation at
  spacelike `t`. `HasSpectralFunction.chargeRadiusSq_eq_integral` is the case of a form factor with
  a continuation.
* `isCompleteBernsteinFunction_of_eq_add_integral`, `iteratedDeriv_succ_nonneg_of_eq_add_integral`
  and `monotoneOn_of_eq_add_integral`: the consequences of a nonnegative spectral function, again
  from the representation at spacelike `t` alone. The corresponding theorems for a form factor with
  a continuation are in the namespace `HasSpectralFunction`.
* `hasSpectralFunction_ofReal_sub_cpow`: the power `(t₀ - t) ^ α` satisfies the hypotheses for
  `0 < α < 1`.

## Relation to other modules

This module is the one-cut counterpart of `EpsilonEridani.QFT.Scattering.Amplitude.Dispersion`,
which treats a crossing-even amplitude with two cuts and one subtraction in `z²`. The structure
`HasSpectralFunction` and its closure lemmas, the proof of the representation, the uniqueness
theorem `forall_sub_apply_zero_eq_iff` and the power example are adapted from `IsEvenDispersive`
there.

* The cut plane and the boundary value from above specialise `cutPlane` and `IsCutPlaneContinuation`
  of `EpsilonEridani.QFT.Scattering.Amplitude.Analyticity` to one cut
  (`HasElasticCut.isCutPlaneContinuation`), and `HasElasticCut.tendsto_discontinuity` is the
  counterpart of `IsCutPlaneContinuation.tendsto_discontinuity`.
* The representation in the upper half-plane is the unsubtracted dispersion relation
  `eq_integral_im_div_sub` of
  `EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Dispersion`, applied to the
  subtracted form factor `(F z - F 0) / z`.
* The uniqueness of the continuation uses `DifferentiableOn.eqOn_of_frequently_ofReal_eq` of
  `TauCeti.Analysis.Complex.RealIdentity`, and hermitian analyticity uses
  `TauCeti.differentiableOn_conj_conj_of_symmetric` of
  `TauCeti.Analysis.Complex.Conformal.Reflection.Basic`.
* Complete Bernstein functions and their representing measures are those of
  `TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein`.

## References

* G. F. Chew, R. Karplus, S. Gasiorowicz, F. Zachariasen, *Electromagnetic structure of the nucleon
  in local-field theory*, Phys. Rev. 110 (1958) 265: dispersion relations for form factors.
* H. M. Nussenzveig, *Causality and Dispersion Relations*, Academic Press (1972), ch. 1.
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, 2nd ed.,
  De Gruyter (2012), ch. 6: complete Bernstein functions.
-/

public section

namespace EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor

open Bornology Complex ComplexConjugate Filter MeasureTheory Set Topology
open EpsilonEridani.QFT.Scattering.Amplitude (IsCutPlaneContinuation cutPlane_subset_rightCutPlane)
open UpperHalfPlane (upperHalfPlaneSet)
open scoped NNReal

variable {t₀ : ℝ} {f g ρ ρ' : ℝ → ℝ} {F G : ℂ → ℂ} {A B : ℝ → ℂ} {w z : ℂ}

/-! ### The continuation of the form factor -/

/-- **The elastic cut hypothesis.** The form factor `f`, a real function of the invariant momentum
transfer `t` in the spacelike region `t ≤ 0`, is the restriction of a function `F` holomorphic
outside the cut `[t₀, ∞)`. For the form factor of a hadron this is an assumption. -/
structure HasElasticCut (t₀ : ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  /-- The continuation is holomorphic outside the cut. -/
  differentiableOn : DifferentiableOn ℂ F (rightCutPlane t₀)
  /-- The continuation is the form factor in the spacelike region. -/
  apply_ofReal : ∀ t : ℝ, t ≤ 0 → F t = f t

namespace HasElasticCut

/-- The continuation at zero momentum transfer is the charge `f 0`. -/
theorem apply_zero (hF : HasElasticCut t₀ f F) : F 0 = f 0 := by
  simpa using hF.apply_ofReal 0 le_rfl

/-- The hypothesis remains true for a lower threshold, that is, a longer cut. -/
theorem mono (hF : HasElasticCut t₀ f F) {t₁ : ℝ} (h : t₁ ≤ t₀) : HasElasticCut t₁ f F where
  differentiableOn := hF.differentiableOn.mono (rightCutPlane_mono h)
  apply_ofReal := hF.apply_ofReal

/-- Only the values outside the cut, and the form factor in the spacelike region, matter. -/
theorem congr (hF : HasElasticCut t₀ f F) (ht₀ : 0 < t₀) (hFG : EqOn G F (rightCutPlane t₀))
    (hfg : EqOn g f (Iic 0)) : HasElasticCut t₀ g G where
  differentiableOn := hF.differentiableOn.congr hFG
  apply_ofReal t ht := by
    rw [hFG (ofReal_mem_rightCutPlane.mpr (ht.trans_lt ht₀)), hF.apply_ofReal t ht, hfg ht]

/-- The hypothesis is additive in the form factor. -/
theorem add (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ g G) :
    HasElasticCut t₀ (f + g) (F + G) where
  differentiableOn := hF.differentiableOn.add hG.differentiableOn
  apply_ofReal t ht := by simp [hF.apply_ofReal t ht, hG.apply_ofReal t ht]

/-- The hypothesis is preserved by the difference of two form factors. -/
theorem sub (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ g G) :
    HasElasticCut t₀ (f - g) (F - G) where
  differentiableOn := hF.differentiableOn.sub hG.differentiableOn
  apply_ofReal t ht := by simp [hF.apply_ofReal t ht, hG.apply_ofReal t ht]

/-- The hypothesis is preserved by a real factor. -/
theorem const_smul (hF : HasElasticCut t₀ f F) (c : ℝ) :
    HasElasticCut t₀ (c • f) ((c : ℂ) • F) where
  differentiableOn := hF.differentiableOn.const_smul (c : ℂ)
  apply_ofReal t ht := by simp [hF.apply_ofReal t ht]

/-- **The spacelike form factor determines its continuation.** If two form factors take equal
values at distinct spacelike momentum transfers accumulating at a point `t₁` below the threshold,
their continuations agree outside the cut. An arbitrarily short spacelike interval suffices. When
the threshold is positive the points may also accumulate at `t₁ = 0`, as `t = -1/n` does. The
agreement is required only within the spacelike region `Iic 0`, where the form factor coincides with
its continuation. -/
theorem eqOn_of_frequently_eq (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ g G) {t₁ : ℝ}
    (ht₁ : t₁ < t₀) (hfg : ∃ᶠ t in 𝓝[≠] t₁ ⊓ 𝓟 (Iic 0), f t = g t) :
    EqOn F G (rightCutPlane t₀) := by
  -- the identity theorem on the real axis, from `TauCeti.Analysis.Complex.RealIdentity`
  refine hF.differentiableOn.eqOn_of_frequently_ofReal_eq hG.differentiableOn
    (isOpen_rightCutPlane t₀) (isPreconnected_rightCutPlane t₀)
    (ofReal_mem_rightCutPlane.mpr ht₁) ?_
  rw [frequently_inf_principal] at hfg
  refine hfg.mono fun t ⟨ht, hfe⟩ ↦ ?_
  rw [hF.apply_ofReal t ht, hG.apply_ofReal t ht, hfe]

/-- The continuation of a form factor is unique. -/
theorem eqOn (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ f G) :
    EqOn F G (rightCutPlane t₀) := by
  obtain ⟨t₁, ht₁⟩ := exists_lt (min 0 t₀)
  have hmem : ∀ᶠ t in 𝓝[≠] t₁, t ∈ Iic 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (ht₁.trans_le (min_le_left _ _)))] with t ht
    exact ht.le
  exact hF.eqOn_of_frequently_eq hG (ht₁.trans_le (min_le_right _ _)) (frequently_inf_principal.mpr
    (hmem.frequently.and_eventually (Eventually.of_forall fun _ ↦ rfl)))

/-- **Hermitian analyticity.** Since the form factor is real in the spacelike region, its
continuation takes conjugate values at conjugate points. -/
theorem apply_conj (hF : HasElasticCut t₀ f F) (hz : z ∈ rightCutPlane t₀) :
    F (conj z) = conj (F z) := by
  -- the reflected function is holomorphic, and equals `F` by the uniqueness of the continuation
  have hconj : HasElasticCut t₀ f fun z ↦ conj (F (conj z)) :=
    ⟨TauCeti.differentiableOn_conj_conj_of_symmetric
      (fun _ hz ↦ conj_mem_rightCutPlane.mpr hz) hF.differentiableOn,
      fun t ht ↦ by simp [hF.apply_ofReal t ht]⟩
  simpa using congrArg conj (hconj.eqOn hF hz)

/-- The continuation is real on the real axis below the threshold. -/
theorem im_apply_ofReal (hF : HasElasticCut t₀ f F) {t : ℝ} (ht : t < t₀) : (F t).im = 0 := by
  have := hF.apply_conj (ofReal_mem_rightCutPlane.mpr ht)
  rwa [conj_ofReal, eq_comm, conj_eq_iff_im] at this

/-- Restricted to the plane with a further cut `(-∞, tL]`, a continuation of the form factor with a
boundary value `A` on the cut is a continuation in the sense of scattering amplitudes, which have a
right-hand and a left-hand cut. The boundary value is needed only at `s > t₀`, not at the branch
point. -/
theorem isCutPlaneContinuation (hF : HasElasticCut t₀ f F)
    (hA : ∀ s : ℝ, t₀ < s → Tendsto F (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 (A s))) (tL : ℝ) :
    IsCutPlaneContinuation tL t₀ F A where
  differentiableOn := hF.differentiableOn.mono (cutPlane_subset_rightCutPlane tL t₀)
  tendsto := hA

/-- **The discontinuity across the cut** is `2 i` times the imaginary part of the boundary value
from above, at every real point where this boundary value exists. -/
theorem tendsto_discontinuity (hF : HasElasticCut t₀ f F) {s : ℝ} {a : ℂ}
    (ha : Tendsto F (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 a)) :
    Tendsto (fun z ↦ F z - F (conj z)) (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 (2 * I * a.im)) := by
  refine tendsto_sub_apply_conj ha ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hF.apply_conj (upperHalfPlaneSet_subset_rightCutPlane hz)

/-- **The spacelike form factor determines the boundary value on the cut.** If two form factors take
equal values at spacelike momentum transfers accumulating at a point `t₁` below the threshold, the
boundary values of their continuations agree at every real point `s` where both exist. In particular
the spectral functions agree on the cut. -/
theorem boundaryValue_eq_of_frequently_eq (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ g G)
    {s : ℝ} {a b : ℂ} (ha : Tendsto F (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 a))
    (hb : Tendsto G (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 b)) {t₁ : ℝ}
    (ht₁ : t₁ < t₀) (hfg : ∃ᶠ t in 𝓝[≠] t₁ ⊓ 𝓟 (Iic 0), f t = g t) : a = b :=
  haveI := Real.nhdsWithin_upperHalfPlaneSet_neBot s
  tendsto_nhds_unique_of_eventuallyEq ha hb
    (((hF.eqOn_of_frequently_eq hG ht₁ hfg).mono
      upperHalfPlaneSet_subset_rightCutPlane).eventuallyEq_of_mem self_mem_nhdsWithin)

end HasElasticCut

/-! ### The hypotheses of the spectral representation -/

/-- The hypotheses of the once-subtracted spectral representation of the form factor `f`, for the
threshold `t₀`. The continuation `F` of the form factor is holomorphic outside the cut `[t₀, ∞)`. On
the cut it has the boundary value `A` from above, and `Im A` is the spectral function. In the upper
half-plane `F z` is `o(z)` at infinity, and `Im A(s) / s²` is integrable on the cut. The
representation also requires `t₀ > 0`, which is a separate hypothesis of the results that need
it. -/
structure HasSpectralFunction (t₀ : ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (A : ℝ → ℂ) : Prop
    extends HasElasticCut t₀ f F where
  /-- The continuation has the boundary value `A` on the cut from above, including the branch point.
  This excludes poles on the cut. -/
  tendsto : ∀ s, t₀ ≤ s → Tendsto F (𝓝[upperHalfPlaneSet] (s : ℂ)) (𝓝 (A s))
  /-- The continuation grows more slowly than `t` in the upper half-plane. -/
  tendsto_div : Tendsto (fun z ↦ F z / z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)
  /-- The spectral integral converges after one subtraction. -/
  integrableOn : IntegrableOn (fun s ↦ (A s).im / s ^ 2) (Ioi t₀)

/-- A real constant satisfies the hypotheses, with vanishing spectral function. -/
theorem hasSpectralFunction_const (t₀ c : ℝ) :
    HasSpectralFunction t₀ (fun _ ↦ c) (fun _ ↦ (c : ℂ)) (fun _ ↦ (c : ℂ)) where
  differentiableOn := differentiableOn_const _
  apply_ofReal _ _ := rfl
  tendsto _ _ := tendsto_const_nhds
  tendsto_div := by
    simpa using (tendsto_const_div_pow_cobounded one_ne_zero (c : ℂ)).mono_left inf_le_left
  integrableOn := by simp

/-! ### The subtracted spectral measure -/

/-- The positive part of `ρ(s) / (π s) ds` on the cut, pushed forward to `ℝ≥0` along
`Real.toNNReal`. For a nonnegative spectral function `ρ` and `0 ≤ t₀` it represents the
subtracted form factor `f 0 - f (-Q²)` (`representsCompleteBernstein_of_eq_add_integral`). Where
the quotient `ρ(s) / (π s)` is negative the density is replaced by `0`.

The threshold of a hadron is positive, and for `0 ≤ t₀` the measure has no atom at zero
(`subtractedSpectralMeasure_singleton_zero`). The definition also admits a negative threshold, which
the representing theorems never use. Then `Real.toNNReal` collapses the part `(t₀, 0]` of the cut to
the point `0`, whose mass is `∫⁻ s in Ioc t₀ 0, ENNReal.ofReal (ρ s / (Real.pi * s))` by
`subtractedSpectralMeasure_apply`. In that case `0` is an atom exactly when this mass is positive.
At `s < 0` the density is positive where `ρ` is negative. -/
noncomputable def subtractedSpectralMeasure (t₀ : ℝ) (ρ : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioi t₀)).withDensity
    fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s))).map Real.toNNReal

theorem subtractedSpectralMeasure_def (t₀ : ℝ) (ρ : ℝ → ℝ) :
    subtractedSpectralMeasure t₀ ρ = ((volume.restrict (Ioi t₀)).withDensity
      fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s))).map Real.toNNReal := (rfl)

/-- The subtracted spectral measure of a measurable set is the integral of its density over the
points of the cut that `Real.toNNReal` maps into the set. -/
theorem subtractedSpectralMeasure_apply (t₀ : ℝ) (ρ : ℝ → ℝ) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    subtractedSpectralMeasure t₀ ρ S = ∫⁻ s in Real.toNNReal ⁻¹' S ∩ Ioi t₀,
      ENNReal.ofReal (ρ s / (Real.pi * s)) := by
  have hS' := measurable_real_toNNReal hS
  rw [subtractedSpectralMeasure_def, Measure.map_apply measurable_real_toNNReal hS,
    withDensity_apply _ hS', Measure.restrict_restrict hS']

/-- The subtracted spectral measure depends only on the spectral function on the cut, up to a null
set. -/
theorem subtractedSpectralMeasure_congr
    (h : ∀ᵐ s ∂volume.restrict (Ioi t₀), ρ s = ρ' s) :
    subtractedSpectralMeasure t₀ ρ = subtractedSpectralMeasure t₀ ρ' := by
  rw [subtractedSpectralMeasure_def, subtractedSpectralMeasure_def]
  exact congrArg (Measure.map _) (withDensity_congr_ae (h.mono fun s hs ↦ by simp only [hs]))

/-- The subtracted spectral measure has no atom at zero when the threshold is nonnegative. -/
@[simp]
theorem subtractedSpectralMeasure_singleton_zero (ht₀ : 0 ≤ t₀) :
    subtractedSpectralMeasure t₀ ρ {0} = 0 := by
  have hempty : Real.toNNReal ⁻¹' {0} ∩ Ioi t₀ = ∅ := by
    ext s
    simpa using fun hs : s ≤ 0 ↦ hs.trans ht₀
  rw [subtractedSpectralMeasure_apply t₀ ρ (measurableSet_singleton 0), hempty,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Integration against the subtracted spectral measure is integration over the cut with the
positive part of `ρ(s) / (π s)` as weight. -/
theorem integral_subtractedSpectralMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s)))
      (volume.restrict (Ioi t₀)))
    {k : ℝ≥0 → E} (hk : AEStronglyMeasurable k (subtractedSpectralMeasure t₀ ρ)) :
    ∫ x, k x ∂subtractedSpectralMeasure t₀ ρ =
      ∫ s in Ioi t₀, max (ρ s / (Real.pi * s)) 0 • k s.toNNReal := by
  rw [subtractedSpectralMeasure_def] at hk ⊢
  rw [integral_map (by fun_prop) hk, integral_withDensity_eq_integral_toReal_smul₀ hρ
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

/-- Where `ρ(s) / (π s)` is nonnegative on the cut, integration against the subtracted spectral
measure is integration over the cut with this weight. -/
theorem integral_subtractedSpectralMeasure_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hρ : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s)))
      (volume.restrict (Ioi t₀)))
    (hnn : ∀ᵐ s ∂volume.restrict (Ioi t₀), 0 ≤ ρ s / (Real.pi * s))
    {k : ℝ≥0 → E} (hk : AEStronglyMeasurable k (subtractedSpectralMeasure t₀ ρ)) :
    ∫ x, k x ∂subtractedSpectralMeasure t₀ ρ =
      ∫ s in Ioi t₀, (ρ s / (Real.pi * s)) • k s.toNNReal := by
  rw [integral_subtractedSpectralMeasure hρ hk]
  exact integral_congr_ae (hnn.mono fun s hs ↦ by simp only [max_eq_left hs])

/-- The density of the subtracted spectral measure is measurable on the cut when `ρ(s) / s²` is
integrable there. -/
theorem aemeasurable_subtractedSpectralMeasure_density
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) :
    AEMeasurable (fun s ↦ ENNReal.ofReal (ρ s / (Real.pi * s)))
      (volume.restrict (Ioi t₀)) := by
  refine ((hρ.aestronglyMeasurable.aemeasurable.mul
    (by fun_prop : Measurable fun s : ℝ ↦ s / Real.pi).aemeasurable).congr
      (ae_of_all _ fun s ↦ ?_)).ennreal_ofReal
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · simp only [Pi.mul_apply]
    field_simp

/-- The subtracted spectral measure satisfies the integrability condition of Stieltjes functions
when the threshold is nonnegative and `ρ(s) / s²` is integrable on the cut. -/
theorem integrable_stieltjesWeight_subtractedSpectralMeasure (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) :
    Integrable TauCeti.stieltjesWeight (subtractedSpectralMeasure t₀ ρ) := by
  have hdm := aemeasurable_subtractedSpectralMeasure_density hρ
  rw [subtractedSpectralMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_iff_integrable_smul₀' hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Integrable.mono' (hρ.norm.const_mul Real.pi⁻¹)
    (hdm.ennreal_toReal.aestronglyMeasurable.smul
      (by fun_prop : Measurable _).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 < s := ht₀.trans_lt hs
  rw [ENNReal.toReal_ofReal', smul_eq_mul, Function.comp_apply, TauCeti.stieltjesWeight_apply,
    Real.coe_toNNReal s hs0.le, norm_mul, Real.norm_of_nonneg (le_max_right _ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + s)⁻¹)]
  calc max (ρ s / (Real.pi * s)) 0 * (1 + s)⁻¹ ≤ |ρ s / (Real.pi * s)| * s⁻¹ := by
        gcongr
        · exact max_le (le_abs_self _) (abs_nonneg _)
        · linarith
    _ = Real.pi⁻¹ * ‖ρ s / s ^ 2‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : 0 < Real.pi * s),
          abs_of_pos (by positivity : 0 < s ^ 2)]
        field_simp

/-! ### The charge radius from the spacelike representation -/

/-- **The slope at zero from the spacelike representation.** Suppose that, for spacelike `t` near
zero, `f t = f 0 + (t / π) ∫_{t₀}^∞ ρ(s) / (s (s - t)) ds` with a real spectral function `ρ`, and
that `ρ(s) / s²` is integrable on the cut. Then `f` has the slope `π⁻¹ ∫_{t₀}^∞ ρ(s) / s² ds` at
zero within the spacelike region. No continuation of `f` to complex momentum transfer is assumed,
and the threshold may be zero. -/
theorem hasDerivWithinAt_zero_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀))
    (hf : ∀ᶠ t in 𝓝[≤] 0,
      f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t))) :
    HasDerivWithinAt f (Real.pi⁻¹ * ∫ s in Ioi t₀, ρ s / s ^ 2) (Iic 0) 0 := by
  have hker : ∀ s t : ℝ, ρ s / (s * (s - t)) = ρ s / s ^ 2 * (s / (s - t)) := fun s t ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [div_mul_div_comm, sq, mul_assoc, mul_comm (ρ s), mul_div_mul_left _ _ hs]
  -- for `t ≤ 0 < s` the kernel is bounded by its value at `t = 0`
  have hcont : ContinuousWithinAt (fun t ↦ ∫ s in Ioi t₀, ρ s / (s * (s - t))) (Iic 0) 0 := by
    simp only [hker]
    refine continuousWithinAt_of_dominated (.of_forall fun t ↦ hρ.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun s : ℝ ↦ s / (s - t)).aestronglyMeasurable) ?_ hρ.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := ht₀.trans_lt hs
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg hs0.le (by linarith))]
      exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (by linarith) (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : s - 0 ≠ 0 := by simpa using (ht₀.trans_lt hs).ne'
      exact (continuousAt_const.mul (continuousAt_const.div (by fun_prop) hs0)).continuousWithinAt
  have key := (hcont.hasDerivWithinAt_sub_smul.const_mul Real.pi⁻¹).const_add (f 0)
  simp only [sub_zero, smul_eq_mul, ← mul_assoc, ← sq] at key
  exact key.congr_of_eventuallyEq hf (by simp)

/-- **The squared charge radius from the spacelike representation**,
`(6 / π) ∫_{t₀}^∞ ρ(s) / s² ds`, for a form factor with the once-subtracted spectral representation
at spacelike `t` near zero and a real spectral function `ρ` with `ρ(s) / s²` integrable on the
cut. -/
theorem chargeRadiusSq_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀))
    (hf : ∀ᶠ t in 𝓝[≤] 0,
      f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t))) :
    chargeRadiusSq f = 6 / Real.pi * ∫ s in Ioi t₀, ρ s / s ^ 2 := by
  rw [chargeRadiusSq_eq (hasDerivWithinAt_zero_of_eq_add_integral ht₀ hρ hf)]
  ring

/-- For a nonnegative spectral function the squared charge radius `6 df/dt (0)` is nonnegative. Only
the representation at spacelike `t` near zero is used. -/
theorem chargeRadiusSq_nonneg_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) (hnn : 0 ≤ᵐ[volume.restrict (Ioi t₀)] ρ)
    (hf : ∀ᶠ t in 𝓝[≤] 0,
      f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t))) :
    0 ≤ chargeRadiusSq f := by
  rw [chargeRadiusSq_of_eq_add_integral ht₀ hρ hf]
  exact mul_nonneg (by positivity) (setIntegral_nonneg_of_ae_restrict
    (hnn.mono fun s hs ↦ div_nonneg hs (sq_nonneg s)))

/-! ### Nonnegative spectral functions in the spacelike representation -/

/-- **The representing measure of the subtracted form factor.** If the form factor has the
once-subtracted spectral representation at spacelike `t` with a nonnegative spectral function `ρ`,
then `f 0 - f (-Q²) = ∫ Q² / (Q² + s) dμ(s)` for `Q² ≥ 0`, where `μ` is the subtracted spectral
measure `ρ(s) / (π s) ds` on the cut. -/
theorem representsCompleteBernstein_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) (hnn : 0 ≤ᵐ[volume.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t))) :
    TauCeti.RepresentsCompleteBernstein (subtractedSpectralMeasure t₀ ρ) 0 0
      fun Q2 ↦ f 0 - f (-Q2) := by
  refine (TauCeti.representsCompleteBernstein_stieltjesBernsteinTransform
    (subtractedSpectralMeasure_singleton_zero ht₀)
    (integrable_stieltjesWeight_subtractedSpectralMeasure ht₀ hρ)).congr
      fun Q2 (hQ2 : 0 ≤ Q2) ↦ ?_
  have hnn' : ∀ᵐ s ∂volume.restrict (Ioi t₀), 0 ≤ ρ s / (Real.pi * s) := by
    filter_upwards [hnn, ae_restrict_mem measurableSet_Ioi] with s hs hst
    exact div_nonneg hs (mul_pos Real.pi_pos (ht₀.trans_lt hst)).le
  simp only [TauCeti.stieltjesBernsteinTransform_apply, NNReal.coe_zero, zero_mul, zero_add]
  rw [integral_subtractedSpectralMeasure_of_nonneg
      (aemeasurable_subtractedSpectralMeasure_density hρ) hnn'
      (by fun_prop : Measurable _).aestronglyMeasurable,
    hf _ (neg_nonpos.mpr hQ2), sub_add_cancel_left, mul_neg, neg_mul, neg_neg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := ht₀.trans_lt hs
  have hsQ : s + Q2 ≠ 0 := by positivity
  simp only [Real.coe_toNNReal s hs0.le, sub_neg_eq_add, add_comm Q2 s, smul_eq_mul]
  field_simp

/-- **Form factors with a nonnegative spectral function.** The subtracted form factor
`f 0 - f (-Q²)` is a complete Bernstein function of `Q² = -t ≥ 0`. By
`TauCeti.IsCompleteBernsteinFunction.isBernsteinFunction` it is in particular nonnegative, and its
derivative in `Q²` is completely monotone for `Q² > 0`. In terms of `t` every derivative of the form
factor is nonnegative at `t < 0` (`iteratedDeriv_succ_nonneg_of_eq_add_integral`). -/
theorem isCompleteBernsteinFunction_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) (hnn : 0 ≤ᵐ[volume.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t))) :
    TauCeti.IsCompleteBernsteinFunction fun Q2 ↦ f 0 - f (-Q2) :=
  TauCeti.isCompleteBernsteinFunction_iff.mpr
    ⟨0, 0, _, representsCompleteBernstein_of_eq_add_integral ht₀ hρ hnn hf⟩

/-- **The signs of the derivatives.** For a nonnegative spectral function every derivative of the
form factor in `t` is nonnegative at `t < 0`. In terms of `Q² = -t` the successive derivatives of
`f (-Q²)` alternate in sign, starting with a nonpositive first derivative. -/
theorem iteratedDeriv_succ_nonneg_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) (hnn : 0 ≤ᵐ[volume.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t)))
    (n : ℕ) {t : ℝ} (ht : t < 0) : 0 ≤ iteratedDeriv (n + 1) f t := by
  have key := (isCompleteBernsteinFunction_of_eq_add_integral ht₀ hρ hnn hf).isBernsteinFunction
    |>.deriv_isCompletelyMonotoneOnIoi.neg_one_pow_mul_iteratedDeriv_nonneg n (neg_pos.mpr ht)
  rw [← iteratedDeriv_succ', iteratedDeriv_const_sub n.succ_pos, iteratedDeriv_neg,
    iteratedDeriv_comp_neg, neg_neg, smul_eq_mul, pow_succ] at key
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination key + iteratedDeriv (n + 1) f t * hsq

/-- For a nonnegative spectral function the form factor is nondecreasing in `t` in the spacelike
region: it falls from its value at `t = 0` as `Q² = -t` grows. -/
theorem monotoneOn_of_eq_add_integral (ht₀ : 0 ≤ t₀)
    (hρ : IntegrableOn (fun s ↦ ρ s / s ^ 2) (Ioi t₀)) (hnn : 0 ≤ᵐ[volume.restrict (Ioi t₀)] ρ)
    (hf : ∀ t ≤ 0, f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, ρ s / (s * (s - t))) :
    MonotoneOn f (Iic 0) := fun t ht t' ht' htt' ↦ by
  have := (isCompleteBernsteinFunction_of_eq_add_integral ht₀ hρ hnn hf).isBernsteinFunction
    |>.monotoneOn (neg_nonneg.mpr ht') (neg_nonneg.mpr ht) (neg_le_neg htt')
  simp only [neg_neg] at this
  linarith

/-! ### Closure properties and continuity of the boundary value -/

namespace HasSpectralFunction

/-- Only the values of the continuation outside the cut, of the form factor in the spacelike region
and of the boundary value on the cut matter. -/
theorem congr (hF : HasSpectralFunction t₀ f F A) (ht₀ : 0 < t₀)
    (hFG : EqOn G F (rightCutPlane t₀)) (hfg : EqOn g f (Iic 0)) (hAB : EqOn B A (Ici t₀)) :
    HasSpectralFunction t₀ g G B where
  toHasElasticCut := hF.toHasElasticCut.congr ht₀ hFG hfg
  tendsto s hs := hAB hs ▸ (hF.tendsto s hs).congr'
    ((hFG.mono upperHalfPlaneSet_subset_rightCutPlane).symm.eventuallyEq_of_mem
      self_mem_nhdsWithin)
  tendsto_div := hF.tendsto_div.congr' (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [hFG (upperHalfPlaneSet_subset_rightCutPlane hz)])
  integrableOn := hF.integrableOn.congr_fun
    (fun s hs ↦ by simp only [hAB (Ioi_subset_Ici_self hs)]) measurableSet_Ioi

/-- The hypotheses are additive in the form factor. -/
theorem add (hF : HasSpectralFunction t₀ f F A) (hG : HasSpectralFunction t₀ g G B) :
    HasSpectralFunction t₀ (f + g) (F + G) (A + B) where
  toHasElasticCut := hF.toHasElasticCut.add hG.toHasElasticCut
  tendsto s hs := (hF.tendsto s hs).add (hG.tendsto s hs)
  tendsto_div := by simpa [add_div] using hF.tendsto_div.add hG.tendsto_div
  integrableOn := (hF.integrableOn.add hG.integrableOn).congr
    (ae_of_all _ fun s ↦ by simp [add_div])

/-- The hypotheses are preserved by the difference of two form factors. -/
theorem sub (hF : HasSpectralFunction t₀ f F A) (hG : HasSpectralFunction t₀ g G B) :
    HasSpectralFunction t₀ (f - g) (F - G) (A - B) where
  toHasElasticCut := hF.toHasElasticCut.sub hG.toHasElasticCut
  tendsto s hs := (hF.tendsto s hs).sub (hG.tendsto s hs)
  tendsto_div := by simpa [sub_div] using hF.tendsto_div.sub hG.tendsto_div
  integrableOn := (hF.integrableOn.sub hG.integrableOn).congr
    (ae_of_all _ fun s ↦ by simp [sub_div])

/-- The hypotheses are preserved by a real factor. -/
theorem const_smul (hF : HasSpectralFunction t₀ f F A) (c : ℝ) :
    HasSpectralFunction t₀ (c • f) ((c : ℂ) • F) ((c : ℂ) • A) where
  toHasElasticCut := hF.toHasElasticCut.const_smul c
  tendsto s hs := (hF.tendsto s hs).const_smul (c : ℂ)
  tendsto_div := by simpa [mul_div_assoc] using hF.tendsto_div.const_mul (c : ℂ)
  integrableOn := (hF.integrableOn.const_mul c).congr
    (ae_of_all _ fun s ↦ by simp [mul_div_assoc])

/-- A real constant may be added to the form factor. This changes the charge and leaves the spectral
function `Im A` unchanged. -/
theorem add_const (hF : HasSpectralFunction t₀ f F A) (c : ℝ) :
    HasSpectralFunction t₀ (fun t ↦ f t + c) (fun z ↦ F z + c) (fun s ↦ A s + c) :=
  hF.add (hasSpectralFunction_const t₀ c)

variable (h : HasSpectralFunction t₀ f F A)
include h

/-- The boundary value is continuous on the cut, including the branch point. -/
theorem continuousOn_boundaryValue : ContinuousOn A (Ici t₀) :=
  continuousOn_of_tendsto_upperHalfPlaneSet
    (h.differentiableOn.continuousOn.mono upperHalfPlaneSet_subset_rightCutPlane) h.tendsto

/-! ### The spectral representation -/

/-- The subtracted form factor is holomorphic outside the cut. -/
private theorem differentiableOn_dslope (ht₀ : 0 < t₀) :
    DifferentiableOn ℂ (dslope F 0) (rightCutPlane t₀) :=
  (Complex.differentiableOn_dslope ((isOpen_rightCutPlane t₀).mem_nhds
    (zero_mem_rightCutPlane.mpr ht₀))).mpr h.differentiableOn

/-- The boundary values on the real line of the subtracted form factor `(F z - F 0) / z`, extended
to the origin by the derivative, and their imaginary parts. -/
private theorem exists_tendsto_dslope (ht₀ : 0 < t₀) (x : ℝ) :
    ∃ c, Tendsto (dslope F 0) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 c) ∧
      (x ≠ 0 → c.im = (Ici t₀).indicator (fun s ↦ (A s).im / s) x) := by
  have hF0 : (F 0).im = 0 := by rw [h.apply_zero, ofReal_im]
  have hd := (h.differentiableOn_dslope ht₀).continuousOn
  rcases lt_or_ge x t₀ with hx | hx
  · have hmem : (x : ℂ) ∈ rightCutPlane t₀ := ofReal_mem_rightCutPlane.mpr hx
    refine ⟨dslope F 0 x, (hd.continuousAt ((isOpen_rightCutPlane t₀).mem_nhds
      hmem)).tendsto.mono_left nhdsWithin_le_nhds, fun hx0 ↦ ?_⟩
    rw [dslope_of_ne _ (ofReal_ne_zero.mpr hx0), slope_def_field, sub_zero, div_ofReal_im,
      sub_im, h.im_apply_ofReal hx, hF0, indicator_of_notMem (by simpa using hx)]
    simp
  · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht₀.trans_le hx).ne'
    refine ⟨(A x - F 0) / x, ?_, fun _ ↦ ?_⟩
    · refine (((h.tendsto x hx).sub_const _).div (tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id) hx0).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hx0)] with z hz
      simp [dslope_of_ne _ hz, slope_def_field]
    · rw [div_ofReal_im, sub_im, hF0, sub_zero, indicator_of_mem (mem_Ici.mpr hx)]

omit h in
/-- The kernel of the spectral representation is the Cauchy kernel applied to `Im A(s) / s²`. -/
private theorem ofReal_mul_div_sub_eq (s : ℝ) (w : ℂ) :
    (s * ((A s).im / s ^ 2 : ℝ) / (s - w) : ℂ) = (A s).im / (s * (s - w)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
    push_cast
    rw [mul_div_assoc', sq, mul_div_mul_left _ _ this, div_div]

/-- The integral in the spectral representation converges absolutely outside the cut, including at
the real points below the threshold. -/
theorem integrableOn_im_div_mul_sub (hw : w ∈ rightCutPlane t₀) :
    IntegrableOn (fun s : ℝ ↦ ((A s).im : ℂ) / (s * (s - w))) (Ioi t₀) := by
  simpa only [IntegrableOn, RCLike.ofReal_eq_complex_ofReal, ofReal_mul_div_sub_eq] using
    integrable_ofReal_mul_div_sub h.integrableOn.ofReal
      (notMem_image_support_restrict_Ioi volume hw)

/-- The integral in the spectral representation is continuous outside the cut. -/
theorem continuousAt_integral_im_div_mul_sub (hw : w ∈ rightCutPlane t₀) :
    ContinuousAt (fun z : ℂ ↦ ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - z))) w := by
  simpa only [RCLike.ofReal_eq_complex_ofReal, ofReal_mul_div_sub_eq] using
    continuousAt_integral_ofReal_mul_div_sub h.integrableOn.ofReal
      (notMem_image_support_restrict_Ioi volume hw)

/-- The spectral representation in the upper half-plane. -/
private theorem eq_add_integral_of_im_pos (ht₀ : 0 < t₀) (hw : 0 < w.im) :
    F w = F 0 + (Real.pi : ℂ)⁻¹ * w * ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - w)) := by
  choose C hC hCim using h.exists_tendsto_dslope ht₀
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  -- the Cauchy integrand over the line is supported on the cut
  have hae : (fun x : ℝ ↦ ((C x).im : ℂ) / (x - w)) =ᵐ[volume]
      (Ioi t₀).indicator fun s : ℝ ↦ ((A s).im : ℂ) / (s * (s - w)) := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume t₀] with x hx0 hxt
    rw [hCim x hx0]
    rcases lt_or_gt_of_ne hxt with hx | hx
    · simp [hx, hx.not_gt]
    · rw [indicator_of_mem (mem_Ici.mpr hx.le), indicator_of_mem (mem_Ioi.mpr hx)]
      push_cast
      rw [div_div]
  have hint := h.integrableOn_im_div_mul_sub (mem_rightCutPlane.mpr (Or.inl hw.ne'))
  have key := eq_integral_im_div_sub
    ((h.differentiableOn_dslope ht₀).mono upperHalfPlaneSet_subset_rightCutPlane) hC
    (tendsto_dslope_cobounded inf_le_left h.tendsto_div 0) hw
    (((integrable_indicator_iff measurableSet_Ioi).mpr hint).congr hae.symm)
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, dslope_of_ne _ hw0,
    slope_def_field, sub_zero, div_eq_iff hw0] at key
  linear_combination key

/-- **The once-subtracted spectral representation.** Outside the cut, the continuation of the form
factor is `F w = F 0 + (w / π) ∫_{t₀}^∞ Im A(s) / (s (s - w)) ds`: the spectral function `Im A`
determines it up to the constant `F 0`. -/
theorem eq_add_integral (ht₀ : 0 < t₀) (hw : w ∈ rightCutPlane t₀) :
    F w = F 0 + (Real.pi : ℂ)⁻¹ * w * ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - w)) := by
  rcases lt_or_ge w.im 0 with him | him
  · have key := congrArg conj (h.eq_add_integral_of_im_pos ht₀ (w := conj w) (by simpa using him))
    have hF0 : conj (F 0) = F 0 := by rw [h.apply_zero, conj_ofReal]
    rw [h.apply_conj hw, conj_conj] at key
    simpa [hF0, ← integral_conj] using key
  · -- both sides are continuous outside the cut, so equality extends to the real points below `t₀`
    have hleft : ContinuousAt F w :=
      h.differentiableOn.continuousOn.continuousAt ((isOpen_rightCutPlane t₀).mem_nhds hw)
    have hright : ContinuousAt (fun z : ℂ ↦ F 0 + (Real.pi : ℂ)⁻¹ * z *
        ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - z))) w :=
      continuousAt_const.add ((by fun_prop : ContinuousAt (fun z : ℂ ↦ (Real.pi : ℂ)⁻¹ * z) w).mul
        (h.continuousAt_integral_im_div_mul_sub hw))
    exact EqOn.eq_of_mem_closure (f := F) (s := upperHalfPlaneSet) (x := w)
      (fun z hz ↦ h.eq_add_integral_of_im_pos ht₀ hz) (mem_closure_upperHalfPlaneSet him)
      hleft.continuousWithinAt hright.continuousWithinAt

/-- The spectral representation of the form factor in the spacelike region,
`f t = f 0 + (t / π) ∫_{t₀}^∞ Im A(s) / (s (s - t)) ds` for `t ≤ 0`. -/
theorem apply_eq_add_integral (ht₀ : 0 < t₀) {t : ℝ} (ht : t ≤ 0) :
    f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, (A s).im / (s * (s - t)) := by
  have key := h.eq_add_integral ht₀ (ofReal_mem_rightCutPlane.mpr (ht.trans_lt ht₀))
  have hint : ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - t)) =
      ((∫ s in Ioi t₀, (A s).im / (s * (s - t)) : ℝ) : ℂ) := by
    simpa only [ofReal_div, ofReal_mul, ofReal_sub] using
      integral_complex_ofReal (μ := volume.restrict (Ioi t₀))
        (f := fun s ↦ (A s).im / (s * (s - t)))
  rw [h.apply_ofReal t ht, h.apply_zero, hint] at key
  exact_mod_cast key

/-- **Uniqueness of the spectral representation.** Two form factors with the same threshold agree in
the spacelike region up to their values at zero, the charges, if and only if their spectral
functions agree on the cut. -/
theorem forall_sub_apply_zero_eq_iff (h' : HasSpectralFunction t₀ g G B) (ht₀ : 0 < t₀) :
    (∀ t ≤ 0, f t - f 0 = g t - g 0) ↔ ∀ s, t₀ < s → (A s).im = (B s).im := by
  refine ⟨fun heq s hs ↦ ?_, fun heq t ht ↦ ?_⟩
  · have hfg : ∀ᶠ t in 𝓝[≠] (-1 : ℝ), t ∈ Iic 0 ∧
        f t = g t + (f 0 - g 0) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds neg_one_lt_zero)] with t ht
      exact ⟨ht.le, by linarith [heq t ht.le]⟩
    have h'' := h'.add_const (f 0 - g 0)
    have hAB := h.boundaryValue_eq_of_frequently_eq h''.toHasElasticCut (h.tendsto s hs.le)
      (h''.tendsto s hs.le) (by linarith) (frequently_inf_principal.mpr hfg.frequently)
    simpa using congrArg im hAB
  · rw [h.apply_eq_add_integral ht₀ ht, h'.apply_eq_add_integral ht₀ ht, add_sub_cancel_left,
      add_sub_cancel_left, setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [heq s hs]]

/-! ### The charge radius -/

/-- The derivative of the continuation at zero momentum transfer is
`π⁻¹ ∫_{t₀}^∞ Im A(s) / s² ds`. -/
theorem hasDerivAt_zero (ht₀ : 0 < t₀) :
    HasDerivAt F ((Real.pi⁻¹ * ∫ s in Ioi t₀, (A s).im / s ^ 2 : ℝ) : ℂ) 0 := by
  have h0 : (0 : ℂ) ∈ rightCutPlane t₀ := zero_mem_rightCutPlane.mpr ht₀
  have hval : (Real.pi : ℂ)⁻¹ * ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - 0)) =
      ((Real.pi⁻¹ * ∫ s in Ioi t₀, (A s).im / s ^ 2 : ℝ) : ℂ) := by
    push_cast [← integral_complex_ofReal]
    simp [sq]
  have key := ((h.continuousAt_integral_im_div_mul_sub h0).hasDerivAt_sub_smul.const_mul
    (Real.pi : ℂ)⁻¹).const_add (F 0)
  refine (key.congr_deriv hval).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_rightCutPlane t₀).mem_nhds h0] with z hz
  rw [h.eq_add_integral ht₀ hz, sub_zero, smul_eq_mul, mul_assoc]

/-- The form factor has a slope at zero momentum transfer within the spacelike region. This slope is
`π⁻¹ ∫_{t₀}^∞ Im A(s) / s² ds`. -/
theorem hasDerivWithinAt_zero (ht₀ : 0 < t₀) :
    HasDerivWithinAt f (Real.pi⁻¹ * ∫ s in Ioi t₀, (A s).im / s ^ 2) (Iic 0) 0 :=
  hasDerivWithinAt_zero_of_eq_add_integral ht₀.le h.integrableOn
    (eventually_nhdsWithin_of_forall fun _ ht ↦ h.apply_eq_add_integral ht₀ ht)

/-- **The squared charge radius from the spectral function**, `(6 / π) ∫_{t₀}^∞ Im A(s) / s² ds`. A
mass squared `s` contributes with the weight `Im A(s) / (π s)` the squared charge radius `6 / s` of
a single pole at `t = s`. As in the definition of `chargeRadiusSq`, there is no division by the
charge `f 0`. -/
theorem chargeRadiusSq_eq_integral (ht₀ : 0 < t₀) :
    chargeRadiusSq f = 6 / Real.pi * ∫ s in Ioi t₀, (A s).im / s ^ 2 :=
  chargeRadiusSq_of_eq_add_integral ht₀.le h.integrableOn
    (eventually_nhdsWithin_of_forall fun _ ht ↦ h.apply_eq_add_integral ht₀ ht)

/-! ### Nonnegative spectral functions -/

/-- For a nonnegative spectral function `Im A` the subtracted spectral measure represents
`f 0 - f (-Q²)` as a complete Bernstein function of `Q²`. -/
theorem representsCompleteBernstein (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    TauCeti.RepresentsCompleteBernstein (subtractedSpectralMeasure t₀ fun s ↦ (A s).im) 0 0
      fun Q2 ↦ f 0 - f (-Q2) :=
  representsCompleteBernstein_of_eq_add_integral ht₀.le h.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hA) fun _ ↦ h.apply_eq_add_integral ht₀

/-- For a nonnegative spectral function `Im A` the subtracted form factor `f 0 - f (-Q²)` is a
complete Bernstein function of `Q² = -t ≥ 0`. -/
theorem isCompleteBernsteinFunction (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    TauCeti.IsCompleteBernsteinFunction fun Q2 ↦ f 0 - f (-Q2) :=
  isCompleteBernsteinFunction_of_eq_add_integral ht₀.le h.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hA) fun _ ↦ h.apply_eq_add_integral ht₀

/-- For a nonnegative spectral function `Im A` every derivative of the form factor in `t` is
nonnegative at `t < 0`. -/
theorem iteratedDeriv_succ_nonneg (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) (n : ℕ) {t : ℝ}
    (ht : t < 0) : 0 ≤ iteratedDeriv (n + 1) f t :=
  iteratedDeriv_succ_nonneg_of_eq_add_integral ht₀.le h.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hA) (fun _ ↦ h.apply_eq_add_integral ht₀) n ht

/-- For a nonnegative spectral function `Im A` the form factor is nondecreasing in `t` in the
spacelike region. -/
theorem monotoneOn (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) : MonotoneOn f (Iic 0) :=
  monotoneOn_of_eq_add_integral ht₀.le h.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hA) fun _ ↦ h.apply_eq_add_integral ht₀

/-- For a nonnegative spectral function `Im A` the squared charge radius is nonnegative. -/
theorem chargeRadiusSq_nonneg (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    0 ≤ chargeRadiusSq f :=
  chargeRadiusSq_nonneg_of_eq_add_integral ht₀.le h.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hA)
    (eventually_nhdsWithin_of_forall fun _ ↦ h.apply_eq_add_integral ht₀)

end HasSpectralFunction

/-! ### A form factor with these properties -/

/-- **The power `(t₀ - t) ^ α` satisfies the hypotheses** of the spectral representation for
`0 < α < 1`. Its spectral function is `-sin(πα) (s - t₀) ^ α`
(`EpsilonEridani.im_sub_cpow_mul_exp`). -/
theorem hasSpectralFunction_ofReal_sub_cpow (ht₀ : 0 < t₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasSpectralFunction t₀ (fun t ↦ (t₀ - t) ^ α) (fun z ↦ (t₀ - z : ℂ) ^ (α : ℂ))
      fun s ↦ (s - t₀ : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α)) where
  differentiableOn := fun z hz ↦ ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (t₀ - z : ℂ)) z)
    |>.cpow_const (ofReal_sub_mem_slitPlane_iff.mpr hz)).differentiableWithinAt
  apply_ofReal t ht := by
    rw [← ofReal_sub, ofReal_cpow (by linarith)]
  tendsto s _ := tendsto_ofReal_sub_cpow (Or.inr (by simpa using hα.1))
  tendsto_div := by
    have hlim : Tendsto (fun z : ℂ ↦ 2 ^ α * ‖z‖ ^ (α - 1)) (cobounded ℂ) (𝓝 0) := by
      simpa using (TauCeti.tendsto_norm_rpow_cobounded (sub_neg.mpr hα.2)).const_mul (2 ^ α)
    refine (squeeze_zero_norm' ?_ hlim).mono_left inf_le_left
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop t₀] with z hz
    have hz0 : 0 < ‖z‖ := ht₀.trans_le hz
    rw [norm_div, Real.rpow_sub_one hz0.ne', ← mul_div_assoc,
      ← Real.mul_rpow zero_le_two hz0.le]
    gcongr
    exact norm_ofReal_sub_cpow_le hα.1.le (by rwa [abs_of_pos ht₀])
  integrableOn := by
    have hint := integrableOn_Ioi_sub_rpow_mul_rpow (s := α) (t := -2) ht₀ (by linarith [hα.1])
      (by linarith [hα.2])
    refine IntegrableOn.congr_fun (hint.const_mul (-Real.sin (Real.pi * α)))
      (fun s (hs : t₀ < s) ↦ ?_) measurableSet_Ioi
    simp only [im_sub_cpow_mul_exp hs.le, Real.rpow_neg (ht₀.trans hs).le, Real.rpow_ofNat,
      ← div_eq_mul_inv, mul_div_assoc]

/-- For every threshold `t₀ > 0` and every charge `e` there is a form factor with charge `e` that
satisfies the hypotheses of the spectral representation and has a strictly positive spectral
function at every `s > t₀`, namely `e + √t₀ - √(t₀ - t)`. Its spectral function `√(s - t₀)` vanishes
at the threshold `s = t₀`. -/
example (ht₀ : 0 < t₀) (e : ℝ) : ∃ f F A, HasSpectralFunction t₀ f F A ∧ f 0 = e ∧
    ∀ s, t₀ < s → 0 < (A s).im := by
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨_, _, _, (hasSpectralFunction_const t₀ (e + t₀ ^ (1 / 2 : ℝ))).sub
    (hasSpectralFunction_ofReal_sub_cpow ht₀ hα), by simp, fun s hs ↦ ?_⟩
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  rw [Pi.sub_apply, sub_im, ofReal_im, im_sub_cpow_mul_exp hs.le, hsin]
  simpa using Real.rpow_pos_of_pos (sub_pos.mpr hs) (1 / 2)

end EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor
