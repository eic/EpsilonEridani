/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic
public import EpsilonEridani.QFT.Scattering.Amplitude.Analyticity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
import EpsilonEridani.Mathematics.Analysis.Asymptotics.Cocompact
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Cpow
import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Dispersion
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrability.BasicExtensions
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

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
identity. For `w` outside the cut the integral converges absolutely; the values on the cut itself,
where it is a principal value, are not treated here.

The slope at `t = 0` then exists, and gives the charge radius `(6 / π) ∫_{t₀}^∞ Im A(s) / s² ds`. If
the spectral function is nonnegative, `f 0 - f (-Q²)` is a complete Bernstein function of
`Q² = -t ≥ 0`: it is nonnegative and nondecreasing, and its successive derivatives in `Q²` alternate
in sign for `Q² > 0`.

The analytic properties and the bound at infinity are **hypotheses, not results**: they are not
derived here from properties of the current matrix element. Nonnegativity of the spectral function
is a further hypothesis. The single-pole form factor `singlePole` of nonzero charge, with a pole at
`Λ² > 0`, does not satisfy the hypotheses, which exclude poles.

## Main definitions

* `HasElasticCut t₀ f F`: `F` is holomorphic outside the cut `[t₀, ∞)` and equals the form factor
  `f` in the spacelike region.
* `HasSpectralFunction t₀ f F A`: in addition, `F` has the boundary value `A` on the cut and
  satisfies the two conditions on growth and convergence above.
* `subtractedSpectralMeasure t₀ A`: the measure `Im A(s) / (π s) ds` on the cut, pushed forward
to `ℝ≥0` along `Real.toNNReal`.

## Main results

* `HasElasticCut.eqOn_of_frequently_eq`: the form factor on an arbitrarily short spacelike interval
  determines its continuation.
* `HasSpectralFunction.eq_add_integral`: the once-subtracted spectral representation.
* `HasSpectralFunction.forall_sub_apply_zero_eq_iff`: two form factors agree up to their charges
  exactly when their spectral functions agree on the cut.
* `HasSpectralFunction.chargeRadiusSq_eq_integral`: the charge radius from the spectral function.
* `HasSpectralFunction.isCompleteBernsteinFunction`: the consequence of a nonnegative spectral
  function.
* `hasSpectralFunction_sub_cpow`: the power `(t₀ - t) ^ α` satisfies the hypotheses for `0 < α < 1`.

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
open EpsilonEridani.QFT.Scattering.Amplitude (cutPlane mem_cutPlane IsCutPlaneContinuation
  im_sub_cpow_mul_exp_add_mul_sub_cpow)
open UpperHalfPlane (upperHalfPlaneSet)
open scoped NNReal

variable {t₀ : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ} {A B : ℝ → ℂ} {w z : ℂ}

/-! ### The plane with the cut of an elastic form factor -/

/-- The complex plane without the cut `[t₀, ∞)` along the real axis. -/
def elasticCutPlane (t₀ : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ Iio t₀}

theorem mem_elasticCutPlane : z ∈ elasticCutPlane t₀ ↔ z.im ≠ 0 ∨ z.re < t₀ := Iff.rfl

/-- The real points outside the cut are those below the threshold. -/
@[simp]
theorem ofReal_mem_elasticCutPlane {t : ℝ} : (t : ℂ) ∈ elasticCutPlane t₀ ↔ t < t₀ :=
  TauCeti.ofReal_mem_setOf_im_ne_zero_or_re_mem_iff

/-- The origin lies outside the cut when the threshold is positive. -/
@[simp]
theorem zero_mem_elasticCutPlane : (0 : ℂ) ∈ elasticCutPlane t₀ ↔ 0 < t₀ := by
  simp [mem_elasticCutPlane]

@[simp]
theorem conj_mem_elasticCutPlane : conj z ∈ elasticCutPlane t₀ ↔ z ∈ elasticCutPlane t₀ := by
  simp [mem_elasticCutPlane]

/-- The plane with a further cut `(-∞, tL]` is smaller. -/
theorem cutPlane_subset_elasticCutPlane (tL t₀ : ℝ) : cutPlane tL t₀ ⊆ elasticCutPlane t₀ :=
  fun _ hz ↦ (mem_cutPlane.mp hz).imp_right And.right

theorem upperHalfPlaneSet_subset_elasticCutPlane : upperHalfPlaneSet ⊆ elasticCutPlane t₀ :=
  fun _ hz ↦ Or.inl (ne_of_gt hz)

theorem isOpen_elasticCutPlane (t₀ : ℝ) : IsOpen (elasticCutPlane t₀) :=
  TauCeti.isOpen_setOf_im_ne_zero_or_re_mem isOpen_Iio

theorem isPreconnected_elasticCutPlane (t₀ : ℝ) : IsPreconnected (elasticCutPlane t₀) :=
  (((convex_Iio t₀).starConvex_setOf_im_ne_zero_or_re_mem (sub_one_lt t₀)).isPathConnected
    (ofReal_mem_elasticCutPlane.mpr (sub_one_lt t₀))).isConnected.isPreconnected

/-- Outside the cut, `t₀ - z` avoids the cut of the principal logarithm. -/
theorem ofReal_sub_mem_slitPlane (hz : z ∈ elasticCutPlane t₀) : (t₀ - z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  exact (mem_elasticCutPlane.mp hz).symm.imp (by simp) (by simp)

/-! ### The continuation of the form factor -/

/-- **The elastic cut hypothesis.** The form factor `f`, a real function of the invariant momentum
transfer `t` in the spacelike region `t ≤ 0`, is the restriction of a function `F` holomorphic
outside the cut `[t₀, ∞)`. For the form factor of a hadron this is an assumption. -/
structure HasElasticCut (t₀ : ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  /-- The continuation is holomorphic outside the cut. -/
  differentiableOn : DifferentiableOn ℂ F (elasticCutPlane t₀)
  /-- The continuation is the form factor in the spacelike region. -/
  apply_ofReal : ∀ t : ℝ, t ≤ 0 → F t = f t

namespace HasElasticCut

/-- Only the values outside the cut, and the form factor in the spacelike region, matter. -/
theorem congr (hF : HasElasticCut t₀ f F) (ht₀ : 0 < t₀) (hFG : EqOn G F (elasticCutPlane t₀))
    (hfg : EqOn g f (Iic 0)) : HasElasticCut t₀ g G where
  differentiableOn := hF.differentiableOn.congr hFG
  apply_ofReal t ht := by
    rw [hFG (ofReal_mem_elasticCutPlane.mpr (ht.trans_lt ht₀)), hF.apply_ofReal t ht, hfg ht]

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
values at spacelike momentum transfers accumulating at a point `t₁` below the threshold, for
instance on an arbitrarily short spacelike interval, or only at the origin `t₁ = 0` itself, their
continuations agree outside the cut. The agreement is required only within the spacelike region
`Iic 0`, where the form factor coincides with its continuation. -/
theorem eqOn_of_frequently_eq (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ g G) {t₁ : ℝ}
    (ht₁ : t₁ < t₀) (hfg : ∃ᶠ t in 𝓝[≠] t₁ ⊓ 𝓟 (Iic 0), f t = g t) :
    EqOn F G (elasticCutPlane t₀) := by
  refine hF.differentiableOn.eqOn_of_frequently_ofReal_eq hG.differentiableOn
    (isOpen_elasticCutPlane t₀) (isPreconnected_elasticCutPlane t₀)
    (ofReal_mem_elasticCutPlane.mpr ht₁) ?_
  rw [frequently_inf_principal] at hfg
  refine hfg.mono fun t ⟨ht, hfe⟩ ↦ ?_
  rw [hF.apply_ofReal t ht, hG.apply_ofReal t ht, hfe]

/-- The continuation of a form factor is unique. -/
theorem eqOn (hF : HasElasticCut t₀ f F) (hG : HasElasticCut t₀ f G) :
    EqOn F G (elasticCutPlane t₀) := by
  obtain ⟨t₁, ht₁⟩ := exists_lt (min 0 t₀)
  have hmem : ∀ᶠ t in 𝓝[≠] t₁, t ∈ Iic 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (ht₁.trans_le (min_le_left _ _)))] with t ht
    exact ht.le
  exact hF.eqOn_of_frequently_eq hG (ht₁.trans_le (min_le_right _ _)) (frequently_inf_principal.mpr
    (hmem.frequently.and_eventually (Eventually.of_forall fun _ ↦ rfl)))

/-- **Hermitian analyticity.** Since the form factor is real in the spacelike region, its
continuation takes conjugate values at conjugate points. -/
theorem apply_conj (hF : HasElasticCut t₀ f F) (hz : z ∈ elasticCutPlane t₀) :
    F (conj z) = conj (F z) := by
  have hconj : HasElasticCut t₀ f fun z ↦ conj (F (conj z)) :=
    ⟨TauCeti.differentiableOn_conj_conj_of_symmetric
      (fun _ hz ↦ conj_mem_elasticCutPlane.mpr hz) hF.differentiableOn,
      fun t ht ↦ by simp [hF.apply_ofReal t ht]⟩
  simpa using congrArg conj (hconj.eqOn hF hz)

/-- The continuation is real on the real axis below the threshold. -/
theorem im_apply_ofReal (hF : HasElasticCut t₀ f F) {t : ℝ} (ht : t < t₀) : (F t).im = 0 := by
  have := hF.apply_conj (ofReal_mem_elasticCutPlane.mpr ht)
  rwa [conj_ofReal, eq_comm, conj_eq_iff_im] at this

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

/-- The measure `Im A(s) / (π s) ds` on the cut `(t₀, ∞)`, pushed forward to `ℝ≥0` along
`Real.toNNReal`. For a nonnegative spectral function `Im A` it represents the subtracted form
factor `f 0 - f (-Q²)` (`HasSpectralFunction.representsCompleteBernstein`). Where `Im A` is
negative the density is replaced by `0`.

The threshold of a hadron is positive, and for `0 ≤ t₀` the measure has no atom at zero
(`subtractedSpectralMeasure_singleton_zero`). The definition also admits a negative threshold,
which the representing theorems never use: then the interval `(t₀, 0]` of the cut lies outside
`ℝ≥0`, and `Real.toNNReal` collapses it to the single point `0`, so the measure acquires an atom
there, of mass `∫⁻ s in Ioc t₀ 0, ENNReal.ofReal ((A s).im / (Real.pi * s)) ∂volume`. -/
noncomputable def subtractedSpectralMeasure (t₀ : ℝ) (A : ℝ → ℂ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioi t₀)).withDensity
    fun s ↦ ENNReal.ofReal ((A s).im / (Real.pi * s))).map Real.toNNReal

theorem subtractedSpectralMeasure_def (t₀ : ℝ) (A : ℝ → ℂ) :
    subtractedSpectralMeasure t₀ A = ((volume.restrict (Ioi t₀)).withDensity
      fun s ↦ ENNReal.ofReal ((A s).im / (Real.pi * s))).map Real.toNNReal := (rfl)

/-- The subtracted spectral measure has no atom at zero, which lies below the threshold. -/
theorem subtractedSpectralMeasure_singleton_zero (ht₀ : 0 ≤ t₀) :
    subtractedSpectralMeasure t₀ A {0} = 0 := by
  rw [subtractedSpectralMeasure_def,
    Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0)]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton 0))]
  convert measure_empty (μ := volume)
  ext s
  simpa using fun hs : s ≤ 0 ↦ hs.trans ht₀

namespace HasSpectralFunction

/-- Only the values of the continuation outside the cut, of the form factor in the spacelike region
and of the boundary value on the cut matter. -/
theorem congr (hF : HasSpectralFunction t₀ f F A) (ht₀ : 0 < t₀)
    (hFG : EqOn G F (elasticCutPlane t₀)) (hfg : EqOn g f (Iic 0)) (hAB : EqOn B A (Ici t₀)) :
    HasSpectralFunction t₀ g G B where
  toHasElasticCut := hF.toHasElasticCut.congr ht₀ hFG hfg
  tendsto s hs := hAB hs ▸ (hF.tendsto s hs).congr'
    ((hFG.mono upperHalfPlaneSet_subset_elasticCutPlane).symm.eventuallyEq_of_mem
      self_mem_nhdsWithin)
  tendsto_div := hF.tendsto_div.congr' (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [hFG (upperHalfPlaneSet_subset_elasticCutPlane hz)])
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

variable (h : HasSpectralFunction t₀ f F A)
include h

/-- Restricted to the plane with a further cut `(-∞, tL]`, the continuation of the form factor is a
continuation in the sense of scattering amplitudes, which have a right-hand and a left-hand cut. -/
theorem isCutPlaneContinuation (tL : ℝ) : IsCutPlaneContinuation tL t₀ F A where
  differentiableOn := h.differentiableOn.mono (cutPlane_subset_elasticCutPlane tL t₀)
  tendsto s hs := h.tendsto s hs.le

/-- **The discontinuity across the cut** is `2 i` times the spectral function. -/
theorem tendsto_discontinuity {s : ℝ} (hs : t₀ < s) :
    Tendsto (fun z ↦ F z - F (conj z)) (𝓝[upperHalfPlaneSet] (s : ℂ))
      (𝓝 (2 * I * (A s).im)) :=
  (h.isCutPlaneContinuation (t₀ - 1)).tendsto_discontinuity (sub_one_lt t₀)
    (fun _ hx ↦ h.im_apply_ofReal hx.2) hs

/-! ### The spectral representation -/

/-- The boundary values on the real line of the subtracted form factor `(F z - F 0) / z`, extended
to the origin by the derivative, and their imaginary parts. -/
private theorem exists_tendsto_dslope (ht₀ : 0 < t₀) (x : ℝ) :
    ∃ c, Tendsto (dslope F 0) (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 c) ∧
      (x ≠ 0 → c.im = (Ici t₀).indicator (fun s ↦ (A s).im / s) x) := by
  have h0 : (0 : ℂ) ∈ elasticCutPlane t₀ := zero_mem_elasticCutPlane.mpr ht₀
  have hF0 : (F 0).im = 0 := by simpa using h.im_apply_ofReal ht₀
  have hd : ContinuousOn (dslope F 0) (elasticCutPlane t₀) :=
    ((Complex.differentiableOn_dslope ((isOpen_elasticCutPlane t₀).mem_nhds h0)).mpr
      h.differentiableOn).continuousOn
  rcases lt_or_ge x t₀ with hx | hx
  · have hmem : (x : ℂ) ∈ elasticCutPlane t₀ := ofReal_mem_elasticCutPlane.mpr hx
    refine ⟨dslope F 0 x, (hd.continuousAt ((isOpen_elasticCutPlane t₀).mem_nhds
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

/-- The subtracted form factor vanishes at infinity in the upper half-plane. -/
private theorem tendsto_dslope_cobounded :
    Tendsto (dslope F 0) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
  have hc : Tendsto (fun z : ℂ ↦ F 0 / z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
    simpa using (tendsto_const_div_pow_cobounded one_ne_zero (F 0)).mono_left inf_le_left
  have hsub := h.tendsto_div.sub hc
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  rw [dslope_of_ne _ (by rintro rfl; simp at hz), slope_def_field, sub_zero, sub_div]

/-- The spectral representation in the upper half-plane. -/
private theorem eq_add_integral_of_im_pos (ht₀ : 0 < t₀) (hw : 0 < w.im) :
    F w = F 0 + (Real.pi : ℂ)⁻¹ * w * ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - w)) := by
  choose C hC hCim using h.exists_tendsto_dslope ht₀
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h0 : (0 : ℂ) ∈ elasticCutPlane t₀ := zero_mem_elasticCutPlane.mpr ht₀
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
  have hint : IntegrableOn (fun s : ℝ ↦ ((A s).im : ℂ) / (s * (s - w))) (Ioi t₀) := by
    refine IntegrableOn.congr_fun (integrable_ofReal_mul_div_sub h.integrableOn.ofReal hw.ne')
      (fun s (hs : t₀ < s) ↦ ?_) measurableSet_Ioi
    have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht₀.trans hs).ne'
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast
    field_simp
  have key := eq_integral_im_div_sub
    (((Complex.differentiableOn_dslope ((isOpen_elasticCutPlane t₀).mem_nhds h0)).mpr
      h.differentiableOn).mono upperHalfPlaneSet_subset_elasticCutPlane) hC
    h.tendsto_dslope_cobounded hw
    (((integrable_indicator_iff measurableSet_Ioi).mpr hint).congr hae.symm)
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, dslope_of_ne _ hw0,
    slope_def_field, sub_zero, div_eq_iff hw0] at key
  linear_combination key

omit h in
/-- Near a point outside the cut the Cauchy kernel `1 / |s - z|` is at most a multiple of `1 / s`,
uniformly for `s` on the cut. -/
private theorem exists_mul_le_norm_sub (ht₀ : 0 < t₀) (hw : w ∈ elasticCutPlane t₀) :
    ∃ k > 0, ∀ᶠ z in 𝓝 w, ∀ s ∈ Ioi t₀, k * s ≤ ‖(s - z : ℂ)‖ := by
  obtain ⟨c, hc, hbound⟩ :=
    TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add (ofReal_sub_mem_slitPlane hw)
  refine ⟨c * min 1 t₀⁻¹, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds w hc] with z hz s (hs : t₀ < s)
  have hmem : (t₀ - z : ℂ) ∈ Metric.ball (t₀ - w : ℂ) c := by
    rwa [Metric.mem_ball, dist_sub_left]
  have hx := hbound _ hmem (s - t₀).toNNReal
  have hs' : (t₀ - z + ((s - t₀ : ℝ) : ℂ) : ℂ) = s - z := by push_cast; ring
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.le), hs'] at hx
  have h₁ : min 1 t₀⁻¹ * (s - t₀) ≤ 1 * (s - t₀) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hs.le)
  have h₂ : min 1 t₀⁻¹ * t₀ ≤ 1 := by
    rw [← inv_mul_cancel₀ ht₀.ne']
    gcongr
    exact min_le_right _ _
  calc c * min 1 t₀⁻¹ * s = c * (min 1 t₀⁻¹ * s) := mul_assoc _ _ _
    _ ≤ c * (1 + (s - t₀)) := by
      gcongr
      linarith
    _ ≤ ‖(s - z : ℂ)‖ := hx

/-- The integral in the spectral representation is continuous outside the cut. -/
private theorem continuousAt_integral (ht₀ : 0 < t₀) (hw : w ∈ elasticCutPlane t₀) :
    ContinuousAt (fun z : ℂ ↦ ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - z))) w := by
  obtain ⟨k, hk, hle⟩ := exists_mul_le_norm_sub ht₀ hw
  have hne : ∀ z : ℂ, (∀ s ∈ Ioi t₀, k * s ≤ ‖(s - z : ℂ)‖) →
      ∀ s ∈ Ioi t₀, (s * (s - z) : ℂ) ≠ 0 := fun z hz s hs ↦ by
    have hs0 : 0 < s := ht₀.trans hs
    exact mul_ne_zero (ofReal_ne_zero.mpr hs0.ne')
      (norm_pos_iff.mp ((by positivity : 0 < k * s).trans_le (hz s hs)))
  refine continuousAt_of_dominated ?_ ?_ (h.integrableOn.norm.const_mul k⁻¹) ?_
  · filter_upwards [hle] with z hz
    exact ((continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn
      (h.isCutPlaneContinuation 0).continuousOn_amplitude)).div (by fun_prop)
      (hne z hz)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [hle] with z hz
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 < s := ht₀.trans hs
    calc ‖((A s).im : ℂ) / (s * (s - z))‖ = |(A s).im| / (s * ‖(s - z : ℂ)‖) := by
          rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs0.le,
            Real.norm_eq_abs]
      _ ≤ |(A s).im| / (s * (k * s)) := by
          gcongr
          exact hz s hs
      _ = k⁻¹ * ‖(A s).im / s ^ 2‖ := by
          rw [norm_div, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hs0.le]
          field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
    exact continuousAt_const.div (by fun_prop) (hne w hle.self_of_nhds s hs)

/-- **The once-subtracted spectral representation.** Outside the cut, the continuation of the form
factor is `F w = F 0 + (w / π) ∫_{t₀}^∞ Im A(s) / (s (s - w)) ds`: the spectral function `Im A`
determines it up to the constant `F 0`. -/
theorem eq_add_integral (ht₀ : 0 < t₀) (hw : w ∈ elasticCutPlane t₀) :
    F w = F 0 + (Real.pi : ℂ)⁻¹ * w * ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - w)) := by
  rcases lt_trichotomy w.im 0 with him | him | him
  · have key := congrArg conj (h.eq_add_integral_of_im_pos ht₀ (w := conj w) (by simpa using him))
    have hF0 : conj (F 0) = F 0 := by
      simpa using (h.apply_conj (zero_mem_elasticCutPlane.mpr ht₀)).symm
    rw [h.apply_conj hw, conj_conj] at key
    simpa [hF0, ← integral_conj] using key
  · -- a real point below the threshold is a limit of points of the upper half-plane
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext rfl (by simp [him])⟩
    have := Real.nhdsWithin_upperHalfPlaneSet_neBot x
    have hleft : ContinuousAt F x :=
      h.differentiableOn.continuousOn.continuousAt ((isOpen_elasticCutPlane t₀).mem_nhds hw)
    have hright : ContinuousAt (fun z : ℂ ↦ F 0 + (Real.pi : ℂ)⁻¹ * z *
        ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - z))) x :=
      continuousAt_const.add ((by fun_prop : ContinuousAt (fun z : ℂ ↦ (Real.pi : ℂ)⁻¹ * z) x).mul
        (h.continuousAt_integral ht₀ hw))
    refine tendsto_nhds_unique ((hleft.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      (hright.tendsto.mono_left (nhdsWithin_le_nhds (s := upperHalfPlaneSet)))
    filter_upwards [self_mem_nhdsWithin] with z hz using h.eq_add_integral_of_im_pos ht₀ hz
  · exact h.eq_add_integral_of_im_pos ht₀ him

/-- The spectral representation of the form factor in the spacelike region,
`f t = f 0 + (t / π) ∫_{t₀}^∞ Im A(s) / (s (s - t)) ds` for `t ≤ 0`. -/
theorem apply_eq_add_integral (ht₀ : 0 < t₀) {t : ℝ} (ht : t ≤ 0) :
    f t = f 0 + Real.pi⁻¹ * t * ∫ s in Ioi t₀, (A s).im / (s * (s - t)) := by
  have key := h.eq_add_integral ht₀ (ofReal_mem_elasticCutPlane.mpr (ht.trans_lt ht₀))
  have h0 : F 0 = f 0 := by simpa using h.apply_ofReal 0 le_rfl
  rw [h.apply_ofReal t ht, h0] at key
  apply ofReal_injective
  rw [key]
  push_cast [← integral_complex_ofReal]
  rfl

/-- **The spacelike form factor determines the spectral function.** If two form factors take equal
values at spacelike momentum transfers accumulating at a point `t₁` below the threshold, within
the spacelike region `Iic 0`, their continuations have the same boundary values on the cut, and in
particular the same spectral function. -/
theorem eqOn_boundaryValue_of_frequently_eq (h' : HasSpectralFunction t₀ g G B) {t₁ : ℝ}
    (ht₁ : t₁ < t₀) (hfg : ∃ᶠ t in 𝓝[≠] t₁ ⊓ 𝓟 (Iic 0), f t = g t) :
    EqOn A B (Ici t₀) := fun s hs ↦ by
  have := Real.nhdsWithin_upperHalfPlaneSet_neBot s
  refine tendsto_nhds_unique ((h.tendsto s hs).congr' ?_) (h'.tendsto s hs)
  exact ((h.toHasElasticCut.eqOn_of_frequently_eq h'.toHasElasticCut ht₁ hfg).mono
    upperHalfPlaneSet_subset_elasticCutPlane).eventuallyEq_of_mem self_mem_nhdsWithin

/-- **Uniqueness of the spectral representation.** Two form factors with the same threshold agree in
the spacelike region up to their values at zero, the charges, if and only if their spectral
functions agree on the cut. -/
theorem forall_sub_apply_zero_eq_iff (h' : HasSpectralFunction t₀ g G B) (ht₀ : 0 < t₀) :
    (∀ t ≤ 0, f t - f 0 = g t - g 0) ↔ ∀ s, t₀ < s → (A s).im = (B s).im := by
  refine ⟨fun heq s hs ↦ ?_, fun heq t ht ↦ ?_⟩
  · have hfg : ∀ᶠ t in 𝓝[≠] (-1 : ℝ), t ∈ Iic 0 ∧
        f t = (g + fun _ ↦ f 0 - g 0 : ℝ → ℝ) t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds neg_one_lt_zero)] with t ht
      refine ⟨ht.le, ?_⟩
      simp only [Pi.add_apply]
      linarith [heq t ht.le]
    have hAB := h.eqOn_boundaryValue_of_frequently_eq
      (h'.add (hasSpectralFunction_const t₀ (f 0 - g 0))) (by linarith)
      (frequently_inf_principal.mpr hfg.frequently) hs.le
    simpa using congrArg im hAB
  · rw [h.apply_eq_add_integral ht₀ ht, h'.apply_eq_add_integral ht₀ ht, add_sub_cancel_left,
      add_sub_cancel_left, setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [heq s hs]]

/-! ### The charge radius -/

/-- The derivative of the continuation at zero momentum transfer is
`π⁻¹ ∫_{t₀}^∞ Im A(s) / s² ds`. -/
theorem hasDerivAt_zero (ht₀ : 0 < t₀) :
    HasDerivAt F ((Real.pi⁻¹ * ∫ s in Ioi t₀, (A s).im / s ^ 2 : ℝ) : ℂ) 0 := by
  have h0 : (0 : ℂ) ∈ elasticCutPlane t₀ := zero_mem_elasticCutPlane.mpr ht₀
  have hval : (Real.pi : ℂ)⁻¹ * ∫ s in Ioi t₀, ((A s).im : ℂ) / (s * (s - 0)) =
      ((Real.pi⁻¹ * ∫ s in Ioi t₀, (A s).im / s ^ 2 : ℝ) : ℂ) := by
    push_cast [← integral_complex_ofReal]
    simp [sq]
  rw [hasDerivAt_iff_tendsto_slope, ← hval]
  refine (((h.continuousAt_integral ht₀ h0).tendsto.const_mul _).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_elasticCutPlane t₀).mem_nhds h0)] with z (hz : z ≠ 0) hzt
  rw [slope_def_field, sub_zero, h.eq_add_integral ht₀ hzt]
  field_simp
  ring

/-- The form factor has a slope at zero momentum transfer within the spacelike region. This slope is
`π⁻¹ ∫_{t₀}^∞ Im A(s) / s² ds`. -/
theorem hasDerivWithinAt_zero (ht₀ : 0 < t₀) :
    HasDerivWithinAt f (Real.pi⁻¹ * ∫ s in Ioi t₀, (A s).im / s ^ 2) (Iic 0) 0 := by
  have key := h.hasDerivAt_zero ht₀
  rw [← ofReal_zero] at key
  exact key.real_of_complex.hasDerivWithinAt.congr
    (fun t ht ↦ by simp [h.apply_ofReal t ht]) (by simpa using
      (congrArg re (h.apply_ofReal 0 le_rfl)).symm)

/-- **The charge radius from the spectral function**, `(6 / π) ∫_{t₀}^∞ Im A(s) / s² ds`. A mass
squared `s` contributes with the weight `Im A(s) / (π s)` the charge radius `6 / s` of a single pole
at `t = s`. As in the definition of `chargeRadiusSq`, there is no division by the charge `f 0`. -/
theorem chargeRadiusSq_eq_integral (ht₀ : 0 < t₀) :
    chargeRadiusSq f = 6 / Real.pi * ∫ s in Ioi t₀, (A s).im / s ^ 2 := by
  rw [chargeRadiusSq_eq (h.hasDerivWithinAt_zero ht₀)]
  ring

/-! ### Nonnegative spectral functions -/

/-- The density of the subtracted spectral measure is measurable on the cut. -/
private theorem aemeasurable_density (ht₀ : 0 < t₀) :
    AEMeasurable (fun s ↦ ENNReal.ofReal ((A s).im / (Real.pi * s)))
      (volume.restrict (Ioi t₀)) :=
  (((continuous_im.comp_continuousOn (h.isCutPlaneContinuation 0).continuousOn_amplitude).div
    (by fun_prop) fun _ hs ↦ (mul_pos Real.pi_pos (ht₀.trans hs)).ne').aemeasurable
      measurableSet_Ioi).ennreal_ofReal

/-- Integration against the subtracted spectral measure is integration over the cut with the weight
`Im A(s) / (π s)`, for a nonnegative spectral function. -/
theorem integral_subtractedSpectralMeasure (ht₀ : 0 < t₀)
    (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) {k : ℝ≥0 → ℝ} (hk : Measurable k) :
    ∫ x, k x ∂subtractedSpectralMeasure t₀ A =
      ∫ s in Ioi t₀, (A s).im / (Real.pi * s) * k s.toNNReal := by
  rw [subtractedSpectralMeasure_def, integral_map (by fun_prop) hk.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (h.aemeasurable_density ht₀)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := ht₀.trans hs
  have hAs := hA s hs
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (A s).im / (Real.pi * s)), smul_eq_mul]

/-- The subtracted spectral measure of a nonnegative spectral function satisfies the integrability
condition of Stieltjes functions. -/
theorem integrable_stieltjesWeight (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    Integrable TauCeti.stieltjesWeight (subtractedSpectralMeasure t₀ A) := by
  have hρm := h.aemeasurable_density ht₀
  rw [subtractedSpectralMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_iff_integrable_smul₀' hρm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Integrable.mono' (h.integrableOn.norm.const_mul Real.pi⁻¹)
    (hρm.ennreal_toReal.aestronglyMeasurable.smul
      (by fun_prop : Measurable _).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 < s := ht₀.trans hs
  have hAs := hA s hs
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Function.comp_apply,
    TauCeti.stieltjesWeight_apply, Real.coe_toNNReal s hs0.le,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (A s).im / (Real.pi * s) * (1 + s)⁻¹ ≤ (A s).im / (Real.pi * s) * s⁻¹ := by
        gcongr
        linarith
    _ = Real.pi⁻¹ * ((A s).im / s ^ 2) := by field_simp

/-- **The representing measure of the subtracted form factor.** For a nonnegative spectral function,
`f 0 - f (-Q²) = ∫ Q² / (Q² + s) dμ(s)` for `Q² ≥ 0`, where `μ` is the subtracted spectral measure
`Im A(s) / (π s) ds` on the cut. -/
theorem representsCompleteBernstein (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    TauCeti.RepresentsCompleteBernstein (subtractedSpectralMeasure t₀ A) 0 0
      fun Q2 ↦ f 0 - f (-Q2) := by
  refine TauCeti.representsCompleteBernstein_iff.mpr
    ⟨subtractedSpectralMeasure_singleton_zero ht₀.le, h.integrable_stieltjesWeight ht₀ hA,
      fun Q2 (hQ2 : 0 ≤ Q2) ↦ ?_⟩
  simp only [TauCeti.stieltjesBernsteinTransform_apply, NNReal.coe_zero, zero_mul, zero_add]
  rw [h.integral_subtractedSpectralMeasure ht₀ hA (by fun_prop),
    h.apply_eq_add_integral ht₀ (neg_nonpos.mpr hQ2), sub_add_cancel_left, mul_neg, neg_mul,
    neg_neg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := ht₀.trans hs
  have hsQ : s + Q2 ≠ 0 := by positivity
  simp only [Real.coe_toNNReal s hs0.le, sub_neg_eq_add, add_comm Q2 s]
  field_simp

/-- **Form factors with a nonnegative spectral function.** The subtracted form factor
`f 0 - f (-Q²)` is a complete Bernstein function of `Q² = -t ≥ 0`. By
`TauCeti.IsCompleteBernsteinFunction.isBernsteinFunction` it is in particular nonnegative, and its
derivative in `Q²` is completely monotone for `Q² > 0`, so that the successive derivatives of the
form factor alternate in sign there. -/
theorem isCompleteBernsteinFunction (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    TauCeti.IsCompleteBernsteinFunction fun Q2 ↦ f 0 - f (-Q2) :=
  TauCeti.isCompleteBernsteinFunction_iff.mpr ⟨0, 0, _, h.representsCompleteBernstein ht₀ hA⟩

/-- For a nonnegative spectral function the form factor is nondecreasing in `t` in the spacelike
region: it falls from its value at `t = 0` as `Q² = -t` grows. -/
theorem monotoneOn (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    MonotoneOn f (Iic 0) := fun t ht t' ht' htt' ↦ by
  have := (h.isCompleteBernsteinFunction ht₀ hA).isBernsteinFunction.monotoneOn
    (neg_nonneg.mpr ht') (neg_nonneg.mpr ht) (neg_le_neg htt')
  simp only [neg_neg] at this
  linarith

/-- For a nonnegative spectral function the charge radius `6 dF/dt (0)` is nonnegative. -/
theorem chargeRadiusSq_nonneg (ht₀ : 0 < t₀) (hA : ∀ s, t₀ < s → 0 ≤ (A s).im) :
    0 ≤ chargeRadiusSq f := by
  rw [h.chargeRadiusSq_eq_integral ht₀]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    div_nonneg (hA s hs) (sq_nonneg s))

end HasSpectralFunction

/-! ### A form factor with these properties -/

/-- The imaginary part of the boundary value of `(t₀ - z) ^ α` on the cut from above, the case of
one cut of the formula for the two-cut power amplitude. -/
private theorem im_sub_cpow_mul_exp {α s : ℝ} (hs : t₀ ≤ s) :
    ((s - t₀ : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α))).im =
      -Real.sin (Real.pi * α) * (s - t₀) ^ α := by
  simpa using im_sub_cpow_mul_exp_add_mul_sub_cpow (α := α) (η := 0) hs hs

/-- **The power `(t₀ - t) ^ α` satisfies the hypotheses** of the spectral representation for
`0 < α < 1`. Its spectral function is `-sin(πα) (s - t₀) ^ α`, the case `η = 0` of
`EpsilonEridani.QFT.Scattering.Amplitude.im_sub_cpow_mul_exp_add_mul_sub_cpow`. -/
theorem hasSpectralFunction_sub_cpow (ht₀ : 0 < t₀) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasSpectralFunction t₀ (fun t ↦ (t₀ - t) ^ α) (fun z ↦ (t₀ - z : ℂ) ^ (α : ℂ))
      fun s ↦ (s - t₀ : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α)) where
  differentiableOn := fun z hz ↦ ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (t₀ - z : ℂ)) z)
    |>.cpow_const (ofReal_sub_mem_slitPlane hz)).differentiableWithinAt
  apply_ofReal t ht := by
    rw [← ofReal_sub, ofReal_cpow (by linarith)]
  tendsto s _ := tendsto_ofReal_sub_cpow (Or.inr (by simpa using hα.1))
  tendsto_div := by
    have hlim : Tendsto (fun z : ℂ ↦ 2 ^ α * ‖z‖ ^ (-(1 - α))) (cobounded ℂ) (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)).comp
        tendsto_norm_cobounded_atTop).const_mul (2 ^ α)
    refine (squeeze_zero_norm' ?_ hlim).mono_left inf_le_left
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop t₀] with z hz
    have hz0 : 0 < ‖z‖ := ht₀.trans_le hz
    calc ‖(t₀ - z : ℂ) ^ (α : ℂ) / z‖ = ‖(t₀ - z : ℂ)‖ ^ α / ‖z‖ := by
          rw [norm_div, norm_cpow_real]
      _ ≤ (2 * ‖z‖) ^ α / ‖z‖ := by
          have : ‖(t₀ - z : ℂ)‖ ≤ 2 * ‖z‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_real, Real.norm_of_nonneg ht₀.le]
            linarith
          gcongr
          exact hα.1.le
      _ = 2 ^ α * ‖z‖ ^ (-(1 - α)) := by
          rw [Real.mul_rpow zero_le_two hz0.le, neg_sub, Real.rpow_sub hz0, Real.rpow_one,
            mul_div_assoc]
  integrableOn := by
    have hint := integrableOn_Ioi_sub_rpow_mul_rpow (s := α) (t := -2) ht₀ (by linarith [hα.1])
      (by linarith [hα.2])
    refine IntegrableOn.congr_fun (hint.const_mul (-Real.sin (Real.pi * α)))
      (fun s (hs : t₀ < s) ↦ ?_) measurableSet_Ioi
    simp only [im_sub_cpow_mul_exp hs.le, Real.rpow_neg (ht₀.trans hs).le, Real.rpow_ofNat,
      ← div_eq_mul_inv, mul_div_assoc]

/-- For every threshold `t₀ > 0` and every charge `e` there is a form factor with charge `e` that
satisfies the hypotheses of the spectral representation and has a strictly positive spectral
function on the cut, namely `e + √t₀ - √(t₀ - t)`. -/
example (ht₀ : 0 < t₀) (e : ℝ) : ∃ f F A, HasSpectralFunction t₀ f F A ∧ f 0 = e ∧
    ∀ s, t₀ < s → 0 < (A s).im := by
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨_, _, _, (hasSpectralFunction_const t₀ (e + t₀ ^ (1 / 2 : ℝ))).sub
    (hasSpectralFunction_sub_cpow ht₀ hα), by simp, fun s hs ↦ ?_⟩
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  rw [Pi.sub_apply, sub_im, ofReal_im, im_sub_cpow_mul_exp hs.le, hsin]
  simpa using Real.rpow_pos_of_pos (sub_pos.mpr hs) (1 / 2)

end EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor
