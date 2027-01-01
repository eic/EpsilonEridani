/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.TIntegration.Basic
public import TauCeti.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The bounded momentum-transfer integration operator

At fixed `β`, `Q²` and `ξ`, the four-fold diffractive structure function is a profile in `t`.
On the real Hilbert space of square-integrable profiles over `[tLo, tHi]`, integration is the
inner product against the constant one, using `innerSL` and `Lp.const` from Mathlib. The
functional `tIntegrateCLM` has operator norm
`√(max (tHi - tLo) 0)`. This includes the zero-width and empty ranges.

For a range of positive length the functional is surjective, has rank one and has a closed
kernel (`ContinuousLinearMap.isClosed_ker`) of codimension one. Differences of normalised
exponential profiles of distinct slopes give explicit nonzero kernel elements. The kernel is
infinite-dimensional by `MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen`, so the
finite-rank functional fails the Fredholm criterion
`TauCeti.isFredholm_iff_finite_ker_of_surjective`.
The measured integral determines a coset of the kernel (`LinearMap.sub_mem_ker_iff`).

The cross-section convention is described in the companion integration module.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT.Scattering.DIS.Diffractive

open MeasureTheory Set
open scoped ENNReal

variable {tLo tHi : ℝ}

/-- Integration of a square-integrable `t`-profile over `[tLo, tHi]`, as a continuous linear
functional. The measure is Lebesgue measure restricted to the specified range, with profiles
identified up to equality almost everywhere on that range. -/
def tIntegrateCLM (tLo tHi : ℝ) : Lp ℝ 2 (volume.restrict (Icc tLo tHi)) →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 (volume.restrict (Icc tLo tHi)) (1 : ℝ))

/-- The operator on square-integrable profiles agrees with the unbundled `t`-integral. -/
theorem tIntegrateCLM_apply (f : Lp ℝ 2 (volume.restrict (Icc tLo tHi))) :
    tIntegrateCLM tLo tHi f = tIntegrate tLo tHi f := by
  rw [tIntegrateCLM, innerSL_apply_apply, ← indicatorConstLp_univ,
    L2.inner_indicatorConstLp_one, setIntegral_univ, tIntegrate_def]

/-- Integrating the `L²` class of a profile gives the integral of the original profile. -/
@[simp]
theorem tIntegrateCLM_toLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc tLo tHi))) :
    tIntegrateCLM tLo tHi (hf.toLp f) = tIntegrate tLo tHi f := by
  rw [tIntegrateCLM_apply, tIntegrate_def, tIntegrate_def]
  exact integral_congr_ae hf.coeFn_toLp

/-- A square-integrable profile belongs to the kernel exactly when its integral vanishes. -/
theorem mem_ker_tIntegrateCLM_iff {f : Lp ℝ 2 (volume.restrict (Icc tLo tHi))} :
    f ∈ (tIntegrateCLM tLo tHi).ker ↔ tIntegrate tLo tHi f = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, tIntegrateCLM_apply]

/-- The exact operator norm is the square root of the integration range's Lebesgue measure. -/
@[simp]
theorem norm_tIntegrateCLM (tLo tHi : ℝ) :
    ‖tIntegrateCLM tLo tHi‖ = Real.sqrt (max (tHi - tLo) 0) := by
  rw [tIntegrateCLM, innerSL_apply_norm, Lp.norm_const' 2 _ (1 : ℝ) (by norm_num) (by norm_num)]
  norm_num [measureReal_restrict_apply_univ, Real.volume_real_Icc, Real.sqrt_eq_rpow]

/-- Integration of a constant `L²` profile is multiplication by the width of the range. -/
@[simp]
theorem tIntegrateCLM_const (c : ℝ) :
    tIntegrateCLM tLo tHi (Lp.const 2 (volume.restrict (Icc tLo tHi)) c) =
      max (tHi - tLo) 0 * c := by
  rw [tIntegrateCLM_apply, tIntegrate_def]
  calc
    _ = ∫ _ : ℝ, c ∂volume.restrict (Icc tLo tHi) := integral_congr_ae (Lp.coeFn_const 2 _ c)
    _ = _ := by
      rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc, smul_eq_mul]

/-- On a range of positive length the integration functional is surjective.
See `tIntegrateCLM_const` for its action on constants. -/
theorem tIntegrateCLM_surjective (h : tLo < tHi) : Function.Surjective (tIntegrateCLM tLo tHi) := by
  intro c
  refine ⟨Lp.const 2 _ (c / (tHi - tLo)), ?_⟩
  rw [tIntegrateCLM_const, max_eq_left (sub_nonneg.mpr h.le),
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]

/-- The integration functional on a nondegenerate interval has rank one. -/
theorem finrank_range_tIntegrateCLM (h : tLo < tHi) :
    Module.finrank ℝ (tIntegrateCLM tLo tHi).range = 1 := by
  rw [LinearMap.range_eq_top.mpr (tIntegrateCLM_surjective h), finrank_top, Module.finrank_self]

/-- On a range of positive length, the kernel of the integration functional has codimension one. -/
theorem finrank_quotient_ker_tIntegrateCLM (h : tLo < tHi) :
    Module.finrank ℝ
      (Lp ℝ 2 (volume.restrict (Icc tLo tHi)) ⧸ (tIntegrateCLM tLo tHi).ker) = 1 := by
  rw [((tIntegrateCLM tLo tHi).toLinearMap.quotKerEquivOfSurjective
    (tIntegrateCLM_surjective h)).finrank_eq, Module.finrank_self]

/-- A normalised exponential profile is square-integrable on the integration range. -/
theorem memLp_normalizedExpProfile (tLo tHi B : ℝ) :
    MemLp (normalizedExpProfile tLo tHi B) 2 (volume.restrict (Icc tLo tHi)) :=
  (continuous_normalizedExpProfile tLo tHi B).continuousOn.memLp_restrict_Icc 2

/-- The difference of the `L²` classes of two normalised exponentials lies in the kernel. -/
theorem normalizedExpProfile_sub_mem_ker_tIntegrateCLM {B₁ B₂ : ℝ} :
    (memLp_normalizedExpProfile tLo tHi B₁).toLp _ -
      (memLp_normalizedExpProfile tLo tHi B₂).toLp _ ∈ (tIntegrateCLM tLo tHi).ker := by
  rw [← MemLp.toLp_sub, mem_ker_tIntegrateCLM_iff, ← tIntegrateCLM_apply, tIntegrateCLM_toLp]
  exact tIntegrate_normalizedExpProfile_sub_eq_zero B₁ B₂

/-- For distinct slopes, the difference of the `L²` classes on a range of positive length
is nonzero. -/
theorem normalizedExpProfile_toLp_sub_ne_zero {B₁ B₂ : ℝ} (h : tLo < tHi) (hB : B₁ ≠ B₂) :
    (memLp_normalizedExpProfile tLo tHi B₁).toLp _ -
      (memLp_normalizedExpProfile tLo tHi B₂).toLp _ ≠ 0 := by
  rw [← MemLp.toLp_sub]
  intro hz
  have hae := ((memLp_normalizedExpProfile tLo tHi B₁).sub
    (memLp_normalizedExpProfile tLo tHi B₂)).coeFn_toLp
  rw [hz] at hae
  exact not_ae_eq_zero_normalizedExpProfile_sub h hB (hae.symm.trans (Lp.coeFn_zero _ _ _))

/-- On a range of positive length the integration functional is not injective.
See `normalizedExpProfile_sub_mem_ker_tIntegrateCLM` for explicit kernel elements. -/
theorem tIntegrateCLM_not_injective (h : tLo < tHi) :
    ¬ Function.Injective (tIntegrateCLM tLo tHi) := by
  intro hinj
  have hz := normalizedExpProfile_sub_mem_ker_tIntegrateCLM (tLo := tLo) (tHi := tHi)
    (B₁ := 0) (B₂ := 1)
  rw [mem_ker_tIntegrateCLM_iff, ← tIntegrateCLM_apply] at hz
  exact normalizedExpProfile_toLp_sub_ne_zero h zero_ne_one (hinj (hz.trans (map_zero _).symm))

/-- The kernel is infinite-dimensional on a range of positive length, even though its quotient
is one-dimensional. -/
theorem not_finiteDimensional_ker_tIntegrateCLM (h : tLo < tHi) :
    ¬ FiniteDimensional ℝ (tIntegrateCLM tLo tHi).ker := by
  intro hker
  let e := (tIntegrateCLM tLo tHi).toLinearMap.quotKerEquivOfSurjective (tIntegrateCLM_surjective h)
  have := e.symm.finiteDimensional
  have hfinite := Module.Finite.of_submodule_quotient (tIntegrateCLM tLo tHi).ker
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))] at hfinite
  exact L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo (nonempty_Ioo.2 h) hfinite

/-- The finite-rank measurement functional is not a Fredholm operator on a nondegenerate range:
its kernel is infinite-dimensional. -/
theorem not_isFredholm_tIntegrateCLM (h : tLo < tHi) :
    ¬ (tIntegrateCLM tLo tHi).IsFredholm := by
  rw [TauCeti.isFredholm_iff_finite_ker_of_surjective (tIntegrateCLM_surjective h)]
  exact not_finiteDimensional_ker_tIntegrateCLM h

end QFT.Scattering.DIS.Diffractive
end EpsilonEridani
