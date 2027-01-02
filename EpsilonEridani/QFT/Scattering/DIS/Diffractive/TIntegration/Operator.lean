/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.TIntegration.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The bounded momentum-transfer integration operator

At fixed `β`, `Q²` and `ξ`, the four-fold diffractive structure function is a profile in `t`.
The functional `tIntegrateCLM` specializes TauCeti's `Set.setIntegralLp` to the real Hilbert
space of square-integrable profiles over `[tLo, tHi]`. It is the inner product against the
constant one (`tIntegrateCLM_eq_innerSL`) and has operator norm `√(max (tHi - tLo) 0)`.
This includes the zero-width and empty ranges.

For a range of positive length the functional is surjective, has rank one and has a closed
kernel (`ContinuousLinearMap.isClosed_ker`) of codimension one. Differences of normalised
exponential profiles of distinct slopes give explicit nonzero kernel elements. On these ranges
the kernel is infinite-dimensional (`not_finiteDimensional_ker_tIntegrateCLM`) and the functional
is not Fredholm (`not_isFredholm_tIntegrateCLM`). The proofs use TauCeti's
`MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen` and
`TauCeti.isFredholm_iff_finite_ker_of_surjective`.
The measured integral determines a coset of the kernel (`LinearMap.sub_mem_ker_iff`).

The integration range, the sign convention `t ≤ 0`, the use of `|t|` in exponential profiles,
and the physics references are described in
`EpsilonEridani.QFT.Scattering.DIS.Diffractive.TIntegration.Basic`.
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
  Set.setIntegralLp univ (measure_lt_top _ _)

/-- The operator on square-integrable profiles agrees with the unbundled `t`-integral. -/
theorem tIntegrateCLM_apply (f : Lp ℝ 2 (volume.restrict (Icc tLo tHi))) :
    tIntegrateCLM tLo tHi f = tIntegrate tLo tHi f := by
  rw [tIntegrateCLM, Set.setIntegralLp_apply, setIntegral_univ, tIntegrate_def]

/-- The integration functional is the inner product against the constant-one profile. -/
theorem tIntegrateCLM_eq_innerSL (tLo tHi : ℝ) :
    tIntegrateCLM tLo tHi = innerSL ℝ (Lp.const 2 (volume.restrict (Icc tLo tHi)) (1 : ℝ)) := by
  ext f
  rw [tIntegrateCLM_apply, tIntegrate_def, innerSL_apply_apply, L2.inner_const_one]

/-- Integrating the `L²` class of a profile gives the integral of the original profile. -/
@[simp]
theorem tIntegrateCLM_toLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc tLo tHi))) :
    tIntegrateCLM tLo tHi (hf.toLp f) = tIntegrate tLo tHi f := by
  rw [tIntegrateCLM_apply, tIntegrate_def, tIntegrate_def]
  exact integral_congr_ae hf.coeFn_toLp

/-- A square-integrable profile belongs to the kernel exactly when its `t`-integral vanishes. -/
theorem mem_ker_tIntegrateCLM_iff {f : Lp ℝ 2 (volume.restrict (Icc tLo tHi))} :
    f ∈ (tIntegrateCLM tLo tHi).ker ↔ tIntegrate tLo tHi f = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, tIntegrateCLM_apply]

/-- The exact operator norm is the square root of the integration range's Lebesgue measure. -/
@[simp]
theorem norm_tIntegrateCLM (tLo tHi : ℝ) :
    ‖tIntegrateCLM tLo tHi‖ = Real.sqrt (max (tHi - tLo) 0) := by
  rw [tIntegrateCLM_eq_innerSL, innerSL_apply_norm,
    Lp.norm_const' 2 _ (1 : ℝ) (by norm_num) (by norm_num)]
  norm_num [measureReal_restrict_apply_univ, Real.volume_real_Icc, Real.sqrt_eq_rpow]

/-- The integration functional vanishes exactly when the range has zero length. -/
@[simp]
theorem tIntegrateCLM_eq_zero_iff : tIntegrateCLM tLo tHi = 0 ↔ tHi ≤ tLo := by
  rw [← norm_eq_zero, norm_tIntegrateCLM, Real.sqrt_eq_zero', max_le_iff, sub_nonpos]
  simp

/-- Integration of a constant `L²` profile is multiplication by the width of the range. -/
@[simp]
theorem tIntegrateCLM_const (c : ℝ) :
    tIntegrateCLM tLo tHi (Lp.const 2 (volume.restrict (Icc tLo tHi)) c) =
      max (tHi - tLo) 0 * c := by
  rw [← MemLp.toLp_const, tIntegrateCLM_toLp, tIntegrate_def,
    setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

/-- On a range of positive length the integration functional is surjective.
See `tIntegrateCLM_const` for its action on constants. -/
theorem tIntegrateCLM_surjective (h : tLo < tHi) : Function.Surjective (tIntegrateCLM tLo tHi) := by
  rw [ContinuousLinearMap.surjective_iff_ne_zero, ne_eq, tIntegrateCLM_eq_zero_iff]
  exact h.not_ge

/-- The integration functional on a nondegenerate interval has rank one. -/
theorem finrank_range_tIntegrateCLM (h : tLo < tHi) :
    Module.finrank ℝ (tIntegrateCLM tLo tHi).range = 1 := by
  rw [LinearMap.range_eq_top.mpr (tIntegrateCLM_surjective h), finrank_top, Module.finrank_self]

/-- On a range of positive length, the kernel of the integration functional has codimension one. -/
theorem finrank_quotient_ker_tIntegrateCLM (h : tLo < tHi) :
    Module.finrank ℝ
      (Lp ℝ 2 (volume.restrict (Icc tLo tHi)) ⧸ (tIntegrateCLM tLo tHi).ker) = 1 := by
  refine Module.Dual.finrank_quotient_ker_eq_one_of_ne_zero
    (f := (tIntegrateCLM tLo tHi).toLinearMap) ?_
  exact ContinuousLinearMap.toLinearMap_eq_zero.not.mpr (tIntegrateCLM_eq_zero_iff.not.mpr h.not_ge)

/-- A normalised exponential profile is square-integrable on the integration range. -/
theorem memLp_normalizedExpProfile (tLo tHi B : ℝ) :
    MemLp (normalizedExpProfile tLo tHi B) 2 (volume.restrict (Icc tLo tHi)) :=
  (continuous_normalizedExpProfile tLo tHi B).continuousOn.memLp_restrict_Icc 2

/-- The difference of the `L²` classes of two normalised exponentials lies in the kernel. -/
theorem normalizedExpProfile_toLp_sub_mem_ker_tIntegrateCLM (tLo tHi B₁ B₂ : ℝ) :
    (memLp_normalizedExpProfile tLo tHi B₁).toLp _ -
      (memLp_normalizedExpProfile tLo tHi B₂).toLp _ ∈ (tIntegrateCLM tLo tHi).ker := by
  rw [← MemLp.toLp_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, tIntegrateCLM_toLp]
  exact tIntegrate_normalizedExpProfile_sub_eq_zero B₁ B₂

/-- For distinct slopes, the difference of the `L²` classes on a range of positive length
is nonzero. -/
theorem normalizedExpProfile_toLp_sub_ne_zero {B₁ B₂ : ℝ} (h : tLo < tHi) (hB : B₁ ≠ B₂) :
    (memLp_normalizedExpProfile tLo tHi B₁).toLp _ -
      (memLp_normalizedExpProfile tLo tHi B₂).toLp _ ≠ 0 := by
  rw [← MemLp.toLp_sub]
  intro hz
  have hsub := (memLp_normalizedExpProfile tLo tHi B₁).sub (memLp_normalizedExpProfile tLo tHi B₂)
  apply not_ae_eq_zero_normalizedExpProfile_sub h hB
  exact (MemLp.toLp_eq_toLp_iff hsub MemLp.zero).mp (by simpa only [MemLp.toLp_zero] using hz)

/-- On a range of positive length the integration functional is not injective.
See `normalizedExpProfile_toLp_sub_mem_ker_tIntegrateCLM` for explicit kernel elements. -/
theorem tIntegrateCLM_not_injective (h : tLo < tHi) :
    ¬ Function.Injective (tIntegrateCLM tLo tHi) := by
  intro hinj
  have hz := LinearMap.mem_ker.mp (normalizedExpProfile_toLp_sub_mem_ker_tIntegrateCLM tLo tHi 0 1)
  exact normalizedExpProfile_toLp_sub_ne_zero h zero_ne_one (hinj (hz.trans (map_zero _).symm))

/-- The kernel is infinite-dimensional on a range of positive length. The ambient `L²` space
modulo the kernel is one-dimensional by `finrank_quotient_ker_tIntegrateCLM`. -/
theorem not_finiteDimensional_ker_tIntegrateCLM (h : tLo < tHi) :
    ¬ FiniteDimensional ℝ (tIntegrateCLM tLo tHi).ker := by
  intro hker
  have hquotient : Module.Finite ℝ
      (Lp ℝ 2 (volume.restrict (Icc tLo tHi)) ⧸ (tIntegrateCLM tLo tHi).ker) :=
    Module.finite_of_finrank_pos (by
      simpa only [finrank_quotient_ker_tIntegrateCLM h] using Nat.one_pos)
  have hfinite := Module.Finite.of_submodule_quotient (tIntegrateCLM tLo tHi).ker
  rw [← restrict_Ioo_eq_restrict_Icc] at hfinite
  exact L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo (nonempty_Ioo.2 h) hfinite

/-- The finite-rank measurement functional is not a Fredholm operator on a nondegenerate range:
its kernel is infinite-dimensional. -/
theorem not_isFredholm_tIntegrateCLM (h : tLo < tHi) :
    ¬ (tIntegrateCLM tLo tHi).IsFredholm := by
  rw [TauCeti.isFredholm_iff_finite_ker_of_surjective (tIntegrateCLM_surjective h)]
  exact not_finiteDimensional_ker_tIntegrateCLM h

end QFT.Scattering.DIS.Diffractive
end EpsilonEridani
