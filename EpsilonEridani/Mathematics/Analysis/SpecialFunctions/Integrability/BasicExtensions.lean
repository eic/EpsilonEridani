/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import TauCeti.MeasureTheory.Integral.NormRpow
import EpsilonEridani.Mathematics.Analysis.ConvolutionExtensions
import EpsilonEridani.Mathematics.HalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrability of powers on an interval, and of `|u - v| ^ s` on a rectangle

For `-1 < s` the powers `x ^ s` and `(b - x) ^ s` are integrable on `[a, b]`. For `(b - x) ^ s` the
condition is also necessary, already for integrability near `b`. By comparison, a bound
`O((b - x) ^ s)` as `x → b⁻` extends local integrability from `(a, b)` to `(a, b]`. The power
`|u - x| ^ s` is integrable on bounded sets (`TauCeti.integrableOn_norm_sub_rpow_of_isBounded`).
Through the difference `u - v` (`MeasureTheory.IntegrableOn.integrable_comp_sub_prod_Icc`), this
gives the integrability of the diagonal singularity `|u - v| ^ s` on a rectangle, which is the
singularity of the difference quotient of a Hölder function of exponent `s + 1`.

## Main statements

* `integrableOn_rpow_Icc`, `integrableOn_sub_rpow_Icc`: the powers `x ^ s` and `(b - x) ^ s` are
  integrable on `[a, b]` for `-1 < s`.
* `integrableAtFilter_sub_rpow_nhdsLT_iff`: `(c - x) ^ s` is integrable near `c` from the left
  exactly when `-1 < s`.
* `MeasureTheory.LocallyIntegrableOn.Ioc_of_isBigO_sub_rpow`: a function locally integrable on
  `(a, b)` and `O((b - x) ^ s)` as `x → b⁻`, `-1 < s`, is locally integrable on `(a, b]`.
* `integrableOn_Ioi_sub_rpow_mul_rpow`: `(x - a) ^ s * x ^ t` is integrable on `(a, ∞)` for `0 < a`,
  `-1 < s` and `s + t < -1`.
* `integrable_abs_sub_rpow_prod_Icc`: `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
  `[a, b] × [c, d]` for `-1 < s`.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace EpsilonEridani

/-- `x ↦ x ^ s` is integrable on `[a, b]` for `-1 < s`: the `IntegrableOn` form of
`intervalIntegral.intervalIntegrable_rpow'`. -/
theorem integrableOn_rpow_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ s) (Icc a b) :=
  ((intervalIntegrable_iff' (by simp)).1 (intervalIntegral.intervalIntegrable_rpow' hs)).mono_set
    Icc_subset_uIcc

/-- `x ↦ (b - x) ^ s` is integrable on `[a, b]` for `-1 < s`: the `IntegrableOn` form of
`TauCeti.intervalIntegrable_sub_rpow`. -/
theorem integrableOn_sub_rpow_Icc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (fun x : ℝ => (b - x) ^ s) (Icc a b) :=
  ((intervalIntegrable_iff' (by simp)).1 (TauCeti.intervalIntegrable_sub_rpow hs a b)).mono_set
    Icc_subset_uIcc

/-- The power `(c - x) ^ s` is integrable near `c` from the left exactly when `-1 < s`. -/
theorem integrableAtFilter_sub_rpow_nhdsLT_iff {c s : ℝ} :
    IntegrableAtFilter (fun x : ℝ => (c - x) ^ s) (𝓝[<] c) ↔ -1 < s := by
  refine ⟨fun ⟨t, ht, h⟩ => ?_, fun h => ⟨Icc (c - 1) c, Icc_mem_nhdsLT (sub_one_lt c),
    integrableOn_sub_rpow_Icc h (c - 1) c⟩⟩
  obtain ⟨a, ha, hat⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt c)).1 ht
  -- Reflect `(a, c)` to `(0, c - a)`, where Mathlib settles the power `x ^ s`.
  rw [← intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.2 ha)]
  have h' := ((volume.measurePreserving_sub_left c).integrableOn_comp_preimage
    (Homeomorph.subLeft c).measurableEmbedding).2 (h.mono_set hat)
  rw [preimage_const_sub_Ioo, sub_self] at h'
  simpa only [Function.comp_def, sub_sub_cancel] using h'

/-- The product `(x - a) ^ s * x ^ t` is integrable on the half-line `(a, ∞)`, `0 < a`, when
`-1 < s`, for integrability at `a`, and `s + t < -1`, for integrability at infinity. -/
theorem integrableOn_Ioi_sub_rpow_mul_rpow {a s t : ℝ} (ha : 0 < a) (hs : -1 < s)
    (hst : s + t < -1) : IntegrableOn (fun x : ℝ => (x - a) ^ s * x ^ t) (Ioi a) := by
  have h2a : a ≤ 2 * a := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi h2a]
  refine IntegrableOn.union ?_ ?_
  · -- near `a` the second factor is continuous
    have hint := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hs).comp_sub_right a
    rw [zero_add, ← two_mul, intervalIntegrable_iff_integrableOn_Icc_of_le h2a] at hint
    refine (hint.mul_continuousOn (fun x hx => ?_) isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact (Real.continuousAt_rpow_const x t (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
  · -- for `2 a < x` the two bases are comparable, `x / 2 ≤ x - a ≤ x`
    have hmeas : Measurable fun x : ℝ => (x - a) ^ s * x ^ t := by fun_prop
    refine ((integrableOn_Ioi_rpow_of_lt hst (by positivity : 0 < 2 * a)).const_mul
      (2 ^ |s|)).mono' hmeas.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x (hx : 2 * a < x) => ?_))
    have hx0 : 0 < x := by linarith
    have hxa : 0 < x - a := by linarith
    have hle : (x - a) ^ s ≤ 2 ^ |s| * x ^ s := by
      rcases le_or_gt 0 s with h | h
      · exact (Real.rpow_le_rpow hxa.le (by linarith) h).trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (abs_nonneg s)))
      · calc (x - a) ^ s ≤ (x / 2) ^ s :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h.le
          _ = 2 ^ |s| * x ^ s := by
              rw [Real.div_rpow hx0.le zero_le_two, abs_of_neg h, Real.rpow_neg zero_le_two]
              ring
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hx0, ← mul_assoc]
    gcongr

/-- The diagonal singularity `(u, v) ↦ |u - v| ^ s` is integrable on the rectangle
`[a, b] × [c, d]` for `-1 < s`. -/
theorem integrable_abs_sub_rpow_prod_Icc {s : ℝ} (hs : -1 < s) (a b c d : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  simpa only [zero_sub, norm_neg, Real.norm_eq_abs] using
    (TauCeti.integrableOn_norm_sub_rpow_of_isBounded (E := ℝ) (mu := volume)
      (by rwa [Module.finrank_self, Nat.cast_one]) (Metric.isBounded_Icc (a - d) (b - c))
      0).integrable_comp_sub_prod_Icc

end EpsilonEridani

namespace MeasureTheory

/-- **Local integrability up to the endpoint from a power bound.** If `f` is locally integrable on
`(a, b)` and `f x = O((b - x) ^ s)` as `x → b⁻` with `-1 < s`, then `f` is locally integrable on
`(a, b]`. -/
theorem LocallyIntegrableOn.Ioc_of_isBigO_sub_rpow {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b s : ℝ} (hf : LocallyIntegrableOn f (Ioo a b)) (hs : -1 < s)
    (hb : f =O[𝓝[<] b] fun x => (b - x) ^ s) : LocallyIntegrableOn f (Ioc a b) := by
  rcases lt_or_ge a b with hab | hab
  · exact (locallyIntegrableOn_Ioc_iff hab).2 ⟨hf, hb.integrableAtFilter
      ⟨Ioo a b, Ioo_mem_nhdsLT hab, hf.aestronglyMeasurable⟩
      (EpsilonEridani.integrableAtFilter_sub_rpow_nhdsLT_iff.2 hs)⟩
  · exact fun x hx => absurd (hx.1.trans_le hx.2) hab.not_gt

end MeasureTheory
