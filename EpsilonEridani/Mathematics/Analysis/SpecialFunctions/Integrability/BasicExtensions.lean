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
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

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
  -- substitute `x = a u + a` in Euler's second beta integral
  have hbeta := (TauCeti.integrableOn_rpow_mul_one_add_rpow (a := s + 1) (b := -(s + t + 1))
    (by linarith) (by linarith)).const_mul (a ^ (s + t))
  have hscaled : IntegrableOn (fun u : ℝ => (a * u) ^ s * (a * u + a) ^ t) (Ioi 0) := by
    refine IntegrableOn.congr_fun hbeta (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    have h₁ : a * u + a = a * (1 + u) := by ring
    have h₂ : -(s + 1 + -(s + t + 1)) = t := by ring
    simp only [h₁, h₂, add_sub_cancel_right]
    rw [Real.mul_rpow ha.le hu.le, Real.mul_rpow ha.le (by positivity), Real.rpow_add ha]
    ring
  have hshifted := (integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ => y ^ s * (y + a) ^ t) 0 ha).mp hscaled
  rw [mul_zero] at hshifted
  simpa using (TauCeti.integrableOn_Ioi_comp_add_right_iff (a := 0) (c := a)
    (f := fun x : ℝ => (x - a) ^ s * x ^ t)).mp (by simpa using hshifted)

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
