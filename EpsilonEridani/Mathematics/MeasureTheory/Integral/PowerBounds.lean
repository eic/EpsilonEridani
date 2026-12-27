/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Integrability at a power singularity

A locally integrable function on `(0, b]` dominated by a power `x ^ δ` as `x → 0⁺`
is interval integrable from `0` to `b` when `-1 < δ`. A moment weight `x ^ r` shifts
this criterion to `-1 < r + δ`. In particular, the inverse-weighted moments in the
Adler and Gottfried sum rules converge if the structure-function difference is locally
integrable away from zero and is `O(x ^ δ)` for some positive `δ`.
-/

public section

namespace EpsilonEridani.MeasureTheory

open Asymptotics Filter Set _root_.MeasureTheory
open scoped Topology

/-- A locally integrable function bounded near zero by an integrable power is integrable
on the entire interval, including at the lower endpoint. -/
theorem intervalIntegrable_of_isBigO_rpow {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {b δ : ℝ}
    (hb : 0 < b) (hδ : -1 < δ) (hf : LocallyIntegrableOn f (Ioc 0 b) volume)
    (h : f =O[𝓝[>] 0] fun x => x ^ δ) :
    IntervalIntegrable f volume 0 b := by
  have hmem : Ioc 0 b ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT hb
  have hpow : IntegrableOn (fun x : ℝ => x ^ δ) (Ioc 0 b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1
      (intervalIntegral.intervalIntegrable_rpow' hδ)
  obtain ⟨s, hs, hfs⟩ :=
    h.integrableAtFilter ⟨Ioc 0 b, hmem, hf.aestronglyMeasurable⟩ ⟨Ioc 0 b, hmem, hpow⟩
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem hs hmem)
  have hcb : c ≤ b := (hcs (right_mem_Ioc.mpr hc)).2.2
  have hnear := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).2
    (hfs.mono_set (fun _ hx => (hcs hx).1))
  have hfar := hf.integrableOn_compact_subset (t := Icc c b)
    (fun x hx => ⟨hc.trans_le hx.1, hx.2⟩) isCompact_Icc
  exact hnear.trans ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).2
    (hfar.mono_set Ioc_subset_Icc_self))

/-- Multiplying by the weight `x ^ r` shifts the endpoint power in the integrability
criterion by `r`. -/
theorem intervalIntegrable_rpow_mul_of_isBigO_rpow {f : ℝ → ℝ} {b r δ : ℝ}
    (hb : 0 < b) (hpow : -1 < r + δ) (hf : LocallyIntegrableOn f (Ioc 0 b) volume)
    (h : f =O[𝓝[>] 0] fun x => x ^ δ) :
    IntervalIntegrable (fun x => x ^ r * f x) volume 0 b := by
  have hweight : ContinuousOn (fun x : ℝ => x ^ r) (Ioc 0 b) :=
    fun x hx => (Real.continuousAt_rpow_const x r (Or.inl hx.1.ne')).continuousWithinAt
  refine intervalIntegrable_of_isBigO_rpow hb hpow
    (hf.continuousOn_mul hweight isLocallyClosed_Ioc) ?_
  refine ((isBigO_refl (fun x : ℝ => x ^ r) _).mul h).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
  exact (Real.rpow_add hx r δ).symm

/-- The inverse-weighted moment converges if its numerator is locally integrable on
`(0, b]` and is `O(x ^ δ)` as `x → 0⁺` for some positive `δ`. -/
theorem intervalIntegrable_div_of_isBigO_rpow {f : ℝ → ℝ} {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hf : LocallyIntegrableOn f (Ioc 0 b) volume)
    (h : f =O[𝓝[>] 0] fun x => x ^ δ) :
    IntervalIntegrable (fun x => f x / x) volume 0 b := by
  simpa only [Real.rpow_neg_one, div_eq_inv_mul] using
    intervalIntegrable_rpow_mul_of_isBigO_rpow (r := -1) hb (by linarith) hf h

end EpsilonEridani.MeasureTheory
