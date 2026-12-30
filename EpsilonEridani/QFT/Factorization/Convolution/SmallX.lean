/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Algebra
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.MultHaarExtensions
import TauCeti.Topology.Algebra.Order.Field

/-!
# The Mellin convolution at small `x`

A density that grows like a power at small momentum fraction, `g z ≈ c z ^ (-(a + 1))` as `z → 0⁺`,
keeps that power under the Mellin convolution with a density `f` on `(0, 1]`, and its coefficient is
multiplied by the moment `∫_0^1 y ^ a f y dy` of `f`:
`x ^ (a + 1) (f ⊗ g) x → c ∫_0^1 y ^ a f y dy` as `x → 0⁺`
(`tendsto_rpow_mul_mellinConv_nhdsGT_zero`). The limit is taken in the scaled convolution written as
an integral over the fixed interval `(0, 1]` (`rpow_mul_mellinConv_eq_setIntegral`).

The exponent `a` is that of the momentum density, `z g z ≈ c z ^ (-a)`, and the moment is the Mellin
transform of `f` at `a + 1`, the abscissa at which the transform of `g` stops converging when
`c ≠ 0`. The density `f` may change sign.
-/

public section

open MeasureTheory Set Filter Topology

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

/-- The Mellin convolution scaled by `x ^ (a + 1)`, as an integral over the fixed interval `(0, 1]`:
the density `f` is weighted by `y ^ a`, and `z ^ (a + 1) g z`, cut off to `(0, 1)`, is evaluated at
`z = x / y`. -/
theorem rpow_mul_mellinConv_eq_setIntegral (f g : ℝ → ℝ) (a : ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ^ (a + 1) * mellinConv f g x = ∫ y in Ioc (0 : ℝ) 1,
      y ^ a * f y * (Ioo (0 : ℝ) 1).indicator (fun z => z ^ (a + 1) * g z) (x / y) := by
  rw [mellinConv_apply_of_mem f g hx, integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left hx.1.le)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 < y := hx.1.trans hy.1
    have hmem : x / y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx.1 hy0, (div_lt_one hy0).2 hy.1⟩
    have := (Real.rpow_pos_of_pos hy0 a).ne'
    simp only [indicator_of_mem hmem, Real.div_rpow hx.1.le hy0.le, Real.rpow_add_one hy0.ne']
    field_simp
  · intro y hy
    have hyx : y ≤ x := not_lt.1 fun h => hy.2 ⟨h, hy.1.2⟩
    rw [indicator_of_notMem fun h : x / y ∈ Ioo (0 : ℝ) 1 =>
      h.2.not_ge ((one_le_div hy.1.1).2 hyx), mul_zero]

/-- **The Mellin convolution preserves a small-`x` power.** Let `z ^ (a + 1) g z` be bounded on
`(0, 1)` and tend to `c` as `z → 0⁺`, and let `y ^ a f y` be integrable on `(0, 1]`. Then
`x ^ (a + 1) (f ⊗ g) x` tends to `(∫_0^1 y ^ a f y dy) c` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_mellinConv_nhdsGT_zero {f g : ℝ → ℝ} {a c C : ℝ}
    (hf : IntegrableOn (fun y => y ^ a * f y) (Ioc 0 1))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)))
    (hC : ∀ z ∈ Ioo (0 : ℝ) 1, |z ^ (a + 1) * g z| ≤ C)
    (hc : Tendsto (fun z => z ^ (a + 1) * g z) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x => x ^ (a + 1) * mellinConv f g x) (𝓝[>] 0)
      (𝓝 ((∫ y in Ioc (0 : ℝ) 1, y ^ a * f y) * c)) := by
  -- With `k z = z ^ (a + 1) g z` cut off to `(0, 1)`, the scaled convolution at `x` is
  -- `∫_0^1 y ^ a f(y) k(x / y) dy`, and `k(x / y) → c` for each `y`, with `|k| ≤ C`.
  set k : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun z => z ^ (a + 1) * g z with hk_def
  have hkm : AEStronglyMeasurable k (volume.restrict (Ioi 0)) :=
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
      ((by fun_prop : Measurable fun z : ℝ => z ^ (a + 1)).aestronglyMeasurable.mul
        hg)).mono_measure Measure.restrict_le_self
  have hkC (z : ℝ) : |k z| ≤ C := by
    by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · simpa only [hk_def, indicator_of_mem hz] using hC z hz
    · simpa only [hk_def, indicator_of_notMem hz, abs_zero] using
        (abs_nonneg _).trans (hC (1 / 2) (by norm_num))
  have hk0 : Tendsto k (𝓝[>] 0) (𝓝 c) := hc.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz
    rw [hk_def, indicator_of_mem hz]
  have hconv : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∫ y in Ioc (0 : ℝ) 1, y ^ a * f y * k (x / y) =
      x ^ (a + 1) * mellinConv f g x := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      using (rpow_mul_mellinConv_eq_setIntegral f g a hx).symm
  refine Tendsto.congr' hconv ?_
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖y ^ a * f y‖ * C) ?_ ?_
    (hf.norm.mul_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hf.aestronglyMeasurable.mul ((hkm.comp_const_div_Ioi hx).mono_measure
      (Measure.restrict_mono_set _ Ioc_subset_Ioi_self))
  · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs (k _)]
    exact mul_le_mul_of_nonneg_left (hkC _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (hk0.comp ((TauCeti.tendsto_const_mul_nhdsGT_zero (inv_pos.2 hy.1)).congr
      (inv_mul_eq_div y))).const_mul _

end Convolution
end Factorization
end QFT
end EpsilonEridani
