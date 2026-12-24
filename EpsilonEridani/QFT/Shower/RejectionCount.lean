/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Shower.Veto
import EpsilonEridani.Mathematics.Topology.Algebra.InfiniteSum.TailSum

/-!
# The number of rejections of the veto algorithm

`EpsilonEridani.QFT.Shower.vetoLaw_apply` proves that the veto algorithm, run with true kernel `K`
under an overestimate `G ≥ K`, accepts a scale with the Sudakov emission law of `K`, whatever `G`
is. This file computes what `G` does change: the number of proposals the algorithm rejects before
it accepts one. As in `EpsilonEridani.QFT.Shower.Veto`, the algorithm is modelled by compositions
of Markov kernels on the scales: the value at `T` of the power
`thinnedKernel G (G - K) ^ n` is the law of the `n`-th rejected scale on the event that the first
`n` proposals from `T` are all rejected, and the mass of `vetoBranchKernel K G n T` is the
probability that exactly `n` proposals are rejected before the accepted one.

The rejected scales form a point pattern below `T`, and the first result is its intensity: summed
over `n ≥ 1`, the laws of the `n`-th rejected scale add up to `thinnedKernel K (G - K)`, the kernel
whose value at `T` has density `(G t - K t) * sudakov K t T` below `T`
(`sum_thinnedKernel_sub_pow_succ`). Its mass on a set of scales is the expected number of
rejected proposals in that set. The proof sums the densities of the composed rejected trials,
`(G t - K t) * vetoWeight (∫ G) (∫ G - ∫ K) n`, with the same series `sudakov_veto_eq` that gives
the main theorem of the veto algorithm. In words: a proposal at `t` is made at rate `G t`, rejected
with probability `1 - K t / G t`, and is reached only if no proposal has been accepted above it,
which has probability `sudakov K t T`.

When the integrated kernel diverges as the scale falls, so that the algorithm stops with
probability one (`isProbabilityMeasure_vetoLaw`), the probability of at least `n` rejections is
the mass of `thinnedKernel G (G - K) ^ n` at `T` (`sum_vetoBranchKernel_add_apply_univ`), and the
tail-sum formula `EpsilonEridani.tsum_nsmul_eq_tsum_tsum_add` turns the intensity into the
expected number of rejections:

  `∑ₙ n · ℙ(exactly n rejections) = ∫_{t ≤ T} (G t - K t) · sudakov K t T dt`

(`tsum_mul_vetoBranchKernel_apply_univ`). This is at most `∫_{t ≤ T} (G t - K t) dt`, the
integrated excess rate (`tsum_mul_vetoBranchKernel_apply_univ_le`), so it is finite when the
overestimate exceeds the kernel by an integrable amount; it depends on `G` only through the excess
`G - K`, linearly. Whenever it is finite, the probability that the first `n` proposals are all
rejected tends to zero, so the number of rejections is almost surely finite
(`tendsto_thinnedKernel_sub_pow_apply_univ`).

For the overestimate `G = c K` with `c ≥ 1` the expected number of rejections is exactly `c - 1`
(`tsum_mul_vetoBranchKernel_const_mul_apply_univ`), the veto-algorithm counterpart of the
expected `c` trials of acceptance–rejection under a bound `c` times the target; for a constant
kernel `K = r > 0` under `G = 2 r` it is `1` (`tsum_mul_vetoBranchKernel_const_two_mul_apply_univ`).

## Main results

* `EpsilonEridani.QFT.Shower.sum_thinnedKernel_sub_pow_succ`: the laws of the rejected scales add
  up to `thinnedKernel K (G - K)`.
* `EpsilonEridani.QFT.Shower.sum_vetoBranchKernel_add` and
  `EpsilonEridani.QFT.Shower.sum_vetoBranchKernel_add_apply_univ`: the branches with at least `n`
  rejections, and their total mass.
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_apply_univ`: **the expected number of
  rejections is `∫_{t ≤ T} (G t - K t) · sudakov K t T dt`.**
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_apply_univ_le` and
  `EpsilonEridani.QFT.Shower.tendsto_thinnedKernel_sub_pow_apply_univ`: its bound by the integrated
  excess rate, and the almost-sure finiteness of the number of rejections.
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_const_mul_apply_univ`: `c - 1` rejections
  on average under the overestimate `c K`.

## References

* T. Sjöstrand, *A model for initial state parton showers*, Phys. Lett. B 157 (1985) 321, for
  the veto algorithm.
* P. A. W. Lewis and G. S. Shedler, *Simulation of nonhomogeneous Poisson processes by thinning*,
  Naval Res. Logist. Quart. 26 (1979) 403, for sampling by thinning a dominating rate, whose
  rejected points have the excess rate `G - K`.
* S. Plätzer and M. Sjödahl, *The Sudakov veto algorithm reloaded*, Eur. Phys. J. Plus 127
  (2012) 26, for the proof of the veto algorithm by summing over the number of rejections.
-/

public section

open MeasureTheory Measure Set Filter ProbabilityTheory

open scoped ENNReal Topology

namespace EpsilonEridani

namespace QFT

namespace Shower

variable {K G h : ℝ → ℝ}

/-- **The branches with at least `n` rejections.** The sum over `m` of the branches with exactly
`m + n` rejections is the veto algorithm restarted from the `n`-th rejected scale: `n` rejected
trials followed by `vetoLaw K G`. -/
theorem sum_vetoBranchKernel_add (K G : ℝ → ℝ) (n : ℕ) :
    Kernel.sum (fun m => vetoBranchKernel K G (m + n)) =
      vetoLaw K G ∘ₖ (thinnedKernel G (fun t => G t - K t) ^ n) := by
  rw [vetoLaw_def, Kernel.comp_sum_left]
  congr 1
  funext m
  rw [vetoBranchKernel_def, vetoBranchKernel_def, Kernel.pow_add, Kernel.comp_assoc]

/-- The mass `thinnedKernel G h T` gives to a measurable set `s` is at most the integral of `h`
over the scales of `s` below `T`, for a non-negative rate `G`: the Sudakov factor `sudakov G t T`
is at most one. -/
theorem thinnedKernel_apply_le (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hG0 : ∀ t, 0 ≤ G t) (hh : Measurable h) (T : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    thinnedKernel G h T s ≤ ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (h t) := by
  rw [thinnedKernel_apply' hGi hh T hs]
  refine setLIntegral_mono' (hs.inter measurableSet_Iic) fun t ht =>
    ENNReal.ofReal_le_ofReal_iff'.2 ?_
  rcases le_total 0 (h t) with hh0 | hh0
  · exact Or.inl (mul_le_of_le_one_right hh0
      (sudakov_le_one (intervalIntegral.integral_nonneg ht.2 fun u _ => hG0 u)))
  · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg hh0 (sudakov_pos G t T).le)

section Continuous

variable (hK : Continuous K) (hG : Continuous G) (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t)

include hK hG hKG in
/-- **The intensity of the rejected scales.** Summed over `n`, the composites
`thinnedKernel G (G - K) ^ (n + 1)` of `n + 1` rejected trials add up to
`thinnedKernel K (G - K)`, whose value at `T` has density `(G t - K t) * sudakov K t T` below `T`.
Its mass on a set of scales is the expected number of rejected proposals the veto algorithm makes
there, from the hard scale `T`. -/
theorem sum_thinnedKernel_sub_pow_succ :
    Kernel.sum (fun n => thinnedKernel G (fun t => G t - K t) ^ (n + 1)) =
      thinnedKernel K (fun t => G t - K t) := by
  ext T : 1
  have hmeas : ∀ n, Measurable fun t => ENNReal.ofReal ((G t - K t) *
      vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n) := by
    intro n
    have hGc := OrderedSimplex.continuous_integral_lower hG T
    have hKc := OrderedSimplex.continuous_integral_lower hK T
    fun_prop
  rw [Kernel.sum_apply]
  simp_rw [thinnedKernel_sub_pow_succ_apply hK hG hKG T]
  rw [← withDensity_tsum hmeas,
    thinnedKernel_apply (fun a b => hK.intervalIntegrable a b) (hG.fun_sub hK).measurable]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
  have hd : 0 ≤ (∫ s in t..T, G s) - ∫ s in t..T, K s := by
    rw [← intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hK.intervalIntegrable _ _)]
    exact intervalIntegral.integral_nonneg ht fun s _ => sub_nonneg.2 (hKG s)
  rw [ENNReal.tsum_apply, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (sub_nonneg.2 (hKG t)) (vetoWeight_nonneg hd n))
      ((vetoWeight_summable _ _).mul_left _),
    tsum_mul_left, sudakov_veto_eq]

include hK hG hKG in
/-- **The number of rejections is almost surely finite** when its expectation, the mass of
`thinnedKernel K (G - K)` at `T`, is finite: the probability that the first `n` proposals from `T`
are all rejected tends to zero. By `thinnedKernel_apply_le` this holds when `G - K` is integrable
below `T`. -/
theorem tendsto_thinnedKernel_sub_pow_apply_univ {T : ℝ}
    (hfin : thinnedKernel K (fun t => G t - K t) T univ ≠ ∞) :
    Tendsto (fun n => (thinnedKernel G (fun t => G t - K t) ^ n) T univ) atTop (𝓝 0) := by
  rw [← sum_thinnedKernel_sub_pow_succ hK hG hKG, Kernel.sum_apply,
    Measure.sum_apply _ MeasurableSet.univ] at hfin
  exact (tendsto_add_atTop_iff_nat 1).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)

include hK hG hK0 hKG in
/-- **The probability of at least `n` rejections.** When the integrated kernel diverges as the
scale falls, the branches with at least `n` rejections have total mass the mass of
`thinnedKernel G (G - K) ^ n` at `T`, the probability that the first `n` proposals are all
rejected: from the `n`-th rejected scale the algorithm stops with probability one. -/
theorem sum_vetoBranchKernel_add_apply_univ {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (n : ℕ) :
    Kernel.sum (fun m => vetoBranchKernel K G (m + n)) T univ =
      (thinnedKernel G (fun t => G t - K t) ^ n) T univ := by
  have hprob : ∀ u, vetoLaw K G u univ = 1 := fun u => by
    have hdiv' : Tendsto (fun t => ∫ s in t..u, K s) atBot atTop := by
      refine (tendsto_atTop_add_const_right _ (-∫ s in u..T, K s) hdiv).congr fun t => ?_
      rw [← intervalIntegral.integral_add_adjacent_intervals (hK.intervalIntegrable t u)
        (hK.intervalIntegrable u T)]
      ring
    have := isProbabilityMeasure_vetoLaw hK hG hK0 hKG hdiv'
    exact measure_univ
  rw [sum_vetoBranchKernel_add, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  simp [hprob]

include hK hG hK0 hKG in
/-- **The expected number of rejections of the veto algorithm.** When the integrated kernel
diverges as the scale falls, the expected number of proposals rejected before the accepted one,
`∑ₙ n · ℙ(exactly n rejections)`, is the mass of `thinnedKernel K (G - K)` at `T`, that is
`∫_{t ≤ T} (G t - K t) · sudakov K t T dt`. It depends on the overestimate only through the
excess `G - K`. -/
theorem tsum_mul_vetoBranchKernel_apply_univ {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel K G n T univ =
      thinnedKernel K (fun t => G t - K t) T univ := by
  simp_rw [← nsmul_eq_mul]
  rw [tsum_nsmul_eq_tsum_tsum_add, ← sum_thinnedKernel_sub_pow_succ hK hG hKG, Kernel.sum_apply,
    Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun k => ?_
  rw [← sum_vetoBranchKernel_add_apply_univ hK hG hK0 hKG hdiv (k + 1), Kernel.sum_apply,
    Measure.sum_apply _ MeasurableSet.univ]

include hK hG hK0 hKG in
/-- The expected number of rejections of the veto algorithm is at most the integrated excess rate
`∫_{t ≤ T} (G t - K t) dt`. -/
theorem tsum_mul_vetoBranchKernel_apply_univ_le {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel K G n T univ ≤
      ∫⁻ t in Iic T, ENNReal.ofReal (G t - K t) := by
  rw [tsum_mul_vetoBranchKernel_apply_univ hK hG hK0 hKG hdiv, ← univ_inter (Iic T)]
  exact thinnedKernel_apply_le (fun a b => hK.intervalIntegrable a b) hK0
    (hG.fun_sub hK).measurable T MeasurableSet.univ

end Continuous

/-- Thinning the Sudakov emission law of `K` by the excess `c K - K` of the overestimate `c K`
scales it by `c - 1`. -/
theorem thinnedKernel_const_mul_sub (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t) (c T : ℝ) :
    thinnedKernel K (fun t => c * K t - K t) T = ENNReal.ofReal (c - 1) • emissionLaw K T := by
  have hS : Measurable fun t => sudakov K t T := (continuous_sudakov hK T).measurable
  rw [thinnedKernel_apply (fun a b => hK.intervalIntegrable a b) (by fun_prop), emissionLaw_def,
    ← withDensity_smul _ (by fun_prop)]
  congr 1
  funext t
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul' (mul_sudakov_nonneg (hK0 t) T)]
  congr 1
  ring

/-- **`c - 1` rejections on average.** Under the overestimate `G = c K` with `c ≥ 1`, of a
continuous non-negative kernel whose integral diverges as the scale falls, the veto algorithm
rejects on average `c - 1` proposals before it accepts one, whatever the kernel. -/
theorem tsum_mul_vetoBranchKernel_const_mul_apply_univ (hK : Continuous K) (hK0 : ∀ t, 0 ≤ K t)
    {c T : ℝ} (hc : 1 ≤ c) (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel K (fun t => c * K t) n T univ =
      ENNReal.ofReal (c - 1) := by
  have := isProbabilityMeasure_emissionLaw (fun t _ => hK0 t)
    (fun _ ht => hasDerivAt_sudakov_of_continuousOn hK.continuousOn ht)
    (continuousOn_sudakov_of_continuousOn hK.continuousOn T self_mem_Iic) hdiv
  rw [tsum_mul_vetoBranchKernel_apply_univ hK (by fun_prop) hK0
      (fun t => le_mul_of_one_le_left (hK0 t) hc) hdiv,
    thinnedKernel_const_mul_sub hK hK0, smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- For a constant kernel `K = r > 0` under the overestimate `G = 2 r`, the veto algorithm rejects
on average one proposal before it accepts one. -/
theorem tsum_mul_vetoBranchKernel_const_two_mul_apply_univ {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel (fun _ => r) (fun _ => 2 * r) n T univ = 1 := by
  have hdiv : Tendsto (fun t => ∫ _ in t..T, r) atBot atTop := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    exact (tendsto_atTop_add_const_left _ T tendsto_neg_atBot_atTop).atTop_mul_const hr
      |>.congr fun t => by ring
  rw [tsum_mul_vetoBranchKernel_const_mul_apply_univ continuous_const (fun _ => hr.le)
    one_le_two hdiv]
  norm_num

end Shower

end QFT

end EpsilonEridani
