/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Shower.Veto
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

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
`(G t - K t) * vetoWeight (∫ G) (∫ G - ∫ K) n`, with `sum_withDensity_vetoWeight`, the
summation of the series `sudakov_veto_eq` that also gives the main theorem of the veto algorithm.
In words: a proposal at `t` is made at rate `G t`, rejected with probability `1 - K t / G t`, and
is reached only if no proposal has been accepted above it, which has probability
`sudakov K t T`.

Since `vetoLaw K G` has total mass at most one at every scale (`vetoLaw_apply_univ_le_one`), the
branches with at least `n` rejections have total mass at most that of
`thinnedKernel G (G - K) ^ n` at `T`, the probability that the first `n` proposals are all
rejected (`sum_vetoBranchKernel_add_apply_univ_le`). When the integrated kernel diverges as the
scale falls, so that `vetoLaw K G` is a probability kernel (`isProbabilityMeasure_vetoLaw`), the
two are equal (`sum_vetoBranchKernel_add_apply_univ`). The tail-sum formula
`∑ₙ n · ℙ(N = n) = ∑ₖ ℙ(N > k)` (`tsum_mul_vetoBranchKernel_apply_univ_eq_tsum_sum`, from TauCeti's
summation by parts `ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul`) then turns the intensity
into the expected number of rejections:

  `∑ₙ n · ℙ(exactly n rejections) = ∫_{t ≤ T} (G t - K t) · sudakov K t T dt`

(`tsum_mul_vetoBranchKernel_apply_univ`). Without the divergence `vetoLaw K G` may have a defect,
and the left side, then the expected number of rejections on the event that the algorithm accepts,
is at most the right (`tsum_mul_vetoBranchKernel_apply_univ_le_thinnedKernel`). In either case it
is at most `∫_{t ≤ T} (G t - K t) dt`, the integrated excess rate
(`tsum_mul_vetoBranchKernel_apply_univ_le`), so it is finite when the overestimate exceeds the
kernel by an integrable amount; it depends on `G` only through the excess `G - K`, linearly.
Whenever the mass of `thinnedKernel K (G - K)` at `T` is finite, the probability, in the
kernel-composition model, that the first `n` proposals are all rejected tends to zero
(`tendsto_thinnedKernel_sub_pow_apply_univ`). That the number of rejections of the algorithm,
realised as a process on a trajectory space, is almost surely finite is not proved here.

For the overestimate `G = c K` with `c ≥ 1`, when the integrated kernel diverges as the scale
falls, the expected number of rejections is exactly `c - 1`
(`tsum_mul_vetoBranchKernel_const_mul_apply_univ`), the veto-algorithm counterpart of the
expected `c` trials of acceptance–rejection under a bound `c` times the target; for a constant
kernel `K = r > 0` under `G = 2 r` it is `1` (`tsum_mul_vetoBranchKernel_const_two_mul_apply_univ`).

## Main results

* `EpsilonEridani.QFT.Shower.sum_thinnedKernel_sub_pow_succ`: the laws of the rejected scales add
  up to `thinnedKernel K (G - K)`.
* `EpsilonEridani.QFT.Shower.sum_vetoBranchKernel_add`,
  `EpsilonEridani.QFT.Shower.sum_vetoBranchKernel_add_apply_univ_le` and
  `EpsilonEridani.QFT.Shower.sum_vetoBranchKernel_add_apply_univ`: the branches with at least `n`
  rejections, and their total mass.
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_apply_univ_eq_tsum_sum`: the expected
  number of rejections as a sum of tail probabilities.
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_apply_univ`: **the expected number of
  rejections is `∫_{t ≤ T} (G t - K t) · sudakov K t T dt`** when the integrated kernel diverges.
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_apply_univ_le_thinnedKernel` and
  `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_apply_univ_le`: without the divergence,
  the expected number of rejections on the event of acceptance is at most the mass of
  `thinnedKernel K (G - K)` and the integrated excess rate.
* `EpsilonEridani.QFT.Shower.tendsto_thinnedKernel_sub_pow_apply_univ`: in the kernel-composition
  model, the probability that the first `n` proposals are all rejected tends to zero.
* `EpsilonEridani.QFT.Shower.tsum_mul_vetoBranchKernel_const_mul_apply_univ`: `c - 1` rejections
  on average under the overestimate `c K`, when the integrated kernel diverges.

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

/-- **The expected number of rejections as a sum of tail probabilities.** The sum
`∑ₙ n · ℙ(exactly n rejections)` is the sum over `k` of the masses of the branches with more than
`k` rejections: the tail-sum formula `∑ₙ n · ℙ(N = n) = ∑ₖ ℙ(N > k)`, the case `u = 1` of
`ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul`. -/
theorem tsum_mul_vetoBranchKernel_apply_univ_eq_tsum_sum (K G : ℝ → ℝ) (T : ℝ) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel K G n T univ =
      ∑' k : ℕ, Kernel.sum (fun m => vetoBranchKernel K G (m + (k + 1))) T univ := by
  have h := ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul (fun _ => 1)
    fun m => vetoBranchKernel K G (m + 1) T univ
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at h
  simp_rw [Kernel.sum_apply, Measure.sum_apply _ MeasurableSet.univ]
  rw [tsum_eq_zero_add' CompleteLattice.summable, Nat.cast_zero, zero_mul, zero_add]
  push_cast
  rw [← h]
  refine tsum_congr fun k => tsum_congr fun m => ?_
  rw [show m + (k + 1) = k + m + 1 by omega]

section Continuous

variable (hK : Continuous K) (hG : Continuous G) (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t)

include hK hG hKG in
/-- **The intensity of the rejected scales.** Summed over `n`, the composites
`thinnedKernel G (G - K) ^ (n + 1)` of `n + 1` rejected trials add up to
`thinnedKernel K (G - K)`, whose value at `T` has density `(G t - K t) * sudakov K t T` below `T`.
Its mass on a set of scales is, in the kernel-composition model, the expected number of rejected
proposals the veto algorithm makes there, from the hard scale `T`. -/
theorem sum_thinnedKernel_sub_pow_succ :
    Kernel.sum (fun n => thinnedKernel G (fun t => G t - K t) ^ (n + 1)) =
      thinnedKernel K (fun t => G t - K t) := by
  ext T : 1
  rw [Kernel.sum_apply]
  simp_rw [thinnedKernel_sub_pow_succ_apply hK hG hKG T]
  exact sum_withDensity_vetoWeight hK hG hKG (hG.fun_sub hK).measurable T
    fun t _ => sub_nonneg.2 (hKG t)

include hK hG hKG in
/-- The mass of `thinnedKernel K (G - K)` at `T` is the sum over `n` of the probabilities that the
first `n + 1` proposals from `T` are all rejected. -/
theorem thinnedKernel_sub_apply_univ_eq_tsum (T : ℝ) :
    thinnedKernel K (fun t => G t - K t) T univ =
      ∑' n : ℕ, (thinnedKernel G (fun t => G t - K t) ^ (n + 1)) T univ := by
  rw [← sum_thinnedKernel_sub_pow_succ hK hG hKG, Kernel.sum_apply,
    Measure.sum_apply _ MeasurableSet.univ]

include hK hG hKG in
/-- **The first `n` proposals are all rejected with vanishing probability**, in the
kernel-composition model, when the mass of `thinnedKernel K (G - K)` at `T`, the intensity mass of
the rejected scales, is finite: the probability that the first `n` proposals from `T` are all
rejected tends to zero. By `thinnedKernel_apply_le`
this holds when `G - K` is integrable below `T`. That the number of rejections of the algorithm,
realised as a process on a trajectory space, is almost surely finite is not proved here. -/
theorem tendsto_thinnedKernel_sub_pow_apply_univ {T : ℝ}
    (hfin : thinnedKernel K (fun t => G t - K t) T univ ≠ ∞) :
    Tendsto (fun n => (thinnedKernel G (fun t => G t - K t) ^ n) T univ) atTop (𝓝 0) := by
  rw [thinnedKernel_sub_apply_univ_eq_tsum hK hG hKG] at hfin
  exact (tendsto_add_atTop_iff_nat 1).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)

include hK hG hK0 hKG in
/-- The branches with at least `n` rejections have total mass at most that of
`thinnedKernel G (G - K) ^ n` at `T`, the probability that the first `n` proposals are all
rejected: `vetoLaw K G` has total mass at most one at every scale. -/
theorem sum_vetoBranchKernel_add_apply_univ_le (T : ℝ) (n : ℕ) :
    Kernel.sum (fun m => vetoBranchKernel K G (m + n)) T univ ≤
      (thinnedKernel G (fun t => G t - K t) ^ n) T univ := by
  rw [sum_vetoBranchKernel_add, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  calc ∫⁻ u, vetoLaw K G u univ ∂(thinnedKernel G (fun t => G t - K t) ^ n) T
      ≤ ∫⁻ _, 1 ∂(thinnedKernel G (fun t => G t - K t) ^ n) T :=
        lintegral_mono fun u => vetoLaw_apply_univ_le_one hK hG hK0 hKG u
    _ = _ := lintegral_one

include hK hG hK0 hKG in
/-- **The probability of at least `n` rejections.** When the integrated kernel diverges as the
scale falls, the branches with at least `n` rejections have total mass the mass of
`thinnedKernel G (G - K) ^ n` at `T`, the probability that the first `n` proposals are all
rejected: `vetoLaw K G` has total mass one at every scale. -/
theorem sum_vetoBranchKernel_add_apply_univ {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) (n : ℕ) :
    Kernel.sum (fun m => vetoBranchKernel K G (m + n)) T univ =
      (thinnedKernel G (fun t => G t - K t) ^ n) T univ := by
  have hprob : ∀ u, vetoLaw K G u univ = 1 := fun u => by
    have := isProbabilityMeasure_vetoLaw hK hG hK0 hKG
      (tendsto_integral_atBot_atTop_of_tendsto (hK.intervalIntegrable u T) hdiv)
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
  rw [tsum_mul_vetoBranchKernel_apply_univ_eq_tsum_sum,
    thinnedKernel_sub_apply_univ_eq_tsum hK hG hKG]
  exact tsum_congr fun k => sum_vetoBranchKernel_add_apply_univ hK hG hK0 hKG hdiv (k + 1)

include hK hG hK0 hKG in
/-- The expected number of rejections on the event that the veto algorithm accepts,
`∑ₙ n · ℙ(exactly n rejections, then acceptance)`, is at most the mass of
`thinnedKernel K (G - K)` at `T`, whether or not the integrated kernel diverges as the scale falls;
with the divergence `vetoLaw K G` has no defect, and the two are equal
(`tsum_mul_vetoBranchKernel_apply_univ`). -/
theorem tsum_mul_vetoBranchKernel_apply_univ_le_thinnedKernel (T : ℝ) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel K G n T univ ≤
      thinnedKernel K (fun t => G t - K t) T univ := by
  rw [tsum_mul_vetoBranchKernel_apply_univ_eq_tsum_sum,
    thinnedKernel_sub_apply_univ_eq_tsum hK hG hKG]
  exact tsum_le_tsum fun k => sum_vetoBranchKernel_add_apply_univ_le hK hG hK0 hKG T (k + 1)

include hK hG hK0 hKG in
/-- The expected number of rejections on the event that the veto algorithm accepts,
`∑ₙ n · ℙ(exactly n rejections, then acceptance)`, is at most the integrated excess rate
`∫_{t ≤ T} (G t - K t) dt`, whether or not the integrated kernel diverges as the scale falls. -/
theorem tsum_mul_vetoBranchKernel_apply_univ_le (T : ℝ) :
    ∑' n : ℕ, (n : ℝ≥0∞) * vetoBranchKernel K G n T univ ≤
      ∫⁻ t in Iic T, ENNReal.ofReal (G t - K t) := by
  refine (tsum_mul_vetoBranchKernel_apply_univ_le_thinnedKernel hK hG hK0 hKG T).trans ?_
  rw [← univ_inter (Iic T)]
  exact thinnedKernel_apply_le (fun a b => hK.intervalIntegrable a b) (hG.fun_sub hK).measurable T
    (fun t _ => hK0 t) MeasurableSet.univ

end Continuous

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
    thinnedKernel_const_mul_sub hK.measurable (fun a b => hK.intervalIntegrable a b) c T
      fun t _ => hK0 t, smul_apply, measure_univ, smul_eq_mul, mul_one]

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
