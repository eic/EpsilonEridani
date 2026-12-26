/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import EpsilonEridani.Mathematics.Calculus.Primitive
public import EpsilonEridani.Mathematics.OrderedSimplexIntegral
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sudakov form factors and the veto algorithm

The no-emission probability of a parton shower, and the theorem that makes the veto
algorithm legitimate.

## The problem the veto algorithm solves

A shower emits at ordered scale `t` with density `K t * Δ_K t`, where

  `Δ_K t = exp (-∫_t^T K)`

is the **Sudakov form factor** — the probability of no emission between `t` and the
starting scale `T`.  Sampling that density directly means inverting `Δ_K`, which for a
realistic splitting kernel has no closed form.

The veto algorithm avoids the inversion.  Pick an overestimate `G ≥ K` whose Sudakov *can*
be inverted, propose a scale from the `G`-density, and accept it with probability
`K t / G t`.  On rejection, **continue downward from the rejected scale** rather than
starting over.  The standard claim is that this reproduces the `K`-density *exactly*, not
approximately — the overestimate introduces no bias, and `G` may be as crude as one likes
at the cost only of efficiency.

Standard references assert this and verify it by the calculation below; it is the kind of
claim a formalization is well suited to pin down.

## What is proved here, and what is not

Summing over the number of rejections, the density of accepting at `t` after exactly `n`
rejections is

  `K t * exp (-∫_t^T G) * (1/n!) * (∫_t^T (G - K))^n`,

and the algorithm's total density is the sum over `n`.  **`vetoSeries_eq_exp_neg` proves
that this sum is exactly `exp (-∫_t^T K)`** — the veto chain reproduces the Sudakov factor
it is meant to, with no hypotheses beyond `a` and `b` being real numbers.  That identity is
the whole content of the claim, and `sudakov_veto_eq` and `vetoDensity_eq` state it in the
shower's own vocabulary.

**The ordered-integral step.** The per-term
formula above comes from an *ordered* `n`-fold integral,

  `∫_{T > t₁ > ... > tₙ > t} ∏ᵢ (G - K) tᵢ dt₁ ... dtₙ = (1/n!) (∫_t^T (G - K))^n`,

and that identity is now `EpsilonEridani.OrderedSimplex.orderedProdIntegral_eq`, proved for
continuous integrands in `EpsilonEridani/Mathematics/OrderedSimplexIntegral.lean` — by induction on
`n` with the fundamental theorem of calculus, not by the symmetrization argument the formula
is usually justified with.  `vetoWeight_eq_ordered` below assembles it into the per-term
weight and `sudakov_veto_ordered` sums the assembled terms to the true Sudakov factor, so
the chain from the ordered rejection integrals to `Δ_K` is machine-checked end to end.

`orderedProdIntegral` is the *iterated* interval integral, smallest variable outermost; its
identification with the Lebesgue integral of the product over the region displayed above,
`T > t₁ > ⋯ > tₙ > t` with the largest coordinate first, is
`EpsilonEridani.OrderedSimplex.setIntegral_descendingRegion_eq_orderedProdIntegral` (and, with
the coordinates listed smallest first,
`EpsilonEridani.OrderedSimplex.setIntegral_orderedRegion_eq_orderedProdIntegral`), proved in
`OrderedSimplexIntegral.lean` by Fubini for `t ≤ T`, the physically relevant case; for `T < t`
the region is empty when `n ≥ 1`, while the iterated integral is signed.

Everything in this file is an identity between real numbers: there is no probability space here.
`EpsilonEridani.QFT.Shower.EmissionProcess` supplies one: for the Poisson process of emissions with
intensity `K`, `EpsilonEridani.QFT.Shower.measure_apply_Ioc_eq_zero_eq_sudakov` proves that the
Sudakov factor is the probability of no emission between the two scales.
`EpsilonEridani.QFT.Shower.Veto` models the veto algorithm, for continuous kernels, as a
composition of Markov kernels on the scales, one composite for each number of rejections, and
`EpsilonEridani.QFT.Shower.vetoLaw_apply` identifies the sum of those composites with the Sudakov
emission law of the true kernel.  The multiplicativity `sudakov_mul_sudakov` of the Sudakov factor
over adjacent scale intervals is what lets the rejected trials compose there.
In `QFT/Shower/FirstAcceptance.lean`,
`EpsilonEridani.QFT.Shower.map_restrict_vetoTrajectory_stoppedValue_eq_vetoLaw` identifies that sum
with the law of the scale at first acceptance on trajectories with finite acceptance time.
`EpsilonEridani.QFT.Shower.hasLaw_stoppedValue_vetoAcceptanceTime` gives the Sudakov law
on the full trajectory measure for continuous rates `0 ≤ K ≤ G` with divergent integrated
true intensity. The identification with the Sudakov law for merely measurable rates remains open.

Everything here is real-valued.  The executable shower is a `Float` transcription and is
not connected to these theorems by any proof; see the generator plan for why that bridge is
deliberately not attempted.
-/

@[expose] public section

namespace EpsilonEridani
namespace QFT
namespace Shower

open scoped Nat

/-- `Real.exp` as its defining series, in the form the veto sum needs.

`Mathlib` states this for a general normed algebra (`NormedSpace.exp_eq_tsum_div`) and
separately identifies `Real.exp` with it (`Real.exp_eq_exp_ℝ`); this is the composition,
specialized to the reals. -/
lemma real_exp_eq_tsum (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / n ! := by
  rw [Real.exp_eq_exp_ℝ]
  exact congrFun NormedSpace.exp_eq_tsum_div x

/-- The weight of the veto chain that rejects exactly `n` proposals, as a function of the
integrated overestimate `b` and the integrated excess `d`.

The `n!` is the symmetry factor of the ordered rejection scales; `vetoWeight_eq_ordered` below
derives this weight from `EpsilonEridani.OrderedSimplex.orderedProdIntegral_eq`, the ordered
integral identity stated in the module docstring. -/
noncomputable def vetoWeight (b d : ℝ) (n : ℕ) : ℝ := d ^ n / n ! * Real.exp (-b)

/-- **The veto identity.** Summing the veto chain over every number of rejections gives
exactly the no-emission factor of the *true* kernel, not of the overestimate.

This is why an overestimated splitting kernel introduces no bias: the `exp (-b)` carried by
the overestimate and the `exp (b - a)` resummed out of the rejections cancel identically to
`exp (-a)`.  Here `a` is the integrated true kernel and `b` the integrated overestimate.
The statement needs no inequality between them. -/
theorem vetoSeries_eq_exp_neg (a b : ℝ) :
    ∑' n : ℕ, vetoWeight b (b - a) n = Real.exp (-a) := by
  unfold vetoWeight
  rw [tsum_mul_right, ← real_exp_eq_tsum, ← Real.exp_add]
  ring_nf

/-- The Sudakov form factor of kernel `K` between `t` and `T`: the probability of no
emission in that range. -/
noncomputable def sudakov (K : ℝ → ℝ) (t T : ℝ) : ℝ :=
  Real.exp (-(∫ s in t..T, K s))

/-- The Sudakov form factor is strictly positive, for any kernel whatsoever.

A no-emission probability never vanishes, which is why a shower terminates rather than
emitting forever. -/
lemma sudakov_pos (K : ℝ → ℝ) (t T : ℝ) : 0 < sudakov K t T :=
  Real.exp_pos _

/-- At the starting scale nothing can have been emitted yet. -/
@[simp]
lemma sudakov_self (K : ℝ → ℝ) (T : ℝ) : sudakov K T T = 1 := by
  simp [sudakov]

/-- A non-negative integrated kernel gives a Sudakov factor that is a probability.

Stated in terms of the integral rather than of `K` pointwise, so that no integrability
hypothesis is needed: whatever the integral evaluates to, if it is non-negative the factor
is at most one. -/
lemma sudakov_le_one {K : ℝ → ℝ} {t T : ℝ} (h : 0 ≤ ∫ s in t..T, K s) :
    sudakov K t T ≤ 1 := by
  rw [sudakov, Real.exp_le_one_iff]
  linarith

/-- The Sudakov form factor tends to `0` as the lower scale falls, when the integrated kernel
diverges there. -/
lemma tendsto_sudakov_atBot {K : ℝ → ℝ} {T : ℝ}
    (hdiv : Filter.Tendsto (fun t => ∫ s in t..T, K s) Filter.atBot Filter.atTop) :
    Filter.Tendsto (fun t => sudakov K t T) Filter.atBot (nhds 0) := by
  simpa [sudakov, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)

/-- The Sudakov form factor of a constant kernel of rate `r`, in closed form. -/
@[simp]
lemma sudakov_const (r t T : ℝ) : sudakov (fun _ => r) t T = Real.exp (-((T - t) * r)) := by
  rw [sudakov, intervalIntegral.integral_const, smul_eq_mul]

/-- The Sudakov form factor is jointly continuous in its two scales, for a kernel that is
integrable on every bounded interval. -/
lemma continuous_uncurry_sudakov {K : ℝ → ℝ}
    (hK : ∀ a b, IntervalIntegrable K MeasureTheory.volume a b) :
    Continuous (Function.uncurry (sudakov K)) := by
  have hprim := intervalIntegral.continuous_primitive hK 0
  have heq : Function.uncurry (sudakov K) = fun p : ℝ × ℝ =>
      Real.exp (-((∫ s in (0 : ℝ)..p.2, K s) - ∫ s in (0 : ℝ)..p.1, K s)) := by
    funext p
    rw [Function.uncurry_apply_pair, sudakov,
      intervalIntegral.integral_interval_sub_left (hK _ _) (hK _ _)]
  rw [heq]
  exact ((hprim.comp continuous_snd).sub (hprim.comp continuous_fst)).neg.rexp

/-- The Sudakov form factor is continuous in the lower scale, for a kernel that is integrable on
every bounded interval. -/
lemma continuous_sudakov_of_intervalIntegrable {K : ℝ → ℝ}
    (hK : ∀ a b, IntervalIntegrable K MeasureTheory.volume a b) (T : ℝ) :
    Continuous fun t => sudakov K t T :=
  (continuous_uncurry_sudakov hK).comp (continuous_id.prodMk continuous_const)

/-- The Sudakov form factor is continuous in the lower scale, for a continuous kernel. This is the
`fun_prop` form of `continuous_sudakov_of_intervalIntegrable`. -/
@[fun_prop]
lemma continuous_sudakov {K : ℝ → ℝ} (hK : Continuous K) (T : ℝ) :
    Continuous fun t => sudakov K t T :=
  continuous_sudakov_of_intervalIntegrable (fun _ _ => hK.intervalIntegrable _ _) T

/-- **The Sudakov form factors of adjacent scale intervals multiply**: the factor from `t` to `T`
is the factor from `t` to `u` times the factor from `u` to `T`, for a kernel integrable on both
intervals. -/
lemma sudakov_mul_sudakov {K : ℝ → ℝ} {t u T : ℝ}
    (htu : IntervalIntegrable K MeasureTheory.volume t u)
    (huT : IntervalIntegrable K MeasureTheory.volume u T) :
    sudakov K t u * sudakov K u T = sudakov K t T := by
  rw [sudakov, sudakov, sudakov, ← Real.exp_add,
    ← intervalIntegral.integral_add_adjacent_intervals htu huT, neg_add]

/-- **The Sudakov form factor of a sum of kernels is the product of their Sudakov factors**, for
kernels integrable between the two scales: the probability of no emission in any of several
channels is the product of the no-emission probabilities of the channels. -/
lemma sudakov_sum {ι : Type*} {s : Finset ι} {K : ι → ℝ → ℝ} {t T : ℝ}
    (hK : ∀ j ∈ s, IntervalIntegrable (K j) MeasureTheory.volume t T) :
    sudakov (∑ j ∈ s, K j) t T = ∏ j ∈ s, sudakov (K j) t T := by
  simp only [sudakov, Finset.sum_apply, intervalIntegral.integral_finsetSum hK, ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-- The Sudakov form factor is continuous in the lower scale on the scales below `T`, for a
kernel that is integrable between each of those scales and `T`. The kernel above `T` does not
enter. -/
lemma continuousOn_sudakov {K : ℝ → ℝ} {T : ℝ}
    (hK : ∀ t ≤ T, IntervalIntegrable K MeasureTheory.volume t T) :
    ContinuousOn (fun t => sudakov K t T) (Set.Iic T) := by
  intro t ht
  have hle : t - 1 ≤ T := by linarith [Set.mem_Iic.1 ht]
  have hint : MeasureTheory.IntegrableOn K (Set.uIcc (t - 1) T) := by
    rw [Set.uIcc_of_le hle]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 (hK (t - 1) hle)
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [Set.uIcc_of_le hle] at hprim
  have hmem : Set.Icc (t - 1) T ∈ nhdsWithin t (Set.Iic T) := by
    rw [← Set.Ici_inter_Iic, Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Ici_mem_nhds (by linarith))
  unfold sudakov
  exact ((hprim t ⟨by linarith, ht⟩).mono_of_mem_nhdsWithin hmem).neg.rexp

/-- The Sudakov form factor is continuous in the lower scale on the scales below `T`, for a
kernel continuous there. The kernel above `T` does not enter. -/
lemma continuousOn_sudakov_of_continuousOn {K : ℝ → ℝ} {T : ℝ}
    (hK : ContinuousOn K (Set.Iic T)) :
    ContinuousOn (fun t => sudakov K t T) (Set.Iic T) :=
  continuousOn_sudakov fun _ ht => hK.intervalIntegrable_of_Iic ht

/-- **The derivative of the Sudakov form factor in its lower limit** is `K t` times the factor
itself, at a point `t` where the kernel is continuous, for a kernel that is integrable between
`t` and `T` and strongly measurable near `t`.

This makes the Sudakov factor the primitive of `K t * sudakov K t T`; see
`EpsilonEridani.QFT.Shower.integral_Iic_mul_sudakov` and
`EpsilonEridani.QFT.Shower.emissionLaw_Iic` for its use as one. -/
lemma hasDerivAt_sudakov {K : ℝ → ℝ} {t T : ℝ}
    (hint : IntervalIntegrable K MeasureTheory.volume t T)
    (hmeas : StronglyMeasurableAtFilter K (nhds t)) (hcont : ContinuousAt K t) :
    HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t := by
  have hprim : HasDerivAt (fun s => ∫ r in s..T, K r) (-K t) t :=
    intervalIntegral.integral_hasDerivAt_left hint hmeas hcont
  have h := hprim.neg.exp
  simp only [Pi.neg_apply, neg_neg] at h
  unfold sudakov
  rwa [mul_comm]

/-- The derivative of the Sudakov form factor in its lower limit, at a scale `t` below `T`, for
a kernel continuous on the scales up to `T`. The kernel above `T` does not enter. -/
lemma hasDerivAt_sudakov_of_continuousOn {K : ℝ → ℝ} {t T : ℝ}
    (hK : ContinuousOn K (Set.Iic T)) (ht : t < T) :
    HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t :=
  hasDerivAt_sudakov (hK.intervalIntegrable_of_Iic ht.le)
    ((hK.mono Set.Iio_subset_Iic_self).stronglyMeasurableAtFilter isOpen_Iio t ht)
    (hK.continuousAt (Iic_mem_nhds ht))

/-- The Sudakov form factor of a kernel `K` non-negative with primitive `Γ` on `(t, T)`, `Γ`
continuous on `[t, T]`, is `exp (Γ t - Γ T)`. -/
lemma sudakov_eq_of_hasDerivAt {K Γ : ℝ → ℝ} {t T : ℝ} (hK0 : ∀ s ∈ Set.Ioo t T, 0 ≤ K s)
    (hΓc : ContinuousOn Γ (Set.Icc t T)) (hΓ : ∀ s ∈ Set.Ioo t T, HasDerivAt Γ (K s) s)
    (ht : t ≤ T) : sudakov K t T = Real.exp (Γ t - Γ T) := by
  rw [sudakov, integral_eq_sub_of_hasDerivAt_of_nonneg ht hΓc hΓ hK0, neg_sub]

/-- The Sudakov form factor of a kernel `K` non-negative with primitive `Γ` on the scales below
`T`, `Γ` continuous from the left at `T`, is `exp (Γ t - Γ T)` at every scale `t ≤ T`. -/
lemma eqOn_sudakov_of_hasDerivAt {K Γ : ℝ → ℝ} {T : ℝ} (hK0 : ∀ s < T, 0 ≤ K s)
    (hΓc : ContinuousWithinAt Γ (Set.Iic T) T) (hΓ : ∀ s < T, HasDerivAt Γ (K s) s) :
    Set.EqOn (fun t => sudakov K t T) (fun t => Real.exp (Γ t - Γ T)) (Set.Iic T) := by
  have hc := continuousOn_Iic_of_continuousWithinAt hΓc fun s hs => (hΓ s hs).continuousAt
  exact fun t ht => sudakov_eq_of_hasDerivAt (fun r hr => hK0 r hr.2)
    (hc.mono Set.Icc_subset_Iic_self) (fun r hr => hΓ r hr.2) ht

/-- The derivative of the Sudakov form factor in its lower limit, at a scale `t` below `T`, for
a kernel non-negative with a primitive `Γ` on the scales below `T`, `Γ` continuous from the left
at `T`. No continuity of the kernel is assumed, and the kernel at and above `T` does not enter. -/
lemma hasDerivAt_sudakov_of_hasDerivAt {K Γ : ℝ → ℝ} {t T : ℝ} (hK0 : ∀ s < T, 0 ≤ K s)
    (hΓc : ContinuousWithinAt Γ (Set.Iic T) T) (hΓ : ∀ s < T, HasDerivAt Γ (K s) s)
    (ht : t < T) :
    HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t := by
  have heq : (fun s => sudakov K s T) =ᶠ[nhds t] fun s => Real.exp (Γ s - Γ T) :=
    (eqOn_sudakov_of_hasDerivAt hK0 hΓc hΓ).eventuallyEq_of_mem (Iic_mem_nhds ht)
  rw [heq.eq_of_nhds, mul_comm]
  exact ((hΓ t ht).sub_const (Γ T)).exp.congr_of_eventuallyEq heq

/-- The Sudakov form factor is continuous in the lower scale on the scales below `T`, for a
kernel non-negative with a primitive `Γ` below `T`, `Γ` continuous from the left at `T`. The
kernel at and above `T` does not enter. -/
lemma continuousOn_sudakov_of_hasDerivAt {K Γ : ℝ → ℝ} {T : ℝ} (hK0 : ∀ s < T, 0 ≤ K s)
    (hΓc : ContinuousWithinAt Γ (Set.Iic T) T) (hΓ : ∀ s < T, HasDerivAt Γ (K s) s) :
    ContinuousOn (fun t => sudakov K t T) (Set.Iic T) := by
  have hc := continuousOn_Iic_of_continuousWithinAt hΓc fun s hs => (hΓ s hs).continuousAt
  exact (hc.sub continuousOn_const).rexp.congr (eqOn_sudakov_of_hasDerivAt hK0 hΓc hΓ)

/-- The veto identity in the shower's own vocabulary: the veto chain built from the
overestimate `G` sums to the Sudakov factor of the true kernel `K`. -/
theorem sudakov_veto_eq (K G : ℝ → ℝ) (t T : ℝ) :
    ∑' n : ℕ, vetoWeight (∫ s in t..T, G s)
        ((∫ s in t..T, G s) - ∫ s in t..T, K s) n = sudakov K t T :=
  vetoSeries_eq_exp_neg _ _

/-- The emission density the veto algorithm realizes at the point of acceptance.

Multiplying the series by the true kernel gives `K t * Δ_K t`, the density the shower is
supposed to sample.  The overestimate `G` has dropped out entirely; it survives only in the
efficiency. -/
theorem vetoDensity_eq (K G : ℝ → ℝ) (t T : ℝ) :
    K t * ∑' n : ℕ, vetoWeight (∫ s in t..T, G s)
        ((∫ s in t..T, G s) - ∫ s in t..T, K s) n = K t * sudakov K t T := by
  rw [sudakov_veto_eq]

/-- The zero-rejection term is the plain overestimate Sudakov, as it must be: with no
rejections the veto algorithm is direct sampling from `G`. -/
@[simp]
lemma vetoWeight_zero (b d : ℝ) : vetoWeight b d 0 = Real.exp (-b) := by
  simp [vetoWeight]

/-- Every veto term is non-negative when the overestimate dominates, so the series is a
genuine decomposition of the Sudakov factor by rejection count rather than a cancellation
between terms of opposite sign. -/
lemma vetoWeight_nonneg {b d : ℝ} (hd : 0 ≤ d) (n : ℕ) : 0 ≤ vetoWeight b d n := by
  unfold vetoWeight
  positivity

/-- The veto series converges, which lets `vetoSeries_eq_exp_neg` be read as a statement
about a sum of probabilities rather than only as a formal identity. -/
lemma vetoWeight_summable (b d : ℝ) : Summable (vetoWeight b d) := by
  unfold vetoWeight
  exact (Real.summable_pow_div_factorial d).mul_right _

/-- The veto weight of `n` rejections depends continuously on the two integrated kernels. -/
@[fun_prop]
lemma continuous_vetoWeight {α : Type*} [TopologicalSpace α] {b d : α → ℝ} (hb : Continuous b)
    (hd : Continuous d) (n : ℕ) : Continuous fun x => vetoWeight (b x) (d x) n := by
  unfold vetoWeight
  fun_prop

/-- The weight of the veto chain with exactly `n` rejections, *derived* from the ordered
`n`-fold integral of the excess `G - K` rather than postulated.

The left-hand side is the shape the algorithm produces: the overestimate's no-emission
factor times the integral of `∏ᵢ (G - K) tᵢ` over the ordered region `T > t₁ > ⋯ > tₙ > t`.
The right-hand side is `vetoWeight`, whose `1 / n !` was previously justified only on paper.
Continuity of `K` and `G` is what `EpsilonEridani.OrderedSimplex.orderedProdIntegral_eq` needs, and
it also turns `∫ (G - K)` into `∫ G - ∫ K`. -/
lemma vetoWeight_eq_ordered {K G : ℝ → ℝ} (hK : Continuous K) (hG : Continuous G)
    (t T : ℝ) (n : ℕ) :
    sudakov G t T * OrderedSimplex.orderedProdIntegral (fun s => G s - K s) T n t
      = vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n := by
  have hGK : Continuous fun s => G s - K s := hG.fun_sub hK
  rw [sudakov, vetoWeight, OrderedSimplex.orderedProdIntegral_eq hGK,
    intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hK.intervalIntegrable _ _)]
  ring

/-- **The veto density from the ordered rejection integrals.** Summing the assembled weights
over the number of rejections gives the Sudakov form factor of the *true* kernel.

This is the analysis half of the veto argument end to end: no step between the ordered
`n`-fold integrals and `Δ_K` is left on paper.  `EpsilonEridani.QFT.Shower.vetoLaw_apply`
identifies the sum of the composed-trial kernels of the veto algorithm with the emission law of
`K`. In `QFT/Shower/FirstAcceptance.lean`,
`EpsilonEridani.QFT.Shower.hasLaw_stoppedValue_vetoAcceptanceTime` identifies the law at
first acceptance for continuous rates `0 ≤ K ≤ G` with divergent integrated true intensity. -/
lemma sudakov_veto_ordered {K G : ℝ → ℝ} (hK : Continuous K) (hG : Continuous G) (t T : ℝ) :
    ∑' n : ℕ, sudakov G t T *
        OrderedSimplex.orderedProdIntegral (fun s => G s - K s) T n t = sudakov K t T := by
  rw [← sudakov_veto_eq K G t T]
  exact tsum_congr fun n => vetoWeight_eq_ordered hK hG t T n

end Shower
end QFT
end EpsilonEridani
