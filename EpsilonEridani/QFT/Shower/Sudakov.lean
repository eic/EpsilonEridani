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
public import EpsilonEridani.Mathematics.OrderedSimplexIntegral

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

**The ordered-integral step is now proved; the probabilistic step is not.** The per-term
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
the region is empty when `n ≥ 1`, while the iterated integral is signed.  What the chain does
**not** establish, and should not be read into it, is anything probabilistic: there is no
probability space anywhere in this file, and that the veto algorithm's output law *is* the
ordered rejection integral remains arithmetic done on paper, because the sampler itself is not
modelled in `Lean`.  The analysis and measure-theoretic halves of the gap are closed; the
probabilistic half is not.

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

/-- A non-positive integrated kernel gives a Sudakov factor of at least one: the dual of
`sudakov_le_one`, stated in terms of the integral for the same reason. -/
lemma one_le_sudakov {K : ℝ → ℝ} {t T : ℝ} (h : ∫ s in t..T, K s ≤ 0) :
    1 ≤ sudakov K t T := by
  rw [sudakov, Real.one_le_exp_iff]
  linarith

/-- The Sudakov form factor tends to `0` as the lower scale falls, when the integrated kernel
diverges there. -/
lemma tendsto_sudakov_atBot {K : ℝ → ℝ} {T : ℝ}
    (hdiv : Filter.Tendsto (fun t => ∫ s in t..T, K s) Filter.atBot Filter.atTop) :
    Filter.Tendsto (fun t => sudakov K t T) Filter.atBot (nhds 0) := by
  simpa [sudakov, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)

/-- The Sudakov form factor of a constant kernel of rate `r`, in closed form. -/
lemma sudakov_const (r t T : ℝ) : sudakov (fun _ => r) t T = Real.exp (-((T - t) * r)) := by
  rw [sudakov, intervalIntegral.integral_const, smul_eq_mul]

/-- The Sudakov form factor is continuous in the lower scale, for a kernel that is integrable on
every bounded interval. -/
@[fun_prop]
lemma continuous_sudakov {K : ℝ → ℝ}
    (hK : ∀ a b, IntervalIntegrable K MeasureTheory.volume a b) (T : ℝ) :
    Continuous fun t => sudakov K t T := by
  have hprim : Continuous fun t : ℝ => ∫ s in t..T, K s := by
    refine (intervalIntegral.continuous_primitive hK T).neg.congr fun t => ?_
    simp only [Pi.neg_apply]
    rw [intervalIntegral.integral_symm t T, neg_neg]
  simpa [sudakov] using (continuous_neg.comp hprim).rexp

/-- **The derivative of the Sudakov form factor in the lower scale** is `K t` times the factor
itself: lowering the scale by `dt` admits an emission with probability `K t dt`, conditionally on
there having been none above `t`.

This is the differential form of the no-emission probability, and is what makes `K t * Δ_K t` the
density of the first emission scale. -/
lemma hasDerivAt_sudakov {K : ℝ → ℝ} (hK : Continuous K) (t T : ℝ) :
    HasDerivAt (fun s => sudakov K s T) (K t * sudakov K t T) t := by
  have hprim : HasDerivAt (fun s => ∫ r in s..T, K r) (-K t) t :=
    intervalIntegral.integral_hasDerivAt_left (hK.intervalIntegrable _ _)
      (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt
  simpa [sudakov, mul_comm] using hprim.neg.exp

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

/-- The weight of the veto chain with exactly `n` rejections, *derived* from the ordered
`n`-fold integral of the excess `G - K` rather than postulated.

The left-hand side is the shape the algorithm produces: the overestimate's no-emission
factor times the integral of `∏ᵢ (G - K) tᵢ` over the ordered region `T > t₁ > ⋯ > tₙ > t`.
The right-hand side is `vetoWeight`, whose `1 / n !` was previously justified only on paper.
Continuity of `K` and `G` is what `EpsilonEridani.OrderedSimplex.orderedProdIntegral_eq` needs, and
it also turns `∫ (G - K)` into `∫ G - ∫ K`. -/
lemma vetoWeight_eq_ordered {K G : ℝ → ℝ} (hK : Continuous K) (hG : Continuous G)
    (t T : ℝ) (n : ℕ) :
    Real.exp (-(∫ s in t..T, G s)) *
        OrderedSimplex.orderedProdIntegral (fun s => G s - K s) T n t
      = vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n := by
  have hGK : Continuous fun s => G s - K s := hG.fun_sub hK
  rw [vetoWeight, OrderedSimplex.orderedProdIntegral_eq hGK,
    intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hK.intervalIntegrable _ _)]
  ring

/-- **The veto density from the ordered rejection integrals.** Summing the assembled weights
over the number of rejections gives the Sudakov form factor of the *true* kernel.

This is the analysis half of the veto argument end to end: no step between the ordered
`n`-fold integrals and `Δ_K` is left on paper.  The step that remains on paper is
probabilistic — that the algorithm's output law is this sum — and is not addressed here;
see the module docstring. -/
lemma sudakov_veto_ordered {K G : ℝ → ℝ} (hK : Continuous K) (hG : Continuous G) (t T : ℝ) :
    ∑' n : ℕ, Real.exp (-(∫ s in t..T, G s)) *
        OrderedSimplex.orderedProdIntegral (fun s => G s - K s) T n t = sudakov K t T := by
  rw [← sudakov_veto_eq K G t T]
  exact tsum_congr fun n => vetoWeight_eq_ordered hK hG t T n

end Shower
end QFT
end EpsilonEridani
