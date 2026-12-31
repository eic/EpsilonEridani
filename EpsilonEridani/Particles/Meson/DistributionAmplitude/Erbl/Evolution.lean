/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Semigroup
public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.OneLoopCoupling
import EpsilonEridani.Mathematics.Analysis.Calculus.ParametricIntegralExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Typeclasses.NullSingletonClassExtensions
import EpsilonEridani.QFT.Factorization.Evolution.PowerLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Leading-order evolution of a distribution amplitude with a running coupling

At leading order the distribution amplitude `φ(u, Q²)` of a pseudoscalar meson obeys the ERBL
equation, in the log scale `τ = log Q²`,

  `∂_τ φ(u, e^τ) = (α_s(τ) / (2π)) (V φ(·, e^τ))(u)`,

with the operator `V = C_F [V₀]₊ ⊗` of
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Basic`. This file treats the equation for
a `DistributionAmplitude`, whose scale dependence it constrains, and a coupling that depends on the
scale.

The equation is imposed weakly, on integrals against polynomials `q`: the operator is moved onto `q`
by its transpose `C_F erblPolynomial`. An amplitude need then only be integrable in `u`, as every
`DistributionAmplitude` is, and nothing is assumed about its behaviour at the endpoints. In
particular the reduced amplitude `φ / (u (1 - u))` need not lie in the `L²` space of the evolution
semigroup. If the equation holds at almost every `u`, with derivatives within the set of log scales,
an integrable bound on the difference quotients in the scale near each scale of the set, and a
plus-prescription integrand that is integrable on the unit square, then it holds weakly
(`DistributionAmplitude.isErblSolutionOn_of_ae_hasDerivWithinAt`). One-sided derivatives at the
endpoints of a closed interval of scales are therefore enough.

The polynomials `C_n^{(3/2)}(2u - 1)` span all polynomials and are eigenvectors of the transposed
operator, so the equation is equivalent to one scalar equation for each Gegenbauer coefficient,

  `d aₙ / dτ = -γ_n (α_s(τ) / (2π)) aₙ`,

with no mixing between different `n`. Hence `aₙ` is multiplied by `exp (-γ_n ∫ α_s / (2π) dτ)`, and
when `α_s / (4π)` solves the one-loop renormalisation-group equation with coefficient `β₀` this is a
power of the ratio of the couplings,

  `aₙ(Q²) = aₙ(Q₀²) (α_s(Q²) / α_s(Q₀²)) ^ (2 γ_n / β₀)`.

The factor two in the exponent comes from the normalisations `α_s / (2π)` of the kernel and
`α_s / (4π)` of `β₀`. These are statements about the leading-order kernel and, for the power law,
the one-loop coupling. Beyond leading order the coefficients mix.

## Main definitions

* `EpsilonEridani.Particles.Meson.DistributionAmplitude.IsErblSolutionOn`: the leading-order ERBL
  equation for a distribution amplitude, in weak form, on a set of log scales.

## Main statements

* `DistributionAmplitude.isErblSolutionOn_of_ae_hasDerivWithinAt`: solutions of the equation at
  almost every momentum fraction, with an integrable bound on the difference quotients in the scale
  and an integrable plus-prescription integrand, are solutions in weak form;
  `DistributionAmplitude.isErblSolutionOn_of_ae_hasDerivWithinAt_of_abs_le` bounds the scale
  derivative instead.
* `DistributionAmplitude.isErblSolutionOn_iff_gegenbauerCoeff`: the equation holds if and only if
  each Gegenbauer coefficient solves its own scalar equation.
* `DistributionAmplitude.IsErblSolutionOn.gegenbauerCoeff_eq_exp_mul`: evolution of the
  coefficients between two log scales, for a coupling integrable between them.
* `DistributionAmplitude.IsErblSolutionOn.gegenbauerCoeff_eq_rpow_mul`: the power law in the
  coupling ratio, for a one-loop coupling with `β₀ ≠ 0` and `a(τ₀) ≠ 0`.
* `DistributionAmplitude.IsErblSolutionOn.ae_eq_of_ae_eq`: two solutions for the same coupling,
  integrable between the two scales, that agree almost everywhere at one scale agree almost
  everywhere at every other scale connected to it.
* `DistributionAmplitude.isErblSolutionOn_asymptotic`: the asymptotic amplitude does not evolve.
* `DistributionAmplitude.IsErblSolutionOn.tendsto_gegenbauerCoeff`: when `C_F > 0` and the
  integral of a coupling that is integrable from the initial scale to every later scale diverges
  at large scales, as it does for an asymptotically free one-loop coupling
  (`DistributionAmplitude.IsErblSolutionOn.tendsto_gegenbauerCoeff_of_isOneLoopRGSolution`), the
  coefficients tend to those of the asymptotic amplitude.
* `DistributionAmplitude.IsErblSolutionOn.ae_eq_mul_erblSemigroup`: where the initial reduced
  amplitude is in `L²(u (1 - u) du)`, `0 ≤ C_F`, and the integral of the coupling between the two
  scales is nonnegative, the solution is the orbit of the evolution semigroup.
* `DistributionAmplitude.isErblSolutionOn_ofGegenbauerCoeff_exp`,
  `DistributionAmplitude.isErblSolutionOn_ofGegenbauerCoeff_rpow`: the solutions with a finite
  Gegenbauer expansion, for any coupling with a primitive and, as powers of the coupling ratio, for
  a one-loop coupling with `β₀ ≠ 0` and a positive coupling ratio `a / a(τ₀)` on the set of log
  scales.

## References

* A. V. Efremov and A. V. Radyushkin, *Factorization and asymptotical behaviour of pion form
  factor in QCD*, Phys. Lett. B **94** (1980) 245.
* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, for the coefficients as powers of the running coupling.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson
namespace DistributionAmplitude

open Filter MeasureTheory Polynomial Set Topology
open QFT.QCD QFT.Factorization.Convolution QFT.Factorization.Evolution

variable {φ ψ : DistributionAmplitude} {c : ColorFactors} {a a' : ℝ → ℝ} {s t : Set ℝ}
  {β₀ τ₀ τ : ℝ} {n : ℕ}

/-! ### The evolution equation -/

/-- **The leading-order ERBL equation** for a distribution amplitude, on the set `s` of log scales
`τ = log Q²`, with the coupling `a(τ) = α_s` as a function of the log scale. It is the weak form of
`∂_τ φ = (a / (2π)) V φ`: for every polynomial `q`,
`d/dτ ∫₀¹ q(u) φ(u, e^τ) du = (a(τ) / (2π)) ∫₀¹ (Vᵀ q)(u) φ(u, e^τ) du`,
where `Vᵀ q = C_F erblPolynomial q` is the transpose of the ERBL operator
(`setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel`) and derivatives are taken within `s`. It is
proved with `isErblSolutionOn_of_forall_hasDerivWithinAt` and used, for a given `q`, through
`IsErblSolutionOn.hasDerivWithinAt_setIntegral`. -/
def IsErblSolutionOn (φ : DistributionAmplitude) (c : ColorFactors) (a : ℝ → ℝ) (s : Set ℝ) :
    Prop :=
  ∀ q : ℝ[X], ∀ τ ∈ s, HasDerivWithinAt (fun t => ∫ u in Icc (0 : ℝ) 1, q.eval u * φ u (Real.exp t))
    (a τ / (2 * Real.pi) *
      (c.cF * ∫ u in Icc (0 : ℝ) 1, (erblPolynomial q).eval u * φ u (Real.exp τ))) s τ

/-- An amplitude whose integral against every polynomial `q` has the scale derivative
`(a(τ) / (2π)) ∫₀¹ (Vᵀ q)(u) φ(u, e^τ) du` within `s` solves the ERBL equation on `s`. -/
theorem isErblSolutionOn_of_forall_hasDerivWithinAt
    (h : ∀ q : ℝ[X], ∀ τ ∈ s,
      HasDerivWithinAt (fun t => ∫ u in Icc (0 : ℝ) 1, q.eval u * φ u (Real.exp t))
        (a τ / (2 * Real.pi) *
          (c.cF * ∫ u in Icc (0 : ℝ) 1, (erblPolynomial q).eval u * φ u (Real.exp τ))) s τ) :
    φ.IsErblSolutionOn c a s :=
  h

/-- The scale derivative of the integral of a solution against a polynomial `q`. -/
theorem IsErblSolutionOn.hasDerivWithinAt_setIntegral (h : φ.IsErblSolutionOn c a s) (q : ℝ[X])
    (hτ : τ ∈ s) :
    HasDerivWithinAt (fun t => ∫ u in Icc (0 : ℝ) 1, q.eval u * φ u (Real.exp t))
      (a τ / (2 * Real.pi) *
        (c.cF * ∫ u in Icc (0 : ℝ) 1, (erblPolynomial q).eval u * φ u (Real.exp τ))) s τ :=
  h q τ hτ

/-- A solution on a set of log scales is a solution on every smaller set. -/
theorem IsErblSolutionOn.mono (h : φ.IsErblSolutionOn c a t) (hst : s ⊆ t) :
    φ.IsErblSolutionOn c a s :=
  isErblSolutionOn_of_forall_hasDerivWithinAt fun q _ hτ =>
    (h.hasDerivWithinAt_setIntegral q (hst hτ)).mono hst

/-- An amplitude that agrees with a solution almost everywhere at each of the scales considered is a
solution. -/
theorem IsErblSolutionOn.congr (h : φ.IsErblSolutionOn c a s)
    (hφψ : ∀ τ ∈ s, (fun u => φ u (Real.exp τ)) =ᵐ[volume.restrict (Icc 0 1)]
      fun u => ψ u (Real.exp τ)) :
    ψ.IsErblSolutionOn c a s := by
  have hcongr (p : ℝ[X]) (τ : ℝ) (hτ : τ ∈ s) : ∫ u in Icc (0 : ℝ) 1, p.eval u * ψ u (Real.exp τ) =
      ∫ u in Icc (0 : ℝ) 1, p.eval u * φ u (Real.exp τ) := by
    refine integral_congr_ae ?_
    filter_upwards [hφψ τ hτ] with u hu
    rw [hu]
  refine isErblSolutionOn_of_forall_hasDerivWithinAt fun q τ hτ => ?_
  rw [hcongr _ τ hτ]
  exact (h.hasDerivWithinAt_setIntegral q hτ).congr_of_mem (hcongr q) hτ

/-- A solution for a coupling `a` is a solution for every coupling that agrees with `a` on the
set of log scales: the equation is tested only at scales of the set. -/
theorem IsErblSolutionOn.congr_coupling (h : φ.IsErblSolutionOn c a s)
    (ha : Set.EqOn a a' s) : φ.IsErblSolutionOn c a' s := by
  refine isErblSolutionOn_of_forall_hasDerivWithinAt fun q τ hτ => ?_
  rw [← ha hτ]
  exact h.hasDerivWithinAt_setIntegral q hτ

/-- **Almost everywhere solutions are solutions.** Suppose that at every `τ ∈ s` the equation
`∂_τ φ = (a / (2π)) V φ` holds for almost every `u ∈ [0, 1]`, with the derivative taken within `s`,
and that `|φ(u, e^t) - φ(u, e^τ)| ≤ B(u) |t - τ|` for `t ∈ s` near `τ` and almost every `u`, with
`B` integrable. Let the plus-prescription integrand of `φ` be integrable on the unit square at each
scale, as it is for a Hölder continuous amplitude (`integrable_erblKernel_mul_sub_erblKernel_mul`).
Then `φ` solves the ERBL equation on `s`. -/
theorem isErblSolutionOn_of_ae_hasDerivWithinAt
    (h : ∀ τ ∈ s, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun t => φ u (Real.exp t))
        (a τ / (2 * Real.pi) * erbl c (φ · (Real.exp τ)) u) s τ)
    (hbound : ∀ τ ∈ s, ∃ B : ℝ → ℝ, IntegrableOn B (Icc 0 1) ∧
      ∀ᶠ t in 𝓝[s] τ, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
        |φ u (Real.exp t) - φ u (Real.exp τ)| ≤ B u * |t - τ|)
    (hint : ∀ τ ∈ s, Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 (Real.exp τ) -
        erblKernel p.2 p.1 * φ p.1 (Real.exp τ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    φ.IsErblSolutionOn c a s := by
  refine isErblSolutionOn_of_forall_hasDerivWithinAt fun q τ hτ => ?_
  obtain ⟨B, hB, hle⟩ := hbound τ hτ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (q.continuous (R := ℝ)).continuousOn (s := Icc (0 : ℝ) 1)
  have hqint (t : ℝ) : IntegrableOn (fun u => q.eval u * φ u (Real.exp t)) (Icc 0 1) :=
    φ.integrableOn_Icc_mul q.continuous.continuousOn (Real.exp t)
  have key := hasDerivWithinAt_integral_of_dominated_loc_of_lip'
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (F := fun t u => q.eval u * φ u (Real.exp t))
    (F' := fun u => q.eval u * (a τ / (2 * Real.pi) * erbl c (φ · (Real.exp τ)) u))
    (bound := fun u => M * B u) (s := s) (x₀ := τ)
    (.of_forall fun t => (hqint t).aestronglyMeasurable) (hqint τ)
    (by
      filter_upwards [hle] with t ht
      filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with u hu hmem
      rw [← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul (hM u hmem) hu (norm_nonneg _) ((norm_nonneg _).trans (hM u hmem)))
    (hB.const_mul M)
    (by
      filter_upwards [h τ hτ] with u hu
      exact hu.const_mul _)
  refine key.congr_deriv ?_
  -- move the operator onto `q`
  simp_rw [erbl_def, mul_left_comm (q.eval _)]
  rw [integral_const_mul, integral_const_mul,
    setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel q (φ.integrableOn_Icc _) (hint τ hτ)]
  simp_rw [mul_comm]

/-- **Almost everywhere solutions with a bounded scale derivative are solutions.** Suppose that
every `τ ∈ s` has a convex neighbourhood `v` within `s` such that, for almost every `u ∈ [0, 1]`,
`∂_t φ = (a / (2π)) V φ` holds at `u` for all `t ∈ v`, with the derivative taken within `v` and the
right-hand side bounded there by an integrable function of `u` alone. Let the plus-prescription
integrand of `φ` be integrable on the unit square at each scale. Then `φ` solves the ERBL equation
on `s`. On a closed interval `s` one can take `v = s` when the bound is uniform, and the derivatives
at its endpoints are one-sided. -/
theorem isErblSolutionOn_of_ae_hasDerivWithinAt_of_abs_le
    (h : ∀ τ ∈ s, ∃ v ∈ 𝓝[s] τ, Convex ℝ v ∧ ∃ B : ℝ → ℝ, IntegrableOn B (Icc 0 1) ∧
      ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), ∀ t ∈ v,
        HasDerivWithinAt (fun t => φ u (Real.exp t))
          (a t / (2 * Real.pi) * erbl c (φ · (Real.exp t)) u) v t ∧
        |a t / (2 * Real.pi) * erbl c (φ · (Real.exp t)) u| ≤ B u)
    (hint : ∀ τ ∈ s, Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 (Real.exp τ) -
        erblKernel p.2 p.1 * φ p.1 (Real.exp τ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    φ.IsErblSolutionOn c a s := by
  refine isErblSolutionOn_of_ae_hasDerivWithinAt (fun τ hτ => ?_) (fun τ hτ => ?_) hint
  · obtain ⟨v, hv, -, B, -, hφ⟩ := h τ hτ
    filter_upwards [hφ] with u hu
    exact (hu τ (mem_of_mem_nhdsWithin hτ hv)).1.mono_of_mem_nhdsWithin hv
  · obtain ⟨v, hv, hconv, B, hB, hφ⟩ := h τ hτ
    refine ⟨B, hB, ?_⟩
    filter_upwards [hv] with t ht
    filter_upwards [hφ] with u hu
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => (hu r hr).1)
      (fun r hr => (hu r hr).2) (mem_of_mem_nhdsWithin hτ hv) ht

/-- **Pointwise solutions are solutions.** Let `φ` satisfy `∂_τ φ = (a / (2π)) V φ` at every
`u ∈ (0, 1)` and every `τ` in an open set `s`, with the right-hand side bounded, locally uniformly
in `τ`, by an integrable function of `u`, and let the plus-prescription integrand of `φ` be
integrable on the unit square at each scale. Then `φ` solves the ERBL equation on `s`. This is
`isErblSolutionOn_of_ae_hasDerivWithinAt_of_abs_le` on open intervals of scales, without exceptional
momentum fractions in `(0, 1)`. -/
theorem isErblSolutionOn_of_hasDerivAt (hs : IsOpen s)
    (h : ∀ τ ∈ s, ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => φ u (Real.exp t))
      (a τ / (2 * Real.pi) * erbl c (φ · (Real.exp τ)) u) τ)
    (hbound : ∀ τ ∈ s, ∃ B : ℝ → ℝ, IntegrableOn B (Icc 0 1) ∧ ∀ᶠ t in 𝓝 τ, ∀ u ∈ Ioo (0 : ℝ) 1,
      |a t / (2 * Real.pi) * erbl c (φ · (Real.exp t)) u| ≤ B u)
    (hint : ∀ τ ∈ s, Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 (Real.exp τ) -
        erblKernel p.2 p.1 * φ p.1 (Real.exp τ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    φ.IsErblSolutionOn c a s := by
  refine isErblSolutionOn_of_ae_hasDerivWithinAt_of_abs_le (fun τ hτ => ?_) hint
  obtain ⟨B, hB, hle⟩ := hbound τ hτ
  obtain ⟨ε, hε, hv⟩ := Metric.mem_nhds_iff.1 (inter_mem (hs.mem_nhds hτ) hle)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ hε), convex_ball τ ε, B, hB, ?_⟩
  filter_upwards [ae_restrict_Icc_mem_Ioo] with u hu t ht
  exact ⟨(h t (hv ht).1 u hu).hasDerivWithinAt, (hv ht).2 u hu⟩

/-! ### The Gegenbauer coefficients evolve independently -/

/-- The right-hand side of the ERBL equation tested on `C_n^{(3/2)}(2u - 1)`. -/
private theorem cF_mul_setIntegral_erblPolynomial (φ : DistributionAmplitude) (c : ColorFactors)
    (n : ℕ) (Q2 : ℝ) :
    c.cF * ∫ u in Icc (0 : ℝ) 1,
        (erblPolynomial ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1))).eval u * φ u Q2 =
      -erblAnomalousDimension c n *
        ∫ u in Icc (0 : ℝ) 1, ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)).eval u * φ u Q2 := by
  simp_rw [← integral_const_mul, ← mul_assoc, cF_mul_eval_erblPolynomial_gegenbauerThreeHalves_comp]
  simp [eval_comp]

/-- **The Gegenbauer coefficients evolve independently.** A distribution amplitude solves the
leading-order ERBL equation if and only if, for every `n`, its `n`-th Gegenbauer coefficient solves
`d aₙ / dτ = -γ_n (a(τ) / (2π)) aₙ`, with `γ_n` the ERBL anomalous dimension. -/
theorem isErblSolutionOn_iff_gegenbauerCoeff :
    φ.IsErblSolutionOn c a s ↔ ∀ n, ∀ τ ∈ s,
      HasDerivWithinAt (fun t => φ.gegenbauerCoeff n (Real.exp t))
        (-erblAnomalousDimension c n * (a τ / (2 * Real.pi)) * φ.gegenbauerCoeff n (Real.exp τ))
        s τ := by
  simp_rw [gegenbauerCoeff_def, ← eval_shiftedGegenbauerThreeHalvesSequence,
    shiftedGegenbauerThreeHalvesSequence_apply]
  refine ⟨fun h n τ hτ => ?_, fun h => isErblSolutionOn_of_forall_hasDerivWithinAt fun q => ?_⟩
  · refine ((h.hasDerivWithinAt_setIntegral _ hτ).const_mul _).congr_deriv ?_
    rw [cF_mul_setIntegral_erblPolynomial]
    ring
  · have hint (p : ℝ[X]) (t : ℝ) :
      IntegrableOn (fun u => p.eval u * φ u (Real.exp t)) (Icc 0 1) :=
      φ.integrableOn_Icc_mul p.continuous.continuousOn (Real.exp t)
    -- both sides are linear in `q`, and the shifted Gegenbauer polynomials span
    have hq : q ∈ Submodule.span ℝ (range (shiftedGegenbauerThreeHalvesSequence ℝ)) := by
      rw [span_range_shiftedGegenbauerThreeHalvesSequence]
      trivial
    induction hq using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨n, rfl⟩ := hp
      intro τ hτ
      rw [shiftedGegenbauerThreeHalvesSequence_apply, cF_mul_setIntegral_erblPolynomial]
      have hK : (2 * (2 * n + 3) / (3 * (n + 1) * (n + 2)) : ℝ) ≠ 0 := by positivity
      refine (((h n τ hτ).const_mul (2 * (2 * n + 3) / (3 * (n + 1) * (n + 2)) : ℝ)⁻¹).congr_deriv
        ?_).congr_of_mem (fun t _ => ?_) hτ
      · field_simp
      · rw [inv_mul_cancel_left₀ hK]
    | zero => simpa using fun τ _ => hasDerivWithinAt_const τ s (0 : ℝ)
    | add p r _ _ hp hr =>
      intro τ hτ
      simp only [map_add, eval_add, add_mul]
      simp_rw [integral_add (hint p _) (hint r _), integral_add (hint (erblPolynomial p) _)
        (hint (erblPolynomial r) _)]
      exact ((hp τ hτ).add (hr τ hτ)).congr_deriv (by ring)
    | smul k p _ hp =>
      intro τ hτ
      simp only [map_smul, eval_smul, smul_eq_mul, mul_assoc]
      simp_rw [integral_const_mul]
      exact ((hp τ hτ).const_mul k).congr_deriv (by ring)

/-- **The asymptotic amplitude does not evolve**: `6 u (1 - u)`, at every scale, solves the
leading-order ERBL equation for every coupling. -/
theorem isErblSolutionOn_asymptotic (c : ColorFactors) (a : ℝ → ℝ) (s : Set ℝ) :
    asymptotic.IsErblSolutionOn c a s := by
  rw [isErblSolutionOn_iff_gegenbauerCoeff]
  intro n τ _
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hasDerivWithinAt_const τ s (1 : ℝ)
  · simpa [hn] using hasDerivWithinAt_const τ s (0 : ℝ)

/-- The reflection `u ↦ 1 - u` of a solution is a solution. -/
theorem IsErblSolutionOn.reflect (h : φ.IsErblSolutionOn c a s) :
    φ.reflect.IsErblSolutionOn c a s := by
  rw [isErblSolutionOn_iff_gegenbauerCoeff] at h ⊢
  intro n τ hτ
  simp only [gegenbauerCoeff_reflect]
  exact ((h n τ hτ).const_mul _).congr_deriv (by ring)

/-- **An integrating factor for an interval-integrable coefficient.** If `g` is interval integrable
between `τ₀` and `τ` and `P` solves the scalar equation `dP/dt = g P` within a set of log scales
containing the interval between them, then `P τ` is the exponential of the integral of `g` times
`P τ₀`. The coefficient need not be continuous: `P` is absolutely continuous because it is
continuous with an interval-integrable derivative, and the product of `P` with the integrating
factor `exp (-∫_{τ₀}^{·} g)` has derivative zero almost everywhere, so it is constant. -/
private theorem eq_exp_integral_mul_of_hasDerivWithinAt {g P : ℝ → ℝ} {s : Set ℝ}
    (hs : uIcc τ₀ τ ⊆ s) (hg : IntervalIntegrable g volume τ₀ τ)
    (hP : ∀ t ∈ s, HasDerivWithinAt P (g t * P t) s t) :
    P τ = Real.exp (∫ u in τ₀..τ, g u) * P τ₀ := by
  -- `P` is continuous on the interval, with an interval-integrable derivative there
  have hcont : ContinuousOn P (uIcc τ₀ τ) :=
    fun t ht => (hP t (hs ht)).continuousWithinAt.mono hs
  have hint : IntervalIntegrable (fun t => g t * P t) volume τ₀ τ :=
    hg.mul_continuousOn hcont
  have hder : ∀ t ∈ Ioo (min τ₀ τ) (max τ₀ τ), HasDerivAt P (g t * P t) t := fun t ht =>
    (hP t (hs (Ioo_subset_Icc_self ht))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hs)
  -- the primitive of `g` based at `τ₀`
  have hGac : AbsolutelyContinuousOnInterval (fun t => ∫ u in τ₀..t, g u) τ₀ τ :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hGder : ∀ᵐ t, t ∈ uIcc τ₀ τ → HasDerivAt (fun t => ∫ u in τ₀..t, g u) (g t) t := by
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem τ₀ left_mem_uIcc
  -- `P` and the integrating factor are absolutely continuous, and so is their product
  have hPac : AbsolutelyContinuousOnInterval P τ₀ τ :=
    hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅) (by simp)
      (fun t ht => hder t ht.1) hint
  have hEac : AbsolutelyContinuousOnInterval (fun t => Real.exp (-∫ u in τ₀..t, g u)) τ₀ τ :=
    hGac.neg.comp_of_contDiffAt fun _ _ => Real.contDiff_exp.contDiffAt
  -- the product of the integrating factor and `P` has derivative zero almost everywhere
  have hQ : ∀ᵐ t, t ∈ uIcc τ₀ τ →
      HasDerivAt (fun t => Real.exp (-∫ u in τ₀..t, g u) * P t) 0 t := by
    filter_upwards [hGder, volume.ae_ne (min τ₀ τ), volume.ae_ne (max τ₀ τ)] with
      t hG hmin hmax hmem
    have htioo : t ∈ Ioo (min τ₀ τ) (max τ₀ τ) := by
      rw [← Icc_min_max, Set.mem_Icc] at hmem
      exact ⟨lt_of_le_of_ne hmem.1 hmin.symm, lt_of_le_of_ne hmem.2 hmax⟩
    refine ((hG hmem).neg.exp.mul (hder t htioo)).congr_deriv ?_
    ring
  obtain ⟨C, hC⟩ := (hEac.mul hPac).const_of_ae_hasDerivAt_zero hQ
  have hτ : Real.exp (-∫ u in τ₀..τ, g u) * P τ = C := hC τ right_mem_uIcc
  have hτ₀ : Real.exp (-∫ u in τ₀..τ₀, g u) * P τ₀ = C := hC τ₀ left_mem_uIcc
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hτ₀
  rw [← hτ₀] at hτ
  calc P τ = Real.exp (∫ u in τ₀..τ, g u) * (Real.exp (-∫ u in τ₀..τ, g u) * P τ) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (∫ u in τ₀..τ, g u) * P τ₀ := by rw [← hτ]

/-- **Leading-order evolution of the Gegenbauer coefficients.** Between two log scales, for a
coupling interval integrable between them, the `n`-th coefficient of a solution is multiplied by
`exp (-γ_n ∫_{τ₀}^{τ} a / (2π))`. -/
theorem IsErblSolutionOn.gegenbauerCoeff_eq_exp_mul (h : φ.IsErblSolutionOn c a s)
    (hs : uIcc τ₀ τ ⊆ s) (ha : IntervalIntegrable a volume τ₀ τ) (n : ℕ) :
    φ.gegenbauerCoeff n (Real.exp τ) =
      Real.exp (-erblAnomalousDimension c n * integratedCouplingLogScale a τ₀ τ) *
        φ.gegenbauerCoeff n (Real.exp τ₀) := by
  rw [integratedCouplingLogScale_def, ← intervalIntegral.integral_const_mul]
  exact eq_exp_integral_mul_of_hasDerivWithinAt hs
    ((ha.div_const (2 * Real.pi)).const_mul (-erblAnomalousDimension c n))
    (isErblSolutionOn_iff_gegenbauerCoeff.1 h n)

/-- **The coefficients are powers of the coupling ratio.** Let `φ` solve the leading-order ERBL
equation between the log scales `τ₀` and `τ`, with a coupling `a = α_s` for which `a / (4π)` solves
the one-loop renormalisation-group equation with coefficient `β₀ ≠ 0` there, and `a(τ₀) ≠ 0`. Then
`aₙ(e^τ) = (a(τ) / a(τ₀)) ^ (2 γ_n / β₀) aₙ(e^τ₀)`. -/
theorem IsErblSolutionOn.gegenbauerCoeff_eq_rpow_mul (h : φ.IsErblSolutionOn c a s)
    (hs : uIcc τ₀ τ ⊆ s) (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun t => a t / (4 * Real.pi)) (h₀ : a τ₀ ≠ 0)
    (n : ℕ) :
    φ.gegenbauerCoeff n (Real.exp τ) =
      (a τ / a τ₀) ^ (2 * erblAnomalousDimension c n / β₀) *
        φ.gegenbauerCoeff n (Real.exp τ₀) := by
  rw [h.gegenbauerCoeff_eq_exp_mul hs
    (continuousOn_of_isOneLoopRGSolution ha).intervalIntegrable n,
    exp_mul_integratedCouplingLogScale_of_isOneLoopRGSolution hβ ha h₀]
  congr 2
  ring

/-- **Uniqueness of the evolution.** Two solutions for the same coupling, interval integrable
between the two scales, which agree almost everywhere at one scale agree almost everywhere at
every other scale connected to it. -/
theorem IsErblSolutionOn.ae_eq_of_ae_eq (hφ : φ.IsErblSolutionOn c a s)
    (hψ : ψ.IsErblSolutionOn c a s) (hs : uIcc τ₀ τ ⊆ s) (ha : IntervalIntegrable a volume τ₀ τ)
    (h₀ : (fun u => φ u (Real.exp τ₀)) =ᵐ[volume] fun u => ψ u (Real.exp τ₀)) :
    (fun u => φ u (Real.exp τ)) =ᵐ[volume] fun u => ψ u (Real.exp τ) := by
  rw [← forall_gegenbauerCoeff_eq_iff_ae_eq] at h₀ ⊢
  intro n
  rw [hφ.gegenbauerCoeff_eq_exp_mul hs ha, hψ.gegenbauerCoeff_eq_exp_mul hs ha, h₀]

/-- **The coefficients tend to those of the asymptotic amplitude.** Let `C_F > 0` and let `φ` solve
the leading-order ERBL equation at all scales above `e^τ₀`, with a coupling integrable from `τ₀`
to every later scale, whose integral `∫_{τ₀}^{τ} a / (2π)` diverges as `τ → ∞`. Then
`aₙ(e^τ) → δ_{n0}`, the coefficients of `6 u (1 - u)`. -/
theorem IsErblSolutionOn.tendsto_gegenbauerCoeff (h : φ.IsErblSolutionOn c a (Ici τ₀))
    (hc : 0 < c.cF) (ha : ∀ τ, τ₀ ≤ τ → IntervalIntegrable a volume τ₀ τ)
    (hT : Tendsto (integratedCouplingLogScale a τ₀) atTop atTop) (n : ℕ) :
    Tendsto (fun τ => φ.gegenbauerCoeff n (Real.exp τ)) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  rcases n with _ | n
  · simp
  have hlim := (Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg
    (neg_lt_zero.2 (erblAnomalousDimension_add_one_pos hc n)))).mul_const
      (φ.gegenbauerCoeff (n + 1) (Real.exp τ₀))
  rw [zero_mul] at hlim
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop τ₀] with τ hτ
  have hsub : uIcc τ₀ τ ⊆ Ici τ₀ := uIcc_of_le hτ ▸ Icc_subset_Ici_self
  exact (h.gegenbauerCoeff_eq_exp_mul hsub (ha τ hτ) (n + 1)).symm

/-- **The coefficients tend to those of the asymptotic amplitude, for a one-loop coupling.** Let
`C_F > 0` and let `φ` solve the leading-order ERBL equation at all scales above `e^τ₀`, with a
coupling for which `a / (4π)` solves the one-loop renormalisation-group equation with `β₀ > 0`
there, and `a(τ₀) ≠ 0`. Then `aₙ(e^τ) → δ_{n0}` as `τ → ∞`. -/
theorem IsErblSolutionOn.tendsto_gegenbauerCoeff_of_isOneLoopRGSolution
    (h : φ.IsErblSolutionOn c a (Ici τ₀)) (hc : 0 < c.cF) (hβ : 0 < β₀)
    (ha : IsOneLoopRGSolution β₀ (Ici τ₀) fun t => a t / (4 * Real.pi)) (h₀ : a τ₀ ≠ 0) (n : ℕ) :
    Tendsto (fun τ => φ.gegenbauerCoeff n (Real.exp τ)) atTop (𝓝 (if n = 0 then 1 else 0)) :=
  h.tendsto_gegenbauerCoeff hc
    (fun τ hτ => ((continuousOn_of_isOneLoopRGSolution ha).mono
      (uIcc_of_le hτ ▸ Icc_subset_Ici_self : uIcc τ₀ τ ⊆ Ici τ₀)).intervalIntegrable)
    (tendsto_integratedCouplingLogScale_atTop_of_isOneLoopRGSolution hβ ha h₀) n

/-! ### The evolution semigroup -/

/-- **Solutions are orbits of the evolution semigroup.** Let `0 ≤ C_F` and let `φ` solve the
leading-order ERBL equation between `τ₀` and `τ`, with a coupling `a = α_s` that is interval
integrable between them, whose integral `T = ∫_{τ₀}^{τ} a / (2π)` is nonnegative, and let the
reduced amplitude `φ / (u (1 - u))` at the initial scale lie in `L²(u (1 - u) du)`. Then at the
final scale `φ` is `u (1 - u)` times the image of the initial reduced amplitude under the
evolution semigroup at `T`. -/
theorem IsErblSolutionOn.ae_eq_mul_erblSemigroup (h : φ.IsErblSolutionOn c a s) (hc : 0 ≤ c.cF)
    (hs : uIcc τ₀ τ ⊆ s) (ha : IntervalIntegrable a volume τ₀ τ)
    (hT : 0 ≤ integratedCouplingLogScale a τ₀ τ)
    (hφ : MemLp (fun u => (u * (1 - u))⁻¹ • φ u (Real.exp τ₀)) 2
      gegenbauerThreeHalvesUnitIntervalMeasure) :
    (fun u => φ u (Real.exp τ)) =ᵐ[volume.restrict (Icc 0 1)] fun u =>
      u * (1 - u) *
        erblSemigroup c hc (integratedCouplingLogScale a τ₀ τ).toNNReal (hφ.toLp _) u := by
  -- the weight times the evolved reduced amplitude, written with `•` for the weighted measure
  simp_rw [← smul_eq_mul ((_ : ℝ) * (1 - _))]
  refine ae_eq_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq
    (φ.integrableOn_Icc _) (integrable_gegenbauerThreeHalvesUnitIntervalMeasure_iff.1
      ((Lp.memLp _).integrable one_le_two)) fun n => ?_
  simp_rw [mul_smul_comm]
  rw [← integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral,
    integral_gegenbauerThreeHalves_two_mul_sub_one_mul_erblSemigroup, Real.coe_toNNReal _ hT]
  have hcoeff := h.gegenbauerCoeff_eq_exp_mul hs ha n
  rw [gegenbauerCoeff_def, gegenbauerCoeff_def, mul_left_comm] at hcoeff
  -- the weight of the space cancels the denominator of the reduced amplitude
  rw [integral_mul_toLp_inv_smul_gegenbauerThreeHalvesUnitIntervalMeasure]
  exact mul_left_cancel₀ (by positivity) hcoeff

/-! ### Finite Gegenbauer expansions -/

/-- **The solution with a finite Gegenbauer expansion.** If `T` is a primitive of `a / (2π)`
within a set of log scales, the amplitude
`6 u (1 - u) (1 + ∑_{1 ≤ n ≤ N} b_n exp (-γ_n T(log Q²)) C_n^{(3/2)}(2u - 1))`
solves the leading-order ERBL equation there. -/
theorem isErblSolutionOn_ofGegenbauerCoeff_exp {T : ℝ → ℝ}
    (hT : ∀ τ ∈ s, HasDerivWithinAt T (a τ / (2 * Real.pi)) s τ) (N : ℕ) (b : ℕ → ℝ) :
    (ofGegenbauerCoeff N fun n Q2 =>
      b n * Real.exp (-erblAnomalousDimension c n * T (Real.log Q2))).IsErblSolutionOn c a s := by
  rw [isErblSolutionOn_iff_gegenbauerCoeff]
  intro n τ hτ
  simp only [gegenbauerCoeff_ofGegenbauerCoeff, Real.log_exp]
  split_ifs with hn hN
  · subst hn
    simpa using hasDerivWithinAt_const τ s (1 : ℝ)
  · exact (((hT τ hτ).const_mul _).exp.const_mul (b n)).congr_deriv (by ring)
  · simpa using hasDerivWithinAt_const τ s (0 : ℝ)

/-- **The solution with a finite Gegenbauer expansion, for a one-loop coupling.** For a coupling
`a = α_s` for which `a / (4π)` solves the one-loop renormalisation-group equation with `β₀ ≠ 0`, on
a set of log scales on which the coupling ratio `a / a(τ₀)` is positive, the amplitude
`6 u (1 - u) (1 + ∑_{1 ≤ n ≤ N} b_n (α_s(Q²) / α_s(Q₀²)) ^ (2 γ_n / β₀) C_n^{(3/2)}(2u - 1))`
solves the leading-order ERBL equation. On a preconnected set of log scales containing `τ₀` with
`a(τ₀) ≠ 0` the coupling ratio is positive by `div_pos_of_isOneLoopRGSolution`. -/
theorem isErblSolutionOn_ofGegenbauerCoeff_rpow (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ s fun t => a t / (4 * Real.pi))
    (hr : ∀ τ ∈ s, 0 < a τ / a τ₀) (N : ℕ) (b : ℕ → ℝ) :
    (ofGegenbauerCoeff N fun n Q2 =>
      b n * (a (Real.log Q2) / a τ₀) ^ (2 * erblAnomalousDimension c n / β₀)).IsErblSolutionOn
        c a s := by
  -- `-(2 / β₀) log (a / a(τ₀))` is a primitive of `a / (2π)`
  have hT (τ : ℝ) (hτ : τ ∈ s) :
      HasDerivWithinAt (fun t => -(2 / β₀) * Real.log (a t / a τ₀)) (a τ / (2 * Real.pi)) s τ :=
    hasDerivWithinAt_neg_two_div_mul_log_div_of_isOneLoopRGSolution hβ ha hτ (hr τ hτ).ne'
  refine (isErblSolutionOn_ofGegenbauerCoeff_exp hT N b).congr fun τ hτ =>
    ae_restrict_of_forall_mem measurableSet_Icc fun u hu => ?_
  have hpow (n : ℕ) : Real.exp (-erblAnomalousDimension c n *
      (-(2 / β₀) * Real.log (a τ / a τ₀))) =
        (a τ / a τ₀) ^ (2 * erblAnomalousDimension c n / β₀) := by
    rw [Real.rpow_def_of_pos (hr τ hτ)]
    congr 1
    ring
  simp only [ofGegenbauerCoeff_apply_of_mem _ _ hu, Real.log_exp, hpow]

/-- In QCD with three colours and three active flavours, the second Gegenbauer coefficient of the
leading-order amplitude evolves with the power `50 / 81` of the coupling ratio. -/
example (h : φ.IsErblSolutionOn (suNColorFactors 3 3) a (uIcc τ₀ τ))
    (ha : IsOneLoopRGSolution (beta0 (suNColorFactors 3 3)) (uIcc τ₀ τ) fun t =>
      a t / (4 * Real.pi)) (h₀ : a τ₀ ≠ 0) :
    φ.gegenbauerCoeff 2 (Real.exp τ) =
      (a τ / a τ₀) ^ (50 / 81 : ℝ) * φ.gegenbauerCoeff 2 (Real.exp τ₀) := by
  have hβ : beta0 (suNColorFactors 3 3) = 9 := by norm_num [beta0_suNColorFactors]
  rw [h.gegenbauerCoeff_eq_rpow_mul subset_rfl (by norm_num [hβ]) ha h₀, hβ]
  norm_num [suNColorFactors]

end DistributionAmplitude
end Meson
end Particles
end EpsilonEridani
