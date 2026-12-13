/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.Basic

/-!
# A measure on `ℝ` is determined by its bilateral Laplace transform on a half-line

The bilateral Laplace transform of a measure `μ` on `ℝ` is `t ↦ ∫ e^{-E t} dμ(E)`. If it converges
at every `t > t₀`, it determines `μ` there: two measures whose transforms converge and agree on
`(t₀, ∞)` are equal (`EpsilonEridani.Measure.ext_of_integral_exp_eqOn_Ioi`). Neither measure needs
to be finite, and neither needs to be supported on a half-line.

The proof tilts both measures by the weight `e^{-E s}` at a time `s = t₀ + 1`. The tilted measures
are finite, and their moment-generating functions are the transforms at `s - u`, which are finite
and agree for `u < 1`, a neighbourhood of `0`. Determinacy of finite measures by their
moment-generating function near `0` (`TauCeti.Measure.ext_of_mgf`) makes the tilted measures equal,
and dividing out the weight recovers the original ones.

## References

* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter VI.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

/-- **A measure on `ℝ` is determined by its bilateral Laplace transform on any half-line.** Two
measures on `ℝ` whose transforms `t ↦ ∫ e^{-E t} dμ(E)` converge and agree at every time `t > t₀`
are equal. Neither measure is assumed finite or supported on a half-line. -/
theorem Measure.ext_of_integral_exp_eqOn_Ioi {μ ν : Measure ℝ} {t₀ : ℝ}
    (hμ : ∀ t, t₀ < t → Integrable (fun E => Real.exp (-(E * t))) μ)
    (hν : ∀ t, t₀ < t → Integrable (fun E => Real.exp (-(E * t))) ν)
    (h : EqOn (fun t => ∫ E, Real.exp (-(E * t)) ∂μ) (fun t => ∫ E, Real.exp (-(E * t)) ∂ν)
      (Ioi t₀)) :
    μ = ν := by
  -- Tilt both measures by the weight `e^{-E s}` at `s = t₀ + 1`.
  set s := t₀ + 1
  set w : ℝ → ℝ≥0 := fun E => (Real.exp (-(E * s))).toNNReal
  have hw : Measurable w := by fun_prop
  have hexp : ∀ E u, w E • Real.exp (u * id E) = Real.exp (-(E * (s - u))) := fun E u => by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, id,
      ← Real.exp_add]
    ring_nf
  -- The exponential moments of a tilted measure are its transform at `s - u`.
  have hmem : ∀ {ρ : Measure ℝ} {u : ℝ}, Integrable (fun E => Real.exp (-(E * (s - u)))) ρ →
      u ∈ integrableExpSet id (ρ.withDensity fun E => w E) := fun hρ => by
    rw [integrableExpSet, mem_ofPred_eq, integrable_withDensity_iff_integrable_smul hw]
    simpa only [hexp] using hρ
  have hmgf : ∀ (ρ : Measure ℝ) (u : ℝ),
      mgf id (ρ.withDensity fun E => w E) u = ∫ E, Real.exp (-(E * (s - u))) ∂ρ := fun ρ u => by
    rw [mgf, integral_withDensity_eq_integral_smul hw]
    simp only [hexp]
  have hlt : ∀ {u : ℝ}, u < 1 → t₀ < s - u := fun hu => by linarith
  have hI : Iio 1 ⊆ integrableExpSet id (μ.withDensity fun E => w E) :=
    fun _ hu => hmem (hμ _ (hlt hu))
  have := TauCeti.isFiniteMeasure_of_zero_mem_integrableExpSet
    (hmem (ρ := ν) (hν _ (hlt (u := 0) one_pos)))
  have htilt : (μ.withDensity fun E => w E) = ν.withDensity fun E => w E :=
    TauCeti.Measure.ext_of_mgf (interior_mono hI (by simp))
      (eventually_of_mem (Iio_mem_nhds one_pos) fun u hu => by
        rw [hmgf, hmgf]
        exact h (hlt hu))
  -- Dividing out the weight recovers the original measures.
  have huntilt : ∀ ρ : Measure ℝ,
      (ρ.withDensity fun E => w E).withDensity (fun E => ENNReal.ofReal (Real.exp (E * s))) =
        ρ := fun ρ => by
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← withDensity_one (μ := ρ)]
    congr 1
    funext E
    rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  rw [← huntilt μ, ← huntilt ν, htilt]

end EpsilonEridani
