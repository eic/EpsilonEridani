/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Basic
public import Mathlib.Probability.Distributions.Beta
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.NonIntegrableExtensions
import EpsilonEridani.Mathematics.Probability.Distributions.BetaExtensions
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# The moments and the inverse moment of a distribution amplitude

At leading order, the large-momentum-transfer limits of the elastic and the two-photon transition
form factors of a pseudoscalar meson depend on its leading-twist distribution amplitude
`φ(u, Q²)` only through the **inverse moment** `∫₀¹ φ(u, Q²) / u du` (and its mirror
`∫₀¹ φ(u, Q²) / (1 - u) du`), where the hard propagators, singular at the endpoints of the unit
interval, are folded with the amplitude.
This file defines the inverse moment, computes it, and records when it is finite.

For the asymptotic amplitude `6 u (1 - u)`, which is the density of the beta distribution with
shape parameters `2` and `2` (`DistributionAmplitude.asymptotic_apply_eq_betaPDFReal`), every mixed
moment is a ratio of beta functions,

  `∫₀¹ u^q (1 - u)^s 6 u (1 - u) du = Β(q + 2, s + 2) / Β(2, 2) = 6 Β(q + 2, s + 2)`,

finite exactly when `q > -2` and `s > -2`. At `q = -1`, `s = 0` this gives the inverse moment
`3`.

For an amplitude given at a scale by a finite Gegenbauer expansion
`6 u (1 - u) ∑_{k < N} a_k C_k^{(3/2)}(2u - 1)`, the inverse moment is finite and equals
`3 ∑_{k < N} (-1)ᵏ a_k`, and its mirror is `3 ∑_{k < N} a_k`, from
`∫₀¹ (1 - u) C_k^{(3/2)}(2u - 1) du = (-1)ᵏ / 2`.

An amplitude that does not vanish at the endpoint has a divergent inverse moment: if `φ(·, Q²)`
is continuous at `0` with `φ(0, Q²) ≠ 0`, then `φ(u, Q²) / u` is not integrable, by comparison
with `1 / u` (`not_integrableOn_div_of_eventually_le_abs`). The flat amplitude `φ(u) = 1` on
`[0, 1]` (`DistributionAmplitude.flat`) is the example: it is a reflection-invariant distribution
amplitude whose even Gegenbauer coefficients `2 (2n + 3) / (3 (n + 1) (n + 2))` decay only like
`1 / n`, and its inverse moment diverges.

## Main definitions

* `DistributionAmplitude.inverseMoment`: the inverse moment `∫₀¹ φ(u, Q²) / u du`.
* `DistributionAmplitude.flat`: the flat amplitude, `1` on the unit interval.

## Main statements

* `DistributionAmplitude.asymptotic_apply_eq_betaPDFReal`: the asymptotic amplitude is the
  `Beta(2, 2)` density, and
  `DistributionAmplitude.setIntegral_Icc_mul_asymptotic_eq_integral_betaMeasure`: integrating
  against it is integrating against `ProbabilityTheory.betaMeasure 2 2`.
* `DistributionAmplitude.setIntegral_Icc_rpow_mul_one_sub_rpow_mul_asymptotic`: the mixed moments
  `6 Β(q + 2, s + 2)` of the asymptotic amplitude, finite exactly when `q > -2` and `s > -2`
  (`DistributionAmplitude.integrableOn_rpow_mul_one_sub_rpow_mul_asymptotic_iff`).
* `DistributionAmplitude.inverseMoment_asymptotic`: the inverse moment of the asymptotic amplitude
  is `3`.
* `DistributionAmplitude.inverseMoment_eq_of_eqOn` and
  `DistributionAmplitude.setIntegral_Icc_div_one_sub_eq_of_eqOn`: the inverse moment of a finite
  Gegenbauer expansion is `3 ∑ (-1)ᵏ a_k`, and its mirror is `3 ∑ a_k`.
* `DistributionAmplitude.not_integrableOn_div_of_continuousWithinAt`: an amplitude continuous and
  non-zero at `u = 0` has a divergent inverse moment; in particular the flat amplitude
  (`DistributionAmplitude.not_integrableOn_div_flat`).

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, for the inverse moment in the pion form factor and in
  the photon-to-pion transition form factor.
* V. L. Chernyak and A. R. Zhitnitsky, *Asymptotic behavior of exclusive processes in QCD*,
  Phys. Rep. **112** (1984) 173, for the inverse moment `3 (1 + a₂ + a₄ + ⋯)` in terms of the
  Gegenbauer coefficients.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open MeasureTheory Polynomial ProbabilityTheory Set Filter Topology

namespace DistributionAmplitude

variable (φ : DistributionAmplitude) {u Q2 : ℝ}

/-! ### The inverse moment -/

/-- The **inverse moment** `∫₀¹ φ(u, Q²) / u du` of a distribution amplitude at the scale `Q²`.
It is meaningful when `u ↦ φ(u, Q²) / u` is integrable on the unit interval, and is `0` by
convention otherwise. -/
def inverseMoment (Q2 : ℝ) : ℝ :=
  ∫ u in Icc (0 : ℝ) 1, φ u Q2 / u

theorem inverseMoment_def (Q2 : ℝ) : φ.inverseMoment Q2 = ∫ u in Icc (0 : ℝ) 1, φ u Q2 / u :=
  (rfl)

/-- `φ(1 - u, Q²) / u` on the line is `φ(v, Q²) / (1 - v)` at `v = 1 - u`. -/
private theorem reflect_div_eq (u Q2 : ℝ) :
    φ.reflect u Q2 / u = (fun v => φ v Q2 / (1 - v)) (1 - u) := by
  simp

/-- The reflected amplitude has an integrable `φ(1 - u, Q²) / u` exactly when `φ(u, Q²) / (1 - u)`
is integrable on the unit interval. -/
theorem integrableOn_reflect_div_iff :
    IntegrableOn (fun u => φ.reflect u Q2 / u) (Icc 0 1) ↔
      IntegrableOn (fun u => φ u Q2 / (1 - u)) (Icc 0 1) := by
  have h₁ : ∀ u ∉ Icc (0 : ℝ) 1, φ.reflect u Q2 / u = 0 := fun u hu => by
    rw [φ.reflect.eq_zero_of_notMem_Icc hu, zero_div]
  have h₂ : ∀ u ∉ Icc (0 : ℝ) 1, φ u Q2 / (1 - u) = 0 := fun u hu => by
    rw [φ.eq_zero_of_notMem_Icc hu, zero_div]
  rw [integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h₁),
    integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h₂)]
  simp_rw [φ.reflect_div_eq]
  exact integrable_comp_sub_left (fun v => φ v Q2 / (1 - v)) 1

/-- **The inverse moment of the reflected amplitude** is the mirror integral
`∫₀¹ φ(u, Q²) / (1 - u) du`. -/
theorem inverseMoment_reflect (Q2 : ℝ) :
    φ.reflect.inverseMoment Q2 = ∫ u in Icc (0 : ℝ) 1, φ u Q2 / (1 - u) := by
  rw [inverseMoment_def,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [φ.reflect.eq_zero_of_notMem_Icc hu, zero_div],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [φ.eq_zero_of_notMem_Icc hu, zero_div]]
  simp_rw [φ.reflect_div_eq]
  exact integral_sub_left_eq_self (fun v => φ v Q2 / (1 - v)) volume 1

/-! ### The moments of the asymptotic amplitude -/

/-- **The asymptotic amplitude is the `Beta(2, 2)` density**: `6 u (1 - u)` on the unit interval,
`0` off it, is `ProbabilityTheory.betaPDFReal 2 2`. -/
theorem asymptotic_apply_eq_betaPDFReal (u Q2 : ℝ) : asymptotic u Q2 = betaPDFReal 2 2 u := by
  rw [asymptotic_apply, betaPDFReal, beta_two_two]
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hu]
    split_ifs with h
    · norm_num
    · -- at the endpoints `6 u (1 - u)` vanishes
      rcases hu.1.eq_or_lt with rfl | hu₀
      · ring
      rcases hu.2.eq_or_lt with rfl | hu₁
      · ring
      exact absurd ⟨hu₀, hu₁⟩ h
  · have h : ¬(0 < u ∧ u < 1) := fun h => hu ⟨h.1.le, h.2.le⟩
    simp [indicator_of_notMem hu, h]

/-- **Integrating against the asymptotic amplitude is integrating against `Beta(2, 2)`.** -/
theorem setIntegral_Icc_mul_asymptotic_eq_integral_betaMeasure (g : ℝ → ℝ) (Q2 : ℝ) :
    ∫ u in Icc (0 : ℝ) 1, g u * asymptotic u Q2 = ∫ u, g u ∂betaMeasure 2 2 := by
  rw [asymptotic.setIntegral_Icc_mul_eq_integral_mul,
    TauCeti.Probability.integral_betaMeasure_eq two_pos two_pos]
  simp_rw [asymptotic_apply_eq_betaPDFReal, smul_eq_mul, mul_comm]

/-- A function is integrable against the asymptotic amplitude on the unit interval exactly when it
is integrable for `Beta(2, 2)`. -/
theorem integrableOn_mul_asymptotic_iff (g : ℝ → ℝ) (Q2 : ℝ) :
    IntegrableOn (fun u => g u * asymptotic u Q2) (Icc 0 1) ↔ Integrable g (betaMeasure 2 2) := by
  rw [TauCeti.Probability.integrable_betaMeasure_iff two_pos two_pos,
    integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 fun u hu => by
      rw [asymptotic.eq_zero_of_notMem_Icc hu, mul_zero])]
  simp_rw [asymptotic_apply_eq_betaPDFReal, smul_eq_mul, mul_comm]

/-- **The mixed moments of the asymptotic amplitude are finite exactly when `q > -2` and
`s > -2`**: `u^q (1 - u)^s 6 u (1 - u)` is integrable on the unit interval if and only if both
endpoint singularities are integrable. -/
theorem integrableOn_rpow_mul_one_sub_rpow_mul_asymptotic_iff {q s : ℝ} (Q2 : ℝ) :
    IntegrableOn (fun u => u ^ q * (1 - u) ^ s * asymptotic u Q2) (Icc 0 1) ↔
      -2 < q ∧ -2 < s := by
  rw [integrableOn_mul_asymptotic_iff (fun u => u ^ q * (1 - u) ^ s),
    TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff two_pos two_pos]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The mixed moments of the asymptotic amplitude as ratios of beta functions**: for `q > -2` and
`s > -2`, `∫₀¹ u^q (1 - u)^s 6 u (1 - u) du = Β(q + 2, s + 2) / Β(2, 2) = 6 Β(q + 2, s + 2)`. -/
theorem setIntegral_Icc_rpow_mul_one_sub_rpow_mul_asymptotic {q s : ℝ} (hq : -2 < q)
    (hs : -2 < s) (Q2 : ℝ) :
    ∫ u in Icc (0 : ℝ) 1, u ^ q * (1 - u) ^ s * asymptotic u Q2 = 6 * beta (q + 2) (s + 2) := by
  rw [setIntegral_Icc_mul_asymptotic_eq_integral_betaMeasure (fun u => u ^ q * (1 - u) ^ s),
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure two_pos two_pos
      (by linarith) (by linarith), beta_two_two, add_comm 2 q, add_comm 2 s]
  ring

/-- The inverse moment of the asymptotic amplitude is finite. -/
theorem integrableOn_div_asymptotic (Q2 : ℝ) :
    IntegrableOn (fun u => asymptotic u Q2 / u) (Icc 0 1) := by
  have h := (integrableOn_rpow_mul_one_sub_rpow_mul_asymptotic_iff (q := -1) (s := 0) Q2).2
    ⟨by norm_num, by norm_num⟩
  simp_rw [Real.rpow_neg_one, Real.rpow_zero, mul_one] at h
  simpa only [div_eq_inv_mul] using h

/-- **The inverse moment of the asymptotic amplitude is `3`**, at every scale. -/
@[simp]
theorem inverseMoment_asymptotic (Q2 : ℝ) : asymptotic.inverseMoment Q2 = 3 := by
  have h := setIntegral_Icc_rpow_mul_one_sub_rpow_mul_asymptotic (q := -1) (s := 0)
    (by norm_num) (by norm_num) Q2
  simp_rw [Real.rpow_neg_one, Real.rpow_zero, mul_one] at h
  rw [inverseMoment_def]
  simp_rw [div_eq_inv_mul]
  rw [h, show (-1 : ℝ) + 2 = 1 by norm_num, zero_add, beta_one_left two_pos]
  norm_num

/-! ### Finite Gegenbauer expansions -/

section Gegenbauer

variable {φ} {N : ℕ} {b : ℕ → ℝ}

/-- On `(0, 1]`, dividing a finite Gegenbauer expansion by `u` removes the factor `u` of the
weight. -/
private theorem eqOn_div_of_eqOn
    (h : EqOn (fun u => φ u Q2)
      (fun u => 6 * u * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1)) :
    EqOn (fun u => φ u Q2 / u)
      (fun u => 6 * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Ioc 0 1) :=
  fun u hu => by
    have hu' : φ u Q2 = _ := h (Ioc_subset_Icc_self hu)
    simp only
    rw [hu', div_eq_iff hu.1.ne']
    ring

/-- **A finite Gegenbauer expansion has a finite inverse moment**: if at the scale `Q²` the
amplitude is `6 u (1 - u) ∑_{k < N} b_k C_k^{(3/2)}(2u - 1)` on the unit interval, then
`φ(u, Q²) / u` is integrable there. -/
theorem integrableOn_div_of_eqOn
    (h : EqOn (fun u => φ u Q2)
      (fun u => 6 * u * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1)) :
    IntegrableOn (fun u => φ u Q2 / u) (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 <|
    ((by fun_prop : Continuous fun u : ℝ => 6 * (1 - u) *
      ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)).integrableOn_Icc
        |>.mono_set Ioc_subset_Icc_self).congr_fun (eqOn_div_of_eqOn h).symm measurableSet_Ioc

/-- **The inverse moment of a finite Gegenbauer expansion**: if at the scale `Q²` the amplitude is
`6 u (1 - u) ∑_{k < N} b_k C_k^{(3/2)}(2u - 1)` on the unit interval, then
`∫₀¹ φ(u, Q²) / u du = 3 ∑_{k < N} (-1)ᵏ aₖ(Q²)`, by
`∫₀¹ (1 - u) C_k^{(3/2)}(2u - 1) du = (-1)ᵏ / 2`. -/
theorem inverseMoment_eq_of_eqOn
    (h : EqOn (fun u => φ u Q2)
      (fun u => 6 * u * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1)) :
    φ.inverseMoment Q2 = 3 * ∑ k ∈ Finset.range N, (-1) ^ k * φ.gegenbauerCoeff k Q2 := by
  have hcoeff : ∀ k ∈ Finset.range N, φ.gegenbauerCoeff k Q2 = b k := fun k hk => by
    simp [φ.gegenbauerCoeff_eq_of_eqOn h k, Finset.mem_range.1 hk]
  rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], inverseMoment_def,
    integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc (eqOn_div_of_eqOn h),
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ∀ u : ℝ, 6 * (1 - u) * (b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) =
      6 * b k * ((1 - u) * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) := fun u => by ring
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_one_sub_mul_gegenbauerThreeHalves_two_mul_sub_one]
  ring

/-- The reflection of a finite Gegenbauer expansion is the expansion with the coefficients
`(-1)ᵏ b_k`, by the parity of `C_k^{(3/2)}`. -/
private theorem eqOn_reflect_of_eqOn
    (h : EqOn (fun u => φ u Q2)
      (fun u => 6 * u * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1)) :
    EqOn (fun u => φ.reflect u Q2)
      (fun u => 6 * u * (1 - u) * ∑ k ∈ Finset.range N,
        (-1) ^ k * b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1) :=
  fun u hu => by
    have hu' : φ (1 - u) Q2 = _ := h (sub_mem_Icc_zero_iff_right.2 hu)
    simp only [reflect_apply] at hu' ⊢
    rw [hu', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, gegenbauerThreeHalves_eval_neg]
    ring

/-- A finite Gegenbauer expansion has a finite mirror inverse moment: `φ(u, Q²) / (1 - u)` is
integrable on the unit interval. -/
theorem integrableOn_div_one_sub_of_eqOn
    (h : EqOn (fun u => φ u Q2)
      (fun u => 6 * u * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1)) :
    IntegrableOn (fun u => φ u Q2 / (1 - u)) (Icc 0 1) :=
  φ.integrableOn_reflect_div_iff.1 (integrableOn_div_of_eqOn (eqOn_reflect_of_eqOn h))

/-- **The mirror inverse moment of a finite Gegenbauer expansion**: if at the scale `Q²` the
amplitude is `6 u (1 - u) ∑_{k < N} b_k C_k^{(3/2)}(2u - 1)` on the unit interval, then
`∫₀¹ φ(u, Q²) / (1 - u) du = 3 ∑_{k < N} aₖ(Q²)`. -/
theorem setIntegral_Icc_div_one_sub_eq_of_eqOn
    (h : EqOn (fun u => φ u Q2)
      (fun u => 6 * u * (1 - u) *
        ∑ k ∈ Finset.range N, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) (Icc 0 1)) :
    ∫ u in Icc (0 : ℝ) 1, φ u Q2 / (1 - u) =
      3 * ∑ k ∈ Finset.range N, φ.gegenbauerCoeff k Q2 := by
  rw [← inverseMoment_reflect, inverseMoment_eq_of_eqOn (eqOn_reflect_of_eqOn h)]
  simp_rw [gegenbauerCoeff_reflect, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

end Gegenbauer

/-! ### Divergence at the endpoints -/

/-- **An amplitude continuous and non-zero at `u = 0` has a divergent inverse moment**: near `0`
it stays above `|φ(0, Q²)| / 2`, so `φ(u, Q²) / u` is not integrable on the unit interval
(`not_integrableOn_div_of_eventually_le_abs`). -/
theorem not_integrableOn_div_of_continuousWithinAt
    (hc : ContinuousWithinAt (fun u => φ u Q2) (Icc 0 1) 0) (h0 : φ 0 Q2 ≠ 0) :
    ¬ IntegrableOn (fun u => φ u Q2 / u) (Icc 0 1) := by
  have hlim : ∀ᶠ u in 𝓝[Icc 0 1] 0, |φ 0 Q2| / 2 < |φ u Q2| :=
    (continuous_abs.continuousAt.comp_continuousWithinAt hc).eventually_const_lt
      (half_lt_self (abs_pos.2 h0))
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  exact not_integrableOn_div_of_eventually_le_abs (by positivity)
    ((hlim.filter_mono hsub).mono fun u hu => hu.le) (hsub self_mem_nhdsWithin)

/-! ### The flat amplitude -/

/-- The **flat amplitude**, `1` on the unit interval and independent of the scale. It is a
distribution amplitude that does not vanish at the endpoints. -/
def flat : DistributionAmplitude where
  toFun u _ := (Icc (0 : ℝ) 1).indicator (fun _ => 1) u
  eq_zero_of_notMem_Icc' _ hu _ := indicator_of_notMem hu _
  integrableOn_Icc' _ :=
    (integrableOn_const (by simp)).congr_fun
      (fun _ hu => (indicator_of_mem hu (fun _ : ℝ => (1 : ℝ))).symm) measurableSet_Icc
  setIntegral_Icc_eq_one' _ := by
    rw [setIntegral_congr_fun measurableSet_Icc fun _ hu =>
      indicator_of_mem hu (fun _ : ℝ => (1 : ℝ))]
    simp

theorem flat_apply (u Q2 : ℝ) : flat u Q2 = (Icc (0 : ℝ) 1).indicator (fun _ => 1) u :=
  (rfl)

@[simp]
theorem flat_apply_of_mem (hu : u ∈ Icc (0 : ℝ) 1) (Q2 : ℝ) : flat u Q2 = 1 := by
  rw [flat_apply, indicator_of_mem hu]

/-- The flat amplitude is reflection invariant. -/
theorem isReflectionInvariant_flat : flat.IsReflectionInvariant := by
  rw [isReflectionInvariant_iff]
  intro u Q2
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [flat_apply_of_mem hu, flat_apply_of_mem (sub_mem_Icc_zero_iff_right.2 hu)]
  · rw [flat.eq_zero_of_notMem_Icc hu, flat.apply_one_sub_eq_zero_of_notMem_Icc hu]

/-- **The Gegenbauer coefficients of the flat amplitude** are
`aₙ = (2n + 3) (1 + (-1)ⁿ) / (3 (n + 1) (n + 2))`: the odd ones vanish and the even ones decay only
like `4 / (3n)`. -/
@[simp]
theorem gegenbauerCoeff_flat (n : ℕ) (Q2 : ℝ) :
    flat.gegenbauerCoeff n Q2 = (2 * n + 3) * (1 + (-1) ^ n) / (3 * (n + 1) * (n + 2)) := by
  rw [gegenbauerCoeff_def, setIntegral_congr_fun measurableSet_Icc fun u hu => by
      rw [flat_apply_of_mem hu, mul_one],
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_gegenbauerThreeHalves_two_mul_sub_one]
  field_simp

/-- **The inverse moment of the flat amplitude diverges.** -/
theorem not_integrableOn_div_flat (Q2 : ℝ) :
    ¬ IntegrableOn (fun u => flat u Q2 / u) (Icc 0 1) :=
  flat.not_integrableOn_div_of_continuousWithinAt
    (continuousWithinAt_const.congr (fun _ hu => flat_apply_of_mem hu Q2)
      (flat_apply_of_mem (left_mem_Icc.2 zero_le_one) Q2))
    (by simp)

end DistributionAmplitude

end Meson
end Particles
end EpsilonEridani
