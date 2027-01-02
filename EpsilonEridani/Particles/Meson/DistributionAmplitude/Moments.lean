/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Basic
public import Mathlib.Probability.Distributions.Beta
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.NonIntegrableExtensions
import EpsilonEridani.Mathematics.MeasureTheory.UnitIntervalUniform
import EpsilonEridani.Mathematics.Probability.Distributions.BetaExtensions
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
`6 u (1 - u) ∑_{k ∈ S} a_k C_k^{(3/2)}(2u - 1)`, for a finite set `S` of degrees that need not be
consecutive and with the agreement needed only up to null sets, the inverse moment is finite and
equals `3 ∑_{k ∈ S} (-1)ᵏ a_k`, and its mirror is `3 ∑_{k ∈ S} a_k`, from
`∫₀¹ (1 - u) C_k^{(3/2)}(2u - 1) du = (-1)ᵏ / 2`.

An amplitude that does not vanish at the endpoint has a divergent inverse moment: if `φ(·, Q²)`
is continuous at `0` with `φ(0, Q²) ≠ 0`, then `φ(u, Q²) / u` is not integrable, by comparison
with `1 / u` (`not_integrableOn_div_of_continuousWithinAt`). The flat amplitude `φ(u) = 1` on
`[0, 1]` (`DistributionAmplitude.flat`) is the example: it is a reflection-invariant distribution
amplitude whose even Gegenbauer coefficients `2 (2n + 3) / (3 (n + 1) (n + 2))` decay only like
`1 / n`, and its inverse moment diverges.

## Main definitions

* `DistributionAmplitude.inverseMoment`: the inverse moment `∫₀¹ φ(u, Q²) / u du`.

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
* `DistributionAmplitude.inverseMoment_eq_of_ae_eq` and
  `DistributionAmplitude.setIntegral_Icc_div_one_sub_eq_of_ae_eq`: the inverse moment of a finite
  Gegenbauer expansion is `3 ∑ (-1)ᵏ a_k`, and its mirror is `3 ∑ a_k`, for a finite set of degrees
  and an agreement needed only up to null sets.
  `DistributionAmplitude.inverseMoment_ofGegenbauerCoeff` and
  `DistributionAmplitude.setIntegral_Icc_div_one_sub_ofGegenbauerCoeff` are the same for the
  amplitude `DistributionAmplitude.ofGegenbauerCoeff S b` with prescribed coefficients, with the
  unit zeroth term explicit.
* `DistributionAmplitude.not_integrableOn_div_flat`: the flat amplitude, continuous and non-zero
  at `u = 0`, has a divergent inverse moment.

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, for the inverse moment in the pion form factor and in
  the photon-to-pion transition form factor.
* V. L. Chernyak and A. R. Zhitnitsky, *Asymptotic behavior of exclusive processes in QCD*,
  Phys. Rep. **112** (1984) 173, for the inverse moment `3 (1 + a₂ + a₄ + ⋯)` in terms of the
  Gegenbauer coefficients.
* The beta distribution's integrability criterion and mixed moments are those of TauCeti,
  `TauCeti/Probability/Distributions/Beta/Basic.lean`
  (`TauCeti.Probability.integrable_betaMeasure_iff`,
  `TauCeti.Probability.integral_betaMeasure_eq`,
  `TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff`,
  `TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure`), with the beta function
  value `ProbabilityTheory.beta_one_left` from `TauCeti/Analysis/SpecialFunctions/Beta/Basic.lean`.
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
@[simp]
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
  rw [h]
  norm_num [beta_one_left]

/-! ### Finite Gegenbauer expansions -/

section Gegenbauer

variable {φ} {S : Finset ℕ} {b : ℕ → ℝ}

/-- On `(0, 1]`, dividing a finite Gegenbauer expansion by `u` removes the factor `u` of the
weight, up to null sets. -/
private theorem ae_div_of_ae_eq
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) :
    (fun u => φ u Q2 / u) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u =>
      6 * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1) := by
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioc] with u hu hmem
  exact (div_eq_iff hmem.1.ne').2 <| hu.trans (by ring)

/-- **A finite Gegenbauer expansion has a finite inverse moment**: if at the scale `Q²` the
amplitude is `6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` for almost every `u` of the unit
interval, for a finite set `S` of degrees, then `φ(u, Q²) / u` is integrable there. -/
theorem integrableOn_div_of_ae_eq
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) :
    IntegrableOn (fun u => φ u Q2 / u) (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 <|
    ((by fun_prop : Continuous fun u : ℝ => 6 * (1 - u) *
      ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)).integrableOn_Icc
        |>.mono_set Ioc_subset_Icc_self).congr_fun_ae (ae_div_of_ae_eq h).symm

/-- **The inverse moment of a finite Gegenbauer expansion**: if at the scale `Q²` the amplitude is
`6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` for almost every `u` of the unit interval, for a
finite set `S` of degrees, then `∫₀¹ φ(u, Q²) / u du = 3 ∑_{k ∈ S} (-1)ᵏ aₖ(Q²)`, by
`∫₀¹ (1 - u) C_k^{(3/2)}(2u - 1) du = (-1)ᵏ / 2`. -/
theorem inverseMoment_eq_of_ae_eq
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) :
    φ.inverseMoment Q2 = 3 * ∑ k ∈ S, (-1) ^ k * φ.gegenbauerCoeff k Q2 := by
  have hcoeff : ∀ k ∈ S, φ.gegenbauerCoeff k Q2 = b k := fun k hk => by
    rw [φ.gegenbauerCoeff_eq_of_ae_eq h k, ite_eq_left hk]
  rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], inverseMoment_def,
    integral_Icc_eq_integral_Ioc]
  have hint : ∫ u in Ioc (0 : ℝ) 1, φ u Q2 / u =
      ∫ u in Ioc (0 : ℝ) 1, 6 * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1) :=
    integral_congr_ae (ae_div_of_ae_eq h)
  rw [hint, ← intervalIntegral.integral_of_le zero_le_one]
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
`(-1)ᵏ b_k` up to null sets, by the parity of `C_k^{(3/2)}`. -/
private theorem ae_reflect_of_ae_eq
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) :
    (fun u => φ.reflect u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) * ∑ k ∈ S,
        (-1) ^ k * b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1) := by
  filter_upwards [measurePreserving_one_sub_volume_restrict_Icc.quasiMeasurePreserving.ae h]
    with u hu
  have hu' : φ (1 - u) Q2 = 6 * (1 - u) * (1 - (1 - u)) *
      ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * (1 - u) - 1) := hu
  rw [reflect_apply, hu', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- the reflected argument is the negated one, where the parity of `C_k^{(3/2)}` applies
  have harg : 2 * (1 - u) - 1 = -(2 * u - 1) := by ring
  rw [harg, gegenbauerThreeHalves_eval_neg]
  ring

/-- A finite Gegenbauer expansion has a finite mirror inverse moment: if at the scale `Q²` the
amplitude is `6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` for almost every `u` of the unit
interval, then `φ(u, Q²) / (1 - u)` is integrable there. -/
theorem integrableOn_div_one_sub_of_ae_eq
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) :
    IntegrableOn (fun u => φ u Q2 / (1 - u)) (Icc 0 1) :=
  φ.integrableOn_reflect_div_iff.1 (integrableOn_div_of_ae_eq (ae_reflect_of_ae_eq h))

/-- **The mirror inverse moment of a finite Gegenbauer expansion**: if at the scale `Q²` the
amplitude is `6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` for almost every `u` of the unit
interval, for a finite set `S` of degrees, then
`∫₀¹ φ(u, Q²) / (1 - u) du = 3 ∑_{k ∈ S} aₖ(Q²)`. -/
theorem setIntegral_Icc_div_one_sub_eq_of_ae_eq
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) :
    ∫ u in Icc (0 : ℝ) 1, φ u Q2 / (1 - u) =
      3 * ∑ k ∈ S, φ.gegenbauerCoeff k Q2 := by
  rw [← inverseMoment_reflect, inverseMoment_eq_of_ae_eq (ae_reflect_of_ae_eq h)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gegenbauerCoeff_reflect, ← mul_assoc, ← mul_pow]
  norm_num

variable (S) (b : ℕ → ℝ → ℝ) (Q2 : ℝ)

/-- The amplitude `ofGegenbauerCoeff S b` has a finite inverse moment at every scale. -/
theorem integrableOn_div_ofGegenbauerCoeff :
    IntegrableOn (fun u => ofGegenbauerCoeff S b u Q2 / u) (Icc 0 1) :=
  integrableOn_div_of_ae_eq (ofGegenbauerCoeff_ae_eq S b Q2)

/-- **The inverse moment of `ofGegenbauerCoeff S b`** is
`3 (1 + ∑_{k ∈ S, k ≠ 0} (-1)ᵏ b_k(Q²))`, the unit term being the contribution of the zeroth
coefficient. -/
@[simp]
theorem inverseMoment_ofGegenbauerCoeff :
    (ofGegenbauerCoeff S b).inverseMoment Q2 =
      3 * (1 + ∑ k ∈ S.erase 0, (-1) ^ k * b k Q2) := by
  rw [inverseMoment_eq_of_ae_eq (ofGegenbauerCoeff_ae_eq S b Q2),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 S), Finset.erase_insert_eq_erase,
    gegenbauerCoeff_zero, pow_zero, one_mul]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk₀, hkS⟩ := Finset.mem_erase.1 hk
  simp [hk₀, hkS]

/-- The amplitude `ofGegenbauerCoeff S b` has a finite mirror inverse moment at every scale. -/
theorem integrableOn_div_one_sub_ofGegenbauerCoeff :
    IntegrableOn (fun u => ofGegenbauerCoeff S b u Q2 / (1 - u)) (Icc 0 1) :=
  integrableOn_div_one_sub_of_ae_eq (ofGegenbauerCoeff_ae_eq S b Q2)

/-- **The mirror inverse moment of `ofGegenbauerCoeff S b`** is `3 (1 + ∑_{k ∈ S, k ≠ 0} b_k(Q²))`,
the unit term being the contribution of the zeroth coefficient. -/
@[simp]
theorem setIntegral_Icc_div_one_sub_ofGegenbauerCoeff :
    ∫ u in Icc (0 : ℝ) 1, ofGegenbauerCoeff S b u Q2 / (1 - u) =
      3 * (1 + ∑ k ∈ S.erase 0, b k Q2) := by
  rw [← inverseMoment_reflect, reflect_ofGegenbauerCoeff, inverseMoment_ofGegenbauerCoeff]
  simp_rw [← mul_assoc, ← mul_pow]
  norm_num

end Gegenbauer

/-! ### The flat amplitude -/

/-- **The inverse moment of the flat amplitude diverges.** -/
theorem not_integrableOn_div_flat (Q2 : ℝ) :
    ¬ IntegrableOn (fun u => flat u Q2 / u) (Icc 0 1) :=
  not_integrableOn_div_of_continuousWithinAt
    (continuousWithinAt_const.congr (fun _ hu => flat_apply_of_mem hu Q2)
      (flat_apply_of_mem (left_mem_Icc.2 zero_le_one) Q2))
    (by simp) (Icc_mem_nhdsGT zero_lt_one)

end DistributionAmplitude

end Meson
end Particles
end EpsilonEridani
