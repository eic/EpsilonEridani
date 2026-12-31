/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The nuclear momentum sum rule and the momentum-weighted crossing theorem

The partons of a nucleus carry all of its momentum. In the per-nucleon convention of
`NuclearPdf`, where the momentum fraction `x` is relative to the per-nucleon momentum `P_A / A`
and runs over `(0, A]`, this is the **momentum sum rule**
`∑_i ∫_0^A x f_i^A(x, Q²) dx = 1` (`NuclearPdf.MomentumSumRule`). Its right-hand side is one in
the per-nucleus convention as well (`NuclearPdf.momentumSumRule_iff_sum_mellinMoment_perNucleus`),
and for a free nucleon it is the free-nucleon momentum sum rule
`∑_i ∫_0^1 x f_i(x, Q²) dx = 1` of `SumRuleAssumptions`
(`NuclearPdf.momentumSumRule_iff_sum_mellinMoment_perNucleon_of_massNumber_eq_one`).

Under moment-space evolution of the per-nucleus momentum moments, vanishing column sums of the
anomalous-dimension matrix at Mellin index `1` conserve the total momentum between positive hard
scales. The nuclear rescaling lemma transports `Evolution.momentum_sumRule_conserved` to the
per-nucleon convention, giving `NuclearPdf.MomentumSumRule.of_isMomentSolution`.

Comparing the nuclear sum rule with that of a free-nucleon reference `f^N`, whose densities live on
`(0, 1]`, constrains the modification ratios `R_i^A = f_i^A / f_i^N` of
`EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio`. Where the nuclear densities vanish wherever
the reference ones do on `(0, 1]`, the comparison is the identity
(`NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one`)

`∑_i ∫_0^1 x f_i^N(x, Q²) (R_i^A(x, Q²) - 1) dx + ∑_i ∫_1^A x f_i^A(x, Q²) dx = 0`.

The second term is the momentum the nuclear partons carry beyond the free-nucleon kinematic limit
`x = 1`; it has no free-nucleon counterpart. For non-negative nuclear densities, and without any
condition on where the reference densities vanish, the momentum-weighted average of `R - 1` over
`(0, 1]` is at most minus that momentum
(`NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one_le`), and so at most zero
(`NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one_nonpos`).
Equality holds exactly when every nuclear density vanishes almost everywhere beyond `x = 1`
and almost everywhere on the zero set of its reference density on `(0, 1]`
(`NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one_eq_zero_iff`).
In the equality case, for non-negative reference densities, either every ratio is one almost
everywhere on its reference support, or suppression and enhancement each occur on a set of
positive measure
(`NuclearPdf.MomentumSumRule.ae_modificationRatio_eq_one_or_exists_measure_lt_and_gt`).

This gives the **crossing theorem**. With non-negative nuclear densities, the modification ratios
cannot all exceed one almost everywhere on `(0, 1]` wherever the reference densities do not vanish
(`NuclearPdf.MomentumSumRule.not_forall_ae_one_lt_modificationRatio`). If moreover the nuclear
partons carry no momentum beyond `x = 1`, the reference densities are non-negative on `(0, 1]`,
and the nuclear densities vanish wherever the reference ones do there, the ratios cannot all lie
below one almost everywhere either
(`NuclearPdf.MomentumSumRule.not_forall_ae_modificationRatio_lt_one`). The theorem is
flavour-summed: it says nothing about a single flavour, one of which may be suppressed everywhere
while another is enhanced.

The momentum beyond `x = 1` is not a technicality. A deuteron with a single parton flavour, whose
density is half the free one on all of `(0, 1]` and which carries the missing half of its momentum
on `(1, 2]`, satisfies every other hypothesis of the second crossing statement and has ratio
`1 / 2` on all of `(0, 1]`
(`NuclearPdf.exists_momentumSumRule_forall_ae_modificationRatio_lt_one`).

## Main definitions

* `NuclearPdf.MomentumSumRule f Q2`: the per-nucleon momentum sum rule at the scale `Q2`.

## Main statements

* `NuclearPdf.sum_integral_mul_perNucleon_eq_of_isMomentSolution`: the total per-nucleon momentum
  is conserved between positive hard scales under momentum-conserving moment-space evolution.
* `NuclearPdf.MomentumSumRule.of_isMomentSolution`: under the same evolution hypotheses, the
  momentum sum rule at one positive hard scale holds at every positive hard scale.
* `NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one`: the momentum-weighted
  deviation of the ratios from one is minus the momentum beyond `x = 1`.
* `NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one_nonpos`: it is at most
  zero.
* `NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one_eq_zero_iff`: the equality
  case, including the zero sets of the reference densities.
* `NuclearPdf.MomentumSumRule.ae_modificationRatio_eq_one_or_exists_measure_lt_and_gt`: the
  positive-measure crossing dichotomy when the weighted deviation sums to zero.
* `NuclearPdf.MomentumSumRule.not_forall_ae_one_lt_modificationRatio`,
  `NuclearPdf.MomentumSumRule.not_forall_ae_modificationRatio_lt_one`: the crossing theorem.
* `NuclearPdf.exists_momentumSumRule_forall_ae_modificationRatio_lt_one`: without its hypothesis
  on the momentum beyond `x = 1`, the second statement fails.

## References

* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, §2, for the sum-rule bookkeeping.
* M. Arneodo, *Nuclear effects in structure functions*, Phys. Rept. **240** (1994) 301.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open Nuclei Set MeasureTheory

namespace NuclearPdf

variable {Flavor : Type} {nuc : Nucleus}

/-! ### The momentum sum rule -/

section SumRule

variable [Fintype Flavor] (f : NuclearPdf nuc Flavor) (Q2 : ℝ)

/-- The *momentum sum rule* of a nucleus at the scale `Q2`, in the per-nucleon convention: the
partons of all flavours carry the whole per-nucleon momentum,
`∑_i ∫_0^A x f_i^A(x, Q²) dx = 1`. -/
def MomentumSumRule : Prop :=
  ∑ i, ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 = 1

lemma momentumSumRule_iff :
    f.MomentumSumRule Q2 ↔ ∑ i, ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 = 1 :=
  Iff.rfl

/-- **The momentum sum rule in the per-nucleus convention** has the same right-hand side one:
`∑_i ∫_0^1 x_A F_i^A(x_A, Q²) dx_A = 1`. -/
theorem momentumSumRule_iff_sum_mellinMoment_perNucleus :
    f.MomentumSumRule Q2 ↔ ∑ i, mellinMoment f.perNucleus 1 i Q2 = 1 := by
  simp only [momentumSumRule_iff, mellinMoment_one_perNucleus]

/-- For a free nucleon, `A = 1`, the momentum sum rule is the free-nucleon one,
`∑_i ∫_0^1 x f_i(x, Q²) dx = 1`. -/
theorem momentumSumRule_iff_sum_mellinMoment_perNucleon_of_massNumber_eq_one
    (h : nuc.massNumber = 1) :
    f.MomentumSumRule Q2 ↔ ∑ i, mellinMoment f.perNucleon 1 i Q2 = 1 := by
  simp only [momentumSumRule_iff, mellinMoment_eq_intervalIntegral, h, Nat.cast_one, pow_one]

end SumRule

/-! ### Conservation under moment-space evolution -/

section Evolution

open QFT.Factorization.Evolution

variable [Fintype Flavor]

/-- The total per-nucleon momentum moment is conserved between positive hard scales if the
per-nucleus momentum moments solve the moment-space evolution with vanishing column sums. -/
theorem sum_integral_mul_perNucleon_eq_of_isMomentSolution (f : NuclearPdf nuc Flavor)
    {S : DglapMomentSystem Flavor}
    (hF : IsMomentSolution S momentumMomentIndex (momentVector f.perNucleus 1))
    (hcol : ∀ j, ∑ i, S.gamma momentumMomentIndex i j = 0)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    ∑ i, ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q1 =
      ∑ i, ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  have h := momentum_sumRule_conserved S hcol _ hF (Real.log Q1) (Real.log Q2)
  apply Complex.ofReal_injective
  simpa only [momentVector, Real.exp_log hQ1, Real.exp_log hQ2, mellinMoment_one_perNucleus,
    Complex.ofReal_sum] using h

/-- A nuclear momentum sum rule at one positive hard scale holds at another positive scale under
momentum-conserving moment-space evolution. -/
theorem MomentumSumRule.of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {S : DglapMomentSystem Flavor} {Q1 Q2 : ℝ} (h : f.MomentumSumRule Q1)
    (hF : IsMomentSolution S momentumMomentIndex (momentVector f.perNucleus 1))
    (hcol : ∀ j, ∑ i, S.gamma momentumMomentIndex i j = 0)
    (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) : f.MomentumSumRule Q2 := by
  rw [momentumSumRule_iff] at h ⊢
  exact (f.sum_integral_mul_perNucleon_eq_of_isMomentSolution hF hcol hQ1 hQ2).symm.trans h

end Evolution

/-! ### The crossing theorem -/

namespace MomentumSumRule

variable {f : NuclearPdf nuc Flavor} {fN : Pdf Flavor} {Q2 : ℝ}

/-- The momentum densities `x f_i^A` are integrable on `(0, 1]` when they are on `(0, A]`. -/
private lemma intervalIntegrable_zero_one
    (hfi : ∀ i, IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0 nuc.massNumber)
    (i : Flavor) : IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0 1 :=
  (hfi i).mono_set (uIcc_subset_uIcc_left
    (by simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one]))

/-- The momentum-weighted deviations `x f_i^N (R_i^A - 1)` are integrable on `(0, 1]`. -/
private lemma intervalIntegrable_deviation
    (hfi : ∀ i, IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0 nuc.massNumber)
    (hNi : ∀ i, IntervalIntegrable (fun x => x * fN i x Q2) volume 0 1) (i : Flavor) :
    IntervalIntegrable (fun x => x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1))
      volume 0 1 :=
  intervalIntegrable_mul_modificationRatio_sub_one (intervalIntegrable_zero_one hfi i) (hNi i)

variable [Fintype Flavor]

/-- Under the momentum sum rule, the momentum carried below the free-nucleon limit `x = 1` is one
minus the momentum carried beyond it. -/
private lemma sum_integral_zero_one (hf : f.MomentumSumRule Q2)
    (hfi : ∀ i, IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0 nuc.massNumber) :
    ∑ i, ∫ x in (0 : ℝ)..1, x * f.perNucleon i x Q2 =
      1 - ∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_zero_one hfi i) ((hfi i).mono_set ?_)) hf
  exact uIcc_subset_uIcc_right (by simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one])

/-- The free-nucleon momentum sum rule, written as a sum of interval integrals. -/
private lemma sum_integral_eq_one (hN : ∑ i, mellinMoment fN 1 i Q2 = 1) :
    ∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 = 1 := by
  simpa only [mellinMoment_eq_intervalIntegral, pow_one] using hN

/-- The non-negative nuclear momentum carried above unit momentum fraction is zero exactly when
all nuclear densities vanish there almost everywhere. -/
theorem sum_integral_mul_perNucleon_one_massNumber_eq_zero_iff
    (hfi : ∀ i, IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 1 nuc.massNumber)
    (hA0 : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (1 : ℝ) nuc.massNumber), 0 ≤ f.perNucleon i x Q2) :
    (∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2) = 0 ↔
    ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (1 : ℝ) nuc.massNumber), f.perNucleon i x Q2 = 0 := by
  have hn i : ∀ᵐ x ∂volume.restrict (Ioc (1 : ℝ) nuc.massNumber),
      0 ≤ x * f.perNucleon i x Q2 := by
    filter_upwards [hA0 i, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    exact mul_nonneg (zero_le_one.trans hmem.1.le) hx
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [intervalIntegral.integral_of_le nuc.one_le_cast_massNumber]
    exact integral_nonneg_of_ae (hn i)]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr' fun i => ?_
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae nuc.one_le_cast_massNumber
    (hn i) (hfi i)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    exact (mul_eq_zero.mp hx).resolve_left (zero_lt_one.trans hmem.1).ne'
  · filter_upwards [h] with x hx
    simp [hx]

variable (hf : f.MomentumSumRule Q2) (hN : ∑ i, mellinMoment fN 1 i Q2 = 1)
  (hfi : ∀ i, IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0 nuc.massNumber)
  (hNi : ∀ i, IntervalIntegrable (fun x => x * fN i x Q2) volume 0 1)
include hf hN hfi hNi

/-- **The crossing identity.** Under the momentum sum rules of the nucleus and of a free-nucleon
reference, where the nuclear densities vanish wherever the reference ones do on `(0, 1]`, the
momentum-weighted deviation of the modification ratios from one over the free-nucleon support is
minus the momentum carried by the nucleus beyond `x = 1`:
`∑_i ∫_0^1 x f_i^N (R_i^A - 1) dx = -∑_i ∫_1^A x f_i^A dx`. -/
theorem sum_integral_mul_modificationRatio_sub_one
    (hsupp : ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) :
    ∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      -∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  have h i := integral_mul_modificationRatio_sub_one (intervalIntegrable_zero_one hfi i)
    (hNi i) (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx h0 => by
      rw [hsupp i x (by rwa [uIoc_of_le zero_le_one] at hx) h0, mul_zero])
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, sum_integral_zero_one hf hfi,
    sum_integral_eq_one hN]
  ring

/-- **The sharp crossing inequality.** Under the momentum sum rules of the nucleus and of a
free-nucleon reference, with nuclear densities non-negative on `(0, 1]`, the momentum-weighted
deviation of the modification ratios from one over the free-nucleon support is at most minus the
momentum carried by the nucleus beyond `x = 1`. -/
theorem sum_integral_mul_modificationRatio_sub_one_le
    (hA0 : ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ f.perNucleon i x Q2) :
    ∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤
      -∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  calc _ ≤ ∑ i, ((∫ x in (0 : ℝ)..1, x * f.perNucleon i x Q2) - ∫ x in (0 : ℝ)..1, x * fN i x Q2) :=
        Finset.sum_le_sum fun i _ => integral_mul_modificationRatio_sub_one_le zero_le_one
          (intervalIntegrable_zero_one hfi i) (hNi i) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact mul_nonneg hx.1.le (hA0 i x hx))
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_integral_zero_one hf hfi, sum_integral_eq_one hN]
      ring

/-- **The momentum-weighted crossing theorem.** Under the momentum sum rules of the nucleus and of
a free-nucleon reference, with non-negative nuclear densities, the momentum-weighted average of
`R_i^A - 1` over the free-nucleon support is at most zero:
`∑_i ∫_0^1 x f_i^N (R_i^A - 1) dx ≤ 0`. -/
theorem sum_integral_mul_modificationRatio_sub_one_nonpos
    (hA0 : ∀ i x, 0 ≤ f.perNucleon i x Q2) :
    ∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤ 0 := by
  refine (sum_integral_mul_modificationRatio_sub_one_le hf hN hfi hNi fun i x _ => hA0 i x).trans ?_
  refine neg_nonpos.2 (Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg nuc.one_le_cast_massNumber fun x hx => mul_nonneg ?_ (hA0 i x))
  exact zero_le_one.trans hx.1

/-- **Equality in the momentum-weighted crossing theorem.** For nuclear densities non-negative
almost everywhere on `(0, 1]` and `(1, A]`, the total momentum-weighted deviation is zero
precisely when each nuclear density vanishes almost everywhere on `(1, A]` and on the
corresponding reference zero set in `(0, 1]`.
If the nuclear densities vanish almost everywhere on the reference zero sets in `(0, 1]`, this
reduces to the absence of nuclear momentum beyond `x = 1`. -/
theorem sum_integral_mul_modificationRatio_sub_one_eq_zero_iff
    (hA0 : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ f.perNucleon i x Q2)
    (hA1 : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (1 : ℝ) nuc.massNumber), 0 ≤ f.perNucleon i x Q2) :
    (∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) = 0 ↔
    (∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) ∧
    (∀ i, ∀ᵐ x ∂volume.restrict (Ioc (1 : ℝ) nuc.massNumber), f.perNucleon i x Q2 = 0) := by
  have hn i : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ x * f.perNucleon i x Q2 := by
    filter_upwards [hA0 i, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    exact mul_nonneg hmem.1.le hx
  have hle i :
      (∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) ≤
        (∫ x in (0 : ℝ)..1, x * f.perNucleon i x Q2) - ∫ x in (0 : ℝ)..1, x * fN i x Q2 :=
    integral_mul_modificationRatio_sub_one_le zero_le_one (intervalIntegrable_zero_one hfi i)
      (hNi i) (hn i)
  have hsum : ∑ i, ((∫ x in (0 : ℝ)..1, x * f.perNucleon i x Q2) -
      ∫ x in (0 : ℝ)..1, x * fN i x Q2) =
      -∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
    rw [Finset.sum_sub_distrib, sum_integral_zero_one hf hfi, sum_integral_eq_one hN]
    ring
  have hsupport :
      (∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) =
        ∑ i, ((∫ x in (0 : ℝ)..1, x * f.perNucleon i x Q2) -
          ∫ x in (0 : ℝ)..1, x * fN i x Q2) ↔
      ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
        fN i x Q2 = 0 → f.perNucleon i x Q2 = 0 := by
    rw [Finset.sum_eq_sum_iff_of_le fun i _ => hle i]
    simp only [Finset.mem_univ, true_implies]
    apply forall_congr' fun i => ?_
    rw [integral_mul_modificationRatio_sub_one_eq_iff zero_le_one
      (intervalIntegrable_zero_one hfi i) (hNi i) (hn i)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with x hx hmem h0
      exact (mul_eq_zero.mp (hx h0)).resolve_left hmem.1.ne'
    · filter_upwards [h] with x hx h0
      simp [hx h0]
  have htail := sum_integral_mul_perNucleon_one_massNumber_eq_zero_iff
    (fun i => (hfi i).mono_set (uIcc_subset_uIcc_right
      (by simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one])))
    hA1
  constructor
  · intro h
    have hbound := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
    rw [h, hsum] at hbound
    have hz : (∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => by
        rw [intervalIntegral.integral_of_le nuc.one_le_cast_massNumber]
        apply integral_nonneg_of_ae
        filter_upwards [hA1 i, ae_restrict_mem measurableSet_Ioc] with x hx hmem
        exact mul_nonneg (zero_le_one.trans hmem.1.le) hx)
    rw [hz, neg_zero] at hsum
    exact ⟨hsupport.mp (h.trans hsum.symm), htail.mp hz⟩
  · rintro ⟨hs, ht⟩
    rw [hsupport.mpr hs, hsum, htail.mpr ht, neg_zero]

omit hf hN hfi hNi in
/-- If the deviations, multiplied by a common nonzero sign, are non-negative almost everywhere
and have non-positive summed integral, every ratio equals one almost everywhere on the reference
support. -/
private lemma ae_modificationRatio_eq_one_of_signed_nonneg (s : ℝ) (hs : s ≠ 0)
    (hi : ∀ i, IntervalIntegrable (fun x => x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1))
      volume 0 1)
    (hpos : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ s * (x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)))
    (hsum : s * ∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤ 0) :
    ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → f.modificationRatio fN i x Q2 = 1 := by
  -- Each signed integral is non-negative, and their sum is not positive, so each vanishes.
  have hnn j : 0 ≤ ∫ x in (0 : ℝ)..1,
      s * (x * fN j x Q2 * (f.modificationRatio fN j x Q2 - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae (hpos j)
  have hsum' : ∑ j, ∫ x in (0 : ℝ)..1,
      s * (x * fN j x Q2 * (f.modificationRatio fN j x Q2 - 1)) ≤ 0 := by
    simpa only [intervalIntegral.integral_const_mul, Finset.mul_sum] using hsum
  have hint i := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1
    (le_antisymm hsum' (Finset.sum_nonneg fun j _ => hnn j)) i (Finset.mem_univ i)
  intro i
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one (hpos i)
    ((hi i).const_mul s)).1 (hint i)
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioc] with x hx hmem h0
  simpa [hs, h0, hmem.1.ne', sub_eq_zero] using hx

omit hf hN hfi hNi in
/-- If the momentum-weighted deviations of the ratios, multiplied by a common nonzero sign `s`,
are non-negative almost everywhere on `(0, 1]` and have non-positive summed integral, and no ratio
is one almost everywhere on the support of the reference there, then the reference carries no
momentum. -/
private lemma sum_mellinMoment_one_eq_zero (s : ℝ) (hs : s ≠ 0)
    (hi : ∀ i, IntervalIntegrable (fun x => x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1))
      volume 0 1)
    (hpos : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ s * (x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)))
    (hsum : s * ∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤ 0)
    (hne : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → f.modificationRatio fN i x Q2 ≠ 1) :
    ∑ i, mellinMoment fN 1 i Q2 = 0 := by
  have heq := ae_modificationRatio_eq_one_of_signed_nonneg s hs hi hpos hsum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mellinMoment_eq_intervalIntegral]
  refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [heq i, hne i] with x hx hx1
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simp [h0]
  · exact (hx1 h0 (hx h0)).elim

omit hf hN hfi hNi in
/-- **Crossing on the reference support.** If the total momentum-weighted deviation is zero
and the reference densities are non-negative, either every ratio equals one almost everywhere
where its reference density is nonzero, or suppression and enhancement each occur on a set of
positive Lebesgue measure with nonzero reference density, possibly for different flavours. -/
theorem ae_modificationRatio_eq_one_or_exists_measure_lt_and_gt
    (hi : ∀ i, IntervalIntegrable (fun x => x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1))
      volume 0 1)
    (hN0 : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ fN i x Q2)
    (hzero : (∑ i, ∫ x in (0 : ℝ)..1, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) = 0) :
    (∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → f.modificationRatio fN i x Q2 = 1) ∨
    (∃ i, 0 < (volume.restrict (Ioc (0 : ℝ) 1))
      {x | fN i x Q2 ≠ 0 ∧ f.modificationRatio fN i x Q2 < 1}) ∧
    (∃ i, 0 < (volume.restrict (Ioc (0 : ℝ) 1))
      {x | fN i x Q2 ≠ 0 ∧ 1 < f.modificationRatio fN i x Q2}) := by
  by_cases hall : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → f.modificationRatio fN i x Q2 = 1
  · exact Or.inl hall
  refine Or.inr ⟨?_, ?_⟩
  · by_contra! h
    apply hall
    refine ae_modificationRatio_eq_one_of_signed_nonneg 1 one_ne_zero
      hi (fun i => ?_) (by simp [hzero])
    have hR : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
        fN i x Q2 ≠ 0 → 1 ≤ f.modificationRatio fN i x Q2 := by
      rw [ae_iff]
      simpa only [not_imp, not_le, nonpos_iff_eq_zero] using h i
    filter_upwards [hR, hN0 i, ae_restrict_mem measurableSet_Ioc] with x hx hn hmem
    rw [one_mul]
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp [h0]
    exact mul_nonneg (mul_nonneg hmem.1.le hn) (sub_nonneg.mpr (hx h0))
  · by_contra! h
    apply hall
    refine ae_modificationRatio_eq_one_of_signed_nonneg (-1) (by norm_num)
      hi (fun i => ?_) (by simp [hzero])
    have hR : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
        fN i x Q2 ≠ 0 → f.modificationRatio fN i x Q2 ≤ 1 := by
      rw [ae_iff]
      simpa only [not_imp, not_le, nonpos_iff_eq_zero] using h i
    filter_upwards [hR, hN0 i, ae_restrict_mem measurableSet_Ioc] with x hx hn hmem
    rw [neg_one_mul, neg_nonneg]
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp [h0]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hmem.1.le hn)
      (sub_nonpos.mpr (hx h0))

/-- **The crossing theorem: the ratios cannot all exceed one.** Under the momentum sum rules of the
nucleus and of a free-nucleon reference, with non-negative nuclear densities, it is impossible that
every modification ratio `R_i^A` exceeds one almost everywhere on `(0, 1]` wherever the reference
density `f_i^N` does not vanish, that is, almost everywhere with respect to the momentum
distribution `x f_i^N(x) dx` of the free nucleon. -/
theorem not_forall_ae_one_lt_modificationRatio (hA0 : ∀ i x, 0 ≤ f.perNucleon i x Q2) :
    ¬∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → 1 < f.modificationRatio fN i x Q2 := by
  intro hR
  have hnonpos := sum_integral_mul_modificationRatio_sub_one_nonpos hf hN hfi hNi hA0
  have hpos i : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ 1 * (x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) := by
    filter_upwards [hR i, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    rw [one_mul]
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp [h0]
    exact mul_nonneg (mul_nonneg hmem.1.le (pos_of_one_lt_modificationRatio (hA0 i x) (hx h0)).le)
      (sub_nonneg.2 (hx h0).le)
  have h0 := sum_mellinMoment_one_eq_zero 1 one_ne_zero (intervalIntegrable_deviation hfi hNi)
    hpos (by simpa using hnonpos) fun i => (hR i).mono fun x hx h0 => (hx h0).ne'
  rw [hN] at h0
  exact one_ne_zero h0

/-- **The crossing theorem: the ratios cannot all lie below one.** Under the momentum sum rules of
the nucleus and of a free-nucleon reference, with non-negative reference densities on `(0, 1]`,
nuclear densities vanishing wherever the reference ones do there, and no nuclear momentum beyond
`x = 1`, it is impossible that every modification ratio `R_i^A` lies below one almost everywhere on
the free-nucleon support `(0, 1]`. -/
theorem not_forall_ae_modificationRatio_lt_one
    (hsupp : ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → f.perNucleon i x Q2 = 0)
    (hN0 : ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i x Q2)
    (h1 : ∑ i, ∫ x in (1 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 = 0) :
    ¬∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), f.modificationRatio fN i x Q2 < 1 := by
  intro hR
  have hpos i : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ -1 * (x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) := by
    filter_upwards [hR i, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    rw [neg_one_mul, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hmem.1.le (hN0 i x hmem))
      (sub_nonpos.2 hx.le)
  have h0 := sum_mellinMoment_one_eq_zero (-1) (by norm_num)
    (intervalIntegrable_deviation hfi hNi) hpos
    (by rw [sum_integral_mul_modificationRatio_sub_one hf hN hfi hNi hsupp, h1]; simp)
    fun i => (hR i).mono fun x hx _ => hx.ne
  rw [hN] at h0
  exact one_ne_zero h0

end MomentumSumRule

/-! ### Momentum beyond the free-nucleon limit

A deuteron with a single parton flavour, whose density is `1` on `(0, 1]` and `1 / 3` on
`(1, 2]`, against a free nucleon whose density is `2` on `(0, 1]`. Both carry unit momentum, and
the ratio is `1 / 2` on all of `(0, 1]`: half of the deuteron's momentum sits beyond `x = 1`. -/

/-- The free-nucleon density `2` on `(0, 1]`. -/
private def halfReference : Pdf Unit := fun _ x _ => if x ∈ Ioc (0 : ℝ) 1 then 2 else 0

/-- The deuteron density `1` on `(0, 1]` and `1 / 3` on `(1, 2]`. -/
private def halfDeuteron : NuclearPdf Nucleus.deuteron Unit where
  perNucleon _ x _ := if x ∈ Ioc (0 : ℝ) 1 then 1 else if x ∈ Ioc (1 : ℝ) 2 then 1 / 3 else 0
  perNucleon_eq_zero_of_notMem _ x _ hx := by
    rw [Nucleus.deuteron_massNumber, Nat.cast_ofNat] at hx
    have h1 : x ∉ Ioc (0 : ℝ) 1 := fun h => hx ⟨h.1, h.2.trans one_le_two⟩
    have h2 : x ∉ Ioc (1 : ℝ) 2 := fun h => hx ⟨zero_lt_one.trans h.1, h.2⟩
    simp [h1, h2]

private lemma halfDeuteron_of_mem_left {x Q2 : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (i : Unit) :
    halfDeuteron.perNucleon i x Q2 = 1 := by
  simp only [halfDeuteron, hx, ↓reduceIte]

private lemma halfDeuteron_of_mem_right {x Q2 : ℝ} (hx : x ∈ Ioc (1 : ℝ) 2) (i : Unit) :
    halfDeuteron.perNucleon i x Q2 = 1 / 3 := by
  have h1 : x ∉ Ioc (0 : ℝ) 1 := fun h => (not_le.2 hx.1) h.2
  simp only [halfDeuteron, h1, hx, ↓reduceIte]

private lemma halfReference_of_mem {x Q2 : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (i : Unit) :
    halfReference i x Q2 = 2 := by
  simp only [halfReference, hx, ↓reduceIte]

private lemma intervalIntegrable_halfDeuteron (Q2 : ℝ) (i : Unit) :
    IntervalIntegrable (fun x => x * halfDeuteron.perNucleon i x Q2) volume 0
      (Nucleus.deuteron.massNumber : ℝ) := by
  rw [Nucleus.deuteron_massNumber, Nat.cast_ofNat]
  refine IntervalIntegrable.trans (b := 1) ?_ ?_
  · refine (intervalIntegrable_congr fun x hx => ?_).2 (continuous_id.intervalIntegrable 0 1)
    rw [uIoc_of_le zero_le_one] at hx
    simp [halfDeuteron_of_mem_left hx]
  · refine (intervalIntegrable_congr fun x hx => ?_).2
      ((continuous_id.div_const 3).intervalIntegrable 1 2)
    rw [uIoc_of_le one_le_two] at hx
    simp [halfDeuteron_of_mem_right hx, div_eq_mul_inv]

private lemma momentumSumRule_halfDeuteron (Q2 : ℝ) : halfDeuteron.MomentumSumRule Q2 := by
  have hi := intervalIntegrable_halfDeuteron Q2 ()
  rw [Nucleus.deuteron_massNumber, Nat.cast_ofNat] at hi
  rw [momentumSumRule_iff, Fintype.sum_unique, Nucleus.deuteron_massNumber, Nat.cast_ofNat,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (hi.mono_set (uIcc_subset_uIcc_left (by simp [uIcc_of_le])))
      (hi.mono_set (uIcc_subset_uIcc_right (by simp [uIcc_of_le])))]
  have h01 : ∫ x in (0 : ℝ)..1, x * halfDeuteron.perNucleon default x Q2 = ∫ x in (0 : ℝ)..1, x :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [halfDeuteron_of_mem_left hx, mul_one])
  have h12 : ∫ x in (1 : ℝ)..2, x * halfDeuteron.perNucleon default x Q2 =
      ∫ x in (1 : ℝ)..2, x / 3 :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
      rw [uIoc_of_le one_le_two] at hx
      rw [halfDeuteron_of_mem_right hx, mul_one_div])
  rw [h01, h12, intervalIntegral.integral_div, integral_id, integral_id]
  norm_num

private lemma sum_mellinMoment_halfReference (Q2 : ℝ) :
    ∑ i, mellinMoment halfReference 1 i Q2 = 1 := by
  rw [Fintype.sum_unique, mellinMoment_eq_intervalIntegral]
  have h : ∫ x in (0 : ℝ)..1, x ^ 1 * halfReference default x Q2 = ∫ x in (0 : ℝ)..1, 2 * x :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [halfReference_of_mem hx, pow_one, mul_comm])
  rw [h, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- **The momentum beyond `x = 1` cannot be dropped from the crossing theorem.** There are
non-negative deuteron densities and free-nucleon densities, satisfying every hypothesis of
`NuclearPdf.MomentumSumRule.not_forall_ae_modificationRatio_lt_one` except the absence of momentum
beyond `x = 1`, whose single modification ratio lies below one on all of `(0, 1]`. -/
theorem exists_momentumSumRule_forall_ae_modificationRatio_lt_one (Q2 : ℝ) :
    ∃ (f : NuclearPdf Nucleus.deuteron Unit) (fN : Pdf Unit),
      f.MomentumSumRule Q2 ∧ ∑ i, mellinMoment fN 1 i Q2 = 1 ∧
      (∀ i, IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume 0
        (Nucleus.deuteron.massNumber : ℝ)) ∧
      (∀ i, IntervalIntegrable (fun x => x * fN i x Q2) volume 0 1) ∧
      (∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) ∧
      (∀ i x, 0 ≤ f.perNucleon i x Q2) ∧ (∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i x Q2) ∧
      ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), f.modificationRatio fN i x Q2 < 1 := by
  refine ⟨halfDeuteron, halfReference, momentumSumRule_halfDeuteron Q2,
    sum_mellinMoment_halfReference Q2, intervalIntegrable_halfDeuteron Q2, fun i => ?_,
    fun i x hx h => by simp [halfReference_of_mem hx] at h, fun i x => ?_,
    fun i x hx => by simp [halfReference_of_mem hx], fun i => ?_⟩
  · refine (intervalIntegrable_congr fun x hx => ?_).2
      ((continuous_const_mul (2 : ℝ)).intervalIntegrable 0 1)
    rw [uIoc_of_le zero_le_one] at hx
    rw [halfReference_of_mem hx, mul_comm]
  · simp only [halfDeuteron]
    split_ifs <;> norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [modificationRatio_def, halfDeuteron_of_mem_left hx, halfReference_of_mem hx]
    norm_num

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
