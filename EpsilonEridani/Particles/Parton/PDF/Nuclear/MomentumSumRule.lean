/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace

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

* `NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one`: the momentum-weighted
  deviation of the ratios from one is minus the momentum beyond `x = 1`.
* `NuclearPdf.MomentumSumRule.sum_integral_mul_modificationRatio_sub_one_nonpos`: it is at most
  zero.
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

/-! ### The momentum-weighted deviation of a modification ratio -/

section Flavour

variable {f : NuclearPdf nuc Flavor} {fN : Pdf Flavor} {i : Flavor} {Q2 : ℝ}

variable (f fN i Q2)

/-- At every `x`, the momentum-weighted deviation `x f_i^N (R_i^A - 1)` of a modification ratio
equals `x f_i^N ((x f_i^A) / (x f_i^N) - 1)`, a form built from the two momentum densities. -/
private lemma mul_modificationRatio_sub_one_eq_div (x : ℝ) :
    x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      x * fN i x Q2 * (x * f.perNucleon i x Q2 / (x * fN i x Q2) - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [mul_div_mul_left _ _ hx, modificationRatio_def]

variable {f fN i Q2}

/-- The momentum-weighted deviation `x f_i^N (R_i^A - 1)` of a modification ratio is integrable on
every interval on which both momentum densities `x f_i^A` and `x f_i^N` are. -/
theorem intervalIntegrable_mul_modificationRatio_sub_one {a b : ℝ}
    (hA : IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => x * fN i x Q2) volume a b) :
    IntervalIntegrable (fun x => x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1))
      volume a b := by
  refine (hA.norm.add hN.norm).mono_fun' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · -- Measurability, from the quotient form of the integrand.
    simp_rw [mul_modificationRatio_sub_one_eq_div f fN i Q2]
    have hA' := hA.def'.aestronglyMeasurable.aemeasurable
    have hN' := hN.def'.aestronglyMeasurable.aemeasurable
    exact (hN'.mul ((hA'.div hN').sub_const 1)).aestronglyMeasurable
  · -- The bound `|x f^N (R - 1)| ≤ |x f^A| + |x f^N|`.
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp only [h0, mul_zero, zero_mul, norm_zero]
      positivity
    · -- Beta-reduce both sides of the bound before rewriting.
      dsimp only
      rw [mul_assoc, mul_modificationRatio_sub_one fun h' => absurd h' h0, mul_sub]
      exact norm_sub_le _ _

/-- **The momentum-weighted deviation of a modification ratio.** Where the nuclear density vanishes
whenever the reference one does, the integral of `x f_i^N (R_i^A - 1)` is the difference of the
momenta `∫ x f_i^A - ∫ x f_i^N` carried by the flavour in the nucleus and in the reference. -/
theorem integral_mul_modificationRatio_sub_one {a b : ℝ}
    (hA : IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => x * fN i x Q2) volume a b)
    (h : ∀ x ∈ uIoc a b, fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) :
    ∫ x in a..b, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      (∫ x in a..b, x * f.perNucleon i x Q2) - ∫ x in a..b, x * fN i x Q2 := by
  rw [← intervalIntegral.integral_sub hA hN]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
  rw [mul_assoc, mul_modificationRatio_sub_one (h x hx), mul_sub]

/-- Where the nuclear density is non-negative on `(a, b]`, the integral of `x f_i^N (R_i^A - 1)`
over `(a, b]` is at most the difference of the momenta `∫_a^b x f_i^A - ∫_a^b x f_i^N`. -/
theorem integral_mul_modificationRatio_sub_one_le {a b : ℝ} (hab : a ≤ b)
    (hA : IntervalIntegrable (fun x => x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => x * fN i x Q2) volume a b)
    (h : ∀ x ∈ Ioc a b, 0 ≤ f.perNucleon i x Q2) :
    ∫ x in a..b, x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤
      (∫ x in a..b, x * f.perNucleon i x Q2) - ∫ x in a..b, x * fN i x Q2 := by
  rw [← intervalIntegral.integral_sub hA hN]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_mul_modificationRatio_sub_one hA hN) (hA.sub hN) fun x hx => ?_
  rw [mul_assoc, ← mul_sub]
  rcases le_or_gt x 0 with hx0 | hx0
  · -- For `x ≤ 0` the nuclear density vanishes, and the bound holds with equality.
    rw [mul_modificationRatio_sub_one fun _ =>
      f.perNucleon_eq_zero_of_notMem i x Q2 fun hmem => hx0.not_gt hmem.1]
  · exact mul_le_mul_of_nonneg_left
      (mul_modificationRatio_sub_one_le (h x (Ioo_subset_Ioc_self hx))) hx0.le

end Flavour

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
    (hNi i) fun x hx => hsupp i x (by rwa [uIoc_of_le zero_le_one] at hx)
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
          (intervalIntegrable_zero_one hfi i) (hNi i) (hA0 i)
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
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one (hpos i)
    ((hi i).const_mul s)).1 (hint i)
  rw [mellinMoment_eq_intervalIntegral]
  refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hz, hne i] with x hx hx1
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simp [h0]
  · simpa [hs, sub_ne_zero.2 (hx1 h0), mul_assoc] using hx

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
