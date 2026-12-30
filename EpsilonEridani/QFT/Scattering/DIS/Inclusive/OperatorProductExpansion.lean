/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Moment
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The operator product expansion for inclusive DIS moments

The operator product expansion relates a weighted structure-function moment to a contraction
of Wilson coefficients with reduced matrix elements over the operators at each spin and twist.
We use `Q2` and `mu2` for the squared hard and renormalization scales. The series is indexed
by the excess twist `k` so that its term has twist `k + 2` and denominator `(√Q2)^k`. The Wilson
coefficient takes both the ratio `Q2 / mu2` and `mu2`, allowing dependence on the renormalization
scale through the running coupling `α_s(μ²)`.

`OPEData.IsMomentExpansion` assumes the convergent expansion of the measured moment and
renormalization-scale independence of each contraction. At spin `n`, callers supply the
weight `x^(n-2)` for `F₂` and `x^(n-1)` for `F₃`. The predicate takes the weight as an independent
parameter. To control the remainder after leading twist, we require vanishing of the twist-three
term and a common summable majorant for the higher-twist terms multiplied by `Q2`. The extra
inverse hard-scale powers beyond twist four can then absorb growth in their contractions.
Pointwise convergence alone gives no uniform rate as `Q² → ∞`.

The parton-model example realizes this interface with only twist two and unit Wilson
coefficients. The moment interpretation of the current-product expansion follows
N. Christ, B. Hasslacher and A. H. Mueller, *Light-cone behavior of perturbation theory*,
Phys. Rev. D **6** (1972), 3543. The example uses `momentF_f2LO_pow` to identify
the reduced matrix elements with charge-weighted Mellin moments.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory
open EpsilonEridani.Particles.Parton.PDF (Pdf mellinMoment)

namespace EpsilonEridani.QFT.Scattering.DIS.Inclusive

/-- Wilson coefficients and reduced matrix elements for one structure-function channel.
The two natural indices are spin and excess twist (twist minus two). -/
structure OPEData where
  /-- The operator basis at each spin and excess twist, allowing, for example, separate
  singlet quark and gluon operators. -/
  OperatorIndex : ℕ → ℕ → Type
  /-- Each operator basis is finite. -/
  operatorFintype : ∀ n k, Fintype (OperatorIndex n k)
  /-- Target-independent coefficient of an operator at `Q²/μ²` and `μ²`, in that order.
  The latter can enter through the running coupling. -/
  wilson (n k : ℕ) : OperatorIndex n k → ℝ → ℝ → ℝ
  /-- Reduced matrix element of an operator for the chosen target at squared scale `μ²`. -/
  reduced (n k : ℕ) : OperatorIndex n k → ℝ → ℝ

attribute [instance] OPEData.operatorFintype

namespace OPEData

/-- The sum of Wilson coefficients times reduced matrix elements over the operator basis. -/
def contraction (D : OPEData) (n k : ℕ) (Q2 mu2 : ℝ) : ℝ :=
  ∑ i, D.wilson n k i (Q2 / mu2) mu2 * D.reduced n k i mu2

/-- The contraction sums the coefficient and matrix-element products at squared scale `mu2`. -/
theorem contraction_def (D : OPEData) (n k : ℕ) (Q2 mu2 : ℝ) :
    D.contraction n k Q2 mu2 =
      ∑ i, D.wilson n k i (Q2 / mu2) mu2 * D.reduced n k i mu2 := (rfl)

/-- The operator contraction with the hard-scale power for twist `k + 2`. -/
def excessTwistTerm (D : OPEData) (n k : ℕ) (Q2 mu2 : ℝ) : ℝ :=
  D.contraction n k Q2 mu2 / (Real.sqrt Q2) ^ k

theorem excessTwistTerm_def (D : OPEData) (n k : ℕ) (Q2 mu2 : ℝ) :
    D.excessTwistTerm n k Q2 mu2 =
      D.contraction n k Q2 mu2 / (Real.sqrt Q2) ^ k := (rfl)

/-- The leading-twist moment is the twist-two operator contraction. -/
def leadingTwistMoment (D : OPEData) (n : ℕ) (Q2 mu2 : ℝ) : ℝ :=
  D.contraction n 0 Q2 mu2

theorem leadingTwistMoment_def (D : OPEData) (n : ℕ) (Q2 mu2 : ℝ) :
    D.leadingTwistMoment n Q2 mu2 = D.contraction n 0 Q2 mu2 := (rfl)

/-- The twist-two term has no inverse power of the hard scale. -/
@[simp] theorem excessTwistTerm_zero (D : OPEData) (n : ℕ) (Q2 mu2 : ℝ) :
    D.excessTwistTerm n 0 Q2 mu2 = D.leadingTwistMoment n Q2 mu2 := by
  simp [excessTwistTerm_def, leadingTwistMoment_def]

/-- The twist-four term carries one inverse power of the squared hard scale. -/
theorem excessTwistTerm_two (D : OPEData) (n : ℕ) {Q2 : ℝ} (hQ2 : 0 ≤ Q2) (mu2 : ℝ) :
    D.excessTwistTerm n 2 Q2 mu2 = D.contraction n 2 Q2 mu2 / Q2 := by
  rw [excessTwistTerm_def, Real.sq_sqrt hQ2]

/-- A convergent moment-space OPE on the squared hard scales `Q2 ≥ Qmin`. The spectral
moment is the interval integral of the structure function against the caller-supplied weight
`w`, which is independent of the spin parameter `n` in this predicate. The series at the
reference renormalization scale `mu2 = 1` determines the series at every positive renormalization
scale by the assumed termwise scale independence. -/
structure IsMomentExpansion (D : OPEData) (n : ℕ) (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (Qmin : ℝ) : Prop where
  threshold_pos : 0 < Qmin
  intervalIntegrable : ∀ Q2, Qmin ≤ Q2 →
    IntervalIntegrable (fun x => w x * F x Q2) volume 0 1
  hasSum_at_one : ∀ Q2, Qmin ≤ Q2 →
    HasSum (fun k => D.excessTwistTerm n k Q2 1) (momentF F w Q2)
  scale_independent : ∀ k Q2, Qmin ≤ Q2 → ∀ mu2 > 0, ∀ nu2 > 0,
    D.contraction n k Q2 mu2 = D.contraction n k Q2 nu2

namespace IsMomentExpansion

variable {D : OPEData} {n : ℕ} {F G : ℝ → ℝ → ℝ} {w v : ℝ → ℝ}
  {Qmin Qmin' Q2 mu2 : ℝ} (h : D.IsMomentExpansion n F w Qmin)

include h

/-- Each twist contribution is independent of the positive renormalization scale. -/
theorem excessTwistTerm_eq (k : ℕ) (hQ2 : Qmin ≤ Q2) (hmu : 0 < mu2) {nu2 : ℝ} (hnu : 0 < nu2) :
    D.excessTwistTerm n k Q2 mu2 = D.excessTwistTerm n k Q2 nu2 := by
  simp only [excessTwistTerm_def, h.scale_independent k Q2 hQ2 mu2 hmu nu2 hnu]

/-- The measured moment sums the twist expansion at every positive renormalization scale. -/
theorem hasSum (hQ2 : Qmin ≤ Q2) (hmu : 0 < mu2) :
    HasSum (fun k => D.excessTwistTerm n k Q2 mu2) (momentF F w Q2) :=
  (h.hasSum_at_one Q2 hQ2).congr_fun fun k => h.excessTwistTerm_eq k hQ2 hmu one_pos

/-- The weighted moment is determined by the Wilson coefficients and matrix elements. -/
theorem momentF_eq_tsum (hQ2 : Qmin ≤ Q2) (hmu : 0 < mu2) :
    momentF F w Q2 = ∑' k, D.excessTwistTerm n k Q2 mu2 :=
  (h.hasSum hQ2 hmu).tsum_eq.symm

/-- Two weighted moments with the same OPE data at spin `n` agree at every `Q2` at or above
both thresholds. -/
theorem momentF_eq (h' : D.IsMomentExpansion n G v Qmin')
    (hQ2 : Qmin ≤ Q2) (hQ2' : Qmin' ≤ Q2) :
    momentF F w Q2 = momentF G v Q2 :=
  (h.hasSum_at_one Q2 hQ2).unique (h'.hasSum_at_one Q2 hQ2')

/-- Leading twist inherits renormalization-scale independence from the twist-two contraction. -/
theorem leadingTwistMoment_eq (hQ2 : Qmin ≤ Q2) (hmu : 0 < mu2)
    {nu2 : ℝ} (hnu : 0 < nu2) :
    D.leadingTwistMoment n Q2 mu2 = D.leadingTwistMoment n Q2 nu2 := by
  simpa only [excessTwistTerm_zero] using h.excessTwistTerm_eq 0 hQ2 hmu hnu

/-- Subtracting the first `N` contributions leaves the sum starting at twist `N + 2`. -/
theorem hasSum_excessTwistTerm_add (hQ2 : Qmin ≤ Q2) (hmu : 0 < mu2) (N : ℕ) :
    HasSum (fun k => D.excessTwistTerm n (k + N) Q2 mu2)
      (momentF F w Q2 - ∑ k ∈ Finset.range N, D.excessTwistTerm n k Q2 mu2) :=
  (hasSum_nat_add_iff' N).2 (h.hasSum hQ2 hmu)

/-- A summable majorant for the norms of the twist-four and higher terms multiplied by `Q2`
bounds the leading-twist remainder by the sum of the majorant divided by `Q2`. -/
theorem norm_momentF_sub_leadingTwistMoment_le (hQ2 : Qmin ≤ Q2) (hmu : 0 < mu2)
    (h₃ : D.excessTwistTerm n 1 Q2 mu2 = 0) {b : ℕ → ℝ} (hb : Summable b)
    (hbound : ∀ k, ‖Q2 * D.excessTwistTerm n (k + 2) Q2 mu2‖ ≤ b k) :
    ‖momentF F w Q2 - D.leadingTwistMoment n Q2 mu2‖ ≤ (∑' k, b k) / Q2 := by
  have hpos : 0 < Q2 := h.threshold_pos.trans_le hQ2
  have hs : HasSum (fun k => D.excessTwistTerm n (k + 2) Q2 mu2)
      (momentF F w Q2 - D.leadingTwistMoment n Q2 mu2) := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₃, add_zero,
      excessTwistTerm_zero] using h.hasSum_excessTwistTerm_add hQ2 hmu 2
  refine hs.norm_le_of_bounded (hb.hasSum.div_const Q2) fun k => (le_div_iff₀ hpos).2 ?_
  simpa only [norm_mul, Real.norm_of_nonneg hpos.le, mul_comm Q2] using hbound k

/-- A common summable majorant for the norms of the twist-four and higher terms multiplied by
`Q2` gives an `O(1/Q²)` leading-twist remainder when twist three eventually vanishes. -/
theorem isBigO_momentF_sub_leadingTwistMoment (hmu : 0 < mu2)
    (h₃ : ∀ᶠ Q2 in atTop, D.excessTwistTerm n 1 Q2 mu2 = 0)
    {b : ℕ → ℝ} (hb : Summable b)
    (hbound : ∀ᶠ Q2 in atTop, ∀ k,
      ‖Q2 * D.excessTwistTerm n (k + 2) Q2 mu2‖ ≤ b k) :
    (fun Q2 => momentF F w Q2 - D.leadingTwistMoment n Q2 mu2)
      =O[atTop] (fun Q2 => (Q2 : ℝ)⁻¹) := by
  refine IsBigO.of_bound (∑' k, b k) ?_
  filter_upwards [eventually_ge_atTop Qmin, h₃, hbound] with Q2 hQ2 h₃' hbound'
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (h.threshold_pos.le.trans hQ2)), ← div_eq_mul_inv]
  exact h.norm_momentF_sub_leadingTwistMoment_le hQ2 hmu h₃' hb hbound'

end IsMomentExpansion

/-- The leading-order parton-model OPE data for `F₂`, with only twist two and a unit Wilson
coefficient. The input density is evaluated at a fixed squared scale `Qref`. -/
def partonModelF2 {ι : Type} [Fintype ι] (e : ι → ℝ) (q : Pdf ι)
    (Qref : ℝ) : OPEData where
  OperatorIndex _ _ := Unit
  operatorFintype _ _ := inferInstance
  wilson _ k _ _ _ := if k = 0 then 1 else 0
  reduced n k _ _ := if k = 0 then ∑ i, e i ^ 2 * mellinMoment q (n - 1) i Qref else 0

/-- The twist-two Wilson coefficient is one in the leading-order parton model. -/
@[simp] theorem wilson_partonModelF2_zero {ι : Type} [Fintype ι] (e : ι → ℝ) (q : Pdf ι)
    (Qref : ℝ) (n : ℕ) (i : (partonModelF2 e q Qref).OperatorIndex n 0) (r mu2 : ℝ) :
    (partonModelF2 e q Qref).wilson n 0 i r mu2 = 1 := by
  simp [partonModelF2]

/-- The twist-two reduced matrix element is the charge-weighted Mellin sum. -/
@[simp] theorem reduced_partonModelF2_zero {ι : Type} [Fintype ι] (e : ι → ℝ) (q : Pdf ι)
    (Qref : ℝ) (n : ℕ) (i : (partonModelF2 e q Qref).OperatorIndex n 0) (mu2 : ℝ) :
    (partonModelF2 e q Qref).reduced n 0 i mu2 =
      ∑ j, e j ^ 2 * mellinMoment q (n - 1) j Qref := by
  simp [partonModelF2]

/-- The contributions above twist two vanish in the leading-order parton model. -/
@[simp] theorem excessTwistTerm_partonModelF2_of_ne_zero {ι : Type} [Fintype ι] (e : ι → ℝ)
    (q : Pdf ι) (n : ℕ) (Qref Q2 mu2 : ℝ) {k : ℕ} (hk : k ≠ 0) :
    (partonModelF2 e q Qref).excessTwistTerm n k Q2 mu2 = 0 := by
  simp [excessTwistTerm_def, contraction_def, partonModelF2, hk]

/-- The leading-twist moment of the parton-model data is the charge-weighted Mellin sum. -/
@[simp] theorem leadingTwistMoment_partonModelF2 {ι : Type} [Fintype ι] (e : ι → ℝ)
    (q : Pdf ι) (n : ℕ) (Qref Q2 mu2 : ℝ) :
    (partonModelF2 e q Qref).leadingTwistMoment n Q2 mu2 =
      ∑ i, e i ^ 2 * mellinMoment q (n - 1) i Qref := by
  simp [leadingTwistMoment_def, contraction_def, partonModelF2]

/-- A parton-model `F₂` realizes the moment expansion at spin `n ≥ 2` when the required
weighted densities are integrable at the fixed scale `Qref`. -/
theorem isMomentExpansion_partonModelF2 {ι : Type} [Fintype ι] (e : ι → ℝ) {q : Pdf ι}
    (Qref : ℝ) {Qmin : ℝ} (hmin : 0 < Qmin) {n : ℕ} (hn : 2 ≤ n)
    (hq : ∀ i, IntervalIntegrable (fun x => x ^ (n - 1) * q i x Qref) volume 0 1) :
    (partonModelF2 e q Qref).IsMomentExpansion n (fun x _ => f2LO e q x Qref)
      (fun x => x ^ (n - 2)) Qmin := by
  have hn' : n - 2 + 1 = n - 1 := by omega
  have hq' (i : ι) : IntervalIntegrable (fun x => x ^ (n - 2 + 1) * q i x Qref) volume 0 1 := by
    simpa only [hn'] using hq i
  refine ⟨hmin, ?_, ?_, ?_⟩
  · intros
    exact intervalIntegrable_pow_mul_f2LO hq' e
  · intro Q2 hQ2
    have hmoment : momentF (fun x _ => f2LO e q x Qref) (fun x => x ^ (n - 2)) Q2 =
        ∑ i, e i ^ 2 * mellinMoment q (n - 1) i Qref := by
      simpa only [momentF_def, hn'] using momentF_f2LO_pow (n := n - 2) hq' e
    rw [hmoment]
    convert hasSum_ite_eq 0 (∑ i, e i ^ 2 * mellinMoment q (n - 1) i Qref) using 1
    ext k
    by_cases hk : k = 0 <;> simp [hk]
  · intros
    simp [contraction_def, partonModelF2]

/- A spin-two example with a logarithmic hard-scale dependence. The factor of `mu2` in the
matrix element cancels the inverse factor in the Wilson coefficient, and the two logarithms
combine to give `log Q2`. -/
example : ∃ D : OPEData, D.IsMomentExpansion 2 (fun _ Q2 => Real.log Q2) 1 1 ∧
    ∀ Q2 mu2, 0 < Q2 → 0 < mu2 → D.leadingTwistMoment 2 Q2 mu2 = Real.log Q2 := by
  let D : OPEData :=
    { OperatorIndex := fun _ _ => Unit
      operatorFintype := fun _ _ => inferInstance
      wilson := fun _ k _ ratio mu2 => if k = 0 then (Real.log ratio + Real.log mu2) / mu2 else 0
      reduced := fun _ _ _ mu2 => mu2 }
  have hcontraction (k : ℕ) {Q2 mu2 : ℝ} (hQ2 : 0 < Q2) (hmu : 0 < mu2) :
      D.contraction 2 k Q2 mu2 =
        if k = 0 then Real.log Q2 else 0 := by
    by_cases hk : k = 0
    · simp [contraction_def, D, hk, Real.log_div hQ2.ne' hmu.ne', hmu.ne']
    · simp [contraction_def, D, hk]
  refine ⟨D, ⟨one_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro Q2 _
    simpa only [Pi.one_apply, one_mul] using
      (intervalIntegrable_const (c := Real.log Q2) (a := 0) (b := 1))
  · intro Q2 hQ2
    have hpos := one_pos.trans_le hQ2
    simp only [momentF_def, Pi.one_apply, one_mul, intervalIntegral.integral_const, sub_zero,
      one_smul]
    refine (hasSum_ite_eq 0 (Real.log Q2)).congr_fun fun k => ?_
    rw [excessTwistTerm_def, hcontraction k hpos one_pos]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  · intro k Q2 hQ2 mu2 hmu nu2 hnu
    have hpos := one_pos.trans_le hQ2
    rw [hcontraction k hpos hmu, hcontraction k hpos hnu]
  · intro Q2 mu2 hQ2 hmu
    simpa [leadingTwistMoment_def] using hcontraction 0 hQ2 hmu

end OPEData
end EpsilonEridani.QFT.Scattering.DIS.Inclusive
