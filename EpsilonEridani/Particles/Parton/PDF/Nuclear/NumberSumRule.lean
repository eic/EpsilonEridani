/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Basic
public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace

/-!
# Nuclear valence and baryon-number sum rules

For a nucleus of mass number `A = Z + N`, the net numbers of up and down quarks per nucleon
are `(2Z + N)/A` and `(Z + 2N)/A`. These counts specify the integrals of the valence densities
`q - qbar` over `(0, A]`. Integrability is required of the difference itself, allowing sea
densities whose individual zeroth moments diverge. Other flavours have zero net valence in
ordinary nuclei, the hypothesis `NoOtherNetValence` in the baryon-number theorem. Zero net
valence is compatible with a quark-antiquark sea.

The valence combinations use the same support and rescaling as `NuclearPdf`. The number sum
rules in the per-nucleus convention count all nucleons, and at `A = 1` they recover the
free-nucleon rules. Summing the up and down valence numbers, with zero net valence for every
other flavour, gives baryon number one per nucleon. The isoscalar counts are both `3/2`,
and the lead-208 counts are `145/104` and `167/104`.

Under moment-space evolution of the per-nucleus valence densities, a vanishing zeroth-moment
anomalous-dimension row conserves the corresponding per-nucleon valence number. The evolution
statement uses the non-singlet channel of the moment-space system; it presumes the reduction
of the density evolution to that system.

## References

* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, §2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Nuclei
namespace Nucleus

variable (nuc : Nucleus)

/-- Net up-quark count per nucleon, `(2Z + N)/A`. -/
def upValenceCount : ℝ :=
  (2 * (nuc.protonNumber : ℝ) + nuc.neutronNumber) / nuc.massNumber

/-- Net down-quark count per nucleon, `(Z + 2N)/A`. -/
def downValenceCount : ℝ :=
  ((nuc.protonNumber : ℝ) + 2 * nuc.neutronNumber) / nuc.massNumber

lemma upValenceCount_def :
    nuc.upValenceCount = (2 * (nuc.protonNumber : ℝ) + nuc.neutronNumber) / nuc.massNumber :=
  (rfl)

lemma downValenceCount_def :
    nuc.downValenceCount = ((nuc.protonNumber : ℝ) + 2 * nuc.neutronNumber) / nuc.massNumber :=
  (rfl)

/-- The nuclear up and down net valence counts sum to three per nucleon. -/
theorem upValenceCount_add_downValenceCount :
    nuc.upValenceCount + nuc.downValenceCount = 3 := by
  rw [upValenceCount_def, downValenceCount_def, ← add_div, cast_neutronNumber]
  field_simp
  ring

/-- The up count of an isoscalar nucleus is three halves per nucleon. -/
theorem upValenceCount_of_isIsoscalar (h : nuc.IsIsoscalar) :
    nuc.upValenceCount = 3 / 2 := by
  have hz := (nuc.isIsoscalar_iff_cast_protonNumber_div_cast_massNumber_eq_inv_two
    (α := ℝ)).1 h
  have hz' := (div_eq_iff (by simp : (nuc.massNumber : ℝ) ≠ 0)).1 hz
  rw [upValenceCount_def, cast_neutronNumber]
  field_simp
  linarith

/-- The down count of an isoscalar nucleus is three halves per nucleon. -/
theorem downValenceCount_of_isIsoscalar (h : nuc.IsIsoscalar) :
    nuc.downValenceCount = 3 / 2 := by
  have := nuc.upValenceCount_add_downValenceCount
  rw [nuc.upValenceCount_of_isIsoscalar h] at this
  linarith

@[simp] lemma upValenceCount_proton : proton.upValenceCount = 2 := by
  norm_num [upValenceCount_def]

@[simp] lemma downValenceCount_proton : proton.downValenceCount = 1 := by
  norm_num [downValenceCount_def]

@[simp] lemma upValenceCount_neutron : neutron.upValenceCount = 1 := by
  norm_num [upValenceCount_def]

@[simp] lemma downValenceCount_neutron : neutron.downValenceCount = 2 := by
  norm_num [downValenceCount_def]

@[simp] lemma upValenceCount_lead208 : lead208.upValenceCount = 145 / 104 := by
  norm_num [upValenceCount_def]

@[simp] lemma downValenceCount_lead208 : lead208.downValenceCount = 167 / 104 := by
  norm_num [downValenceCount_def]

end Nucleus
end Nuclei

namespace Parton.PDF.NuclearPdf

open Nuclei MeasureTheory Set
open QFT.Factorization.Evolution

variable {Flavor : Type} {nuc : Nucleus} (f : NuclearPdf nuc (Species Flavor))

/-- The signed valence combination of a nuclear PDF, indexed by quark flavour. It inherits the
nuclear support `(0, A]`. -/
def valencePdf : NuclearPdf nuc Flavor where
  perNucleon i x Q2 := valenceDensity f.perNucleon i Q2 x
  perNucleon_eq_zero_of_notMem i x Q2 hx := by
    simp [f.perNucleon_eq_zero_of_notMem _ _ _ hx]

@[simp]
lemma valencePdf_perNucleon_apply (i : Flavor) (x Q2 : ℝ) :
    f.valencePdf.perNucleon i x Q2 = valenceDensity f.perNucleon i Q2 x :=
  (rfl)

/-- Taking the valence combination commutes with the conversion to per-nucleus densities.
Use this lemma to rewrite explicitly to `valenceDensity f.perNucleus`; the existing
`perNucleus_apply` and `valencePdf_perNucleon_apply` simp lemmas expand the left-hand side
with the nuclear rescaling factor outside the signed difference. -/
lemma valencePdf_perNucleus_apply (i : Flavor) (x Q2 : ℝ) :
    f.valencePdf.perNucleus i x Q2 = valenceDensity f.perNucleus i Q2 x := by
  simp [mul_sub]

/-- The net quark number of flavour `i` per nucleon at hard scale `Q2`, computed by integrating
the signed valence density over its nuclear support. -/
def valenceNumber (i : Flavor) (Q2 : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x

lemma valenceNumber_def (i : Flavor) (Q2 : ℝ) :
    f.valenceNumber i Q2 =
      ∫ x in (0 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x :=
  (rfl)

/-- The total valence number in the nucleus is `A` times the valence number per nucleon. -/
theorem mellinMoment_zero_valencePdf_perNucleus (i : Flavor) (Q2 : ℝ) :
    mellinMoment f.valencePdf.perNucleus 0 i Q2 = nuc.massNumber * f.valenceNumber i Q2 := by
  rw [mellinMoment_zero_perNucleus, valenceNumber_def]
  simp only [valencePdf_perNucleon_apply]

/-- The per-nucleus valence density on the unit interval is integrable exactly when the
per-nucleon valence density on the nuclear interval is integrable. -/
theorem intervalIntegrable_valenceDensity_perNucleus_iff (i : Flavor) (Q2 : ℝ) :
    IntervalIntegrable (valenceDensity f.perNucleus i Q2) volume 0 1 ↔
      IntervalIntegrable (valenceDensity f.perNucleon i Q2) volume 0 nuc.massNumber := by
  simpa only [valencePdf_perNucleus_apply, valencePdf_perNucleon_apply, mul_zero, mul_one]
    using f.valencePdf.intervalIntegrable_perNucleus_iff i Q2 0 1

/-- The number sum rule for a specified net valence count per nucleon. The signed difference
must be integrable, even for flavours with zero prescribed count. -/
def NumberSumRule (i : Flavor) (Q2 count : ℝ) : Prop :=
  IntervalIntegrable (valenceDensity f.perNucleon i Q2) volume 0 nuc.massNumber ∧
    f.valenceNumber i Q2 = count

lemma numberSumRule_iff (i : Flavor) (Q2 count : ℝ) :
    f.NumberSumRule i Q2 count ↔
      IntervalIntegrable (valenceDensity f.perNucleon i Q2) volume 0 nuc.massNumber ∧
      f.valenceNumber i Q2 = count :=
  Iff.rfl

/-- For interval-integrable per-nucleon densities, subtracting the antiquark integral from the
quark integral, both taken from zero to the nuclear mass number, gives the net valence count
in the number sum rule. -/
theorem NumberSumRule.of_quark_integral_eq_of_antiquark_integral_eq
    {f : NuclearPdf nuc (Species Flavor)} {i : Flavor} {Q2 q qbar : ℝ}
    (hq : IntervalIntegrable (fun x => f.perNucleon (.quark i) x Q2) volume 0 nuc.massNumber)
    (hqbar : IntervalIntegrable (fun x => f.perNucleon (.antiquark i) x Q2)
      volume 0 nuc.massNumber)
    (h : (∫ x in (0 : ℝ)..nuc.massNumber, f.perNucleon (.quark i) x Q2) = q)
    (hbar : (∫ x in (0 : ℝ)..nuc.massNumber, f.perNucleon (.antiquark i) x Q2) = qbar) :
    f.NumberSumRule i Q2 (q - qbar) := by
  have hdensity : valenceDensity f.perNucleon i Q2 = fun x =>
      f.perNucleon (.quark i) x Q2 - f.perNucleon (.antiquark i) x Q2 :=
    funext fun x => valenceDensity_apply _ i Q2 x
  rw [numberSumRule_iff, valenceNumber_def, hdensity]
  exact ⟨hq.sub hqbar, by rw [intervalIntegral.integral_sub hq hqbar, h, hbar]⟩

/-- A number sum rule supplies integrability of the signed valence density. -/
theorem NumberSumRule.intervalIntegrable {f : NuclearPdf nuc (Species Flavor)}
    {i : Flavor} {Q2 count : ℝ} (h : f.NumberSumRule i Q2 count) :
    IntervalIntegrable (valenceDensity f.perNucleon i Q2) volume 0 nuc.massNumber :=
  ((f.numberSumRule_iff i Q2 count).1 h).1

/-- A number sum rule fixes the per-nucleon valence number to its prescribed count. -/
theorem NumberSumRule.valenceNumber_eq {f : NuclearPdf nuc (Species Flavor)}
    {i : Flavor} {Q2 count : ℝ} (h : f.NumberSumRule i Q2 count) :
    f.valenceNumber i Q2 = count :=
  ((f.numberSumRule_iff i Q2 count).1 h).2

/-- The valence density of a nucleus obeying a number sum rule is integrable on `(0, 1]`. -/
theorem NumberSumRule.intervalIntegrable_zero_one {f : NuclearPdf nuc (Species Flavor)}
    {i : Flavor} {Q2 count : ℝ} (h : f.NumberSumRule i Q2 count) :
    IntervalIntegrable (fun x => f.valencePdf.perNucleon i x Q2) volume 0 1 := by
  simpa only [valencePdf_perNucleon_apply] using h.intervalIntegrable.mono_set
    (uIcc_subset_uIcc_left (by simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one]))

/-- Under a number sum rule, the valence number below the free-nucleon limit `x = 1` is the count
minus the valence number beyond it. -/
theorem NumberSumRule.integral_zero_one {f : NuclearPdf nuc (Species Flavor)}
    {i : Flavor} {Q2 count : ℝ} (h : f.NumberSumRule i Q2 count) :
    ∫ x in (0 : ℝ)..1, valenceDensity f.perNucleon i Q2 x =
      count - ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x := by
  have h1 : (1 : ℝ) ∈ uIcc 0 (nuc.massNumber : ℝ) := by
    simp [uIcc_of_le, nuc.one_le_cast_massNumber, zero_le_one]
  rw [eq_sub_iff_add_eq, intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable.mono_set (uIcc_subset_uIcc_left h1))
    (h.intervalIntegrable.mono_set (uIcc_subset_uIcc_right h1)), ← valenceNumber_def,
    h.valenceNumber_eq]

/-- In the per-nucleus convention the number sum rule counts `A` times the per-nucleon count. -/
theorem numberSumRule_iff_mellinMoment_zero_valencePdf_perNucleus
    (i : Flavor) (Q2 count : ℝ) :
    f.NumberSumRule i Q2 count ↔
      IntervalIntegrable (valenceDensity f.perNucleus i Q2) volume 0 1 ∧
      mellinMoment f.valencePdf.perNucleus 0 i Q2 = nuc.massNumber * count := by
  rw [numberSumRule_iff, intervalIntegrable_valenceDensity_perNucleus_iff,
    mellinMoment_zero_valencePdf_perNucleus, mul_right_inj' (by simp : (nuc.massNumber : ℝ) ≠ 0)]

/-- At `A = 1`, for quarks and antiquarks with individually integrable densities, the valence
number agrees with the free-nucleon API `PDF.valenceNumber`. -/
theorem valenceNumber_eq_of_massNumber_eq_one (h : nuc.massNumber = 1)
    (i : Flavor) (Q2 : ℝ)
    (hq : IntervalIntegrable (fun x => f.perNucleon (.quark i) x Q2) volume 0 1)
    (hqbar : IntervalIntegrable (fun x => f.perNucleon (.antiquark i) x Q2) volume 0 1) :
    f.valenceNumber i Q2 = PDF.valenceNumber f.perNucleon i Q2 := by
  rw [valenceNumber_def, h, Nat.cast_one,
    PDF.valenceNumber_eq_intervalIntegral_valenceDensity hq hqbar]

/-- At `A = 1` the number sum rule is the free-nucleon valence-number prescription, when the
quark and antiquark densities are separately integrable. -/
theorem numberSumRule_iff_valenceNumber_of_massNumber_eq_one (h : nuc.massNumber = 1)
    (i : Flavor) (Q2 count : ℝ)
    (hq : IntervalIntegrable (fun x => f.perNucleon (.quark i) x Q2) volume 0 1)
    (hqbar : IntervalIntegrable (fun x => f.perNucleon (.antiquark i) x Q2) volume 0 1) :
    f.NumberSumRule i Q2 count ↔ PDF.valenceNumber f.perNucleon i Q2 = count := by
  have heq : valenceDensity f.perNucleon i Q2 =
      fun x => f.perNucleon (.quark i) x Q2 - f.perNucleon (.antiquark i) x Q2 :=
    funext (valenceDensity_apply f.perNucleon i Q2)
  have hi : IntervalIntegrable (valenceDensity f.perNucleon i Q2) volume 0 1 := by
    rw [heq]
    exact hq.sub hqbar
  rw [numberSumRule_iff, valenceNumber_eq_of_massNumber_eq_one f h i Q2 hq hqbar,
    h, Nat.cast_one, and_iff_right hi]

/-- The non-up, non-down flavours have integrable valence densities with zero net valence.
This is the number-sum-rule condition used when neglecting intrinsic heavy flavour, and also
allows a sea containing equal net numbers of quarks and antiquarks of any other flavour. -/
def NoOtherNetValence (u d : Flavor) (Q2 : ℝ) : Prop :=
  ∀ i, i ≠ u → i ≠ d → f.NumberSumRule i Q2 0

lemma noOtherNetValence_iff (u d : Flavor) (Q2 : ℝ) :
    f.NoOtherNetValence u d Q2 ↔ ∀ i, i ≠ u → i ≠ d → f.NumberSumRule i Q2 0 :=
  Iff.rfl

/-- When the up and down number sum rules hold and all other flavours have zero net valence,
the nuclear baryon number per nucleon is one. -/
theorem baryonNumber_eq_one [Fintype Flavor] {u d : Flavor} (hud : u ≠ d) (Q2 : ℝ)
    (hu : f.NumberSumRule u Q2 nuc.upValenceCount)
    (hd : f.NumberSumRule d Q2 nuc.downValenceCount)
    (hother : f.NoOtherNetValence u d Q2) :
    (1 / 3 : ℝ) * ∑ i, f.valenceNumber i Q2 = 1 := by
  classical
  have hsum : ∑ i, f.valenceNumber i Q2 =
      ∑ i ∈ ({u, d} : Finset Flavor), f.valenceNumber i Q2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact ((f.noOtherNetValence_iff u d Q2).1 hother i hi.1 hi.2).valenceNumber_eq
  rw [hsum, Finset.sum_insert (by simpa using hud), Finset.sum_singleton,
    hu.valenceNumber_eq, hd.valenceNumber_eq, nuc.upValenceCount_add_downValenceCount]
  norm_num

/-- The per-nucleon valence count is conserved by moment-space evolution if the corresponding
anomalous-dimension row at the valence index vanishes. -/
theorem valenceNumber_eq_of_isMomentSolution [Fintype Flavor] (S : DglapMomentSystem Flavor)
    (hF : IsMomentSolution S valenceMomentIndex (momentVector f.valencePdf.perNucleus 0))
    (i : Flavor) (hrow : ∀ j, S.gamma valenceMomentIndex i j = 0)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    f.valenceNumber i Q1 = f.valenceNumber i Q2 := by
  have h := hF.apply_eq_exp_mul_of_gamma_row_apply_eq_zero_of_ne
    (i := i) (fun j _ => hrow j) (Real.log Q2) (Real.log Q1)
  simp only [hrow, mul_zero, Complex.exp_zero, one_mul, momentVector, Real.exp_log hQ1,
    Real.exp_log hQ2, mellinMoment_zero_valencePdf_perNucleus] at h
  exact mul_left_cancel₀ (by simp : (nuc.massNumber : ℝ) ≠ 0) (Complex.ofReal_injective h)

/-- The number sum rule at one positive scale is preserved at another positive scale under the
non-singlet evolution hypothesis, provided the valence density remains integrable. -/
theorem NumberSumRule.of_isMomentSolution [Fintype Flavor] {S : DglapMomentSystem Flavor}
    {i : Flavor} {Q1 Q2 count : ℝ} {f : NuclearPdf nuc (Species Flavor)}
    (h : f.NumberSumRule i Q1 count)
    (hF : IsMomentSolution S valenceMomentIndex (momentVector f.valencePdf.perNucleus 0))
    (hrow : ∀ j, S.gamma valenceMomentIndex i j = 0)
    (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hi : IntervalIntegrable (valenceDensity f.perNucleon i Q2) volume 0 nuc.massNumber) :
    f.NumberSumRule i Q2 count :=
  (f.numberSumRule_iff i Q2 count).2
    ⟨hi, (f.valenceNumber_eq_of_isMomentSolution S hF i hrow hQ1 hQ2).symm.trans h.valenceNumber_eq⟩

end Parton.PDF.NuclearPdf
end Particles
end EpsilonEridani
