/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.NumberSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Ratio

/-!
# The valence crossing theorem

The number sum rule of a nucleus fixes the integral of each valence density
`f_{q_v}^A = f_q^A - f_qbar^A` over `(0, A]` to a count `c_A` per nucleon
(`NuclearPdf.NumberSumRule`): `(2Z + N)/A` for up quarks and `(Z + 2N)/A` for down quarks. A
free-nucleon reference `f_{q_v}^N` has its own count `c_N`, the integral of its valence densities
over the free-nucleon kinematic interval `(0, 1]`. For the isoscalar nucleon `(p + n)/2` it is
`3/2` for both up and down, the average of the free proton's and free neutron's counts
(`Nucleus.upValenceCount_proton`, `Nucleus.upValenceCount_neutron` and their down twins).
Comparing the two constrains the valence modification ratio `R_{q_v}^A = f_{q_v}^A / f_{q_v}^N`
(`NuclearPdf.modificationRatio` of `NuclearPdf.valencePdf`), flavour by flavour.

Where the nuclear valence density vanishes wherever the reference one does on `(0, 1]`, the
comparison is the identity
(`NuclearPdf.NumberSumRule.integral_mul_modificationRatio_sub_one`)

`∫_0^1 f_{q_v}^N (R_{q_v}^A - 1) dx = (c_A - c_N) - ∫_1^A f_{q_v}^A dx`.

The last term is the valence number the nucleus carries beyond the free-nucleon kinematic limit
`x = 1`. For a valence density that is non-negative on `(0, 1]`, the left-hand side is at most the
right-hand side without any condition on where the reference vanishes
(`NuclearPdf.NumberSumRule.integral_mul_modificationRatio_sub_one_le`); for one non-negative on
all of `(0, A]` it is at most the offset `c_A - c_N`
(`NuclearPdf.NumberSumRule.integral_mul_modificationRatio_sub_one_le_sub`), and so at most zero
when `c_A ≤ c_N` (`NuclearPdf.NumberSumRule.integral_mul_modificationRatio_sub_one_nonpos`). The
latter covers every isoscalar nucleus against the isoscalar nucleon, where both counts are `3/2`
(`Nucleus.upValenceCount_of_isIsoscalar`, `Nucleus.downValenceCount_of_isIsoscalar`), and the up
quarks of a neutron-rich nucleus such as lead-208, whose offset is
`145/104 - 3/2 = -11/104` (`Nucleus.upValenceCount_lead208`). Its down quarks have offset
`+11/104`, and the bound then allows a valence ratio above one on average.

This gives the **valence crossing theorem**, for a single flavour and with a nonzero reference
count. With a valence density non-negative on `(0, 1]` and offset at most the valence number
beyond `x = 1`, the valence ratio cannot exceed one almost everywhere on `(0, 1]` wherever the
reference does not vanish
(`NuclearPdf.NumberSumRule.not_forall_ae_one_lt_modificationRatio`). With a non-negative reference,
a nuclear valence density vanishing wherever the reference does on `(0, 1]`, and a valence number
beyond `x = 1` at most the offset, it cannot lie below one almost everywhere on `(0, 1]` either
(`NuclearPdf.NumberSumRule.not_forall_ae_modificationRatio_lt_one`). This second half is the
case `s = ∅` of **forced enhancement**: under the same hypotheses, if the valence ratio lies below
one almost everywhere on `(0, 1] \ s`, where the reference valence density does not vanish almost
everywhere, it exceeds one on a subset of `s ∩ (0, 1]` of positive measure
(`NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_pos`). Unlike the momentum crossing
theorem of `EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule`, which is summed over
flavours, these statements hold for each valence flavour separately.

## Main statements

* `NuclearPdf.NumberSumRule.integral_mul_modificationRatio_sub_one`: the number-weighted deviation
  of the valence ratio from one is the offset minus the valence number beyond `x = 1`.
* `NuclearPdf.NumberSumRule.integral_mul_modificationRatio_sub_one_le_sub`: it is at most the
  offset.
* `NuclearPdf.NumberSumRule.not_forall_ae_one_lt_modificationRatio`,
  `NuclearPdf.NumberSumRule.not_forall_ae_modificationRatio_lt_one`: the valence crossing theorem.
* `NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_pos`: valence suppression off a set
  forces valence enhancement on a positive-measure part of it.

## References

* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, §2, for the sum-rule bookkeeping.
* M. Arneodo, *Nuclear effects in structure functions*, Phys. Rept. **240** (1994) 301.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF
namespace NuclearPdf

open Nuclei Set MeasureTheory

variable {Flavor : Type} {nuc : Nucleus} {f : NuclearPdf nuc (Species Flavor)} {fN : Pdf Flavor}
  {i : Flavor} {Q2 cA cN : ℝ}

namespace NumberSumRule

/-- Under the number sum rule of a nucleus, with an integrable reference valence density on
`(0, 1]`, the number-weighted deviation `f_{q_v}^N (R_{q_v}^A - 1)` of the valence ratio is
integrable on `(0, 1]`. -/
theorem intervalIntegrable_mul_modificationRatio_sub_one (hf : f.NumberSumRule i Q2 cA)
    (hNi : IntervalIntegrable (fun x => fN i x Q2) volume 0 1) :
    IntervalIntegrable (fun x => fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1))
      volume 0 1 := by
  simpa only [one_mul] using
    NuclearPdf.intervalIntegrable_mul_modificationRatio_sub_one (w := fun _ => 1)
    (by simpa only [one_mul] using intervalIntegrable_zero_one hf)
    (by simpa only [one_mul] using hNi)

/-- The valence number `c_N` of the reference, written as an interval integral. -/
private lemma integral_eq (hN : mellinMoment fN 0 i Q2 = cN) :
    ∫ x in (0 : ℝ)..1, fN i x Q2 = cN := by
  simpa only [mellinMoment_eq_intervalIntegral, pow_zero, one_mul] using hN

/-- If the number-weighted deviation of the valence ratio vanishes almost everywhere on `(0, 1]`,
and the ratio differs from one almost everywhere there wherever the reference does not vanish, then
the reference carries no valence number. -/
private lemma mellinMoment_zero_eq_zero
    (hz : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) = 0)
    (hne : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → f.valencePdf.modificationRatio fN i x Q2 ≠ 1) :
    mellinMoment fN 0 i Q2 = 0 := by
  rw [mellinMoment_eq_intervalIntegral]
  refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hz, hne] with x hx hx1
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simp [h0]
  · exact absurd hx (mul_ne_zero h0 (sub_ne_zero.2 (hx1 h0)))

variable (hf : f.NumberSumRule i Q2 cA) (hN : mellinMoment fN 0 i Q2 = cN)
  (hNi : IntervalIntegrable (fun x => fN i x Q2) volume 0 1)
include hf hN hNi

/-- **The valence crossing identity.** Under the number sum rule of a nucleus with count `c_A` and
a free-nucleon reference valence density with valence number `c_N`, where the nuclear valence
density vanishes wherever the reference one does on `(0, 1]`, the number-weighted deviation of
the valence ratio from one over the free-nucleon interval `(0, 1]` is the offset `c_A - c_N` minus
the valence number carried by the nucleus beyond `x = 1`:
`∫_0^1 f_{q_v}^N (R_{q_v}^A - 1) dx = c_A - c_N - ∫_1^A f_{q_v}^A dx`. -/
theorem integral_mul_modificationRatio_sub_one
    (hsupp : ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → valenceDensity f.perNucleon i Q2 x = 0) :
    ∫ x in (0 : ℝ)..1, fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) =
      cA - cN - ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x := by
  have h := NuclearPdf.integral_mul_modificationRatio_sub_one (w := fun _ => 1)
    (by simpa only [one_mul] using intervalIntegrable_zero_one hf)
    (by simpa only [one_mul] using hNi) fun x hx h0 => by
      simpa only [valencePdf_perNucleon_apply, one_mul] using
        hsupp x (by rwa [uIoc_of_le zero_le_one] at hx) h0
  simp only [one_mul, valencePdf_perNucleon_apply] at h
  rw [h, integral_zero_one hf, integral_eq hN]
  ring

/-- **The sharp valence crossing inequality.** Under the number sum rule of a nucleus with count
`c_A` and a free-nucleon reference valence density with valence number `c_N`, with a nuclear
valence density non-negative on `(0, 1]`, the number-weighted deviation of the valence ratio from
one over the free-nucleon interval `(0, 1]` is at most the offset `c_A - c_N` minus the valence
number carried by the nucleus beyond `x = 1`. -/
theorem integral_mul_modificationRatio_sub_one_le
    (hA0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ valenceDensity f.perNucleon i Q2 x) :
    ∫ x in (0 : ℝ)..1, fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) ≤
      cA - cN - ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x := by
  have h := NuclearPdf.integral_mul_modificationRatio_sub_one_le (w := fun _ => 1) zero_le_one
    (by simpa only [one_mul] using intervalIntegrable_zero_one hf)
    (by simpa only [one_mul] using hNi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simpa only [valencePdf_perNucleon_apply, one_mul] using hA0 x hx)
  simp only [one_mul, valencePdf_perNucleon_apply] at h
  rw [integral_zero_one hf, integral_eq hN] at h
  linarith

/-- **The valence crossing inequality with its isospin offset.** Under the number sum rule of a
nucleus with count `c_A` and a free-nucleon reference valence density with valence number `c_N`,
with a nuclear valence density non-negative on `(0, A]`, the number-weighted deviation of the
valence ratio from one over the free-nucleon interval `(0, 1]` is at most the offset:
`∫_0^1 f_{q_v}^N (R_{q_v}^A - 1) dx ≤ c_A - c_N`. -/
theorem integral_mul_modificationRatio_sub_one_le_sub
    (hA0 : ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, 0 ≤ valenceDensity f.perNucleon i Q2 x) :
    ∫ x in (0 : ℝ)..1, fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) ≤ cA - cN := by
  refine (integral_mul_modificationRatio_sub_one_le hf hN hNi fun x hx =>
    hA0 x ⟨hx.1, hx.2.trans nuc.one_le_cast_massNumber⟩).trans (sub_le_self _ ?_)
  exact intervalIntegral.integral_nonneg nuc.one_le_cast_massNumber fun x hx =>
    hA0 x ⟨zero_lt_one.trans_le hx.1, hx.2⟩

/-- **The valence crossing theorem, averaged form.** Under the number sum rule of a nucleus with
count `c_A` and a free-nucleon reference valence density with valence number `c_N ≥ c_A`, with a
nuclear valence density non-negative on `(0, A]`, the number-weighted average of
`R_{q_v}^A - 1` over the free-nucleon interval `(0, 1]` is at most zero:
`∫_0^1 f_{q_v}^N (R_{q_v}^A - 1) dx ≤ 0`. For an isoscalar nucleus against the isoscalar nucleon
both counts are `3/2`. -/
theorem integral_mul_modificationRatio_sub_one_nonpos
    (hA0 : ∀ x ∈ Ioc (0 : ℝ) nuc.massNumber, 0 ≤ valenceDensity f.perNucleon i Q2 x)
    (hc : cA ≤ cN) :
    ∫ x in (0 : ℝ)..1, fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) ≤ 0 :=
  (integral_mul_modificationRatio_sub_one_le_sub hf hN hNi hA0).trans (sub_nonpos.2 hc)

/-- **The valence crossing theorem: the valence ratio cannot exceed one.** Under the number sum
rule of a nucleus with count `c_A` and a free-nucleon reference valence density with nonzero
valence number `c_N`, with a nuclear valence density non-negative on `(0, 1]` and an offset
`c_A - c_N` at most the valence number carried beyond `x = 1`, it is impossible that the valence
ratio `R_{q_v}^A` exceeds one almost everywhere on `(0, 1]` wherever the reference valence
density does not vanish. The offset condition holds for every isoscalar nucleus against the
isoscalar nucleon when the valence density is non-negative on `(1, A]`. -/
theorem not_forall_ae_one_lt_modificationRatio
    (hA0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ valenceDensity f.perNucleon i Q2 x)
    (hc : cA - cN ≤ ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x)
    (hcN : cN ≠ 0) :
    ¬∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      fN i x Q2 ≠ 0 → 1 < f.valencePdf.modificationRatio fN i x Q2 := by
  intro hR
  -- The deviation is non-negative almost everywhere, and its integral is not positive.
  have hpos : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) := by
    filter_upwards [hR, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp [h0]
    have hA : 0 ≤ f.valencePdf.perNucleon i x Q2 := by
      rw [valencePdf_perNucleon_apply]
      exact hA0 x hmem
    exact mul_nonneg (pos_of_one_lt_modificationRatio hA (hx h0)).le (sub_nonneg.2 (hx h0).le)
  have hint : ∫ x in (0 : ℝ)..1,
      fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1) = 0 := by
    refine le_antisymm ((integral_mul_modificationRatio_sub_one_le hf hN hNi hA0).trans ?_) ?_
    · linarith
    · rw [intervalIntegral.integral_of_le zero_le_one]
      exact integral_nonneg_of_ae hpos
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hpos
    (intervalIntegrable_mul_modificationRatio_sub_one hf hNi)).1 hint
  exact hcN (hN ▸ mellinMoment_zero_eq_zero hz (hR.mono fun x hx h0 => (hx h0).ne'))

/-- **Forced enhancement of the valence ratio.** Under the number sum rule of a nucleus with
count `c_A` and a free-nucleon reference valence density with valence number `c_N`, with a
reference valence density non-negative on `(0, 1]`, a nuclear valence density vanishing wherever
the reference one does there, and a valence number carried beyond `x = 1` at most the offset
`c_A - c_N`: if the valence ratio `R_{q_v}^A` lies below one almost everywhere on `(0, 1] \ s`,
where the reference valence density does not vanish almost everywhere, then `R_{q_v}^A` exceeds
one on a subset of `s ∩ (0, 1]` of positive measure. -/
theorem measure_one_lt_modificationRatio_pos
    (hsupp : ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → valenceDensity f.perNucleon i Q2 x = 0)
    (hN0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i x Q2)
    (hc : ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x ≤ cA - cN)
    {s : Set ℝ}
    (hlt : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1 \ s),
      f.valencePdf.modificationRatio fN i x Q2 < 1)
    (hne : ¬∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1 \ s), fN i x Q2 = 0) :
    0 < (volume.restrict (s ∩ Ioc (0 : ℝ) 1))
      {x | 1 < f.valencePdf.modificationRatio fN i x Q2} := by
  refine pos_iff_ne_zero.2 fun h0 => hne ?_
  -- Without enhancement on `s`, the ratio is at most one almost everywhere on `(0, 1]`.
  have hle : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      f.valencePdf.modificationRatio fN i x Q2 ≤ 1 := by
    refine ae_restrict_of_ae_restrict_of_subset (fun x hx => ?_)
      ((ae_restrict_union_iff (s ∩ Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) 1 \ s) _).2
        ⟨?_, hlt.mono fun _ hx => hx.le⟩)
    · by_cases hs : x ∈ s
      exacts [Or.inl ⟨hs, hx⟩, Or.inr ⟨hx, hs⟩]
    · exact ae_iff.2 (by simpa only [not_le] using h0)
  -- So the number-weighted deviation is non-positive there, while its integral is non-negative.
  have hnpos : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ -(fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1)) := by
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hN0 x hmem) (sub_nonpos.2 hx))
  have hint : ∫ x in (0 : ℝ)..1,
      -(fN i x Q2 * (f.valencePdf.modificationRatio fN i x Q2 - 1)) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [intervalIntegral.integral_neg, integral_mul_modificationRatio_sub_one hf hN hNi hsupp]
      linarith
    · rw [intervalIntegral.integral_of_le zero_le_one]
      exact integral_nonneg_of_ae hnpos
  -- Hence the deviation vanishes almost everywhere, and off `s`, where `R < 1`, so does `f^N`.
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnpos
    (intervalIntegrable_mul_modificationRatio_sub_one hf hNi).neg).1 hint
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hz, hlt] with x hx hx1
  simpa [sub_eq_zero, hx1.ne] using hx

/-- **The valence crossing theorem: the valence ratio cannot lie below one.** Under the number
sum rule of a nucleus with count `c_A` and a free-nucleon reference valence density with nonzero
valence number `c_N`, with a reference valence density non-negative on `(0, 1]`, a nuclear valence
density vanishing wherever the reference one does there, and a valence number carried beyond
`x = 1` at most the offset `c_A - c_N`, it is impossible that the valence ratio `R_{q_v}^A` lies
below one almost everywhere on `(0, 1]`. -/
theorem not_forall_ae_modificationRatio_lt_one
    (hsupp : ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → valenceDensity f.perNucleon i Q2 x = 0)
    (hN0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i x Q2)
    (hc : ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x ≤ cA - cN)
    (hcN : cN ≠ 0) :
    ¬∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), f.valencePdf.modificationRatio fN i x Q2 < 1 := by
  intro hR
  -- This is forced enhancement with nowhere left for the enhancement to go.
  refine (measure_one_lt_modificationRatio_pos hf hN hNi hsupp hN0 hc (s := ∅)
    (by simpa only [sdiff_empty] using hR) fun h0 => hcN ?_).ne' (by simp)
  rw [← integral_eq hN, intervalIntegral.integral_of_le zero_le_one]
  exact integral_eq_zero_of_ae (by simpa only [sdiff_empty] using h0 : ∀ᵐ x ∂_, fN i x Q2 = 0)

end NumberSumRule

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
