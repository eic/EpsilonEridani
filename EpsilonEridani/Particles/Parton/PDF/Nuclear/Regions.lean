/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.ValenceCrossing

/-!
# The named regions of the nuclear modification ratio

The words *shadowing*, *antishadowing*, *EMC effect* and *Fermi motion* name regions of
momentum fraction in which a nuclear modification ratio `R_i^A(x, Q²) = f_i^A / f_i^N`
(`NuclearPdf.modificationRatio`) departs from one in a stated direction. This file defines each
as a property of the ratio on an interval whose endpoints are arguments, and nothing else: no
definition mentions multiple scattering, binding, correlated pairs or a medium-modified nucleon.
An explanation of a region is a separate theorem whose conclusion is one of these predicates.

* `NuclearPdf.Shadowing`: `R < 1` on `(0, x₁)`.
* `NuclearPdf.Antishadowing`: `R > 1` on `(x₁, x₂)`.
* `NuclearPdf.EMCDepletion`: `R < 1` on `(x₃, x₄)`, with `x₄ < 1`.
* `NuclearPdf.FermiRise`: `R > 1` on `(x₄, 1)`, with `x₄ < 1`, and `R → ∞` as `x → 1⁻`. The
  divergence is what distinguishes this region from antishadowing; it reflects the free-nucleon
  density vanishing at the kinematic limit `x = 1` while the nuclear one does not.

Regions with opposite signs of departure from one cannot overlap. Hence a shadowing interval ends
before a non-empty antishadowing interval in `x ≥ 0` begins
(`NuclearPdf.Shadowing.le_of_antishadowing`), antishadowing and EMC intervals are disjoint
(`NuclearPdf.Antishadowing.disjoint_of_emcDepletion`), and a non-empty EMC or shadowing interval
ends before the Fermi rise begins (`NuclearPdf.EMCDepletion.le_of_fermiRise`,
`NuclearPdf.Shadowing.le_of_fermiRise`). Together, four regions on non-empty intervals are ordered
`0 < x₁ ≤ x₂ ≤ x₃ ≤ x₄ < 1` unless shadowing ends exactly where the Fermi rise begins
(`NuclearPdf.Shadowing.ordered_of_antishadowing_emcDepletion_fermiRise`). The predicates themselves
say nothing on an empty interval; non-emptiness is a hypothesis of each ordering statement.
Nothing forces the four intervals to cover `(0, 1)`: the gaps between them are where no statement
here constrains the ratio. All four can hold at once
(`NuclearPdf.exists_shadowing_antishadowing_emcDepletion_fermiRise`).

The valence crossing theorem of `EpsilonEridani.Particles.Parton.PDF.Nuclear.ValenceCrossing` turns
suppression into enhancement. Suppose the nucleus carries at most the offset `c_A - c_N`
of valence number beyond `x = 1` (for an isoscalar nucleus against the isoscalar nucleon, with
non-negative valence density, this says it carries none), the reference valence density is
non-negative, and the nuclear valence density vanishes wherever the reference does on `(0, 1]`.
Then the number-weighted deviation `∫_0^1 f_{q_v}^N (R_{q_v}^A - 1) dx` is non-negative. Thus
if the valence ratio lies below one almost everywhere on `(0, 1]` outside a set `s`, and the
reference valence density does not vanish almost everywhere there, the ratio exceeds one on a
subset of `s ∩ (0, 1]` of positive measure
(`NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_pos`). With shadowing on `(0, x₁)`
and suppression on `(x₂, 1)` this is **forced antishadowing** on `(x₁, x₂)`
(`NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_Ioo_pos`); with shadowing alone it
places the enhancement in `(x₁, 1)`
(`NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_Ioo_one_pos`).

The conclusion is a positive-measure statement, not antishadowing on the whole interval: the sum
rule constrains an integral, not the ratio pointwise. Two further limitations are part of the
statement. Suppression must reach the free-nucleon limit `x = 1`: with an EMC depletion on
`(x₃, x₄)` followed by a Fermi rise on `(x₄, 1)`, the compensating enhancement may sit entirely in
the Fermi region. And the nucleus must carry no more valence number beyond `x = 1` than the offset
allows. Otherwise the deficit below `x = 1` can be made up there, and a valence ratio below one
on all of `(0, 1]` is consistent with the number sum rule. The argument is flavour by flavour,
which is why it is made for the valence ratio: the momentum sum rule is summed over flavours and
gives no conclusion for the gluon alone.

## Main definitions

* `NuclearPdf.Shadowing`, `NuclearPdf.Antishadowing`, `NuclearPdf.EMCDepletion`,
  `NuclearPdf.FermiRise`: the four named regions.

## Main statements

* `NuclearPdf.Shadowing.le_of_antishadowing`, `NuclearPdf.Antishadowing.disjoint_of_emcDepletion`,
  `NuclearPdf.EMCDepletion.le_of_fermiRise`, `NuclearPdf.Shadowing.le_of_fermiRise`: regions of
  opposite sign do not overlap.
* `NuclearPdf.Shadowing.ordered_of_antishadowing_emcDepletion_fermiRise`: the regions are ordered.
* `NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_Ioo_pos`: forced antishadowing.
* `NuclearPdf.NumberSumRule.measure_one_lt_modificationRatio_Ioo_one_pos`: shadowing forces
  enhancement in `(x₁, 1)`.
* `NuclearPdf.exists_shadowing_antishadowing_emcDepletion_fermiRise`: the four regions can be
  realised by a single ratio.

## References

* J. J. Aubert *et al.* (European Muon Collaboration), *The ratio of the nucleon structure
  functions `F₂^N` for iron and deuterium*, Phys. Lett. B **123** (1983) 275.
* D. F. Geesaman, K. Saito and A. W. Thomas, *The nuclear EMC effect*, Ann. Rev. Nucl. Part. Sci.
  **45** (1995) 337.
* M. Arneodo, *Nuclear effects in structure functions*, Phys. Rept. **240** (1994) 301.
* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, §2, for the sum-rule bookkeeping.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF
namespace NuclearPdf

open Nuclei Set MeasureTheory Filter Topology

variable {Flavor : Type} {nuc : Nucleus}

/-! ### The four regions -/

section Regions

variable (f : NuclearPdf nuc Flavor) (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)

/-- *Shadowing* on `(0, x₁)`: the modification ratio of flavour `i` against the reference `fN` lies
below one at every momentum fraction `0 < x < x₁`. -/
def Shadowing (x₁ : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 x₁, f.modificationRatio fN i x Q2 < 1

/-- *Antishadowing* on `(x₁, x₂)`: the modification ratio of flavour `i` against the reference `fN`
exceeds one at every momentum fraction `x₁ < x < x₂`. -/
def Antishadowing (x₁ x₂ : ℝ) : Prop :=
  ∀ x ∈ Ioo x₁ x₂, 1 < f.modificationRatio fN i x Q2

/-- The *EMC depletion* on `(x₃, x₄)`: the modification ratio of flavour `i` against the reference
`fN` lies below one at every momentum fraction `x₃ < x < x₄`, an interval ending below the
free-nucleon limit, `x₄ < 1`. -/
def EMCDepletion (x₃ x₄ : ℝ) : Prop :=
  x₄ < 1 ∧ ∀ x ∈ Ioo x₃ x₄, f.modificationRatio fN i x Q2 < 1

/-- The *Fermi rise* above `x₄ < 1`: the modification ratio of flavour `i` against the reference
`fN` exceeds one at every momentum fraction `x₄ < x < 1` and tends to `+∞` as `x → 1⁻`. -/
def FermiRise (x₄ : ℝ) : Prop :=
  x₄ < 1 ∧ (∀ x ∈ Ioo x₄ 1, 1 < f.modificationRatio fN i x Q2) ∧
    Tendsto (fun x => f.modificationRatio fN i x Q2) (𝓝[<] 1) atTop

lemma shadowing_iff (x₁ : ℝ) :
    f.Shadowing fN i Q2 x₁ ↔ ∀ x ∈ Ioo 0 x₁, f.modificationRatio fN i x Q2 < 1 :=
  Iff.rfl

lemma antishadowing_iff (x₁ x₂ : ℝ) :
    f.Antishadowing fN i Q2 x₁ x₂ ↔ ∀ x ∈ Ioo x₁ x₂, 1 < f.modificationRatio fN i x Q2 :=
  Iff.rfl

lemma emcDepletion_iff (x₃ x₄ : ℝ) :
    f.EMCDepletion fN i Q2 x₃ x₄ ↔
      x₄ < 1 ∧ ∀ x ∈ Ioo x₃ x₄, f.modificationRatio fN i x Q2 < 1 :=
  Iff.rfl

lemma fermiRise_iff (x₄ : ℝ) :
    f.FermiRise fN i Q2 x₄ ↔
      x₄ < 1 ∧ (∀ x ∈ Ioo x₄ 1, 1 < f.modificationRatio fN i x Q2) ∧
        Tendsto (fun x => f.modificationRatio fN i x Q2) (𝓝[<] 1) atTop :=
  Iff.rfl

variable {f fN i Q2}

/-- Shadowing on an interval holds on every shorter one. -/
theorem Shadowing.mono {x₁ x₁' : ℝ} (h : f.Shadowing fN i Q2 x₁) (hx : x₁' ≤ x₁) :
    f.Shadowing fN i Q2 x₁' :=
  fun x hx' => h x (Ioo_subset_Ioo_right hx hx')

/-- Antishadowing on an interval holds on every subinterval. -/
theorem Antishadowing.mono {x₁ x₂ x₁' x₂' : ℝ} (h : f.Antishadowing fN i Q2 x₁ x₂)
    (h₁ : x₁ ≤ x₁') (h₂ : x₂' ≤ x₂) : f.Antishadowing fN i Q2 x₁' x₂' :=
  fun x hx => h x (Ioo_subset_Ioo h₁ h₂ hx)

/-- An EMC depletion on an interval holds on every subinterval. -/
theorem EMCDepletion.mono {x₃ x₄ x₃' x₄' : ℝ} (h : f.EMCDepletion fN i Q2 x₃ x₄)
    (h₃ : x₃ ≤ x₃') (h₄ : x₄' ≤ x₄) : f.EMCDepletion fN i Q2 x₃' x₄' :=
  ⟨h₄.trans_lt h.1, fun x hx => h.2 x (Ioo_subset_Ioo h₃ h₄ hx)⟩

/-- A Fermi rise above `x₄` is a Fermi rise above every larger `x₄' < 1`. -/
theorem FermiRise.mono {x₄ x₄' : ℝ} (h : f.FermiRise fN i Q2 x₄) (hx : x₄ ≤ x₄')
    (hx' : x₄' < 1) : f.FermiRise fN i Q2 x₄' :=
  ⟨hx', fun x hx'' => h.2.1 x (Ioo_subset_Ioo_left hx hx''), h.2.2⟩

/-- A shadowing interval ends at or before a non-empty antishadowing interval in `x ≥ 0` begins. -/
theorem Shadowing.le_of_antishadowing {x₁ x₂ x₃ : ℝ} (hs : f.Shadowing fN i Q2 x₁)
    (ha : f.Antishadowing fN i Q2 x₂ x₃) (h₂ : 0 ≤ x₂) (h₂₃ : x₂ < x₃) : x₁ ≤ x₂ := by
  by_contra! h
  obtain ⟨x, hx₂, hx⟩ := exists_between (lt_min h h₂₃)
  exact (hs x ⟨h₂.trans_lt hx₂, hx.trans_le (min_le_left _ _)⟩).not_gt
    (ha x ⟨hx₂, hx.trans_le (min_le_right _ _)⟩)

/-- An antishadowing interval and an EMC depletion interval do not overlap. -/
theorem Antishadowing.disjoint_of_emcDepletion {x₁ x₂ x₃ x₄ : ℝ}
    (ha : f.Antishadowing fN i Q2 x₁ x₂) (he : f.EMCDepletion fN i Q2 x₃ x₄) :
    Disjoint (Ioo x₁ x₂) (Ioo x₃ x₄) :=
  disjoint_left.2 fun x hx hx' => (ha x hx).not_gt (he.2 x hx')

/-- A non-empty EMC depletion interval ends at or before the Fermi rise begins. -/
theorem EMCDepletion.le_of_fermiRise {x₃ x₄ x₄' : ℝ} (he : f.EMCDepletion fN i Q2 x₃ x₄)
    (hF : f.FermiRise fN i Q2 x₄') (h₃₄ : x₃ < x₄) : x₄ ≤ x₄' := by
  by_contra! h
  obtain ⟨x, hx₃, hx⟩ := exists_between (max_lt h₃₄ h)
  exact (he.2 x ⟨(le_max_left _ _).trans_lt hx₃, hx⟩).not_gt
    (hF.2.1 x ⟨(le_max_right _ _).trans_lt hx₃, hx.trans he.1⟩)

/-- A non-empty shadowing interval ends at or before the Fermi rise begins. -/
theorem Shadowing.le_of_fermiRise {x₁ x₄ : ℝ} (hs : f.Shadowing fN i Q2 x₁)
    (hF : f.FermiRise fN i Q2 x₄) (h₁ : 0 < x₁) : x₁ ≤ x₄ := by
  by_contra! h
  obtain ⟨x, hx₄, hx⟩ := exists_between (max_lt (lt_min h₁ zero_lt_one) (lt_min h hF.1))
  exact (hs x ⟨(le_max_left _ _).trans_lt hx₄, hx.trans_le (min_le_left _ _)⟩).not_gt
    (hF.2.1 x ⟨(le_max_right _ _).trans_lt hx₄, hx.trans_le (min_le_right _ _)⟩)

/-- **The regions are ordered.** If the four regions hold on non-empty intervals `(0, x₁)`,
`(x₁, x₂)`, `(x₃, x₄)` and `(x₄, 1)`, and shadowing does not end where the Fermi rise begins, then
`0 < x₁ ≤ x₂ ≤ x₃ ≤ x₄ < 1`. The hypothesis `x₁ ≠ x₄` cannot be dropped: the ratio
`(1/2) / (1 - x)` shows all four regions with `x₁ = x₄ = 1/2`, an EMC depletion on `(3/10, 1/2)`
and antishadowing on `(1/2, 7/10)`, in the reverse order. -/
theorem Shadowing.ordered_of_antishadowing_emcDepletion_fermiRise {x₁ x₂ x₃ x₄ : ℝ}
    (hs : f.Shadowing fN i Q2 x₁) (ha : f.Antishadowing fN i Q2 x₁ x₂)
    (he : f.EMCDepletion fN i Q2 x₃ x₄) (hF : f.FermiRise fN i Q2 x₄) (h₁ : 0 < x₁)
    (h₁₂ : x₁ < x₂) (h₃₄ : x₃ < x₄) (h₁₄ : x₁ ≠ x₄) :
    0 < x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄ ∧ x₄ < 1 := by
  refine ⟨h₁, h₁₂.le, ?_, h₃₄.le, hF.1⟩
  have h₁₄' : x₁ < x₄ := (hs.le_of_fermiRise hF h₁).lt_of_ne h₁₄
  by_contra! h
  obtain ⟨x, hx₁, hx⟩ := exists_between (max_lt (lt_min h₁₂ h₁₄') (lt_min h h₃₄))
  exact (ha x ⟨(le_max_left _ _).trans_lt hx₁, hx.trans_le (min_le_left _ _)⟩).not_gt
    (he.2 x ⟨(le_max_right _ _).trans_lt hx₁, hx.trans_le (min_le_right _ _)⟩)

end Regions

/-! ### Forced enhancement of the valence ratio -/

namespace NumberSumRule

variable {f : NuclearPdf nuc (Species Flavor)} {fN : Pdf Flavor} {i : Flavor} {Q2 cA cN : ℝ}

variable (hf : f.NumberSumRule i Q2 cA) (hN : mellinMoment fN 0 i Q2 = cN)
  (hNi : IntervalIntegrable (fun x => fN i x Q2) volume 0 1)
  (hsupp : ∀ x ∈ Ioc (0 : ℝ) 1, fN i x Q2 = 0 → valenceDensity f.perNucleon i Q2 x = 0)
  (hN0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i x Q2)
  (hc : ∫ x in (1 : ℝ)..nuc.massNumber, valenceDensity f.perNucleon i Q2 x ≤ cA - cN)
include hf hN hNi hsupp hN0 hc

/-- **Forced antishadowing.** Under the hypotheses of the valence crossing theorem, if the valence
ratio `R_{q_v}^A` shows shadowing on `(0, x₁)` with `x₁ ≤ 1`, where the reference valence density
does not vanish almost everywhere, and lies below one on `(x₂, 1)`, then `R_{q_v}^A` exceeds one
on a subset of `(x₁, x₂)` of positive measure. -/
theorem measure_one_lt_modificationRatio_Ioo_pos {x₁ x₂ : ℝ} (hx₁ : x₁ ≤ 1)
    (hshadow : f.valencePdf.Shadowing fN i Q2 x₁)
    (hlarge : ∀ x ∈ Ioo x₂ 1, f.valencePdf.modificationRatio fN i x Q2 < 1)
    (hne : ¬∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) x₁), fN i x Q2 = 0) :
    0 < (volume.restrict (Ioo x₁ x₂)) {x | 1 < f.valencePdf.modificationRatio fN i x Q2} := by
  refine (measure_one_lt_modificationRatio_pos hf hN hNi hsupp hN0 hc ?_ fun h => hne ?_).trans_le
    (Measure.restrict_mono_set volume inter_subset_left _)
  · -- Off `(x₁, x₂)`, the interval `(0, 1]` is covered by the two suppression intervals and the
    -- three points `x₁`, `x₂`, `1`, which are null.
    have hsub : Ioc (0 : ℝ) 1 \ Ioo x₁ x₂ ⊆ (Ioo 0 x₁ ∪ Ioo x₂ 1) ∪ {x₁, x₂, 1} := by
      intro x
      simp only [Set.mem_sdiff, mem_union, mem_Ioc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
      grind
    refine ae_restrict_of_ae_restrict_of_subset hsub ((ae_restrict_union_iff _ _ _).2
      ⟨(ae_restrict_union_iff _ _ _).2 ⟨ae_restrict_of_forall_mem measurableSet_Ioo hshadow,
        ae_restrict_of_forall_mem measurableSet_Ioo hlarge⟩, ?_⟩)
    rw [Measure.restrict_eq_zero.2 ((toFinite _).measure_zero volume), ae_zero]
    exact eventually_bot
  · refine ae_restrict_of_ae_restrict_of_subset (s := Ioo 0 x₁) (fun x hx => ?_) h
    exact ⟨Ioo_subset_Ioc_self (Ioo_subset_Ioo_right hx₁ hx), fun h => h.1.not_gt hx.2⟩

/-- **Shadowing forces enhancement.** Under the hypotheses of the valence crossing theorem, if the
valence ratio `R_{q_v}^A` shows shadowing on `(0, x₁)` with `x₁ ≤ 1`, where the reference valence
density does not vanish almost everywhere, then `R_{q_v}^A` exceeds one on a subset of `(x₁, 1)`
of positive measure. -/
theorem measure_one_lt_modificationRatio_Ioo_one_pos {x₁ : ℝ} (hx₁ : x₁ ≤ 1)
    (hshadow : f.valencePdf.Shadowing fN i Q2 x₁)
    (hne : ¬∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) x₁), fN i x Q2 = 0) :
    0 < (volume.restrict (Ioo x₁ 1)) {x | 1 < f.valencePdf.modificationRatio fN i x Q2} :=
  measure_one_lt_modificationRatio_Ioo_pos hf hN hNi hsupp hN0 hc hx₁ hshadow
    (fun _ hx => (hx.1.not_gt hx.2).elim) hne

end NumberSumRule

/-! ### The four regions realised together -/

/-- The cubic `(x - 1/10)(x - 3/10)(x - 7/10)`, whose sign alternates across the region
boundaries used in `exists_shadowing_antishadowing_emcDepletion_fermiRise`. -/
private def regionCubic (x : ℝ) : ℝ := (x - 1 / 10) * (x - 3 / 10) * (x - 7 / 10)

/-- The reference density `1 - x` on `(0, 1]`. -/
private def regionReference : Pdf Flavor := fun _ x _ => (Ioc (0 : ℝ) 1).indicator (1 - ·) x

/-- A nuclear density `1 - x + regionCubic x` on `(0, 1]`, whose ratio to `regionReference` is
`1 + regionCubic x / (1 - x)`. -/
private def regionPdf (nuc : Nucleus) : NuclearPdf nuc Flavor where
  perNucleon _ x _ := (Ioc (0 : ℝ) 1).indicator (fun x => 1 - x + regionCubic x) x
  perNucleon_eq_zero_of_notMem _ x _ hx := indicator_of_notMem
    (fun (h : x ∈ Ioc (0 : ℝ) 1) => hx ⟨h.1, h.2.trans nuc.one_le_cast_massNumber⟩) _

private lemma modificationRatio_regionPdf {i : Flavor} {x Q2 : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (regionPdf nuc).modificationRatio regionReference i x Q2 = 1 + regionCubic x / (1 - x) := by
  have hx' : x ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hx
  have h1 : 1 - x ≠ 0 := sub_ne_zero.2 hx.2.ne'
  simp only [modificationRatio_def, regionPdf, regionReference, indicator_of_mem hx']
  field_simp

private lemma modificationRatio_regionPdf_lt_one_iff {i : Flavor} {x Q2 : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (regionPdf nuc).modificationRatio regionReference i x Q2 < 1 ↔ regionCubic x < 0 := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  rw [modificationRatio_regionPdf hx, add_lt_iff_neg_left]
  exact ⟨fun h => lt_of_not_ge fun h' => h.not_ge (div_nonneg h' h1.le),
    fun h => div_neg_of_neg_of_pos h h1⟩

private lemma one_lt_modificationRatio_regionPdf_iff {i : Flavor} {x Q2 : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 < (regionPdf nuc).modificationRatio regionReference i x Q2 ↔ 0 < regionCubic x := by
  rw [modificationRatio_regionPdf hx, lt_add_iff_pos_right, div_pos_iff_of_pos_right
    (by linarith [hx.2])]

/-- **The four regions can be realised together.** For every nucleus there are a nuclear density
and a free-nucleon reference whose modification ratio, for every flavour and scale, shows
shadowing on `(0, 1/10)`, antishadowing on `(1/10, 3/10)`, an EMC depletion on `(3/10, 7/10)` and
a Fermi rise above `7/10`. -/
theorem exists_shadowing_antishadowing_emcDepletion_fermiRise (nuc : Nucleus) (Flavor : Type) :
    ∃ (f : NuclearPdf nuc Flavor) (fN : Pdf Flavor), ∀ i Q2,
      f.Shadowing fN i Q2 (1 / 10) ∧ f.Antishadowing fN i Q2 (1 / 10) (3 / 10) ∧
        f.EMCDepletion fN i Q2 (3 / 10) (7 / 10) ∧ f.FermiRise fN i Q2 (7 / 10) := by
  refine ⟨regionPdf nuc, regionReference, fun i Q2 => ⟨fun x hx => ?_, fun x hx => ?_,
    ⟨by norm_num, fun x hx => ?_⟩, by norm_num, fun x hx => ?_, ?_⟩⟩
  · rw [modificationRatio_regionPdf_lt_one_iff ⟨hx.1, by linarith [hx.2]⟩]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2]))
      (by linarith [hx.2])
  · rw [one_lt_modificationRatio_regionPdf_iff ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2]))
      (by linarith [hx.2])
  · rw [modificationRatio_regionPdf_lt_one_iff ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [hx.1]) (by linarith [hx.1]))
      (by linarith [hx.2])
  · rw [one_lt_modificationRatio_regionPdf_iff ⟨by linarith [hx.1], hx.2⟩]
    exact mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.1])) (by linarith [hx.1])
  · -- Near `x = 1` the ratio is `1 + regionCubic x · (1 - x)⁻¹`, with `regionCubic 1 > 0` and
    -- `(1 - x)⁻¹ → ∞`.
    have hcont : Continuous regionCubic := by unfold regionCubic; fun_prop
    have hcubic : Tendsto regionCubic (𝓝[<] 1) (𝓝 (regionCubic 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[<] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
          ((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto 1
        simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 hx
    refine (tendsto_atTop_add_const_left _ 1
      (hcubic.pos_mul_atTop (by norm_num [regionCubic]) hinv)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [modificationRatio_regionPdf hx, div_eq_mul_inv]

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
