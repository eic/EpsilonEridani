/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.ValenceCrossing
import TauCeti.Topology.Algebra.Order.Field

/-!
# The named regions of the nuclear modification ratio

The words *shadowing*, *antishadowing*, *EMC effect* and *Fermi motion* name regions of
momentum fraction in which a nuclear modification ratio `R_i^A(x, Q²) = f_i^A / f_i^N`
(`NuclearPdf.modificationRatio`) departs from one in a stated direction. This file defines each
as a property of a function `R : ℝ → ℝ` on an interval whose endpoints are arguments, to be
applied to the ratio `fun x => f.modificationRatio fN i x Q2`, and nothing else: no definition
mentions multiple scattering, binding, correlated pairs or a medium-modified nucleon.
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
* S. J. Brodsky and H. J. Lu, *Shadowing and antishadowing of nuclear structure functions*,
  Phys. Rev. Lett. **64** (1990) 1342, for the sum-rule argument that shadowing forces
  antishadowing.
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

variable (R : ℝ → ℝ)

/-- *Shadowing* on `(0, x₁)`: the ratio `R`, typically a modification ratio
`fun x => f.modificationRatio fN i x Q2`, lies below one at every momentum fraction `0 < x < x₁`. -/
def Shadowing (x₁ : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 x₁, R x < 1

/-- *Antishadowing* on `(x₁, x₂)`: the ratio `R` exceeds one at every momentum fraction
`x₁ < x < x₂`. -/
def Antishadowing (x₁ x₂ : ℝ) : Prop :=
  ∀ x ∈ Ioo x₁ x₂, 1 < R x

/-- The *EMC depletion* on `(x₃, x₄)`: the ratio `R` lies below one at every momentum fraction
`x₃ < x < x₄`, an interval ending below the free-nucleon limit, `x₄ < 1`. -/
def EMCDepletion (x₃ x₄ : ℝ) : Prop :=
  x₄ < 1 ∧ ∀ x ∈ Ioo x₃ x₄, R x < 1

/-- The *Fermi rise* above `x₄ < 1`: the ratio `R` exceeds one at every momentum fraction
`x₄ < x < 1` and tends to `+∞` as `x → 1⁻`. -/
def FermiRise (x₄ : ℝ) : Prop :=
  x₄ < 1 ∧ (∀ x ∈ Ioo x₄ 1, 1 < R x) ∧ Tendsto R (𝓝[<] 1) atTop

lemma shadowing_iff (x₁ : ℝ) : Shadowing R x₁ ↔ ∀ x ∈ Ioo 0 x₁, R x < 1 :=
  Iff.rfl

lemma antishadowing_iff (x₁ x₂ : ℝ) : Antishadowing R x₁ x₂ ↔ ∀ x ∈ Ioo x₁ x₂, 1 < R x :=
  Iff.rfl

lemma emcDepletion_iff (x₃ x₄ : ℝ) :
    EMCDepletion R x₃ x₄ ↔ x₄ < 1 ∧ ∀ x ∈ Ioo x₃ x₄, R x < 1 :=
  Iff.rfl

lemma fermiRise_iff (x₄ : ℝ) :
    FermiRise R x₄ ↔ x₄ < 1 ∧ (∀ x ∈ Ioo x₄ 1, 1 < R x) ∧ Tendsto R (𝓝[<] 1) atTop :=
  Iff.rfl

variable {R}

/-- Shadowing on an interval holds on every shorter one. -/
theorem Shadowing.mono {x₁ x₁' : ℝ} (h : Shadowing R x₁) (hx : x₁' ≤ x₁) :
    Shadowing R x₁' :=
  fun x hx' => h x (Ioo_subset_Ioo_right hx hx')

/-- Antishadowing on an interval holds on every subinterval. -/
theorem Antishadowing.mono {x₁ x₂ x₁' x₂' : ℝ} (h : Antishadowing R x₁ x₂)
    (h₁ : x₁ ≤ x₁') (h₂ : x₂' ≤ x₂) : Antishadowing R x₁' x₂' :=
  fun x hx => h x (Ioo_subset_Ioo h₁ h₂ hx)

/-- An EMC depletion on an interval holds on every subinterval. -/
theorem EMCDepletion.mono {x₃ x₄ x₃' x₄' : ℝ} (h : EMCDepletion R x₃ x₄)
    (h₃ : x₃ ≤ x₃') (h₄ : x₄' ≤ x₄) : EMCDepletion R x₃' x₄' :=
  ⟨h₄.trans_lt h.1, fun x hx => h.2 x (Ioo_subset_Ioo h₃ h₄ hx)⟩

/-- A Fermi rise above `x₄` is a Fermi rise above every larger `x₄' < 1`. -/
theorem FermiRise.mono {x₄ x₄' : ℝ} (h : FermiRise R x₄) (hx : x₄ ≤ x₄')
    (hx' : x₄' < 1) : FermiRise R x₄' :=
  ⟨hx', fun x hx'' => h.2.1 x (Ioo_subset_Ioo_left hx hx''), h.2.2⟩

/-- An interval on which `R` lies below one and an interval on which it exceeds one do not
overlap. -/
private lemma disjoint_Ioo_of_lt_one_of_one_lt {a b c d : ℝ} (hlt : ∀ x ∈ Ioo a b, R x < 1)
    (hgt : ∀ x ∈ Ioo c d, 1 < R x) : Disjoint (Ioo a b) (Ioo c d) :=
  disjoint_left.2 fun x hx hx' => (hlt x hx).not_gt (hgt x hx')

/-- A shadowing interval ends at or before a non-empty antishadowing interval in `x ≥ 0` begins. -/
theorem Shadowing.le_of_antishadowing {x₁ x₂ x₃ : ℝ} (hs : Shadowing R x₁)
    (ha : Antishadowing R x₂ x₃) (h₂ : 0 ≤ x₂) (h₂₃ : x₂ < x₃) : x₁ ≤ x₂ := by
  have := Ioo_disjoint_Ioo.1 (disjoint_Ioo_of_lt_one_of_one_lt hs ha)
  grind

/-- An antishadowing interval and an EMC depletion interval do not overlap. -/
theorem Antishadowing.disjoint_of_emcDepletion {x₁ x₂ x₃ x₄ : ℝ}
    (ha : Antishadowing R x₁ x₂) (he : EMCDepletion R x₃ x₄) :
    Disjoint (Ioo x₁ x₂) (Ioo x₃ x₄) :=
  (disjoint_Ioo_of_lt_one_of_one_lt he.2 ha).symm

/-- A non-empty EMC depletion interval ends at or before the Fermi rise begins. -/
theorem EMCDepletion.le_of_fermiRise {x₃ x₄ x₄' : ℝ} (he : EMCDepletion R x₃ x₄)
    (hF : FermiRise R x₄') (h₃₄ : x₃ < x₄) : x₄ ≤ x₄' := by
  have := Ioo_disjoint_Ioo.1 (disjoint_Ioo_of_lt_one_of_one_lt he.2 hF.2.1)
  grind [he.1]

/-- A non-empty shadowing interval ends at or before the Fermi rise begins. -/
theorem Shadowing.le_of_fermiRise {x₁ x₄ : ℝ} (hs : Shadowing R x₁)
    (hF : FermiRise R x₄) (h₁ : 0 < x₁) : x₁ ≤ x₄ := by
  have := Ioo_disjoint_Ioo.1 (disjoint_Ioo_of_lt_one_of_one_lt hs hF.2.1)
  grind [hF.1]

/-- **The regions are ordered.** If the four regions hold on non-empty intervals `(0, x₁)`,
`(x₁, x₂)`, `(x₃, x₄)` and `(x₄, 1)`, and shadowing does not end where the Fermi rise begins, then
`0 < x₁ ≤ x₂ ≤ x₃ ≤ x₄ < 1`. The hypothesis `x₁ ≠ x₄` cannot be dropped: the ratio
`(1/2) / (1 - x)` shows all four regions with `x₁ = x₄ = 1/2`, an EMC depletion on `(3/10, 1/2)`
and antishadowing on `(1/2, 7/10)`, in the reverse order. -/
theorem Shadowing.ordered_of_antishadowing_emcDepletion_fermiRise {x₁ x₂ x₃ x₄ : ℝ}
    (hs : Shadowing R x₁) (ha : Antishadowing R x₁ x₂)
    (he : EMCDepletion R x₃ x₄) (hF : FermiRise R x₄) (h₁ : 0 < x₁)
    (h₁₂ : x₁ < x₂) (h₃₄ : x₃ < x₄) (h₁₄ : x₁ ≠ x₄) :
    0 < x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄ ∧ x₄ < 1 := by
  refine ⟨h₁, h₁₂.le, ?_, h₃₄.le, hF.1⟩
  have h₁₄' : x₁ < x₄ := (hs.le_of_fermiRise hF h₁).lt_of_ne h₁₄
  have := Ioo_disjoint_Ioo.1 (ha.disjoint_of_emcDepletion he)
  grind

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

/-- **Forced antishadowing.** Under the number sum rule of a nucleus with count `c_A` and a
free-nucleon reference valence density with valence number `c_N`, with a reference valence density
non-negative on `(0, 1]`, a nuclear valence density vanishing wherever the reference one does
there, and a valence number carried beyond `x = 1` at most the offset `c_A - c_N`: if the
valence ratio `R_{q_v}^A` shows shadowing on `(0, x₁)` with `x₁ ≤ 1`, where the reference valence
density does not vanish almost everywhere, and lies below one on `(x₂, 1)`, then `R_{q_v}^A`
exceeds one on a subset of `(x₁, x₂)` of positive measure. -/
theorem measure_one_lt_modificationRatio_Ioo_pos {x₁ x₂ : ℝ} (hx₁ : x₁ ≤ 1)
    (hshadow : Shadowing (fun x => f.valencePdf.modificationRatio fN i x Q2) x₁)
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

/-- **Shadowing forces enhancement.** Under the number sum rule of a nucleus with count `c_A` and a
free-nucleon reference valence density with valence number `c_N`, with a reference valence density
non-negative on `(0, 1]`, a nuclear valence density vanishing wherever the reference one does
there, and a valence number carried beyond `x = 1` at most the offset `c_A - c_N`: if the
valence ratio `R_{q_v}^A` shows shadowing on `(0, x₁)` with `x₁ ≤ 1`, where the reference valence
density does not vanish almost everywhere, then `R_{q_v}^A` exceeds one on a subset of `(x₁, 1)`
of positive measure. -/
theorem measure_one_lt_modificationRatio_Ioo_one_pos {x₁ : ℝ} (hx₁ : x₁ ≤ 1)
    (hshadow : Shadowing (fun x => f.valencePdf.modificationRatio fN i x Q2) x₁)
    (hne : ¬∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) x₁), fN i x Q2 = 0) :
    0 < (volume.restrict (Ioo x₁ 1)) {x | 1 < f.valencePdf.modificationRatio fN i x Q2} :=
  measure_one_lt_modificationRatio_Ioo_pos hf hN hNi hsupp hN0 hc hx₁ hshadow
    (fun _ hx => (hx.1.not_gt hx.2).elim) hne

end NumberSumRule

/-! ### The four regions realised together -/

/-- If a ratio is one plus a perturbation divided by a positive reference, it is below
one exactly when the perturbation is negative. -/
lemma lt_one_iff_of_eq_one_add_div {R p r : ℝ} (hR : R = 1 + p / r) (hr : 0 < r) :
    R < 1 ↔ p < 0 := by
  rw [hR, add_lt_iff_neg_left, div_lt_iff₀ hr, zero_mul]

/-- If a ratio is one plus a perturbation divided by a positive reference, it exceeds
one exactly when the perturbation is positive. -/
lemma one_lt_iff_of_eq_one_add_div {R p r : ℝ} (hR : R = 1 + p / r) (hr : 0 < r) :
    1 < R ↔ 0 < p := by
  rw [hR, lt_add_iff_pos_right, div_pos_iff_of_pos_right hr]

/-- A perturbation continuous and positive at `1` induces a divergent ratio when the reference
vanishes as a positive power of `1 - x`. -/
theorem tendsto_atTop_of_eq_one_add_div_mul_sub_pow {R p : ℝ → ℝ} {c : ℝ} {n : ℕ}
    (hR : ∀ x ∈ Ioo (0 : ℝ) 1, R x = 1 + p x / (c * (1 - x) ^ n))
    (hp : ContinuousAt p 1) (hp₁ : 0 < p 1) (hc : 0 < c) (hn : n ≠ 0) :
    Tendsto R (𝓝[<] 1) atTop := by
  have hp' : Tendsto (fun x => p x / c) (𝓝[<] 1) (𝓝 (p 1 / c)) :=
    (hp.div_const c).tendsto.mono_left nhdsWithin_le_nhds
  have hinv := (TauCeti.tendsto_inv_pow_sub_nhdsLT_iff (a := (1 : ℝ)) (k := n)).2 hn
  refine (tendsto_atTop_add_const_left _ 1 (hp'.pos_mul_atTop (div_pos hp₁ hc) hinv)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  rw [hR x hx, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm c⁻¹]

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
  exact lt_one_iff_of_eq_one_add_div (modificationRatio_regionPdf hx) (sub_pos.2 hx.2)

private lemma one_lt_modificationRatio_regionPdf_iff {i : Flavor} {x Q2 : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 < (regionPdf nuc).modificationRatio regionReference i x Q2 ↔ 0 < regionCubic x := by
  exact one_lt_iff_of_eq_one_add_div (modificationRatio_regionPdf hx) (sub_pos.2 hx.2)

/-- **The four regions can be realised together.** For every nucleus there are a nuclear density
and a free-nucleon reference whose modification ratio, for every flavour and scale, shows
shadowing on `(0, 1/10)`, antishadowing on `(1/10, 3/10)`, an EMC depletion on `(3/10, 7/10)` and
a Fermi rise above `7/10`. -/
theorem exists_shadowing_antishadowing_emcDepletion_fermiRise (nuc : Nucleus) (Flavor : Type) :
    ∃ (f : NuclearPdf nuc Flavor) (fN : Pdf Flavor), ∀ i Q2,
      Shadowing (f.modificationRatio fN i · Q2) (1 / 10) ∧
        Antishadowing (f.modificationRatio fN i · Q2) (1 / 10) (3 / 10) ∧
        EMCDepletion (f.modificationRatio fN i · Q2) (3 / 10) (7 / 10) ∧
        FermiRise (f.modificationRatio fN i · Q2) (7 / 10) := by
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
  · apply tendsto_atTop_of_eq_one_add_div_mul_sub_pow
      (p := regionCubic) (c := 1) (n := 1)
    · intro x hx
      simpa only [one_mul, pow_one] using modificationRatio_regionPdf (nuc := nuc) (i := i)
        (Q2 := Q2) hx
    · have hcont : Continuous regionCubic := by unfold regionCubic; fun_prop
      exact hcont.continuousAt
    · norm_num [regionCubic]
    · exact zero_lt_one
    · exact one_ne_zero

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
