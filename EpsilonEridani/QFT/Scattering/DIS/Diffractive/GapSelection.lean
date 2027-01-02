/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.DissociationBound
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.RapidityGap.XiBound
/-!

# Gap-based and mass-based selection of diffractive events

A diffractive cross section is measured either by bounding the mass `M_Y` of the target-side
system, `M_Y ≤ M_Y^max` (`massBoundedCrossSection`), or by requiring a rapidity gap
`Δη ≥ Δη^min` between the diffractive system and the target-side system. This file defines the
second selection, compares it with the first, and shows that the two are different functionals
of the event distribution whose difference is a definite physical contribution.

As in `DissociationBound`, the cross section is a measure `σ` on a space of events, with the
target-side mass `mY` and the rapidity gap `gap` of each event as functions on it.

* `gapSelectedCrossSection σ gap gapMin` is `σ` restricted to the events with `Δη ≥ Δη^min`.
* **Agreement where the gap bounds decide.** Let `gapLower ≤ Δη ≤ gapUpper` be bounds on the gap
  of each event; for diffractive DIS events the exact bounds
  `ln(1/ξ) - c₁ ≤ Δη ≤ ln(1/ξ) + c₂` of
  `Kinematics.log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap` and
  `Kinematics.rapidityGap_le_log_inv_xi_add_rapidityGapUpperError` are such bounds. On the
  region `gapMassDecidedRegion` of events that either have `M_Y ≤ M_Y^max` and
  `Δη^min ≤ ln(1/ξ) - c₁`, or have `M_Y > M_Y^max` and `ln(1/ξ) + c₂ < Δη^min`, both selections
  accept or reject each event alike, and the two cross sections agree on every set of such events
  (`gapSelectedCrossSection_apply_eq_massBoundedCrossSection_apply`). For a distribution of
  diffractive DIS events with the rapidity gap of their final state as `Δη`, the hypotheses of the
  two gap bounds discharge the bounds, and the region is stated with the error terms `c₁`
  (`rapidityGapLowerError`) and `c₂` (`rapidityGapUpperError`) themselves
  (`gapSelectedCrossSection_rapidityGap_apply_eq_massBoundedCrossSection_apply`).
* **The exact difference.** In general, the gap selection exceeds the mass selection by the events
  heavier than `M_Y^max` that pass the gap requirement, and falls short of it by the events with
  `M_Y ≤ M_Y^max` that fail it
  (`gapSelectedCrossSection_add_restrict_eq_massBoundedCrossSection_add_restrict`).
* **The disputed band.** If every event with `M_Y ≤ a` passes the gap requirement and every event
  with `M_Y > b` fails it, for `a ≤ M_Y^max ≤ b`, the gap selection exceeds the mass selection by
  at most the cross section of the mass band `(M_Y^max, b]`
  (`gapSelectedCrossSection_le_massBoundedCrossSection_add_massBandCrossSection`) and falls short
  of it by at most that of the band `(a, M_Y^max]`
  (`massBoundedCrossSection_le_gapSelectedCrossSection_add_massBandCrossSection`). Both bounds are
  attained, when the gap requirement acts as a mass bound at `b`, respectively at `a`
  (`gapSelectedCrossSection_eq_massBoundedCrossSection_add_massBandCrossSection`,
  `massBoundedCrossSection_eq_gapSelectedCrossSection_add_massBandCrossSection`), and a single
  event in the band makes either bound attained with a band of cross section `1`, so that the two
  selections differ
  (`gapSelectedCrossSection_dirac_eq_massBoundedCrossSection_add_massBandCrossSection`,
  `massBoundedCrossSection_dirac_eq_gapSelectedCrossSection_add_massBandCrossSection`). When `a`
  is at least the target mass `M`, every event of the band `(a, b]` has `M_Y > M` and is
  target-dissociative, so the difference between the two selections is a dissociative
  contribution, not an uncertainty. For diffractive DIS events with `a = M`: if every
  target-elastic event passes the gap requirement, the mass-selected cross section exceeds the
  gap-selected one by at most the target-dissociative cross section with `M_Y ≤ M_Y^max`
  (`massBoundedCrossSection_targetSideMass_le_gapSelectedCrossSection_add_restrict`).
* `gapSurvival σ mY gap MYmax gapMin s` is the ratio of the gap-selected to the mass-selected
  cross section of a set `s` of events. It is a definition only: the gap survival is the quantity
  a comparison between the two selections must supply, and no property of it beyond its defining
  relation (`gapSurvival_mul_massBoundedCrossSection`) is asserted.

## References

* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2–3.
* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §2–3.

-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω} {mY gap gapLower gapUpper : Ω → ℝ}
  {s : Set Ω} {MYmax gapMin a b : ℝ}

/-! ### The gap-selected cross section -/

/-- **The gap-selected diffractive cross section**: the event distribution `σ` restricted to the
events whose rapidity gap `gap` satisfies `Δη ≥ Δη^min`. -/
def gapSelectedCrossSection (σ : Measure Ω) (gap : Ω → ℝ) (gapMin : ℝ) : Measure Ω :=
  σ.restrict (gap ⁻¹' Ici gapMin)

lemma gapSelectedCrossSection_def (σ : Measure Ω) (gap : Ω → ℝ) (gapMin : ℝ) :
    gapSelectedCrossSection σ gap gapMin = σ.restrict (gap ⁻¹' Ici gapMin) := (rfl)

/-- The gap-selected cross section of a measurable set of events. -/
@[simp]
lemma gapSelectedCrossSection_apply (gapMin : ℝ) (hs : MeasurableSet s) :
    gapSelectedCrossSection σ gap gapMin s = σ (s ∩ gap ⁻¹' Ici gapMin) := by
  rw [gapSelectedCrossSection_def, Measure.restrict_apply hs]

/-- **Antitonicity in the gap requirement**: lowering `Δη^min` admits more events. -/
theorem gapSelectedCrossSection_antitone (σ : Measure Ω) (gap : Ω → ℝ) :
    Antitone (gapSelectedCrossSection σ gap) :=
  fun _ _ h => Measure.restrict_mono_set σ (preimage_mono (Ici_subset_Ici.mpr h))

/-- The gap-selected cross section is at most the whole event distribution. -/
theorem gapSelectedCrossSection_le (gapMin : ℝ) : gapSelectedCrossSection σ gap gapMin ≤ σ :=
  Measure.restrict_le_self

/-- **The two selections coincide when they accept the same events.** If almost every event
passes the gap requirement `Δη ≥ Δη^min` exactly when its target-side mass satisfies
`M_Y ≤ M_Y^max`, the gap-selected and the mass-selected cross sections are equal. -/
theorem gapSelectedCrossSection_eq_massBoundedCrossSection
    (h : ∀ᵐ ω ∂σ, gapMin ≤ gap ω ↔ mY ω ≤ MYmax) :
    gapSelectedCrossSection σ gap gapMin = massBoundedCrossSection σ mY MYmax := by
  rw [gapSelectedCrossSection_def, massBoundedCrossSection_def]
  exact Measure.restrict_congr_set (h.mono fun _ hω => hω).set_eq

/-! ### Agreement where the gap bounds decide -/

omit [MeasurableSpace Ω] in
/-- **The region where the gap bounds decide the gap selection as the mass selection does.**
Given a lower bound `gapLower` and an upper bound `gapUpper` on the rapidity gap of each event,
such as `ln(1/ξ) - c₁` and `ln(1/ξ) + c₂` for diffractive DIS events, it consists of the events
with `M_Y ≤ M_Y^max` whose lower gap bound already meets the requirement, `Δη^min ≤ gapLower`,
together with the events with `M_Y > M_Y^max` whose upper gap bound already fails it,
`gapUpper < Δη^min`. -/
def gapMassDecidedRegion (mY gapLower gapUpper : Ω → ℝ) (MYmax gapMin : ℝ) : Set Ω :=
  {ω | mY ω ≤ MYmax ∧ gapMin ≤ gapLower ω} ∪ {ω | MYmax < mY ω ∧ gapUpper ω < gapMin}

omit [MeasurableSpace Ω] in
@[simp]
lemma mem_gapMassDecidedRegion_iff {ω : Ω} :
    ω ∈ gapMassDecidedRegion mY gapLower gapUpper MYmax gapMin ↔
      (mY ω ≤ MYmax ∧ gapMin ≤ gapLower ω) ∨ (MYmax < mY ω ∧ gapUpper ω < gapMin) :=
  Iff.rfl

/-- **Gap and mass selection agree where the gap bounds decide.** If the rapidity gap of almost
every event lies between `gapLower` and `gapUpper`, the gap-selected and the mass-selected cross
sections agree on every measurable set of events in `gapMassDecidedRegion`. With the bounds
`ln(1/ξ) - c₁ ≤ Δη ≤ ln(1/ξ) + c₂` of diffractive DIS, these are the events with `M_Y ≤ M_Y^max`
and `Δη^min ≤ ln(1/ξ) - c₁`, and the events with `M_Y > M_Y^max` and `ln(1/ξ) + c₂ < Δη^min`. -/
theorem gapSelectedCrossSection_apply_eq_massBoundedCrossSection_apply
    (hlower : ∀ᵐ ω ∂σ, gapLower ω ≤ gap ω) (hupper : ∀ᵐ ω ∂σ, gap ω ≤ gapUpper ω)
    (hs : MeasurableSet s) (hsD : s ⊆ gapMassDecidedRegion mY gapLower gapUpper MYmax gapMin) :
    gapSelectedCrossSection σ gap gapMin s = massBoundedCrossSection σ mY MYmax s := by
  rw [gapSelectedCrossSection_apply _ hs, massBoundedCrossSection_apply _ hs]
  refine measure_congr ((hlower.and hupper).mono fun ω ⟨hl, hu⟩ => ?_).set_eq
  simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
  refine and_congr_right fun hω => ?_
  rcases hsD hω with ⟨hm, hg⟩ | ⟨hm, hg⟩
  · exact iff_of_true (hg.trans hl) hm
  · exact iff_of_false (hu.trans_lt hg).not_ge hm.not_ge

/-! ### The difference between the two selections -/

/-- **The exact difference between gap and mass selection.** The gap-selected cross section plus
the events with `M_Y ≤ M_Y^max` that fail the gap requirement equals the mass-selected cross
section plus the events with `M_Y > M_Y^max` that pass it: both are the distribution of the events
accepted by either selection. -/
theorem gapSelectedCrossSection_add_restrict_eq_massBoundedCrossSection_add_restrict
    (hmY : AEMeasurable mY σ) (hgap : AEMeasurable gap σ) (MYmax gapMin : ℝ) :
    gapSelectedCrossSection σ gap gapMin + σ.restrict (mY ⁻¹' Iic MYmax ∩ gap ⁻¹' Iio gapMin) =
      massBoundedCrossSection σ mY MYmax +
        σ.restrict (gap ⁻¹' Ici gapMin ∩ mY ⁻¹' Ioi MYmax) := by
  have hG := hgap.nullMeasurableSet_preimage (measurableSet_Ici (a := gapMin))
  have hGc := hgap.nullMeasurableSet_preimage (measurableSet_Iio (a := gapMin))
  have hM := hmY.nullMeasurableSet_preimage (measurableSet_Iic (a := MYmax))
  have hMc := hmY.nullMeasurableSet_preimage (measurableSet_Ioi (a := MYmax))
  -- both sides are the restriction of `σ` to the events accepted by either selection
  rw [gapSelectedCrossSection_def, massBoundedCrossSection_def,
    ← Measure.restrict_union₀ ?_ (hM.inter hGc), ← Measure.restrict_union₀ ?_ (hG.inter hMc)]
  · congr 1
    ext ω
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, mem_Iio, mem_Ioi]
    grind
  all_goals
    refine Disjoint.aedisjoint (disjoint_left.2 fun ω h₁ h₂ => ?_)
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, mem_Iio, mem_Ioi] at h₁ h₂
    grind

/-- **Light events pass the gap.** If almost every event with `M_Y ≤ a` passes the gap
requirement, the cross section with dissociation bound `a` is at most the gap-selected one. -/
theorem massBoundedCrossSection_le_gapSelectedCrossSection
    (h : ∀ᵐ ω ∂σ, mY ω ≤ a → gapMin ≤ gap ω) :
    massBoundedCrossSection σ mY a ≤ gapSelectedCrossSection σ gap gapMin := by
  rw [massBoundedCrossSection_def, gapSelectedCrossSection_def]
  exact Measure.restrict_mono_ae (h.mono fun _ hω => hω)

/-- **Heavy events fail the gap.** If almost every event with `M_Y > b` fails the gap
requirement, the gap-selected cross section is at most the cross section with dissociation
bound `b`. -/
theorem gapSelectedCrossSection_le_massBoundedCrossSection
    (h : ∀ᵐ ω ∂σ, b < mY ω → gap ω < gapMin) :
    gapSelectedCrossSection σ gap gapMin ≤ massBoundedCrossSection σ mY b := by
  rw [massBoundedCrossSection_def, gapSelectedCrossSection_def]
  exact Measure.restrict_mono_ae
    (h.mono fun _ hω hg => not_lt.1 fun hb => (hω hb).not_ge (mem_Ici.1 hg))

/-- **The excess of the gap selection is bounded by the upper part of the disputed band.** If
almost every event with `M_Y > b` fails the gap requirement, for `M_Y^max ≤ b`, the gap-selected
cross section exceeds the cross section with dissociation bound `M_Y^max` by at most the cross
section of the mass band `(M_Y^max, b]`. The bound is attained
(`gapSelectedCrossSection_eq_massBoundedCrossSection_add_massBandCrossSection`). -/
theorem gapSelectedCrossSection_le_massBoundedCrossSection_add_massBandCrossSection
    (hmY : AEMeasurable mY σ) (h : ∀ᵐ ω ∂σ, b < mY ω → gap ω < gapMin) (hb : MYmax ≤ b) :
    gapSelectedCrossSection σ gap gapMin ≤
      massBoundedCrossSection σ mY MYmax + massBandCrossSection σ mY MYmax b :=
  (gapSelectedCrossSection_le_massBoundedCrossSection h).trans_eq
    (massBoundedCrossSection_eq_add_massBandCrossSection hmY hb)

/-- **The deficit of the gap selection is bounded by the lower part of the disputed band.** If
almost every event with `M_Y ≤ a` passes the gap requirement, for `a ≤ M_Y^max`, the cross
section with dissociation bound `M_Y^max` exceeds the gap-selected cross section by at most the
cross section of the mass band `(a, M_Y^max]`. The bound is attained
(`massBoundedCrossSection_eq_gapSelectedCrossSection_add_massBandCrossSection`). -/
theorem massBoundedCrossSection_le_gapSelectedCrossSection_add_massBandCrossSection
    (hmY : AEMeasurable mY σ) (h : ∀ᵐ ω ∂σ, mY ω ≤ a → gapMin ≤ gap ω) (ha : a ≤ MYmax) :
    massBoundedCrossSection σ mY MYmax ≤
      gapSelectedCrossSection σ gap gapMin + massBandCrossSection σ mY a MYmax := by
  rw [massBoundedCrossSection_eq_add_massBandCrossSection hmY ha]
  gcongr
  exact massBoundedCrossSection_le_gapSelectedCrossSection h

/-- **The excess bound is attained.** If almost every event passes the gap requirement exactly
when `M_Y ≤ b`, for `M_Y^max ≤ b`, the gap-selected cross section is the cross section with
dissociation bound `M_Y^max` plus the whole cross section of the mass band `(M_Y^max, b]`. -/
theorem gapSelectedCrossSection_eq_massBoundedCrossSection_add_massBandCrossSection
    (hmY : AEMeasurable mY σ) (h : ∀ᵐ ω ∂σ, gapMin ≤ gap ω ↔ mY ω ≤ b) (hb : MYmax ≤ b) :
    gapSelectedCrossSection σ gap gapMin =
      massBoundedCrossSection σ mY MYmax + massBandCrossSection σ mY MYmax b := by
  rw [gapSelectedCrossSection_eq_massBoundedCrossSection h,
    massBoundedCrossSection_eq_add_massBandCrossSection hmY hb]

/-- **The deficit bound is attained.** If almost every event passes the gap requirement exactly
when `M_Y ≤ a`, for `a ≤ M_Y^max`, the cross section with dissociation bound `M_Y^max` is the
gap-selected cross section plus the whole cross section of the mass band `(a, M_Y^max]`. -/
theorem massBoundedCrossSection_eq_gapSelectedCrossSection_add_massBandCrossSection
    (hmY : AEMeasurable mY σ) (h : ∀ᵐ ω ∂σ, gapMin ≤ gap ω ↔ mY ω ≤ a) (ha : a ≤ MYmax) :
    massBoundedCrossSection σ mY MYmax =
      gapSelectedCrossSection σ gap gapMin + massBandCrossSection σ mY a MYmax := by
  rw [gapSelectedCrossSection_eq_massBoundedCrossSection h,
    massBoundedCrossSection_eq_add_massBandCrossSection hmY ha]

/-! ### The two selections differ -/

/-- **The excess bound is attained with a non-empty band.** For `M_Y^max < b`, take a single event
of target-side mass `M_Y = b` whose rapidity gap is `-M_Y`, with gap requirement `Δη ≥ -b`, so that
the gap requirement acts as a mass bound at `b`. Then the gap-selected cross section is the
mass-selected one plus the whole band `(M_Y^max, b]`, that band carries cross section `1`, and the
two selections differ. -/
theorem gapSelectedCrossSection_dirac_eq_massBoundedCrossSection_add_massBandCrossSection
    (hb : MYmax < b) :
    gapSelectedCrossSection (Measure.dirac b) Neg.neg (-b) =
        massBoundedCrossSection (Measure.dirac b) id MYmax +
          massBandCrossSection (Measure.dirac b) id MYmax b ∧
      massBandCrossSection (Measure.dirac b) id MYmax b univ = 1 ∧
      gapSelectedCrossSection (Measure.dirac b) Neg.neg (-b) ≠
        massBoundedCrossSection (Measure.dirac b) id MYmax := by
  refine ⟨gapSelectedCrossSection_eq_massBoundedCrossSection_add_massBandCrossSection
    measurable_id.aemeasurable (ae_of_all _ fun _ => neg_le_neg_iff) hb.le, ?_, fun h => ?_⟩
  · simp [massBandCrossSection_apply _ _ MeasurableSet.univ, hb]
  · have := congrArg (· univ) h
    simp [gapSelectedCrossSection_apply _ MeasurableSet.univ,
      massBoundedCrossSection_apply _ MeasurableSet.univ, hb.not_ge] at this

/-- **The deficit bound is attained with a non-empty band.** For `a < M_Y^max`, take a single
event of target-side mass `M_Y = M_Y^max` whose rapidity gap is `-M_Y`, with gap requirement
`Δη ≥ -a`, so that the gap requirement acts as a mass bound at `a`. Then the mass-selected cross
section is the gap-selected one plus the whole band `(a, M_Y^max]`, that band carries cross section
`1`, and the two selections differ. -/
theorem massBoundedCrossSection_dirac_eq_gapSelectedCrossSection_add_massBandCrossSection
    (ha : a < MYmax) :
    massBoundedCrossSection (Measure.dirac MYmax) id MYmax =
        gapSelectedCrossSection (Measure.dirac MYmax) Neg.neg (-a) +
          massBandCrossSection (Measure.dirac MYmax) id a MYmax ∧
      massBandCrossSection (Measure.dirac MYmax) id a MYmax univ = 1 ∧
      gapSelectedCrossSection (Measure.dirac MYmax) Neg.neg (-a) ≠
        massBoundedCrossSection (Measure.dirac MYmax) id MYmax := by
  refine ⟨massBoundedCrossSection_eq_gapSelectedCrossSection_add_massBandCrossSection
    measurable_id.aemeasurable (ae_of_all _ fun _ => neg_le_neg_iff) ha.le, ?_, fun h => ?_⟩
  · simp [massBandCrossSection_apply _ _ MeasurableSet.univ, ha]
  · have := congrArg (· univ) h
    simp [gapSelectedCrossSection_apply _ MeasurableSet.univ,
      massBoundedCrossSection_apply _ MeasurableSet.univ, ha.not_ge] at this

/-! ### Diffractive DIS events -/

section Kinematics

open Diffractive.Kinematics
open DIS.Kinematics (Bilin DisKinematics)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [MeasurableSpace (DisKinematics V)]
  {g : Bilin V} {σ : Measure (DisKinematics V)} {gap : DisKinematics V → ℝ} {M : ℝ}

/-- **The deficit of the gap selection is target-dissociative.** For a distribution of diffractive
events off a target of non-negative mass `M`, if almost every target-elastic event passes the gap
requirement `Δη ≥ Δη^min`, then for `M ≤ M_Y^max` the cross section with dissociation bound
`M_Y^max` exceeds the gap-selected cross section by at most the cross section of the
target-dissociative events with `M_Y ≤ M_Y^max`. -/
theorem massBoundedCrossSection_targetSideMass_le_gapSelectedCrossSection_add_restrict
    (hM : 0 ≤ M) (hσ : ∀ᵐ K ∂σ, K ∈ physicalRegionUnion g M)
    (hmY : AEMeasurable (targetSideMass g) σ)
    (h : ∀ᵐ K ∂σ, K ∈ physicalRegion g M M → gapMin ≤ gap K) (hMYmax : M ≤ MYmax) :
    massBoundedCrossSection σ (targetSideMass g) MYmax ≤
      gapSelectedCrossSection σ gap gapMin +
        σ.restrict (targetDissociativeRegion g M ∩ targetSideMass g ⁻¹' Iic MYmax) := by
  rw [← massBandCrossSection_targetSideMass_eq_restrict_targetDissociativeRegion_inter hM MYmax hσ]
  exact massBoundedCrossSection_le_gapSelectedCrossSection_add_massBandCrossSection hmY
    ((hσ.and h).mono fun K ⟨hK, hg⟩ hle =>
      hg ((targetSideMass_le_iff_mem_physicalRegion_self hM hK).1 hle)) hMYmax

end Kinematics

section RapidityGap

open Diffractive.Kinematics
open DIS.Kinematics (DisKinematics)
open LinearMap.BilinForm.LightConeBasis (minkowskiAxis)
open Lorentz.Vector (minkowskiProduct)

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gap and mass selection agree where the error terms `c₁`, `c₂` decide.** Let each event `ω`
be a diffractive DIS event `K ω` whose final state `p ω` is split by `S ω` into the diffractive
system `X` and the target-side system `Y`, both nonempty, and select on the rapidity gap of
`p ω` along the axis `i`. Suppose almost every event satisfies the hypotheses of the lower gap
bound `ln(1/ξ_LC) - c₁ ≤ Δη` (`log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap`) and of the
upper gap bound `Δη ≤ ln(1/ξ) + c₂` (`rapidityGap_le_log_inv_xi_add_rapidityGapUpperError`):
`q⁺ ≤ 0`, every particle has positive plus momentum, the particles of `X`, of `Y` and of the
whole final state have transverse masses at least `mXT`, `mYT` and `mT`, the final state carries
the hadronic momentum `P + q` with no momentum transverse to the axis, and `ξ ≠ 0`. Then the
gap-selected and the mass-selected cross sections agree on every measurable set of events that
have `M_Y ≤ M_Y^max` and `Δη^min ≤ ln(1/ξ_LC) - c₁`, or have `M_Y > M_Y^max` and
`ln(1/ξ) + c₂ < Δη^min`, with `c₁ = rapidityGapLowerError M_{Y,T}² ξ_LC mXT mYT` and
`c₂ = rapidityGapUpperError Q² M_X² t W² M² mT`. -/
theorem gapSelectedCrossSection_rapidityGap_apply_eq_massBoundedCrossSection_apply (i : Fin d)
    (K : Ω → DisKinematics (Lorentz.Vector d)) (p : Ω → ι → Lorentz.Vector d) (S : Ω → Finset ι)
    {mXT mYT mT : ℝ} (hmXT : 0 < mXT) (hmYT : 0 < mYT) (hmT : 0 < mT)
    (hX : ∀ᵐ ω ∂σ, pX (K ω) = ∑ j ∈ S ω, p ω j)
    (hY : ∀ᵐ ω ∂σ, (K ω).pPrime = ∑ j ∈ (S ω)ᶜ, p ω j)
    (hS : ∀ᵐ ω ∂σ, (S ω).Nonempty) (hSc : ∀ᵐ ω ∂σ, (S ω)ᶜ.Nonempty)
    (hq : ∀ᵐ ω ∂σ, (minkowskiAxis i).plus (K ω).q ≤ 0)
    (hp : ∀ᵐ ω ∂σ, ∑ j, p ω j = (K ω).p + (K ω).q)
    (hT : ∀ᵐ ω ∂σ, (minkowskiAxis i).transverseProj ((K ω).p + (K ω).q) = 0)
    (hplus : ∀ᵐ ω ∂σ, ∀ j, 0 < (minkowskiAxis i).plus (p ω j))
    (hmXTs : ∀ᵐ ω ∂σ, ∀ j ∈ S ω,
      mXT ^ 2 ≤ 2 * (minkowskiAxis i).plus (p ω j) * (minkowskiAxis i).minus (p ω j))
    (hmYTs : ∀ᵐ ω ∂σ, ∀ j ∉ S ω,
      mYT ^ 2 ≤ 2 * (minkowskiAxis i).plus (p ω j) * (minkowskiAxis i).minus (p ω j))
    (hmTs : ∀ᵐ ω ∂σ, ∀ j,
      mT ^ 2 ≤ 2 * (minkowskiAxis i).plus (p ω j) * (minkowskiAxis i).minus (p ω j))
    (hξ : ∀ᵐ ω ∂σ, xi (minkowskiProduct (d := d)).toBilinForm (K ω) ≠ 0)
    (hs : MeasurableSet s)
    (hsD : s ⊆ gapMassDecidedRegion mY
      (fun ω => Real.log (xiLC (minkowskiAxis i) (K ω))⁻¹ -
        rapidityGapLowerError
          (2 * (minkowskiAxis i).plus (K ω).pPrime * (minkowskiAxis i).minus (K ω).pPrime)
          (xiLC (minkowskiAxis i) (K ω)) mXT mYT)
      (fun ω => Real.log (xi (minkowskiProduct (d := d)).toBilinForm (K ω))⁻¹ +
        rapidityGapUpperError ((K ω).Q2 (minkowskiProduct (d := d)).toBilinForm)
          (MX2 (minkowskiProduct (d := d)).toBilinForm (K ω))
          (tMom (minkowskiProduct (d := d)).toBilinForm (K ω))
          ((K ω).W2 (minkowskiProduct (d := d)).toBilinForm)
          ((minkowskiProduct (d := d)).toBilinForm (K ω).p (K ω).p) mT)
      MYmax gapMin) :
    gapSelectedCrossSection σ (fun ω => rapidityGap (p ω) 1 (EuclideanSpace.single i 1)) gapMin s =
      massBoundedCrossSection σ mY MYmax s := by
  refine gapSelectedCrossSection_apply_eq_massBoundedCrossSection_apply ?_ ?_ hs hsD
  · filter_upwards [hX, hY, hS, hSc, hq, hplus, hmXTs, hmYTs] with ω hX hY hS hSc hq hplus hmX hmY
    -- the particles of `Y` have positive minus momentum, by their transverse-mass bound
    exact log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap i (K ω) (p ω) hX hY hS hSc hq
      (fun j _ => hplus j) (fun j hj => ((minkowskiAxis i).plus_pos_iff_minus_pos_of_sq_le
        hmYT.ne' (hmY j hj)).1 (hplus j)) hmXT hmYT hmX hmY
  · filter_upwards [hS, hp, hT, hplus, hmTs, hξ] with ω hS hp hT hplus hm hξ
    have : Nonempty ι := ⟨hS.choose⟩
    exact rapidityGap_le_log_inv_xi_add_rapidityGapUpperError i (K ω) (p ω) hp hT hplus hmT hm hξ

end RapidityGap

/-! ### Gap survival -/

/-- **The gap survival** of a set `s` of events: the gap-selected cross section with gap
requirement `Δη ≥ Δη^min` divided by the cross section with dissociation bound `M_Y^max`. It is
the factor relating a mass-selected cross section to the gap-selected one at the same kinematics
(`gapSurvival_mul_massBoundedCrossSection`). -/
def gapSurvival (σ : Measure Ω) (mY gap : Ω → ℝ) (MYmax gapMin : ℝ) (s : Set Ω) : ℝ≥0∞ :=
  gapSelectedCrossSection σ gap gapMin s / massBoundedCrossSection σ mY MYmax s

lemma gapSurvival_def (σ : Measure Ω) (mY gap : Ω → ℝ) (MYmax gapMin : ℝ) (s : Set Ω) :
    gapSurvival σ mY gap MYmax gapMin s =
      gapSelectedCrossSection σ gap gapMin s / massBoundedCrossSection σ mY MYmax s := (rfl)

/-- **Gap-selected from mass-selected cross section.** The gap-selected cross section is the gap
survival times the mass-selected cross section, whenever the latter is non-zero and finite. -/
theorem gapSurvival_mul_massBoundedCrossSection
    (h0 : massBoundedCrossSection σ mY MYmax s ≠ 0)
    (hfin : massBoundedCrossSection σ mY MYmax s ≠ ∞) :
    gapSurvival σ mY gap MYmax gapMin s * massBoundedCrossSection σ mY MYmax s =
      gapSelectedCrossSection σ gap gapMin s :=
  ENNReal.div_mul_cancel h0 hfin

end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
