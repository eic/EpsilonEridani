/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Dissociation
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
/-!

# The diffractive cross section with a dissociation bound

A large-rapidity-gap measurement of the diffractive cross section does not separate the
target-elastic events, in which the target survives intact with `M_Y = M`, from the
target-dissociative events with a low-mass system `M_Y > M`: it accepts every event with
`M_Y ≤ M_Y^max` for some bound `M_Y^max`. This file makes that bound explicit data of the cross
section.

The cross section is a measure `σ` on a space of events, the distribution in which the
differential cross section in any set of kinematic variables is a density, together with the
target-side mass `mY` of each event. Then

* `massBoundedCrossSection σ mY MYmax` is `σ` restricted to the events with `M_Y ≤ M_Y^max`;
* `massBandCrossSection σ mY a b` is `σ` restricted to the events with `a < M_Y ≤ b`, the
  contribution of the mass band `(a, b]`, which is dissociative when `a` is at least the target
  mass `M`;
* `elasticFraction σ mY M MYmax s` is the ratio of the cross sections with bounds `M` and
  `M_Y^max` on a set `s` of events.

The target-elastic cross section is the instance with the bound equal to the target mass: when
`σ` is carried by events with `M ≤ M_Y`, the bound `M_Y^max = M` selects exactly the events with
`M_Y = M` (`massBoundedCrossSection_eq_restrict_preimage_singleton`), and for diffractive DIS
events these are the target-elastic events `physicalRegion g M M`
(`massBoundedCrossSection_targetSideMass_self_eq_restrict_physicalRegion`), while each band above
`M` is carried by the target-dissociative events
(`massBandCrossSection_targetSideMass_eq_restrict_targetDissociativeRegion_inter`).

The main results are

* additivity, `σ_{≤ b} = σ_{≤ a} + σ_{(a, b]}` for `a ≤ b`
  (`massBoundedCrossSection_eq_add_massBandCrossSection`), so that the cross section with
  bound `M_Y^max` is the target-elastic cross section plus the dissociative cross section of the
  band `M < M_Y ≤ M_Y^max`, and more generally the elastic part plus the sum over the bands of any
  finite partition of `(M, M_Y^max]` into mass bands
  (`massBoundedCrossSection_eq_add_sum_massBandCrossSection`); the cross section of a band
  `(a, b]` is the sum of the contributions of the parts of any countable measurable
  partition of `(a, b]` by `M_Y` (`massBandCrossSection_eq_sum_restrict_preimage`);
* monotonicity in the bound (`massBoundedCrossSection_monotone`);
* the elastic fraction relates an elastic prediction to a mass-bounded measurement,
  `σ_el(s) = f_el(s) σ_{≤ M_Y^max}(s)` (`elasticFraction_mul_massBoundedCrossSection`); it lies
  in `[0, 1]` (`elasticFraction_le_one`), decreases as the bound is raised
  (`elasticFraction_antitone`), and equals `1` exactly when the dissociative contribution vanishes
  (`elasticFraction_eq_one_iff`).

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

variable {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω} {mY : Ω → ℝ} {s : Set Ω}

/-! ### The cross section with a dissociation bound -/

/-- **The diffractive cross section with dissociation bound `M_Y^max`**: the event distribution
`σ` restricted to the events whose target-side mass `mY` satisfies `M_Y ≤ M_Y^max`. -/
def massBoundedCrossSection (σ : Measure Ω) (mY : Ω → ℝ) (MYmax : ℝ) : Measure Ω :=
  σ.restrict (mY ⁻¹' Iic MYmax)

lemma massBoundedCrossSection_def (σ : Measure Ω) (mY : Ω → ℝ) (MYmax : ℝ) :
    massBoundedCrossSection σ mY MYmax = σ.restrict (mY ⁻¹' Iic MYmax) := (rfl)

/-- The cross section with dissociation bound `M_Y^max` of a measurable set of events. -/
@[simp]
lemma massBoundedCrossSection_apply (MYmax : ℝ) (hs : MeasurableSet s) :
    massBoundedCrossSection σ mY MYmax s = σ (s ∩ mY ⁻¹' Iic MYmax) := by
  rw [massBoundedCrossSection_def, Measure.restrict_apply hs]

/-- **The cross section of the mass band `(a, b]`**: the event distribution `σ` restricted to the
events with `a < M_Y ≤ b`. For `a = M` the target mass, it is the dissociative contribution to the
cross section with dissociation bound `b`. -/
def massBandCrossSection (σ : Measure Ω) (mY : Ω → ℝ) (a b : ℝ) : Measure Ω :=
  σ.restrict (mY ⁻¹' Ioc a b)

lemma massBandCrossSection_def (σ : Measure Ω) (mY : Ω → ℝ) (a b : ℝ) :
    massBandCrossSection σ mY a b = σ.restrict (mY ⁻¹' Ioc a b) := (rfl)

/-- The cross section of the mass band `(a, b]` of a measurable set of events. -/
@[simp]
lemma massBandCrossSection_apply (a b : ℝ) (hs : MeasurableSet s) :
    massBandCrossSection σ mY a b s = σ (s ∩ mY ⁻¹' Ioc a b) := by
  rw [massBandCrossSection_def, Measure.restrict_apply hs]

/-- An empty mass band carries no cross section. -/
@[simp]
lemma massBandCrossSection_eq_zero_of_le {a b : ℝ} (h : b ≤ a) :
    massBandCrossSection σ mY a b = 0 := by
  rw [massBandCrossSection_def, Ioc_eq_empty (not_lt.mpr h), preimage_empty,
    Measure.restrict_empty]

/-- **Monotonicity in the dissociation bound**: raising `M_Y^max` admits more events. -/
theorem massBoundedCrossSection_monotone (σ : Measure Ω) (mY : Ω → ℝ) :
    Monotone (massBoundedCrossSection σ mY) :=
  fun _ _ h => Measure.restrict_mono_set σ (preimage_mono (Iic_subset_Iic.mpr h))

/-- The cross section with any dissociation bound is at most the whole event distribution. -/
theorem massBoundedCrossSection_le (MYmax : ℝ) : massBoundedCrossSection σ mY MYmax ≤ σ :=
  Measure.restrict_le_self

/-- **Additivity in the dissociation bound.** For `a ≤ b`, the cross section with bound `b` is
the cross section with bound `a` plus the cross section of the mass band `(a, b]`. With
`a = M` the target mass, it is the target-elastic cross section plus the dissociative cross
section with `M < M_Y ≤ b`. -/
theorem massBoundedCrossSection_eq_add_massBandCrossSection (hmY : AEMeasurable mY σ)
    {a b : ℝ} (h : a ≤ b) :
    massBoundedCrossSection σ mY b =
      massBoundedCrossSection σ mY a + massBandCrossSection σ mY a b := by
  rw [massBoundedCrossSection_def, massBoundedCrossSection_def, massBandCrossSection_def,
    ← Measure.restrict_union₀ _ (hmY.nullMeasurableSet_preimage measurableSet_Ioc),
    ← preimage_union, Iic_union_Ioc_eq_Iic h]
  exact (Disjoint.preimage mY (Iic_disjoint_Ioc le_rfl)).aedisjoint

/-- **Additivity over a partition by mass.** For bounds `m 0 ≤ m 1 ≤ ⋯ ≤ m n`, the cross
section with bound `m n` is the cross section with bound `m 0` plus the cross sections of the
mass bands `(m i, m (i + 1)]`. With `m 0 = M` the target mass, this splits the
cross section with bound `m n` into its target-elastic part and the contributions of the mass
bands of the partition. -/
theorem massBoundedCrossSection_eq_add_sum_massBandCrossSection (hmY : AEMeasurable mY σ)
    {m : ℕ → ℝ} {n : ℕ} (hm : ∀ i < n, m i ≤ m (i + 1)) :
    massBoundedCrossSection σ mY (m n) = massBoundedCrossSection σ mY (m 0) +
      ∑ i ∈ Finset.range n, massBandCrossSection σ mY (m i) (m (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [massBoundedCrossSection_eq_add_massBandCrossSection hmY (hm n n.lt_succ_self),
      ih fun i hi => hm i (hi.trans n.lt_succ_self), Finset.sum_range_succ, add_assoc]

open Function in
/-- **Additivity over a measurable partition by mass.** If the mass band `(a, b]` is the union of
countably many pairwise disjoint measurable sets of masses `B i`, the cross section of the band
is the sum of the restrictions of `σ` to the events with `M_Y ∈ B i`. -/
theorem massBandCrossSection_eq_sum_restrict_preimage {ι : Type*} [Countable ι]
    (hmY : AEMeasurable mY σ) {a b : ℝ} {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Disjoint on B)) (hunion : ⋃ i, B i = Ioc a b) :
    massBandCrossSection σ mY a b = Measure.sum fun i => σ.restrict (mY ⁻¹' B i) := by
  rw [massBandCrossSection_def, ← hunion, preimage_iUnion]
  exact Measure.restrict_iUnion_ae (fun i j hij => ((hdisj hij).preimage mY).aedisjoint)
    fun i => hmY.nullMeasurableSet_preimage (hB i)

/-- **The target-elastic cross section.** When the event distribution is carried by events with
`M ≤ M_Y`, the cross section with dissociation bound equal to `M` is the distribution of the
events with `M_Y = M`. -/
theorem massBoundedCrossSection_eq_restrict_preimage_singleton {M : ℝ}
    (hσ : ∀ᵐ ω ∂σ, M ≤ mY ω) :
    massBoundedCrossSection σ mY M = σ.restrict (mY ⁻¹' {M}) := by
  refine Measure.restrict_congr_set (hσ.mono fun ω hω => ?_).set_eq
  simp only [mem_preimage, mem_Iic, mem_singleton_iff]
  exact ⟨fun h => le_antisymm h hω, le_of_eq⟩

/-! ### The elastic fraction -/

/-- **The elastic fraction** of a set `s` of events with respect to the dissociation bound
`M_Y^max`: the target-elastic cross section, the cross section with bound equal to the target
mass `M`, divided by the cross section with bound `M_Y^max`. It is the factor by which a
target-elastic prediction must be divided to be compared with a measurement admitting
dissociation up to `M_Y^max` (`elasticFraction_mul_massBoundedCrossSection`). -/
def elasticFraction (σ : Measure Ω) (mY : Ω → ℝ) (M MYmax : ℝ) (s : Set Ω) : ℝ≥0∞ :=
  massBoundedCrossSection σ mY M s / massBoundedCrossSection σ mY MYmax s

lemma elasticFraction_def (σ : Measure Ω) (mY : Ω → ℝ) (M MYmax : ℝ) (s : Set Ω) :
    elasticFraction σ mY M MYmax s =
      massBoundedCrossSection σ mY M s / massBoundedCrossSection σ mY MYmax s := (rfl)

/-- The elastic fraction is at most one. -/
theorem elasticFraction_le_one {M MYmax : ℝ} (h : M ≤ MYmax) :
    elasticFraction σ mY M MYmax s ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact massBoundedCrossSection_monotone σ mY h s)

/-- **Elastic prediction versus mass-bounded measurement.** The target-elastic cross section is
the elastic fraction times the cross section with dissociation bound `M_Y^max`, whenever the
latter is finite. -/
theorem elasticFraction_mul_massBoundedCrossSection {M MYmax : ℝ} (h : M ≤ MYmax)
    (hfin : massBoundedCrossSection σ mY MYmax s ≠ ∞) :
    elasticFraction σ mY M MYmax s * massBoundedCrossSection σ mY MYmax s =
      massBoundedCrossSection σ mY M s :=
  ENNReal.div_mul_cancel'
    (fun h0 => le_antisymm (h0 ▸ massBoundedCrossSection_monotone σ mY h s) (zero_le))
    (fun htop => absurd htop hfin)

/-- The elastic fraction decreases as the dissociation bound is raised. -/
theorem elasticFraction_antitone (σ : Measure Ω) (mY : Ω → ℝ) (M : ℝ) (s : Set Ω) :
    Antitone fun MYmax => elasticFraction σ mY M MYmax s :=
  fun _ _ h => ENNReal.div_le_div_left (massBoundedCrossSection_monotone σ mY h s) _

/-- **The elastic fraction is one exactly when there is no dissociation.** For a set of events
with non-zero, finite cross section with bound `M_Y^max ≥ M`, the elastic fraction is `1` exactly
when the dissociative cross section of the band `M < M_Y ≤ M_Y^max` vanishes on it. -/
theorem elasticFraction_eq_one_iff (hmY : AEMeasurable mY σ) {M MYmax : ℝ} (h : M ≤ MYmax)
    (h0 : massBoundedCrossSection σ mY MYmax s ≠ 0)
    (hfin : massBoundedCrossSection σ mY MYmax s ≠ ∞) :
    elasticFraction σ mY M MYmax s = 1 ↔ massBandCrossSection σ mY M MYmax s = 0 := by
  have hadd := massBoundedCrossSection_eq_add_massBandCrossSection hmY h
  have hfinM : massBoundedCrossSection σ mY M s ≠ ∞ :=
    ne_top_of_le_ne_top hfin (massBoundedCrossSection_monotone σ mY h s)
  rw [elasticFraction_def, ENNReal.div_eq_one_iff h0 hfin, hadd, FunLike.coe_add, Pi.add_apply]
  refine ⟨fun h' => (ENNReal.add_right_inj hfinM).1 (h'.symm.trans (add_zero _).symm),
    fun h' => by rw [h', add_zero]⟩

/-! ### Diffractive DIS events -/

section Kinematics

open Diffractive.Kinematics
open DIS.Kinematics (Bilin DisKinematics)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [MeasurableSpace (DisKinematics V)]
  {g : Bilin V} {σ : Measure (DisKinematics V)} {M : ℝ}

/-- **The target-elastic case of the dissociation bound.** For a distribution of diffractive
events off a target of non-negative mass `M`, the cross section with dissociation bound `M` is
the distribution of the target-elastic events `physicalRegion g M M`. -/
theorem massBoundedCrossSection_targetSideMass_self_eq_restrict_physicalRegion (hM : 0 ≤ M)
    (hσ : ∀ᵐ K ∂σ, K ∈ physicalRegionUnion g M) :
    massBoundedCrossSection σ (targetSideMass g) M = σ.restrict (physicalRegion g M M) := by
  refine Measure.restrict_congr_set (hσ.mono fun K hK => ?_).set_eq
  simp only [mem_preimage, mem_Iic]
  exact targetSideMass_le_iff_mem_physicalRegion_self hM hK

/-- **The dissociative bands.** For a distribution of diffractive events off a target of
non-negative mass `M`, the cross section of the mass band `M < M_Y ≤ M_Y^max` is the
distribution of the target-dissociative events with `M_Y ≤ M_Y^max`. -/
theorem massBandCrossSection_targetSideMass_eq_restrict_targetDissociativeRegion_inter
    (hM : 0 ≤ M) (MYmax : ℝ) (hσ : ∀ᵐ K ∂σ, K ∈ physicalRegionUnion g M) :
    massBandCrossSection σ (targetSideMass g) M MYmax =
      σ.restrict (targetDissociativeRegion g M ∩ targetSideMass g ⁻¹' Iic MYmax) := by
  refine Measure.restrict_congr_set (hσ.mono fun K hK => ?_).set_eq
  simp only [mem_preimage, mem_Ioc, mem_inter_iff, mem_Iic,
    mem_targetDissociativeRegion_iff_lt_targetSideMass hM, and_iff_right hK]

end Kinematics

end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
