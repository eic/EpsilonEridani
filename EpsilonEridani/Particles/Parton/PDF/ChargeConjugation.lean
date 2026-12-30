/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.Particles.Parton.Species

/-!
# Charge conjugation and valence numbers of collinear densities

A collinear density over the parton species `Species Flavor` carries the quark, antiquark and
gluon densities of a hadron in one `PDF.Pdf`, so a species sum such as the momentum sum rule
`∑ₛ ∫₀¹ x fₛ(x) dx = 1` runs over all of them, the gluon included.

Charge conjugation acts on densities by pulling back along `Species.conj`,
`PDF.chargeConj f s = f s.conj`: the densities of a hadron's antiparticle are the charge
conjugates of the hadron's densities. The operation is an involution, it preserves
`PDF.IsPartonDensity`, `PDF.Regularity` and `PDF.Assumptions`, the momentum sum and the sum-rule
bundle `PDF.SumRuleAssumptions`; these are instances of the general results
`PDF.Assumptions.comap` and its companions.

On a density over `Species Flavor` the integral `∫₀¹ (q_i(x) - qbar_i(x)) dx` is the net number of
quarks of flavour `i`, the valence number `PDF.valenceNumber`; the integrand `q_i(x) - qbar_i(x)`
at one scale is the valence density `PDF.valenceDensity`. The valence sum rules of a hadron
prescribe it flavour by flavour. Charge conjugation negates every valence number, and a flavour
whose quark and antiquark densities agree, as in a charge-conjugation invariant density, has no
valence number. Its charge-conjugation even counterpart `∫₀¹ (q_i(x) + qbar_i(x)) dx`, read on a
helicity distribution, is the helicity charge `PDF.helicityCharge` of flavour `i`: the quark spin
content `Δq` carried by the quarks and antiquarks of that flavour, which enters the first moment
of the polarized structure function `g₁`.

For a density carrying the sum-rule bundle, prescribing the valence numbers to be a given
`v : Flavor → ℝ` is a condition on the bundle's scale-independent valence targets alone
(`valenceNumber_eq_sub_valenceTarget`, `forall_valenceNumber_eq_iff_valenceTarget`). The
valence number is then the same at every scale, its value being the scale-independent target
difference of `valenceNumber_eq_sub_valenceTarget`, so such a prescription needs to be checked at
only one scale.

## Main definitions

* `EpsilonEridani.Particles.Parton.PDF.chargeConj`: the charge-conjugate density.
* `EpsilonEridani.Particles.Parton.PDF.valenceNumber`: `∫₀¹ (q_i - qbar_i)`.
* `EpsilonEridani.Particles.Parton.PDF.valenceDensity`: `q_i(x) - qbar_i(x)` at one scale.
* `EpsilonEridani.Particles.Parton.PDF.quarkAddAntiquark`: the charge-conjugation even
  combination `q_i + qbar_i`, as a density over the flavours.
* `EpsilonEridani.Particles.Parton.PDF.quarkSubAntiquark`: the corresponding signed valence
  density `q_i - qbar_i` over the flavours.
* `EpsilonEridani.Particles.Parton.PDF.helicityCharge`: `∫₀¹ (Δq_i + Δqbar_i)`.

## Main statements

* `PDF.IsPartonDensity.chargeConj`, `PDF.Regularity.chargeConj`, `PDF.Assumptions.chargeConj`,
  `PDF.SumRuleAssumptions.chargeConj`: charge conjugation preserves the density assumptions and
  the sum-rule bundle.
* `PDF.dependsOn_comp_chargeConj`: a function of the densities determined by a set of species is,
  after charge conjugation, determined by the conjugate species.
* `PDF.sum_mellinMoment_chargeConj`: it preserves every species-summed moment, in particular the
  momentum sum.
* `PDF.chargeConj_weight`: it commutes with a species-wise rescaling, conjugating the weight.
* `PDF.valenceNumber_chargeConj`, `PDF.valenceDensity_chargeConj`: it negates the valence numbers
  and the valence densities.
* `PDF.quarkSubAntiquark_chargeConj`: it negates the signed valence PDF;
  `PDF.quarkSubAntiquark_apply_eq_valenceDensity` identifies its values with the valence density
  at a fixed scale.
* `PDF.valenceDensity_weight`: the valence density of a species-wise rescaling.
* `PDF.helicityCharge_chargeConj`: it preserves the helicity charges.
* `PDF.helicityCharge_eq_integral`: for integrable densities the helicity charge is
  `∫₀¹ (Δq_i + Δqbar_i)`.
* `PDF.helicityCharge_eq_mellinMoment_quarkAddAntiquark`: for integrable densities the helicity
  charge is the zeroth moment of `PDF.quarkAddAntiquark`.
* `PDF.sum_mellinMoment_one_quark_add_antiquark_eq_one_sub`: when the momentum sum rule holds at a
  scale, the quark and antiquark momentum fractions there sum to one minus the gluon momentum
  fraction.
* `PDF.valenceNumber_eq_sub_valenceTarget`: under the sum-rule bundle, the valence number is the
  quark target minus the antiquark target.
* `PDF.forall_valenceNumber_eq_iff_valenceTarget`: under the sum-rule bundle, prescribed valence
  numbers are a condition on the bundle's valence targets alone.
* `PDF.valenceNumber_eq_zero_of_quark_eq_antiquark`: a flavour with equal quark and antiquark
  densities on the unit interval at a scale has vanishing valence number there;
  `PDF.valenceNumber_eq_zero_of_chargeConj_eq` is the case of a charge-conjugation invariant
  density.
* `PDF.valenceNumber_eq_intervalIntegral`: for separately integrable quark and antiquark densities,
  the valence number is the interval integral of their difference.
  `PDF.valenceNumber_eq_intervalIntegral_valenceDensity` states it as the interval integral of
  the valence density.
* `PDF.quarkAddAntiquark_chargeConj`: `q_i + qbar_i` is invariant under charge conjugation;
  `PDF.mellinMoment_quarkAddAntiquark`: its moments are the sums of the quark and antiquark
  moments, when those integrands are integrable; and `PDF.Assumptions.quarkAddAntiquark` and its
  companions: it inherits the density assumptions.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 6.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open Species

variable {Flavor : Type}

/-- The charge-conjugate density: the density of species `s` is the density of `s.conj` in `f`.
The densities of a hadron's antiparticle are the charge conjugates of the hadron's densities. -/
def chargeConj (f : Pdf (Species Flavor)) : Pdf (Species Flavor) :=
  comap conj f

theorem chargeConj_eq_comap (f : Pdf (Species Flavor)) : chargeConj f = comap conj f :=
  (rfl)

@[simp]
theorem chargeConj_apply (f : Pdf (Species Flavor)) (s : Species Flavor) (x Q2 : ℝ) :
    chargeConj f s x Q2 = f s.conj x Q2 := by
  rw [chargeConj_eq_comap, comap_apply]

@[simp]
theorem chargeConj_chargeConj (f : Pdf (Species Flavor)) : chargeConj (chargeConj f) = f := by
  rw [chargeConj_eq_comap, chargeConj_eq_comap, comap_comap, conj_involutive.comp_self, comap_id]

theorem chargeConj_involutive :
    Function.Involutive (chargeConj : Pdf (Species Flavor) → Pdf (Species Flavor)) :=
  chargeConj_chargeConj

/-- A function of the densities determined by the densities of the species in `S` becomes, after
charge conjugation of its argument, determined by the densities of the conjugates of `S`. -/
theorem dependsOn_comp_chargeConj {β : Type*} {F : Pdf (Species Flavor) → β}
    {S : Set (Species Flavor)} (hF : DependsOn F S) :
    DependsOn (F ∘ chargeConj) (conj ⁻¹' S) := by
  rw [← conj_involutive.image_eq_preimage_symm]
  convert dependsOn_comp_comap conj hF using 1
  funext f
  simp only [Function.comp_apply, chargeConj_eq_comap]

@[simp]
theorem mellinMoment_chargeConj (f : Pdf (Species Flavor)) (n : ℕ) (s : Species Flavor)
    (Q2 : ℝ) : mellinMoment (chargeConj f) n s Q2 = mellinMoment f n s.conj Q2 := by
  rw [chargeConj_eq_comap, mellinMoment_comap]

/-- Charge conjugation preserves every moment summed over all species; for `n = 1` this is the
statement that the momentum sum of the conjugate density is that of the density. -/
theorem sum_mellinMoment_chargeConj [Fintype Flavor] (f : Pdf (Species Flavor)) (n : ℕ)
    (Q2 : ℝ) : ∑ s, mellinMoment (chargeConj f) n s Q2 = ∑ s, mellinMoment f n s Q2 := by
  rw [chargeConj_eq_comap]
  exact sum_mellinMoment_comap conj_involutive.bijective f n Q2

/-- Charge conjugation commutes with a species-wise rescaling: the conjugate of a rescaled
density is the conjugate density rescaled by the conjugated weight. -/
@[simp]
theorem chargeConj_weight (w : Species Flavor → ℝ) (f : Pdf (Species Flavor)) :
    chargeConj (weight w f) = weight (w ∘ conj) (chargeConj f) := by
  rw [chargeConj_eq_comap, comap_weight, chargeConj_eq_comap]

/-- Charge conjugation preserves the physical half of the density assumptions. -/
theorem IsPartonDensity.chargeConj {f : Pdf (Species Flavor)} (h : IsPartonDensity f) :
    IsPartonDensity (chargeConj f) := by
  rw [chargeConj_eq_comap]
  exact h.comap conj

/-- Charge conjugation preserves the analytic half of the density assumptions. -/
theorem Regularity.chargeConj {f : Pdf (Species Flavor)} (h : Regularity f) :
    Regularity (chargeConj f) := by
  rw [chargeConj_eq_comap]
  exact h.comap conj

/-- Charge conjugation preserves the density assumptions. -/
theorem Assumptions.chargeConj {f : Pdf (Species Flavor)} (h : Assumptions f) :
    Assumptions (chargeConj f) := by
  rw [chargeConj_eq_comap]
  exact h.comap conj

/-- Charge conjugation preserves the sum-rule bundle, with the target values of each species
taken from its conjugate. -/
def SumRuleAssumptions.chargeConj [Fintype Flavor] {f : Pdf (Species Flavor)}
    (h : SumRuleAssumptions f) : SumRuleAssumptions (chargeConj f) :=
  h.comap conj_involutive.bijective

@[simp]
theorem SumRuleAssumptions.chargeConj_valenceTarget [Fintype Flavor] {f : Pdf (Species Flavor)}
    (h : SumRuleAssumptions f) (s : Species Flavor) :
    h.chargeConj.valenceTarget s = h.valenceTarget s.conj :=
  (rfl)

/-- **The momentum sum rule, quarks against the gluon.** When the momentum fractions of all parton
species sum to one at the scale `Q2` (the momentum field `PDF.SumRuleAssumptions.momentum` of the
sum-rule bundle at that scale), the momentum fractions `∫₀¹ x q_i` and `∫₀¹ x qbar_i` of the quarks
and antiquarks of all flavours add up to one minus the momentum fraction `∫₀¹ x g` of the gluon: the
momentum the quarks and antiquarks do not carry is carried by the gluon. -/
theorem sum_mellinMoment_one_quark_add_antiquark_eq_one_sub [Fintype Flavor]
    {f : Pdf (Species Flavor)} {Q2 : ℝ} (hmom : ∑ s, mellinMoment f 1 s Q2 = 1) :
    ∑ i, (mellinMoment f 1 (.quark i) Q2 + mellinMoment f 1 (.antiquark i) Q2)
      = 1 - mellinMoment f 1 .gluon Q2 := by
  rw [Species.sum_univ] at hmom
  rw [Finset.sum_add_distrib]
  linarith

/-- The valence number `∫₀¹ (q_i(x, Q²) - qbar_i(x, Q²)) dx` of flavour `i` in the density `f`:
the net number of quarks of flavour `i` that the density carries at the scale `Q2`. It is the
zeroth power moment, `mellinMoment f 0`, of the quark density minus that of the antiquark
density. -/
def valenceNumber (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) : ℝ :=
  mellinMoment f 0 (.quark i) Q2 - mellinMoment f 0 (.antiquark i) Q2

theorem valenceNumber_def (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) :
    valenceNumber f i Q2 = mellinMoment f 0 (.quark i) Q2 - mellinMoment f 0 (.antiquark i) Q2 :=
  (rfl)

/-- The valence density `q_i(x, Q²) - qbar_i(x, Q²)` of flavour `i` in the density `f`, as a
function of the momentum fraction `x` at the scale `Q2`: the quark density of flavour `i` minus
its antiquark density. When both are integrable on the unit interval its integral there is the
valence number (`valenceNumber_eq_intervalIntegral_valenceDensity`). -/
def valenceDensity (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) : ℝ → ℝ :=
  fun x => f (.quark i) x Q2 - f (.antiquark i) x Q2

@[simp]
theorem valenceDensity_apply (f : Pdf (Species Flavor)) (i : Flavor) (Q2 x : ℝ) :
    valenceDensity f i Q2 x = f (.quark i) x Q2 - f (.antiquark i) x Q2 :=
  (rfl)

/-- The valence density of a species-wise rescaling (`weight`): the quark density times the
quark's weight minus the antiquark density times the antiquark's weight. -/
theorem valenceDensity_weight (w : Species Flavor → ℝ) (f : Pdf (Species Flavor)) (i : Flavor)
    (Q2 x : ℝ) :
    valenceDensity (weight w f) i Q2 x =
      w (.quark i) * f (.quark i) x Q2 - w (.antiquark i) * f (.antiquark i) x Q2 := by
  rw [valenceDensity_apply, weight_apply, weight_apply]

/-- Under the sum-rule bundle, the valence number of a flavour is the target value of its quark
minus that of its antiquark, at every scale. -/
theorem valenceNumber_eq_sub_valenceTarget [Fintype Flavor] {f : Pdf (Species Flavor)}
    (h : SumRuleAssumptions f) (i : Flavor) (Q2 : ℝ) :
    valenceNumber f i Q2 = h.valenceTarget (.quark i) - h.valenceTarget (.antiquark i) := by
  rw [valenceNumber_def, h.valence, h.valence]

/-- **Prescribed valence numbers are a condition on the valence targets.** For a density carrying
the sum-rule bundle, carrying the valence numbers `v` at every flavour and every scale holds
exactly when the target of the quark of each flavour minus that of its antiquark is `v` at that
flavour. In particular such a prescription constrains no other datum of the bundle. -/
theorem forall_valenceNumber_eq_iff_valenceTarget [Fintype Flavor] {f : Pdf (Species Flavor)}
    (h : SumRuleAssumptions f) (v : Flavor → ℝ) :
    (∀ i Q2, valenceNumber f i Q2 = v i) ↔
      ∀ i, h.valenceTarget (.quark i) - h.valenceTarget (.antiquark i) = v i := by
  refine ⟨fun hf i => ?_, fun hf i Q2 => ?_⟩
  · rw [← valenceNumber_eq_sub_valenceTarget h i 0]
    exact hf i 0
  · rw [valenceNumber_eq_sub_valenceTarget h i Q2]
    exact hf i

/-- Charge conjugation negates the valence number of every flavour. -/
@[simp]
theorem valenceNumber_chargeConj (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) :
    valenceNumber (chargeConj f) i Q2 = -valenceNumber f i Q2 := by
  simp [valenceNumber_def]

/-- Charge conjugation negates the valence density of every flavour. -/
@[simp]
theorem valenceDensity_chargeConj (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) :
    valenceDensity (chargeConj f) i Q2 = -valenceDensity f i Q2 := by
  funext x
  simp

/-- A flavour whose quark and antiquark densities coincide on the unit interval at the scale
`Q2` has vanishing valence number there. -/
theorem valenceNumber_eq_zero_of_quark_eq_antiquark {f : Pdf (Species Flavor)} {i : Flavor}
    {Q2 : ℝ} (h : Set.EqOn (f (.quark i) · Q2) (f (.antiquark i) · Q2) (Set.Icc 0 1)) :
    valenceNumber f i Q2 = 0 := by
  rw [valenceNumber_def, mellinMoment_congr h, sub_self]

/-- A density invariant under charge conjugation has vanishing valence number for every flavour
at every scale. -/
theorem valenceNumber_eq_zero_of_chargeConj_eq {f : Pdf (Species Flavor)} (h : chargeConj f = f)
    (i : Flavor) (Q2 : ℝ) : valenceNumber f i Q2 = 0 :=
  valenceNumber_eq_zero_of_quark_eq_antiquark fun x _ => by
    simpa using congr_fun₃ h (.antiquark i) x Q2

/-- **The valence number as one integral.** When the quark and the antiquark densities of a
flavour are separately integrable on the unit interval, its valence number is the interval integral
of their difference, `∫₀¹ (q_i - qbar_i)`. -/
theorem valenceNumber_eq_intervalIntegral {f : Pdf (Species Flavor)} {i : Flavor} {Q2 : ℝ}
    (hq : IntervalIntegrable (fun x => f (.quark i) x Q2) MeasureTheory.volume 0 1)
    (hqbar : IntervalIntegrable (fun x => f (.antiquark i) x Q2) MeasureTheory.volume 0 1) :
    valenceNumber f i Q2 = ∫ x in (0 : ℝ)..1, (f (.quark i) x Q2 - f (.antiquark i) x Q2) := by
  rw [valenceNumber_def, mellinMoment_zero_sub_mellinMoment_zero hq hqbar]

/-- **The valence number is the interval integral of the valence density** over the unit interval,
when the quark and the antiquark densities of the flavour are separately integrable there:
`valenceNumber_eq_intervalIntegral` with the integrand folded into `valenceDensity`. -/
theorem valenceNumber_eq_intervalIntegral_valenceDensity {f : Pdf (Species Flavor)}
    {i : Flavor} {Q2 : ℝ}
    (hq : IntervalIntegrable (fun x => f (.quark i) x Q2) MeasureTheory.volume 0 1)
    (hqbar : IntervalIntegrable (fun x => f (.antiquark i) x Q2) MeasureTheory.volume 0 1) :
    valenceNumber f i Q2 = ∫ x in (0 : ℝ)..1, valenceDensity f i Q2 x := by
  simpa only [valenceDensity_apply] using valenceNumber_eq_intervalIntegral hq hqbar

/-! ### The quark plus and minus antiquark densities

The charge-conjugation even combination `q_i + qbar_i` of a flavour is what a vector current that
couples to quarks and antiquarks with the same squared charge sees, for instance the leading-order
`F₂ = x Σᵢ eᵢ² (qᵢ + qbarᵢ)`; the odd combination `q_i - qbar_i` is the valence density.
-/

/-- The quark plus antiquark density of each flavour, `q_i + qbar_i`, as a density over the
flavours: the sum of the pullbacks of the quark and of the antiquark densities. -/
def quarkAddAntiquark (f : Pdf (Species Flavor)) : Pdf Flavor :=
  comap Species.quark f + comap Species.antiquark f

/-- The quark plus antiquark density is the sum of the pullbacks of the quark and of the
antiquark densities. -/
theorem quarkAddAntiquark_eq_comap_add_comap (f : Pdf (Species Flavor)) :
    quarkAddAntiquark f = comap Species.quark f + comap Species.antiquark f :=
  (rfl)

@[simp]
theorem quarkAddAntiquark_apply (f : Pdf (Species Flavor)) (i : Flavor) (x Q2 : ℝ) :
    quarkAddAntiquark f i x Q2 = f (.quark i) x Q2 + f (.antiquark i) x Q2 := by
  rw [quarkAddAntiquark_eq_comap_add_comap, Pi.add_apply, Pi.add_apply, Pi.add_apply, comap_apply,
    comap_apply]

/-- The signed valence density of each flavour, `q_i - qbar_i`, as a density over the flavours:
the difference of the pullbacks of the quark and antiquark densities. -/
def quarkSubAntiquark (f : Pdf (Species Flavor)) : Pdf Flavor :=
  comap Species.quark f - comap Species.antiquark f

/-- The signed valence density is the difference of the quark and antiquark pullbacks. -/
theorem quarkSubAntiquark_eq_comap_sub_comap (f : Pdf (Species Flavor)) :
    quarkSubAntiquark f = comap Species.quark f - comap Species.antiquark f :=
  (rfl)

/-- The value of the signed valence density at momentum fraction `x` and scale `Q2`. -/
@[simp]
theorem quarkSubAntiquark_apply (f : Pdf (Species Flavor)) (i : Flavor) (x Q2 : ℝ) :
    quarkSubAntiquark f i x Q2 = f (.quark i) x Q2 - f (.antiquark i) x Q2 :=
  (rfl)

/-- At a fixed scale, the signed valence PDF gives the valence density of each flavour. -/
theorem quarkSubAntiquark_apply_eq_valenceDensity (f : Pdf (Species Flavor)) (i : Flavor)
    (x Q2 : ℝ) : quarkSubAntiquark f i x Q2 = valenceDensity f i Q2 x :=
  (rfl)

/-- The quark plus antiquark density is invariant under charge conjugation: a hadron and its
antiparticle have the same `q_i + qbar_i`. -/
@[simp]
theorem quarkAddAntiquark_chargeConj (f : Pdf (Species Flavor)) :
    quarkAddAntiquark (chargeConj f) = quarkAddAntiquark f := by
  ext i x Q2
  simp [add_comm]

/-- Charge conjugation negates the signed valence PDF of every flavour. -/
@[simp]
theorem quarkSubAntiquark_chargeConj (f : Pdf (Species Flavor)) :
    quarkSubAntiquark (chargeConj f) = -quarkSubAntiquark f := by
  ext i x Q2
  simp

/-- If every flavour in `s` has vanishing quark and antiquark densities at `x` and `Q2`, every
weighted sum of `q + qbar` over `s` vanishes there. -/
theorem sum_mul_quarkAddAntiquark_eq_zero {f : Pdf (Species Flavor)} {s : Finset Flavor}
    {x Q2 : ℝ} (h : ∀ i ∈ s, f (.quark i) x Q2 = 0 ∧ f (.antiquark i) x Q2 = 0)
    (g : Flavor → ℝ) : ∑ i ∈ s, g i * quarkAddAntiquark f i x Q2 = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [(h i hi).1, (h i hi).2]

/-- If every flavour in `s` has vanishing quark and antiquark densities at `x` and `Q2`, every
weighted sum of `q - qbar` over `s` vanishes there. -/
theorem sum_mul_quarkSubAntiquark_eq_zero {f : Pdf (Species Flavor)} {s : Finset Flavor}
    {x Q2 : ℝ} (h : ∀ i ∈ s, f (.quark i) x Q2 = 0 ∧ f (.antiquark i) x Q2 = 0)
    (g : Flavor → ℝ) : ∑ i ∈ s, g i * quarkSubAntiquark f i x Q2 = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [(h i hi).1, (h i hi).2]

/-- When the quark and the antiquark moment integrands are integrable on the unit interval, the
moment of `q_i + qbar_i` is the sum of the moments of the quark and of the antiquark density. -/
theorem mellinMoment_quarkAddAntiquark {f : Pdf (Species Flavor)} {n : ℕ} {i : Flavor} {Q2 : ℝ}
    (hq : IntervalIntegrable (fun x => x ^ n * f (.quark i) x Q2) MeasureTheory.volume 0 1)
    (hqbar : IntervalIntegrable (fun x => x ^ n * f (.antiquark i) x Q2) MeasureTheory.volume 0 1) :
    mellinMoment (quarkAddAntiquark f) n i Q2
      = mellinMoment f n (.quark i) Q2 + mellinMoment f n (.antiquark i) Q2 := by
  have hq' : IntervalIntegrable (fun x => x ^ n * comap Species.quark f i x Q2)
      MeasureTheory.volume 0 1 := by
    simpa only [comap_apply] using hq
  have hqbar' : IntervalIntegrable (fun x => x ^ n * comap Species.antiquark f i x Q2)
      MeasureTheory.volume 0 1 := by
    simpa only [comap_apply] using hqbar
  rw [quarkAddAntiquark_eq_comap_add_comap, mellinMoment_add hq' hqbar', mellinMoment_comap,
    mellinMoment_comap]

/-- The quark plus antiquark density of a parton density is a parton density. -/
theorem IsPartonDensity.quarkAddAntiquark {f : Pdf (Species Flavor)} (h : IsPartonDensity f) :
    IsPartonDensity (quarkAddAntiquark f) := by
  rw [quarkAddAntiquark_eq_comap_add_comap]
  exact (h.comap _).add (h.comap _)

/-- The quark plus antiquark density of a regular density is regular. -/
theorem Regularity.quarkAddAntiquark {f : Pdf (Species Flavor)} (h : Regularity f) :
    Regularity (quarkAddAntiquark f) := by
  rw [quarkAddAntiquark_eq_comap_add_comap]
  exact (h.comap _).add (h.comap _)

/-- The quark plus antiquark density preserves the density assumptions. -/
theorem Assumptions.quarkAddAntiquark {f : Pdf (Species Flavor)} (h : Assumptions f) :
    Assumptions (quarkAddAntiquark f) := by
  rw [quarkAddAntiquark_eq_comap_add_comap]
  exact (h.comap _).add (h.comap _)

/-- The helicity charge `Δq_i(Q²) = ∫₀¹ (Δq_i(x, Q²) + Δqbar_i(x, Q²)) dx` of flavour `i` in the
helicity distribution `f`: the fraction of the target's spin carried by the quarks and antiquarks
of flavour `i` at the scale `Q2`. It is the zeroth power moment, `mellinMoment f 0`, of the quark
density plus that of the antiquark density, the charge-conjugation even counterpart of
`valenceNumber`. -/
def helicityCharge (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) : ℝ :=
  mellinMoment f 0 (.quark i) Q2 + mellinMoment f 0 (.antiquark i) Q2

theorem helicityCharge_def (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) :
    helicityCharge f i Q2 = mellinMoment f 0 (.quark i) Q2 + mellinMoment f 0 (.antiquark i) Q2 :=
  (rfl)

/-- When the quark and antiquark densities of flavour `i` are integrable on the unit interval, the
helicity charge is the single integral `∫₀¹ (Δq_i(x, Q²) + Δqbar_i(x, Q²)) dx`. -/
theorem helicityCharge_eq_integral {f : Pdf (Species Flavor)} {i : Flavor} {Q2 : ℝ}
    (hq : MeasureTheory.IntegrableOn (fun x : ℝ => f (.quark i) x Q2) (Set.Icc 0 1))
    (hqbar : MeasureTheory.IntegrableOn (fun x : ℝ => f (.antiquark i) x Q2) (Set.Icc 0 1)) :
    helicityCharge f i Q2 =
      ∫ x in Set.Icc (0 : ℝ) 1, (f (.quark i) x Q2 + f (.antiquark i) x Q2) := by
  rw [helicityCharge_def, mellinMoment_zero_eq_integral, mellinMoment_zero_eq_integral,
    MeasureTheory.integral_add hq hqbar]

/-- When the quark and antiquark densities of flavour `i` are integrable on the unit interval, the
helicity charge is the zeroth moment of the quark plus antiquark density `q_i + qbar_i`. -/
theorem helicityCharge_eq_mellinMoment_quarkAddAntiquark {f : Pdf (Species Flavor)} {i : Flavor}
    {Q2 : ℝ} (hq : IntervalIntegrable (fun x => f (.quark i) x Q2) MeasureTheory.volume 0 1)
    (hqbar : IntervalIntegrable (fun x => f (.antiquark i) x Q2) MeasureTheory.volume 0 1) :
    helicityCharge f i Q2 = mellinMoment (quarkAddAntiquark f) 0 i Q2 := by
  rw [helicityCharge_def, mellinMoment_quarkAddAntiquark
    (by simpa only [pow_zero, one_mul] using hq) (by simpa only [pow_zero, one_mul] using hqbar)]

/-- Charge conjugation preserves the helicity charge of every flavour: it exchanges the quark and
antiquark terms of the sum. -/
@[simp]
theorem helicityCharge_chargeConj (f : Pdf (Species Flavor)) (i : Flavor) (Q2 : ℝ) :
    helicityCharge (chargeConj f) i Q2 = helicityCharge f i Q2 := by
  simp [helicityCharge_def, add_comm]

end PDF

end Parton
end Particles
end EpsilonEridani
