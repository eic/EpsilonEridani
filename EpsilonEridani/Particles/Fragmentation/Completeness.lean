/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear.Basic
public import EpsilonEridani.Particles.Fragmentation.MomentumSumRule
-- The Borel σ-algebra on `Lorentz.Vector` in `IsHadronComplete` is an instance of this module.
public import Physlib.SpaceAndTime.SpaceTime.Basic
import EpsilonEridani.Mathematics.Basic.ENNReal.BigOperatorsExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.DiracExtensions
import EpsilonEridani.Mathematics.MeasureTheory.UnitIntervalUniform
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Completeness of the hadron sum and the momentum sum rule

The momentum sum rule `∑_h ∫₀¹ dz z D_h^i(z, Q²) = 1` for fragmentation functions states that the
hadrons produced by a parton carry all of its momentum. For the densities extracted from the
final-state sum of a `FragCorrelator` it is a consequence of three facts about the complete
hadronic final states of the parton, provided that the densities exist, that is, that the fraction
spectrum of each species is absolutely continuous with respect to Lebesgue measure on `(0, 1]`:

* *completeness*: a final state of the correlator for the species `h`, the observed hadron together
  with an unobserved system, is a complete final state with one of its hadrons of species `h`
  singled out, and the weighted final-state sum becomes the sum over the complete final states and
  over the hadrons of species `h` in each, an equality of measures;
* *light-cone momentum conservation*: the hadrons of a complete final state together carry the
  light-cone momentum `k · n` of the parton, which is nonzero;
* *normalization*: the probabilities of the complete final states add up to one.

A complete final state is a multiset of hadron species with their momenta, and the complete final
states are distributed according to a measure `ν`, the squared overlap of the states with the
state of the fragmenting parton. The correlator describes the same state in the frame in which the
observed hadron has its fixed momentum `P_h`, with a light-cone direction normalized to `P_h`. The
relation `FragCorrelator.SinglesOut` states that a Lorentz transformation connects the two
descriptions, which identifies the unobserved momentum with that of the remaining hadrons and
`FragCorrelator.fraction` with the share of the hadron in the light-cone momentum of the state
(`FragCorrelator.SinglesOut.fraction_eq`).

Completeness is the hypothesis `IsHadronComplete` on the final-state sums of the correlators. Their
states are weighted as in `FragCorrelator.stateNumberMeasure`, by the squared matrix element and the
collinear quark weight `z ^ 3`, the weight with which they enter the collinear density. Together
with momentum conservation it implies that the number density of each species counts the hadrons of
the complete final states (`IsHadronComplete.numberMeasure_eq`). Conservation and normalization are
separate hypotheses of the theorems. Without normalization the momentum fractions add up to the
total weight of the final states.

## Main definitions

* `hadronMomenta S h`, `hadronFractions k n S h`: the multisets of the momenta and of the light-cone
  fractions of the hadrons of species `h` in the final state `S`.
* `FragCorrelator.SinglesOut`: a final state of the correlator is a complete final state with one
  hadron singled out.
* `IsHadronComplete`: completeness of the hadron sum.

## Main results

* `IsHadronComplete.numberMeasure_eq`: completeness and light-cone momentum conservation imply that
  the number density of the species `h` is the integral over `ν` of the counting measure of the
  light-cone fractions of the hadrons of species `h` in the complete final states.
* `IsHadronComplete.numberMeasure_univ`: completeness alone implies that the total mass of the
  number density of the species `h` is the integral over `ν` of the number of hadrons of species
  `h`. If `ν` is a probability measure, this is the mean multiplicity.
* `momentumSumRule_collinearDensity`: completeness, conservation of a nonzero light-cone momentum,
  normalization and absolute continuity of the fraction spectra imply `MomentumSumRule` for the
  collinear densities.
* `IsHadronComplete.sum_setIntegral_mul_collinearDensity`: under completeness, conservation of a
  nonzero light-cone momentum and absolute continuity of the fraction spectra, the first moments at
  a fixed flavour and scale add up to the total weight of the complete final states, if that is
  finite.
* `IsHadronComplete.sum_setIntegral_mul_const_mul_collinearDensity_eq_one_iff`: under completeness,
  conservation of a nonzero light-cone momentum, normalization and absolute continuity of the
  fraction spectra on `(0, 1]`, the sum rule fixes the constant factor of the collinear densities.
* `IsHadronComplete.setLIntegral_collinearDensity`: under completeness, σ-finiteness and absolute
  continuity of the fraction spectrum, the zeroth moment of the collinear density of the species `h`
  is the integral over `ν` of the number of hadrons of species `h`, both possibly infinite.
  Momentum conservation is not needed.
* `exists_isHadronComplete_collinearDensity_ae_eq_twoSpeciesFrag`: normalized, momentum-conserving
  complete final states of two hadron species that realize the family `twoSpeciesFrag`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §12.4.
* J. C. Collins and D. E. Soper, *Parton distribution and decay functions*, Nucl. Phys. B194 (1982)
  445–492.
* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016)
  136–202, arXiv:1607.02521, §2.
-/

public section

noncomputable section

open MeasureTheory Lorentz.Vector Set
open scoped ENNReal

namespace EpsilonEridani.Particles.Fragmentation

/-! ### Complete hadronic final states -/

section FinalState

variable {Hadron : Type*} [DecidableEq Hadron]

/-- The momenta of the hadrons of species `h` in the final state `S`, a multiset of hadron species
with their momenta. A species occurring several times contributes one entry for each hadron. -/
def hadronMomenta (S : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    Multiset Lorentz.Vector :=
  (S.filter fun p => p.1 = h).map Prod.snd

theorem hadronMomenta_def (S : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    hadronMomenta S h = (S.filter fun p => p.1 = h).map Prod.snd := (rfl)

@[simp]
theorem hadronMomenta_zero (h : Hadron) :
    hadronMomenta (0 : Multiset (Hadron × Lorentz.Vector)) h = 0 := (rfl)

@[simp]
theorem hadronMomenta_cons (S : Multiset (Hadron × Lorentz.Vector)) (p : Hadron × Lorentz.Vector)
    (h : Hadron) :
    hadronMomenta (p ::ₘ S) h =
      if p.1 = h then p.2 ::ₘ hadronMomenta S h else hadronMomenta S h := by
  by_cases hp : p.1 = h <;> simp [hadronMomenta_def, hp]

@[simp]
theorem hadronMomenta_singleton (p : Hadron × Lorentz.Vector) (h : Hadron) :
    hadronMomenta {p} h = if p.1 = h then {p.2} else 0 := by
  by_cases hp : p.1 = h <;> simp [← Multiset.cons_zero, hp]

@[simp]
theorem hadronMomenta_add (S T : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    hadronMomenta (S + T) h = hadronMomenta S h + hadronMomenta T h := by
  simp [hadronMomenta_def]

@[simp]
theorem mem_hadronMomenta {S : Multiset (Hadron × Lorentz.Vector)} {h : Hadron}
    {q : Lorentz.Vector} : q ∈ hadronMomenta S h ↔ (h, q) ∈ S := by
  simp [hadronMomenta_def]

@[simp]
theorem card_hadronMomenta (S : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    (hadronMomenta S h).card = S.countP fun p => p.1 = h := by
  rw [hadronMomenta_def, Multiset.card_map, Multiset.countP_eq_card_filter]

/-- The light-cone momentum fractions `(p · n) / (k · n)` of the hadrons of species `h` in the
final state `S`, produced by a parton of momentum `k`. -/
def hadronFractions (k n : Lorentz.Vector) (S : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    Multiset ℝ :=
  (hadronMomenta S h).map fun q => ⟪q, n⟫ₘ / ⟪k, n⟫ₘ

variable (k n : Lorentz.Vector) (S : Multiset (Hadron × Lorentz.Vector))

theorem hadronFractions_def (h : Hadron) :
    hadronFractions k n S h = (hadronMomenta S h).map fun q => ⟪q, n⟫ₘ / ⟪k, n⟫ₘ := (rfl)

@[simp]
theorem hadronFractions_zero (h : Hadron) :
    hadronFractions k n (0 : Multiset (Hadron × Lorentz.Vector)) h = 0 := (rfl)

@[simp]
theorem hadronFractions_cons (p : Hadron × Lorentz.Vector) (h : Hadron) :
    hadronFractions k n (p ::ₘ S) h =
      if p.1 = h then (⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ) ::ₘ hadronFractions k n S h
      else hadronFractions k n S h := by
  by_cases hp : p.1 = h <;> simp [hadronFractions_def, hp]

@[simp]
theorem hadronFractions_singleton (p : Hadron × Lorentz.Vector) (h : Hadron) :
    hadronFractions k n {p} h = if p.1 = h then {⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ} else 0 := by
  by_cases hp : p.1 = h <;> simp [hadronFractions_def, hp]

@[simp]
theorem hadronFractions_add (T : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    hadronFractions k n (S + T) h = hadronFractions k n S h + hadronFractions k n T h := by
  simp [hadronFractions_def]

@[simp]
theorem mem_hadronFractions {h : Hadron} {z : ℝ} :
    z ∈ hadronFractions k n S h ↔ ∃ p, (h, p) ∈ S ∧ ⟪p, n⟫ₘ / ⟪k, n⟫ₘ = z := by
  simp [hadronFractions_def]

@[simp]
theorem card_hadronFractions (h : Hadron) :
    (hadronFractions k n S h).card = S.countP fun p => p.1 = h := by
  rw [hadronFractions_def, Multiset.card_map, card_hadronMomenta]

/-- The light-cone momentum fractions of all the hadrons of a final state add up to the
light-cone momentum of the state in units of that of the parton. -/
theorem sum_sum_hadronFractions [Fintype Hadron] :
    ∑ h, (hadronFractions k n S h).sum = ⟪(S.map Prod.snd).sum, n⟫ₘ / ⟪k, n⟫ₘ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons p S ih =>
    have hcons : ∀ h, (hadronFractions k n (p ::ₘ S) h).sum =
        (if p.1 = h then ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ else 0) + (hadronFractions k n S h).sum := by
      intro h
      by_cases hp : p.1 = h <;> simp [hp]
    rw [Finset.sum_congr rfl fun h _ => hcons h, Finset.sum_add_distrib, ih]
    simp [add_div]

end FinalState

/-! ### Completeness of the hadron sum -/

section SinglesOut

variable {Hadron Flavor : Type*}

/-- The final state of the correlator `K` with unobserved momentum `r` is the complete final state
`T` with its hadron of momentum `q` singled out. The hadron has the observed species, the unobserved
system consists of the other hadrons `U` of `T`, and a Lorentz transformation `Λ` takes the frame of
`T` to the frame of `K`: it maps `q` to the observed momentum, the momentum of `U` to `r`, and the
light-cone direction `n` to a nonzero multiple of that of `K`. -/
def FragCorrelator.SinglesOut (K : FragCorrelator Hadron Flavor) (n : Lorentz.Vector)
    (T : Multiset (Hadron × Lorentz.Vector)) (q r : Lorentz.Vector) : Prop :=
  ∃ (U : Multiset (Hadron × Lorentz.Vector)) (Λ : LorentzGroup 3) (c : ℝ), c ≠ 0 ∧
    T = (K.hadron, q) ::ₘ U ∧ Λ • q = K.momentum ∧ Λ • (U.map Prod.snd).sum = r ∧
    Λ • n = c • K.lightConeDirection

theorem FragCorrelator.singlesOut_iff {K : FragCorrelator Hadron Flavor} {n : Lorentz.Vector}
    {T : Multiset (Hadron × Lorentz.Vector)} {q r : Lorentz.Vector} :
    K.SinglesOut n T q r ↔
      ∃ (U : Multiset (Hadron × Lorentz.Vector)) (Λ : LorentzGroup 3) (c : ℝ), c ≠ 0 ∧
        T = (K.hadron, q) ::ₘ U ∧ Λ • q = K.momentum ∧ Λ • (U.map Prod.snd).sum = r ∧
        Λ • n = c • K.lightConeDirection := (Iff.rfl)

/-- The fraction measured by the correlator is the share of the singled-out hadron in the light-cone
momentum of the complete final state. -/
theorem FragCorrelator.SinglesOut.fraction_eq {K : FragCorrelator Hadron Flavor}
    {n : Lorentz.Vector} {T : Multiset (Hadron × Lorentz.Vector)} {q r : Lorentz.Vector}
    (h : K.SinglesOut n T q r) :
    K.fraction r = ⟪q, n⟫ₘ / ⟪(T.map Prod.snd).sum, n⟫ₘ := by
  obtain ⟨U, Λ, c, hc, rfl, hq, hU, hn⟩ := h
  exact K.fraction_eq_div_of_lorentz Λ hc hq (by simp [smul_add, hq, hU]) hn

end SinglesOut

section Completeness

variable {Hadron Flavor X Y E : Type*} [DecidableEq Hadron] [MeasurableSpace X]
  [MeasurableSpace Y] [NormedAddCommGroup E]

/-- **Completeness of the hadron sum**, for a parton of flavour `i` at the squared scale `Q2`. The
complete final states `S y` of the parton are distributed according to `ν`. The hadron sum of the
correlators `K h`, with observed species `h`, is complete when almost every final state of `K h`,
with respect to `FragCorrelator.stateNumberMeasure`, is a complete final state with one of its
hadrons of species `h` singled out, and the pushforward of `FragCorrelator.stateNumberMeasure` to
these choices is the counting measure of the hadrons of species `h` in `S y`, integrated over `ν`.
This is an equality of measures: several final states of `K h` may share the weight of one choice,
and states of zero weight are unconstrained. The labels of the correlators are part of the
hypothesis, so that `K h` is the correlator for the species `h`, the flavour `i` and the scale
`Q2`. -/
structure IsHadronComplete (i : Flavor) (Q2 : ℝ) (K : Hadron → FragCorrelator Hadron Flavor)
    (μ : Hadron → Measure X) (r : Hadron → X → Lorentz.Vector)
    (A : FragCorrelator Hadron Flavor → ℝ → X → E)
    (ν : Measure Y) (S : Y → Multiset (Hadron × Lorentz.Vector)) (n : Lorentz.Vector) :
    Prop where
  /-- The correlator `K h` observes the species `h`. -/
  hadron_eq : ∀ h, (K h).hadron = h
  /-- All the correlators describe the same parton flavour. -/
  flavor_eq : ∀ h, (K h).flavor = i
  /-- All the correlators are taken at the same scale. -/
  scaleSq_eq : ∀ h, (K h).scaleSq = Q2
  /-- The light-cone frequency is almost everywhere measurable for the final-state measure. -/
  aemeasurable_frequency : ∀ h, AEMeasurable (fun x => (K h).frequency (r h x)) (μ h)
  /-- The weight depends measurably on the final state of the correlator. -/
  aemeasurable_stateWeight : ∀ h, AEMeasurable ((K h).stateWeight A) (μ h)
  /-- The counting measure of the hadrons of each species depends measurably on the complete final
  state. -/
  aemeasurable_sum_map_dirac_hadronMomenta : ∀ h, AEMeasurable
    (fun y => ((hadronMomenta (S y) h).map fun q => Measure.dirac (y, q)).sum) ν
  /-- A map `σ` takes almost every final state `x` of `K h`, with respect to `stateNumberMeasure`,
  to a complete final state and the momentum of the hadron singled out in it. Under `σ` the
  final-state sum of `K h` becomes the sum over the complete final states and over the hadrons of
  species `h` in each of them. -/
  exists_singlesOut : ∀ h, ∃ σ : X → Y × Lorentz.Vector, Measurable σ ∧
    (∀ᵐ x ∂(K h).stateNumberMeasure (μ h) (r h) A,
      (K h).SinglesOut n (S (σ x).1) (σ x).2 (r h x)) ∧
    ((K h).stateNumberMeasure (μ h) (r h) A).map σ =
      ν.bind fun y => ((hadronMomenta (S y) h).map fun q => Measure.dirac (y, q)).sum

namespace IsHadronComplete

variable {i : Flavor} {Q2 : ℝ}
  {K : Hadron → FragCorrelator Hadron Flavor} {μ : Hadron → Measure X}
  {r : Hadron → X → Lorentz.Vector} {A : FragCorrelator Hadron Flavor → ℝ → X → E}
  {ν : Measure Y} {S : Y → Multiset (Hadron × Lorentz.Vector)} {k n : Lorentz.Vector}

/-- Completeness of the hadron sum depends on the amplitude only through the weights of almost all
final states. The two amplitudes may take values in different spaces. -/
theorem congr_stateWeight {E' : Type*} [NormedAddCommGroup E']
    {A' : FragCorrelator Hadron Flavor → ℝ → X → E'} (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (h : ∀ h, (K h).stateWeight A =ᵐ[μ h] (K h).stateWeight A') :
    IsHadronComplete i Q2 K μ r A' ν S n where
  hadron_eq := hK.hadron_eq
  flavor_eq := hK.flavor_eq
  scaleSq_eq := hK.scaleSq_eq
  aemeasurable_frequency := hK.aemeasurable_frequency
  aemeasurable_stateWeight j := (hK.aemeasurable_stateWeight j).congr (h j)
  aemeasurable_sum_map_dirac_hadronMomenta := hK.aemeasurable_sum_map_dirac_hadronMomenta
  exists_singlesOut j :=
    (K j).stateNumberMeasure_congr_stateWeight _ _ (h j) ▸ hK.exists_singlesOut j

private theorem map_sum_map_dirac_hadronMomenta (S : Y → Multiset (Hadron × Lorentz.Vector))
    (k n : Lorentz.Vector) (h : Hadron) (y : Y) :
    (((hadronMomenta (S y) h).map fun q => Measure.dirac (y, q)).sum).map
        (fun p : Y × Lorentz.Vector => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ) =
      ((hadronFractions k n (S y) h).map Measure.dirac).sum := by
  simpa only [hadronFractions_def, Multiset.map_map, Function.comp_def] using
    ((hadronMomenta (S y) h).map fun q => (y, q)).map_sum_map_dirac
      (g := fun p : Y × Lorentz.Vector => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ) (by fun_prop)

/-- The counting measure of the light-cone fractions of the hadrons of each species depends
measurably on the complete final state. -/
theorem aemeasurable_sum_map_dirac_hadronFractions (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (k : Lorentz.Vector) (h : Hadron) :
    AEMeasurable (fun y => ((hadronFractions k n (S y) h).map Measure.dirac).sum) ν := by
  have hg : Measurable fun p : Y × Lorentz.Vector => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ := by fun_prop
  simpa only [Function.comp_def, map_sum_map_dirac_hadronMomenta] using
    (Measure.measurable_map _ hg).comp_aemeasurable
      (hK.aemeasurable_sum_map_dirac_hadronMomenta h)

private theorem ae_fst_of_map_eq {h : Hadron} {ρ : Measure X} {σ : X → Y × Lorentz.Vector}
    (hσ : Measurable σ)
    (hm : AEMeasurable
      (fun y => ((hadronMomenta (S y) h).map fun q => Measure.dirac (y, q)).sum) ν)
    (hmap : ρ.map σ =
      ν.bind fun y => ((hadronMomenta (S y) h).map fun q => Measure.dirac (y, q)).sum)
    {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂ρ, p (σ x).1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  refine measure_mono_null (t := σ ⁻¹' (Prod.fst ⁻¹' N)) (fun x hx => hN hx) ?_
  rw [← Measure.map_apply hσ (measurable_fst hNm), hmap,
    Measure.bind_apply (measurable_fst hNm) hm, lintegral_eq_zero_iff' ?_]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with y hy
    have := Multiset.sum_map_dirac_apply_eq_zero
      (s := (hadronMomenta (S y) h).map fun q => (y, q)) (measurable_fst hNm) (by simp [hy])
    simpa only [Multiset.map_map, Function.comp_def, Pi.zero_apply] using this
  · exact (Measure.measurable_coe (measurable_fst hNm)).comp_aemeasurable hm

/-- **The number density counts the hadrons of the complete final states.** If the hadron sum is
complete and the hadrons of almost every complete final state together carry the light-cone momentum
of the parton, the number density of the observed hadron is the integral, over the complete final
states with respect to `ν`, of the counting measure of the light-cone fractions of their hadrons of
species `h`. If `ν` is a probability measure, this is a mean over the complete final states. -/
theorem numberMeasure_eq (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) (h : Hadron) :
    (K h).numberMeasure (μ h) (r h) A =
      ν.bind fun y => ((hadronFractions k n (S y) h).map Measure.dirac).sum := by
  obtain ⟨σ, hσ, hsingle, hmap⟩ := hK.exists_singlesOut h
  have hg : Measurable fun p : Y × Lorentz.Vector => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ := by fun_prop
  have hfrac : (fun x => (K h).fraction (r h x)) =ᵐ[(K h).stateNumberMeasure (μ h) (r h) A]
      (fun p : Y × Lorentz.Vector => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ) ∘ σ := by
    filter_upwards [hsingle, ae_fst_of_map_eq hσ
      (hK.aemeasurable_sum_map_dirac_hadronMomenta h) hmap hS] with x hx hSx
    rw [hx.fraction_eq, hSx, Function.comp_apply]
  rw [(K h).numberMeasure_eq_map _ _ _ (hK.aemeasurable_frequency h)
      (hK.aemeasurable_stateWeight h),
    Measure.map_congr hfrac, ← Measure.map_map hg hσ, hmap,
    Measure.map_bind (hK.aemeasurable_sum_map_dirac_hadronMomenta h) hg.aemeasurable]
  simp only [map_sum_map_dirac_hadronMomenta]

/-- If the hadron sum is complete and the hadrons of almost every complete final state together
carry the light-cone momentum of the parton, lower integration against the number density of the
species `h` is the integral, over the complete final states with respect to `ν`, of the sum of the
test function over the fractions of their hadrons of species `h`. -/
theorem lintegral_numberMeasure (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) (h : Hadron)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(K h).numberMeasure (μ h) (r h) A =
      ∫⁻ y, ((hadronFractions k n (S y) h).map f).sum ∂ν := by
  rw [hK.numberMeasure_eq hS h,
    Measure.lintegral_bind (hK.aemeasurable_sum_map_dirac_hadronFractions k h) hf.aemeasurable]
  simp only [Multiset.lintegral_sum_map_dirac]

/-- **The total mass of the number density is the multiplicity.** If the hadron sum is complete,
the total mass of the number density of the species `h` is the integral over `ν` of the number of
hadrons of species `h` in the complete final states. If `ν` is a probability measure, this is the
mean multiplicity. Both sides may be infinite. -/
theorem numberMeasure_univ (hK : IsHadronComplete i Q2 K μ r A ν S n) (h : Hadron) :
    (K h).numberMeasure (μ h) (r h) A univ =
      ∫⁻ y, ((S y).countP fun p => p.1 = h : ℕ) ∂ν := by
  obtain ⟨σ, hσ, -, hmap⟩ := hK.exists_singlesOut h
  rw [(K h).numberMeasure_eq_map _ _ _ (hK.aemeasurable_frequency h)
      (hK.aemeasurable_stateWeight h),
    Measure.map_apply_univ
      (((K h).aemeasurable_fraction_comp (hK.aemeasurable_frequency h)).mono_ac
        (by
          rw [FragCorrelator.stateNumberMeasure_def]
          exact withDensity_absolutelyContinuous _ _)),
    ← Measure.map_apply_univ hσ.aemeasurable, hmap,
    Measure.bind_apply .univ (hK.aemeasurable_sum_map_dirac_hadronMomenta h)]
  refine lintegral_congr fun y => ?_
  simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map, card_hadronMomenta] using
    ((hadronMomenta (S y) h).map fun q => (y, q)).measure_univ_sum_map_dirac

/-- If the hadron sum is complete, the hadrons of almost every complete final state together carry
the light-cone momentum of the parton, and the fraction spectrum of the species `h` is σ-finite and
absolutely continuous on `(0, 1]`, lower integration against its collinear density is the integral,
over the complete final states with respect to `ν`, of the sum of the test function over the
fractions of their hadrons of species `h`. -/
theorem setLIntegral_collinearDensity_mul (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) {h : Hadron}
    [SigmaFinite ((K h).fractionMeasure (μ h) (r h) A)]
    (hac : (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((K h).collinearDensity (μ h) (r h) A z) * f z =
      ∫⁻ y, ((hadronFractions k n (S y) h).map f).sum ∂ν := by
  rw [(K h).setLIntegral_collinearDensity_mul (μ h) (r h) A hac hf.aemeasurable,
    hK.lintegral_numberMeasure hS h hf]

/-- **The zeroth moment is the multiplicity.** If the hadron sum is complete and the fraction
spectrum of the species `h` is σ-finite and absolutely continuous on `(0, 1]`, the integral of its
collinear density is the integral over `ν` of the number of hadrons of species `h` in the complete
final states. If `ν` is a probability measure, this is the mean multiplicity. Both sides may be
infinite. The theorem `sigmaFinite_fractionMeasure` gives σ-finiteness for finitely
many species and momentum-conserving complete final states of finite total weight. -/
theorem setLIntegral_collinearDensity (hK : IsHadronComplete i Q2 K μ r A ν S n) {h : Hadron}
    [SigmaFinite ((K h).fractionMeasure (μ h) (r h) A)]
    (hac : (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1)) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((K h).collinearDensity (μ h) (r h) A z) =
      ∫⁻ y, ((S y).countP fun p => p.1 = h : ℕ) ∂ν := by
  rw [← hK.numberMeasure_univ h, ← lintegral_one,
    ← (K h).setLIntegral_collinearDensity_mul (μ h) (r h) A hac aemeasurable_const]
  simp only [mul_one]

private theorem sum_lintegral_ofReal_numberMeasure_eq_lintegral [Fintype Hadron]
    (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) :
    ∑ h, ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A =
      ∫⁻ _, ENNReal.ofReal (⟪k, n⟫ₘ / ⟪k, n⟫ₘ) ∂ν := by
  have hmem : ∀ᵐ y ∂ν, ∀ h, ∀ z ∈ hadronFractions k n (S y) h, 0 ≤ z := by
    refine ae_all_iff.2 fun h => ?_
    have hae := (K h).ae_pos_numberMeasure (μ h) (r h) A
    rw [hK.numberMeasure_eq hS h] at hae
    filter_upwards [Measure.ae_ae_of_ae_bind
      (hK.aemeasurable_sum_map_dirac_hadronFractions k h) hae] with y hy z hz
    exact (Multiset.pure_le_ae_sum_map_dirac hz hy).le
  simp only [hK.lintegral_numberMeasure hS _ ENNReal.measurable_ofReal]
  rw [← lintegral_finsetSum' _ fun h _ => ?_]
  · refine lintegral_congr_ae ?_
    filter_upwards [hmem, hS] with y hy hSy
    simp only [← ENNReal.ofReal_multiset_sum_of_nonneg (hy _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun h _ => Multiset.sum_nonneg (hy h),
      sum_sum_hadronFractions, hSy]
  · simpa only [Multiset.lintegral_sum_map_dirac, Function.comp_def] using
      (Measure.measurable_lintegral ENNReal.measurable_ofReal).comp_aemeasurable
        (hK.aemeasurable_sum_map_dirac_hadronFractions k h)

/-- **The hadrons carry the momentum of the parton.** If the hadron sum is complete and the hadrons
of almost every complete final state together carry the nonzero light-cone momentum of the parton,
the momentum fractions carried by the hadrons of all species add up to the total weight of the
complete final states. -/
theorem sum_lintegral_ofReal_numberMeasure [Fintype Hadron]
    (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hk : ⟪k, n⟫ₘ ≠ 0) (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) :
    ∑ h, ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A = ν univ := by
  rw [hK.sum_lintegral_ofReal_numberMeasure_eq_lintegral hS, div_self hk, ENNReal.ofReal_one,
    lintegral_one]

section Density

variable [Finite Hadron] [IsFiniteMeasure ν] (hK : IsHadronComplete i Q2 K μ r A ν S n)
  (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ)

include hK hS

private theorem lintegral_ofReal_numberMeasure_ne_top (h : Hadron) :
    ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A ≠ ∞ := by
  cases nonempty_fintype Hadron
  have hle : ∫⁻ _, ENNReal.ofReal (⟪k, n⟫ₘ / ⟪k, n⟫ₘ) ∂ν ≤ ν univ := by
    rw [← lintegral_one]
    exact lintegral_mono fun _ => ENNReal.ofReal_le_one.2 (div_self_le_one _)
  rw [← hK.sum_lintegral_ofReal_numberMeasure_eq_lintegral hS] at hle
  exact ne_top_of_le_ne_top (measure_ne_top ν univ) ((Finset.single_le_sum
    (f := fun h => ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A)
    (fun _ _ => zero_le) (Finset.mem_univ h)).trans hle)

/-- For finitely many species and complete final states of finite total weight, completeness and
light-cone momentum conservation make the fraction spectrum of a species σ-finite, if it is
concentrated on positive fractions. -/
theorem sigmaFinite_fractionMeasure {h : Hadron}
    (hpos : ∀ᵐ z ∂(K h).fractionMeasure (μ h) (r h) A, 0 < z) :
    SigmaFinite ((K h).fractionMeasure (μ h) (r h) A) := by
  let w : ℝ → ℝ≥0∞ := (fun z => ENNReal.ofReal (z ^ 3)) * ENNReal.ofReal
  have hfin : IsFiniteMeasure (((K h).fractionMeasure (μ h) (r h) A).withDensity w) := by
    rw [withDensity_mul _ (by fun_prop) (by fun_prop), ← FragCorrelator.numberMeasure_def]
    exact isFiniteMeasure_withDensity (hK.lintegral_ofReal_numberMeasure_ne_top hS h)
  refine sigmaFinite_of_sigmaFinite_withDensity (w := w) (by fun_prop) ?_
  filter_upwards [hpos] with z hz
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hz 3)).ne' (ENNReal.ofReal_pos.2 hz).ne'

variable {h : Hadron}
  (hac : (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1))

include hac

private theorem setLIntegral_ofReal_mul_collinearDensity :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * (K h).collinearDensity (μ h) (r h) A z) =
      ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A := by
  have := hK.sigmaFinite_fractionMeasure hS
    (hac.ae_le ((ae_restrict_mem measurableSet_Ioc).mono fun _ hz => hz.1))
  rw [← (K h).setLIntegral_collinearDensity_mul (μ h) (r h) A hac (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  rw [ENNReal.ofReal_mul hz.1.le, mul_comm]

/-- For finitely many species, completeness, light-cone momentum conservation and finite total
weight of the complete final states make the first-moment integrand of the collinear density of a
species integrable, if its fraction spectrum is absolutely continuous on `(0, 1]`. -/
theorem integrableOn_mul_collinearDensity :
    IntegrableOn (fun z => z * (K h).collinearDensity (μ h) (r h) A z) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal, hK.setLIntegral_ofReal_mul_collinearDensity hS hac]
  · exact (hK.lintegral_ofReal_numberMeasure_ne_top hS h).lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg hz.1.le ((K h).collinearDensity_nonneg _ _ _ z)

end Density

/-- **The first moments add up to the total weight of the complete final states**, if this weight is
finite, the hadron sum over finitely many species is complete, the hadrons of almost every complete
final state together carry the nonzero light-cone momentum of the parton, and the fraction spectra
of all species are absolutely continuous on `(0, 1]`. For a parton state of unit norm the weight is
one, see `momentumSumRule_collinearDensity`. -/
theorem sum_setIntegral_mul_collinearDensity [Fintype Hadron] [IsFiniteMeasure ν]
    (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hac : ∀ h, (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    (hk : ⟪k, n⟫ₘ ≠ 0) (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) :
    ∑ h, ∫ z in Icc (0 : ℝ) 1, z * (K h).collinearDensity (μ h) (r h) A z = ν.real univ := by
  have hint : ∀ h, ∫ z in Icc (0 : ℝ) 1, z * (K h).collinearDensity (μ h) (r h) A z =
      (∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A).toReal := by
    intro h
    rw [integral_Icc_eq_integral_Ioc, ← hK.setLIntegral_ofReal_mul_collinearDensity hS (hac h)]
    refine integral_eq_lintegral_of_nonneg_ae ?_ (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg hz.1.le ((K h).collinearDensity_nonneg _ _ _ z)
  rw [Finset.sum_congr rfl fun h _ => hint h, ← ENNReal.toReal_sum fun h _ =>
    hK.lintegral_ofReal_numberMeasure_ne_top hS h,
    hK.sum_lintegral_ofReal_numberMeasure hk hS, measureReal_def]

/-- **The momentum sum rule fixes the normalization.** Suppose that the hadron sum over finitely
many species is complete, that the complete final states have total probability one and carry the
nonzero light-cone momentum of the parton, and that the fraction spectra of all species are
absolutely continuous on `(0, 1]`. Then the first moments of the collinear densities multiplied by a
common constant `c` add up to one exactly for `c = 1`. -/
theorem sum_setIntegral_mul_const_mul_collinearDensity_eq_one_iff [Fintype Hadron]
    [IsProbabilityMeasure ν] (hK : IsHadronComplete i Q2 K μ r A ν S n)
    (hac : ∀ h, (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    (hk : ⟪k, n⟫ₘ ≠ 0) (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) {c : ℝ} :
    ∑ h, ∫ z in Icc (0 : ℝ) 1, z * (c * (K h).collinearDensity (μ h) (r h) A z) = 1 ↔ c = 1 := by
  simp only [mul_left_comm _ c, integral_const_mul, ← Finset.mul_sum,
    hK.sum_setIntegral_mul_collinearDensity hac hk hS, probReal_univ, mul_one]

end IsHadronComplete

/-- **Completeness of the hadron sum implies the momentum sum rule.** Suppose that for every flavour
`i` and squared scale `Q2` the hadron sum of the correlators `C h i Q2` is complete, that the
complete final states are normalized to total probability one, and that their hadrons together carry
the nonzero light-cone momentum `k · n` of the parton. Then the collinear densities, when they exist
(`hac`), satisfy the momentum sum rule. -/
theorem momentumSumRule_collinearDensity {H F : Type} [Fintype H] [DecidableEq H]
    {C : H → F → ℝ → FragCorrelator H F} {m : H → F → ℝ → Measure X}
    {p : H → F → ℝ → X → Lorentz.Vector} {B : FragCorrelator H F → ℝ → X → E}
    {ν : F → ℝ → Measure Y} [∀ i Q2, IsProbabilityMeasure (ν i Q2)]
    {S : F → ℝ → Y → Multiset (H × Lorentz.Vector)} {k n : F → ℝ → Lorentz.Vector}
    (hC : ∀ i Q2, IsHadronComplete i Q2 (fun h => C h i Q2) (fun h => m h i Q2)
      (fun h => p h i Q2) B (ν i Q2) (S i Q2) (n i Q2))
    (hac : ∀ h i Q2, (C h i Q2).fractionMeasure (m h i Q2) (p h i Q2) B ≪
      volume.restrict (Ioc (0 : ℝ) 1))
    (hk : ∀ i Q2, ⟪k i Q2, n i Q2⟫ₘ ≠ 0)
    (hS : ∀ i Q2, ∀ᵐ y ∂ν i Q2, ⟪((S i Q2 y).map Prod.snd).sum, n i Q2⟫ₘ = ⟪k i Q2, n i Q2⟫ₘ) :
    MomentumSumRule fun h i z Q2 => (C h i Q2).collinearDensity (m h i Q2) (p h i Q2) B z := by
  refine (momentumSumRule_iff _).2 fun i Q2 =>
    ⟨fun h => (hC i Q2).integrableOn_mul_collinearDensity (hS i Q2) (hac h i Q2), ?_⟩
  simpa only [zMoment, pow_one, probReal_univ] using
    (hC i Q2).sum_setIntegral_mul_collinearDensity (hac · i Q2) (hk i Q2) (hS i Q2)

end Completeness

/-! ### Complete final states of two hadrons

A parton of light-like momentum `P` turns into the two massless collinear hadrons `(0, y P)` and
`(1, (1 - y) P)`, with probability density `2 y` in `y ∈ (0, 1]`. In the correlators the observed
hadron has momentum `P`, so the unobserved system has momentum `(1 / z - 1) P`. -/

section TwoHadron

open LightFront

private def collinearMomentum : Lorentz.Vector := ofLightFront 1 0 0

private def nullDirection : Lorentz.Vector := ofLightFront 0 1 0

private theorem collinearMomentum_nullDirection : ⟪collinearMomentum, nullDirection⟫ₘ = 1 := by
  simp [collinearMomentum, nullDirection]

private theorem causallyFollows_smul_collinearMomentum {c : ℝ} (hc : 0 ≤ c) :
    causallyFollows 0 (c • collinearMomentum) := by
  rw [causallyFollows_zero_iff]
  have ht : (c • collinearMomentum).timeComponent = c * (√2)⁻¹ := by
    simp [collinearMomentum, timeComponent]
  exact ⟨by simp [collinearMomentum], ht ▸ by positivity⟩

private def twoHadronCorrelator (Q2 : ℝ) (h : Fin 2) : FragCorrelator (Fin 2) Unit where
  hadron := h
  flavor := ()
  scaleSq := Q2
  momentum := collinearMomentum
  lightConeDirection := nullDirection
  linkPath := .straight
  momentum_future := by simpa using causallyFollows_smul_collinearMomentum zero_le_one
  lightConeDirection_future := by
    rw [causallyFollows_zero_iff]
    simp [nullDirection, timeComponent]
  lightConeDirection_null := by simp [nullDirection]
  lightConeDirection_normalized := collinearMomentum_nullDirection

private def recoil (z : ℝ) : Lorentz.Vector := (z⁻¹ - 1) • collinearMomentum

private theorem frequency_recoil (Q2 : ℝ) (h : Fin 2) (z : ℝ) :
    (twoHadronCorrelator Q2 h).frequency (recoil z) = z⁻¹ := by
  rw [FragCorrelator.frequency_eq_one_add]
  simp [twoHadronCorrelator, recoil, collinearMomentum_nullDirection]

private theorem fraction_recoil (Q2 : ℝ) (h : Fin 2) (z : ℝ) :
    (twoHadronCorrelator Q2 h).fraction (recoil z) = z := by
  rw [FragCorrelator.fraction_def, frequency_recoil, inv_inv]

private def twoHadronAmplitude (K : FragCorrelator (Fin 2) Unit) (s z : ℝ) : ℂ :=
  Complex.exp (↑(-s * K.frequency (recoil z)) * Complex.I) * ((√(z ^ 3))⁻¹ : ℝ)

private def twoHadronMeasure (h : Fin 2) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    fun z => ENNReal.ofReal (twoSpeciesFrag h () z 0)

private theorem twoHadronMeasure_eq (h : Fin 2) :
    twoHadronMeasure h = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      fun z => ENNReal.ofReal (![2 * z, 2 * (1 - z)] h) := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [twoSpeciesFrag_def, indicatorUnitInterval_of_mem _ (Ioc_subset_Icc_self hz)]

private theorem measurable_twoHadronDensity (h : Fin 2) :
    Measurable fun z : ℝ => ![2 * z, 2 * (1 - z)] h :=
  Continuous.measurable (by fun_prop)

private theorem ae_mem_twoHadronMeasure (h : Fin 2) :
    ∀ᵐ z ∂twoHadronMeasure h, z ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem measurable_stateWeight (Q2 : ℝ) (h : Fin 2) :
    Measurable ((twoHadronCorrelator Q2 h).stateWeight twoHadronAmplitude) := by
  refine FragCorrelator.measurable_stateWeight _ _ ?_
  unfold twoHadronAmplitude
  simp only [neg_zero, zero_mul]
  fun_prop

private theorem measurable_frequency_recoil (Q2 : ℝ) (h : Fin 2) :
    Measurable fun z => (twoHadronCorrelator Q2 h).frequency (recoil z) := by
  simp only [frequency_recoil]
  fun_prop

private theorem fractionMeasure_eq (Q2 : ℝ) (h : Fin 2) :
    (twoHadronCorrelator Q2 h).fractionMeasure (twoHadronMeasure h) recoil twoHadronAmplitude =
      (twoHadronMeasure h).withDensity fun z =>
        ((twoHadronCorrelator Q2 h).stateWeight twoHadronAmplitude z : ℝ≥0∞) := by
  rw [FragCorrelator.fractionMeasure_eq_map _ _ _ _ (measurable_frequency_recoil Q2 h).aemeasurable]
  simp only [fraction_recoil, Measure.map_id']

private theorem stateNumberMeasure_eq (Q2 : ℝ) (h : Fin 2) :
    (twoHadronCorrelator Q2 h).stateNumberMeasure (twoHadronMeasure h) recoil twoHadronAmplitude =
      twoHadronMeasure h := by
  rw [FragCorrelator.stateNumberMeasure_def]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [ae_mem_twoHadronMeasure h] with z hz
  have hz3 : 0 < z ^ 3 := pow_pos hz.1 3
  rw [Pi.one_apply, fraction_recoil, ← ENNReal.ofReal_coe_nnreal, FragCorrelator.coe_stateWeight,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [twoHadronAmplitude, Real.sq_sqrt hz3.le, hz3.ne']

private theorem numberMeasure_eq (Q2 : ℝ) (h : Fin 2) :
    (twoHadronCorrelator Q2 h).numberMeasure (twoHadronMeasure h) recoil twoHadronAmplitude =
      twoHadronMeasure h := by
  rw [FragCorrelator.numberMeasure_eq_map _ _ _ _ (measurable_frequency_recoil Q2 h).aemeasurable
    (measurable_stateWeight Q2 h).aemeasurable, stateNumberMeasure_eq]
  simp only [fraction_recoil, Measure.map_id']

private def twoHadronState (y : ℝ) : Multiset (Fin 2 × Lorentz.Vector) :=
  {(0, y • collinearMomentum), (1, (1 - y) • collinearMomentum)}

private theorem sum_twoHadronState (y : ℝ) :
    ((twoHadronState y).map Prod.snd).sum = collinearMomentum := by
  simp [twoHadronState, ← add_smul]

private theorem hadronMomenta_twoHadronState (y : ℝ) (h : Fin 2) :
    hadronMomenta (twoHadronState y) h = {(![y, 1 - y] h) • collinearMomentum} := by
  fin_cases h <;> simp [twoHadronState]

/-- The longitudinal boost that takes the momentum `z P` of a hadron to the observed momentum
`P`. -/
private theorem exists_boost_collinearMomentum {z : ℝ} (hz : 0 < z) :
    ∃ Λ : LorentzGroup 3, (∀ a : ℝ, Λ • (a • collinearMomentum) = (a / z) • collinearMomentum) ∧
      Λ • nullDirection = z • nullDirection := by
  refine ⟨LorentzGroup.boost 2 (Real.tanh (Real.log z)) (Real.abs_tanh_lt_one _), fun a => ?_, ?_⟩
  all_goals
    rw [boost_two_tanh_log_smul hz]
    refine ext_lightFront ?_ ?_ ?_ <;> simp [collinearMomentum, nullDirection, div_eq_inv_mul]

private theorem singlesOut_twoHadronState (Q2 : ℝ) (h : Fin 2) {z : ℝ} (hz : 0 < z) :
    (twoHadronCorrelator Q2 h).SinglesOut nullDirection (twoHadronState (![z, 1 - z] h))
      (z • collinearMomentum) (recoil z) := by
  obtain ⟨Λ, hP, hn⟩ := exists_boost_collinearMomentum hz
  refine FragCorrelator.singlesOut_iff.2
    ⟨{(1 - h, (1 - z) • collinearMomentum)}, Λ, z, hz.ne', ?_, ?_, ?_, hn⟩
  · fin_cases h
    · simp [twoHadronState, twoHadronCorrelator]
    · simpa [twoHadronState, twoHadronCorrelator] using Multiset.pair_comm _ _
  · simp [hP, hz.ne', twoHadronCorrelator]
  · simp only [Multiset.map_singleton, Multiset.sum_singleton, hP, recoil]
    rw [sub_div, div_self hz.ne', one_div]

private theorem map_one_sub_twoHadronMeasure :
    (twoHadronMeasure 0).map (fun y => 1 - y) = twoHadronMeasure 1 := by
  have hmp := measurePreserving_one_sub_volume_restrict_Icc.withDensity_comp
    (g := fun z => ENNReal.ofReal (2 * (1 - z))) (by fun_prop)
  simpa [twoHadronMeasure_eq, restrict_Ioc_eq_restrict_Icc, Function.comp_def] using hmp.map_eq

private theorem isProbabilityMeasure_twoHadronMeasure :
    IsProbabilityMeasure (twoHadronMeasure 0) := by
  have hint : ∫ z in Ioc (0 : ℝ) 1, 2 * z = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  rw [twoHadronMeasure_eq]
  refine TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal ?_ (by simpa using hint)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  simpa using hz.1.le

private theorem isHadronComplete_twoHadron (Q2 : ℝ) :
    IsHadronComplete () Q2 (twoHadronCorrelator Q2) twoHadronMeasure (fun _ => recoil)
      twoHadronAmplitude (twoHadronMeasure 0) twoHadronState nullDirection := by
  have hm : ∀ h : Fin 2, Measurable fun y : ℝ => ![y, 1 - y] h :=
    fun h => Continuous.measurable (by fun_prop)
  have hP : Measurable fun a : ℝ => a • collinearMomentum :=
    (continuous_id.smul continuous_const).measurable
  have hσ : ∀ h : Fin 2, Measurable fun z : ℝ => (![z, 1 - z] h, z • collinearMomentum) :=
    fun h => (hm h).prodMk hP
  have hτ : ∀ h : Fin 2, Measurable fun y : ℝ => (y, (![y, 1 - y] h) • collinearMomentum) :=
    fun h => measurable_id.prodMk (hP.comp (hm h))
  have hmap : ∀ h : Fin 2, (twoHadronMeasure 0).map (fun y => ![y, 1 - y] h) =
      twoHadronMeasure h := by
    intro h
    fin_cases h
    · simp
    · simpa using map_one_sub_twoHadronMeasure
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun h => (measurable_frequency_recoil Q2 h).aemeasurable,
    fun h => (measurable_stateWeight Q2 h).aemeasurable, fun h => ?_, fun h =>
      ⟨fun z => (![z, 1 - z] h, z • collinearMomentum), hσ h, ?_, ?_⟩⟩
  · simp only [hadronMomenta_twoHadronState, Multiset.map_singleton, Multiset.sum_singleton]
    exact (Measure.measurable_dirac.comp (hτ h)).aemeasurable
  · rw [stateNumberMeasure_eq]
    filter_upwards [ae_mem_twoHadronMeasure h] with z hz
    exact singlesOut_twoHadronState Q2 h hz.1
  · simp only [hadronMomenta_twoHadronState, Multiset.map_singleton, Multiset.sum_singleton]
    rw [stateNumberMeasure_eq, Measure.bind_dirac_eq_map _ (hτ h), ← hmap h,
      Measure.map_map (hσ h) (hm h)]
    congr 1
    ext y : 1
    fin_cases h <;> simp

/-- **Final states of two hadron species realize the family `twoSpeciesFrag`.** There are
correlators for two hadron species, with future-causal unobserved momenta and amplitudes that
satisfy the light-cone phase relation `A s x = exp (-i s ω x) A 0 x`, where `ω` is the light-cone
frequency, and there are normalized momentum-conserving complete final states, for which the hadron
sum is complete and the collinear densities are `2z` and `2(1 - z)` almost everywhere on `(0, 1]`.
The witness constructed in the proof has one hadron of each species, with collinear momenta. -/
theorem exists_isHadronComplete_collinearDensity_ae_eq_twoSpeciesFrag (Q2 : ℝ) :
    ∃ (K : Fin 2 → FragCorrelator (Fin 2) Unit) (μ : Fin 2 → Measure ℝ)
      (r : Fin 2 → ℝ → Lorentz.Vector) (A : FragCorrelator (Fin 2) Unit → ℝ → ℝ → ℂ)
      (ν : Measure ℝ) (S : ℝ → Multiset (Fin 2 × Lorentz.Vector)) (k n : Lorentz.Vector),
      IsProbabilityMeasure ν ∧ IsHadronComplete () Q2 K μ r A ν S n ∧ ⟪k, n⟫ₘ ≠ 0 ∧
      (∀ y, ((S y).map Prod.snd).sum = k) ∧
      (∀ h, ∀ᵐ x ∂μ h, causallyFollows 0 (r h x)) ∧
      (∀ h s x, A (K h) s x =
        Complex.exp (↑(-s * (K h).frequency (r h x)) * Complex.I) • A (K h) 0 x) ∧
      (∀ h, (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1)) ∧
      ∀ h, (K h).collinearDensity (μ h) (r h) A =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun z => twoSpeciesFrag h () z Q2 := by
  have hac : ∀ h, (twoHadronCorrelator Q2 h).fractionMeasure (twoHadronMeasure h) recoil
      twoHadronAmplitude ≪ volume.restrict (Ioc (0 : ℝ) 1) := fun h => by
    rw [fractionMeasure_eq]
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have hk : ⟪collinearMomentum, nullDirection⟫ₘ ≠ 0 := by simp [collinearMomentum_nullDirection]
  refine ⟨twoHadronCorrelator Q2, twoHadronMeasure, fun _ => recoil, twoHadronAmplitude,
    twoHadronMeasure 0, twoHadronState, collinearMomentum, nullDirection,
    isProbabilityMeasure_twoHadronMeasure, isHadronComplete_twoHadron Q2, hk, sum_twoHadronState,
    fun h => ?_, fun h s x => ?_, hac, fun h => ?_⟩
  · filter_upwards [ae_mem_twoHadronMeasure h] with z hz
    exact causallyFollows_smul_collinearMomentum (sub_nonneg.2 ((one_le_inv₀ hz.1).2 hz.2))
  · simp [twoHadronAmplitude]
  · have := isProbabilityMeasure_twoHadronMeasure
    have := (isHadronComplete_twoHadron Q2).sigmaFinite_fractionMeasure
      (ae_of_all _ fun y => by rw [sum_twoHadronState])
      ((hac h).ae_le ((ae_restrict_mem measurableSet_Ioc).mono fun _ hz => hz.1))
    have hD : (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun z => ENNReal.ofReal
        ((twoHadronCorrelator Q2 h).collinearDensity (twoHadronMeasure h) recoil
          twoHadronAmplitude z)) =
        (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
          fun z => ENNReal.ofReal (![2 * z, 2 * (1 - z)] h) := by
      rw [← FragCorrelator.numberMeasure_eq_withDensity_collinearDensity _ _ _ _ (hac h),
        numberMeasure_eq, twoHadronMeasure_eq]
    rw [withDensity_eq_iff_of_sigmaFinite (by fun_prop)
      (measurable_twoHadronDensity h).ennreal_ofReal.aemeasurable] at hD
    filter_upwards [hD, ae_restrict_mem measurableSet_Ioc] with z hz hmem
    have hz01 : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hmem
    have hnn := assumptions_twoSpeciesFrag.nonneg h () z Q2 hz01.1 hz01.2
    rw [twoSpeciesFrag_def, indicatorUnitInterval_of_mem _ hz01] at hnn ⊢
    exact (ENNReal.ofReal_eq_ofReal_iff (FragCorrelator.collinearDensity_nonneg _ _ _ _ z) hnn).1 hz

end TwoHadron

end EpsilonEridani.Particles.Fragmentation
