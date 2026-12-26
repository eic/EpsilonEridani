/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear
public import EpsilonEridani.Particles.Fragmentation.MomentumSumRule
import EpsilonEridani.Mathematics.MeasureTheory.Measure.DiracExtensions
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront

/-!
# Completeness of the hadron sum and the momentum sum rule

The momentum sum rule `∑_h ∫₀¹ dz z D_h^i(z, Q²) = 1` for fragmentation functions states that the
hadrons produced by a parton carry all of its momentum. For the densities extracted from the
final-state sum of a `FragCorrelator` it is a consequence of three facts about the complete
hadronic final states of the parton:

* *completeness*: a pair of an observed hadron `h` and an unobserved system is a complete final
  state with one of its hadrons of species `h` singled out, and each such choice occurs exactly
  once in the final-state sum;
* *light-cone momentum conservation*: the hadrons of a complete final state together carry the
  light-cone momentum `k · n` of the parton;
* *normalization*: the probabilities of the complete final states add up to one.

A complete final state is a multiset of hadron species with their momenta, and the complete final
states are distributed according to a measure `ν`, the squared overlap of the states with the
state of the fragmenting parton. In the final state `S` the hadron of momentum `p` has the
light-cone fraction `(p · n) / (k · n)`. This ratio is the fraction `FragCorrelator.fraction` of the
correlator, whose light-cone direction is normalized to the momentum of the observed hadron
instead, because the ratio is invariant under Lorentz transformations and under rescaling of `n`
(`FragCorrelator.fraction_eq_div_of_lorentz`).

Completeness is the hypothesis `IsHadronComplete`, stated for the number densities
`FragCorrelator.numberMeasure`, with Lebesgue densities `FragCorrelator.collinearDensity`,
where it says that the final-state sum of the correlator for the species `h` counts the hadrons of
species `h` in the complete final states (`isHadronComplete_iff`). Conservation and normalization
are separate hypotheses of the theorems. Without normalization the momentum fractions add up to the
total weight of the final states.

## Main definitions

* `hadronFractions k n S h`: the multiset of the light-cone fractions of the hadrons of species `h`
  in the final state `S`.
* `IsHadronComplete`: completeness of the hadron sum.

## Main results

* `momentumSumRule_collinearDensity`: completeness, light-cone momentum conservation and
  normalization imply `MomentumSumRule` for the collinear densities.
* `IsHadronComplete.sum_setIntegral_mul_collinearDensity`: at a fixed flavour and scale the first
  moments add up to the total weight of the complete final states.
* `IsHadronComplete.setLIntegral_collinearDensity`: the zeroth moment of the collinear density of
  the species `h` is the mean number of hadrons of species `h`, both possibly infinite.
* `exists_isHadronComplete_collinearDensity_eq_twoSpeciesFrag`: complete final states of two
  collinear hadrons that realize the family `twoSpeciesFrag`.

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

/-- The light-cone momentum fractions `(p · n) / (k · n)` of the hadrons of species `h` in the
final state `S`, a multiset of hadron species with their momenta, produced by a parton of momentum
`k`. A species occurring several times contributes one entry for each hadron. -/
def hadronFractions (k n : Lorentz.Vector) (S : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    Multiset ℝ :=
  (S.filter fun p => p.1 = h).map fun p => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ

variable (k n : Lorentz.Vector) (S : Multiset (Hadron × Lorentz.Vector))

theorem hadronFractions_def (h : Hadron) : hadronFractions k n S h =
    (S.filter fun p => p.1 = h).map fun p => ⟪p.2, n⟫ₘ / ⟪k, n⟫ₘ := (rfl)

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
theorem hadronFractions_add (T : Multiset (Hadron × Lorentz.Vector)) (h : Hadron) :
    hadronFractions k n (S + T) h = hadronFractions k n S h + hadronFractions k n T h := by
  simp [hadronFractions_def]

@[simp]
theorem mem_hadronFractions {h : Hadron} {z : ℝ} :
    z ∈ hadronFractions k n S h ↔ ∃ p, (h, p) ∈ S ∧ ⟪p, n⟫ₘ / ⟪k, n⟫ₘ = z := by
  simp only [hadronFractions_def, Multiset.mem_map, Multiset.mem_filter, Prod.exists]
  grind

@[simp]
theorem card_hadronFractions (h : Hadron) :
    (hadronFractions k n S h).card = S.countP fun p => p.1 = h := by
  rw [hadronFractions_def, Multiset.card_map, Multiset.countP_eq_card_filter]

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

section Completeness

variable {Hadron Flavor X Y E : Type*} [DecidableEq Hadron] [MeasurableSpace X]
  [MeasurableSpace Y] [NormedAddCommGroup E]

/-- **Completeness of the hadron sum**, at a fixed parton flavour and scale. The complete final
states `S y` of a parton of momentum `k` are distributed according to `ν`. The hadron sum of the
correlators `K h`, with observed species `h`, is complete when, for every `h`, the number density of
the observed hadron is the mean, over the complete final states, of the counting measure of the
light-cone fractions of their hadrons of species `h`. Each choice of an observed hadron in a
complete final state, leaving the other hadrons as the unobserved system, is thus counted once and
nothing else contributes. See `isHadronComplete_iff` for the statement in terms of the final-state
sums. -/
structure IsHadronComplete (K : Hadron → FragCorrelator Hadron Flavor) (μ : Hadron → Measure X)
    (r : Hadron → X → Lorentz.Vector) (A : FragCorrelator Hadron Flavor → ℝ → X → E)
    (ν : Measure Y) (S : Y → Multiset (Hadron × Lorentz.Vector)) (k n : Lorentz.Vector) :
    Prop where
  /-- The counting measure of the fractions of each species depends measurably on the final
  state. -/
  aemeasurable_count : ∀ h, AEMeasurable
    (fun y => ((hadronFractions k n (S y) h).map Measure.dirac).sum) ν
  /-- The number density of each observed species counts every hadron of that species in every
  complete final state once. -/
  numberMeasure_eq : ∀ h, (K h).numberMeasure (μ h) (r h) A =
    ν.bind fun y => ((hadronFractions k n (S y) h).map Measure.dirac).sum

open Classical in
/-- The hadron sum is complete exactly when, for every species `h` and every measurable set `t` of
fractions, the `z ^ 3`-weighted sum over the final states of the correlator with fraction in `t` is
the mean number of hadrons of species `h` with fraction in `t` in the complete final states. -/
theorem isHadronComplete_iff {K : Hadron → FragCorrelator Hadron Flavor} {μ : Hadron → Measure X}
    {r : Hadron → X → Lorentz.Vector} {A : FragCorrelator Hadron Flavor → ℝ → X → E}
    {ν : Measure Y} {S : Y → Multiset (Hadron × Lorentz.Vector)} {k n : Lorentz.Vector}
    (hr : ∀ h, Measurable fun x => (K h).frequency (r h x))
    (hA : ∀ h, AEMeasurable ((K h).stateWeight A) (μ h))
    (hS : ∀ h, AEMeasurable
      (fun y => ((hadronFractions k n (S y) h).map Measure.dirac).sum) ν) :
    IsHadronComplete K μ r A ν S k n ↔ ∀ h t, MeasurableSet t →
      ∫⁻ x in (fun x => (K h).fraction (r h x)) ⁻¹' t,
          ((K h).stateWeight A x : ℝ≥0∞) * ENNReal.ofReal ((K h).fraction (r h x) ^ 3) ∂μ h =
        ∫⁻ y, ((hadronFractions k n (S y) h).countP (· ∈ t) : ℕ) ∂ν := by
  have key : ∀ h t, MeasurableSet t →
      ν.bind (fun y => ((hadronFractions k n (S y) h).map Measure.dirac).sum) t =
        ∫⁻ y, ((hadronFractions k n (S y) h).countP (· ∈ t) : ℕ) ∂ν := by
    intro h t ht
    rw [Measure.bind_apply ht (hS h)]
    simp only [Multiset.measure_apply_sum_map_dirac, Multiset.countP_eq_card_filter]
  constructor
  · intro hK h t ht
    rw [← key h t ht, ← hK.numberMeasure_eq h, (K h).numberMeasure_apply _ _ _ (hr h) (hA h) ht]
  · refine fun hK => ⟨hS, fun h => Measure.ext fun t ht => ?_⟩
    rw [key h t ht, (K h).numberMeasure_apply _ _ _ (hr h) (hA h) ht, hK h t ht]

namespace IsHadronComplete

variable {K : Hadron → FragCorrelator Hadron Flavor} {μ : Hadron → Measure X}
  {r : Hadron → X → Lorentz.Vector} {A : FragCorrelator Hadron Flavor → ℝ → X → E}
  {ν : Measure Y} {S : Y → Multiset (Hadron × Lorentz.Vector)} {k n : Lorentz.Vector}

/-- Lower integration against the number density of the species `h` is the mean, over the complete
final states, of the sum of the test function over the fractions of their hadrons of species
`h`. -/
theorem lintegral_numberMeasure (hK : IsHadronComplete K μ r A ν S k n) (h : Hadron)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(K h).numberMeasure (μ h) (r h) A =
      ∫⁻ y, ((hadronFractions k n (S y) h).map f).sum ∂ν := by
  rw [hK.numberMeasure_eq h, Measure.lintegral_bind (hK.aemeasurable_count h) hf.aemeasurable]
  simp only [Multiset.lintegral_sum_map_dirac]

/-- **The hadrons carry the momentum of the parton.** If the hadron sum is complete and the hadrons
of almost every complete final state together carry the light-cone momentum of the parton, the
momentum fractions carried by the hadrons of all species add up to the total weight of the complete
final states. The spectrum condition enters through the sign of the observed fractions. -/
theorem sum_lintegral_ofReal_numberMeasure [Fintype Hadron]
    (hK : IsHadronComplete K μ r A ν S k n)
    (hpos : ∀ h, ∀ᵐ z ∂(K h).fractionMeasure (μ h) (r h) A, 0 ≤ z)
    (hk : ⟪k, n⟫ₘ ≠ 0) (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) :
    ∑ h, ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A = ν univ := by
  have hmem : ∀ᵐ y ∂ν, ∀ h, ∀ z ∈ hadronFractions k n (S y) h, 0 ≤ z := by
    refine ae_all_iff.2 fun h => ?_
    have hae : ∀ᵐ z ∂(K h).numberMeasure (μ h) (r h) A, 0 ≤ z :=
      ((K h).numberMeasure_absolutelyContinuous _ _ _).ae_le (hpos h)
    rw [hK.numberMeasure_eq h] at hae
    filter_upwards [Measure.ae_ae_of_ae_bind (hK.aemeasurable_count h) hae] with y hy z hz
    exact Multiset.pure_le_ae_sum_map_dirac hz hy
  have hofReal : ∀ s : Multiset ℝ, (∀ z ∈ s, 0 ≤ z) →
      (s.map ENNReal.ofReal).sum = ENNReal.ofReal s.sum := by
    intro s hs
    have h := ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset s))
      (f := fun x => (x : ℝ)) fun x _ => hs x (Multiset.coe_mem)
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_univ, Multiset.map_univ_coe,
      Multiset.map_id'] using h.symm
  simp only [hK.lintegral_numberMeasure _ ENNReal.measurable_ofReal]
  rw [← lintegral_finsetSum' _ fun h _ => ?_, ← lintegral_one]
  · refine lintegral_congr_ae ?_
    filter_upwards [hmem, hS] with y hy hSy
    simp only [hofReal _ (hy _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun h _ => Multiset.sum_nonneg (hy h),
      sum_sum_hadronFractions, hSy, div_self hk, ENNReal.ofReal_one]
  · simpa only [Multiset.lintegral_sum_map_dirac, Function.comp_def] using
      (Measure.measurable_lintegral ENNReal.measurable_ofReal).comp_aemeasurable
        (hK.aemeasurable_count h)

section Density

variable [Finite Hadron] (hK : IsHadronComplete K μ r A ν S k n)
  (hac : ∀ h, (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1))
  (hk : ⟪k, n⟫ₘ ≠ 0) (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ)

include hK hac hk hS

private theorem lintegral_ofReal_numberMeasure_ne_top [IsFiniteMeasure ν] (h : Hadron) :
    ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A ≠ ∞ := by
  cases nonempty_fintype Hadron
  have hsum := hK.sum_lintegral_ofReal_numberMeasure
    (fun h => (hac h).ae_le ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => hz.1.le)) hk hS
  exact ne_top_of_le_ne_top (measure_ne_top ν univ) (hsum ▸ Finset.single_le_sum
    (f := fun h => ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A)
    (fun _ _ => zero_le) (Finset.mem_univ h))

/-- For finitely many species, completeness and light-cone momentum conservation make the fraction
spectrum of each species σ-finite. -/
theorem sigmaFinite_fractionMeasure [IsFiniteMeasure ν] (h : Hadron) :
    SigmaFinite ((K h).fractionMeasure (μ h) (r h) A) := by
  have hmem : ∀ᵐ z ∂(K h).fractionMeasure (μ h) (r h) A, z ∈ Ioc (0 : ℝ) 1 :=
    (hac h).ae_le (ae_restrict_mem measurableSet_Ioc)
  let w : ℝ → ℝ≥0∞ := (fun z => ENNReal.ofReal (z ^ 3)) * ENNReal.ofReal
  have hw : Measurable w := by fun_prop
  have hfin : IsFiniteMeasure (((K h).fractionMeasure (μ h) (r h) A).withDensity w) := by
    rw [withDensity_mul _ (by fun_prop) (by fun_prop), ← FragCorrelator.numberMeasure_def]
    exact isFiniteMeasure_withDensity (hK.lintegral_ofReal_numberMeasure_ne_top hac hk hS h)
  have hw0 : ∀ᵐ z ∂(K h).fractionMeasure (μ h) (r h) A, w z ≠ 0 := by
    filter_upwards [hmem] with z hz
    have := hz.1
    simp only [w, Pi.mul_apply, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or, not_le]
    exact ⟨by positivity, this⟩
  have hwtop : ∀ z, w z ≠ ∞ := fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top
  rw [← withDensity_inv_same hw hw0 (ae_of_all _ hwtop)]
  refine SigmaFinite.withDensity_of_ne_top
    ((withDensity_absolutelyContinuous _ _).ae_le (hw0.mono fun z hz => ENNReal.inv_ne_top.2 hz))

/-- Lower integration against the collinear density of the species `h` is the mean, over the
complete final states, of the sum of the test function over the fractions of their hadrons of
species `h`. -/
theorem setLIntegral_collinearDensity_mul [IsFiniteMeasure ν] (h : Hadron)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((K h).collinearDensity (μ h) (r h) A z) * f z =
      ∫⁻ y, ((hadronFractions k n (S y) h).map f).sum ∂ν := by
  have := hK.sigmaFinite_fractionMeasure hac hk hS h
  rw [← hK.lintegral_numberMeasure h hf,
    (K h).numberMeasure_eq_withDensity_collinearDensity (μ h) (r h) A (hac h),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply]

/-- **The zeroth moment is the mean multiplicity**: the integral of the collinear density of the
species `h` is the mean number of hadrons of species `h` in the complete final states. Both sides
may be infinite. -/
theorem setLIntegral_collinearDensity [IsFiniteMeasure ν] (h : Hadron) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((K h).collinearDensity (μ h) (r h) A z) =
      ∫⁻ y, ((S y).countP fun p => p.1 = h : ℕ) ∂ν := by
  simpa using
    hK.setLIntegral_collinearDensity_mul hac hk hS h (f := fun _ => 1) measurable_const

private theorem setLIntegral_ofReal_mul_collinearDensity [IsFiniteMeasure ν] (h : Hadron) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * (K h).collinearDensity (μ h) (r h) A z) =
      ∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A := by
  rw [hK.lintegral_numberMeasure h ENNReal.measurable_ofReal,
    ← hK.setLIntegral_collinearDensity_mul hac hk hS h ENNReal.measurable_ofReal]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  rw [ENNReal.ofReal_mul hz.1.le, mul_comm]

/-- The first-moment integrand of the collinear density of each species is integrable. -/
theorem integrableOn_mul_collinearDensity [IsFiniteMeasure ν] (h : Hadron) :
    IntegrableOn (fun z => z * (K h).collinearDensity (μ h) (r h) A z) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal, hK.setLIntegral_ofReal_mul_collinearDensity hac hk hS h]
  · exact (hK.lintegral_ofReal_numberMeasure_ne_top hac hk hS h).lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg hz.1.le ((K h).collinearDensity_nonneg _ _ _ z)

end Density

/-- **The first moments add up to the total weight of the complete final states.** For a parton
state of unit norm this weight is one, see `momentumSumRule_collinearDensity`. -/
theorem sum_setIntegral_mul_collinearDensity [Fintype Hadron] [IsFiniteMeasure ν]
    (hK : IsHadronComplete K μ r A ν S k n)
    (hac : ∀ h, (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    (hk : ⟪k, n⟫ₘ ≠ 0) (hS : ∀ᵐ y ∂ν, ⟪((S y).map Prod.snd).sum, n⟫ₘ = ⟪k, n⟫ₘ) :
    ∑ h, ∫ z in Icc (0 : ℝ) 1, z * (K h).collinearDensity (μ h) (r h) A z = ν.real univ := by
  have hint : ∀ h, ∫ z in Icc (0 : ℝ) 1, z * (K h).collinearDensity (μ h) (r h) A z =
      (∫⁻ z, ENNReal.ofReal z ∂(K h).numberMeasure (μ h) (r h) A).toReal := by
    intro h
    rw [integral_Icc_eq_integral_Ioc, ← hK.setLIntegral_ofReal_mul_collinearDensity hac hk hS h]
    refine integral_eq_lintegral_of_nonneg_ae ?_ (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg hz.1.le ((K h).collinearDensity_nonneg _ _ _ z)
  rw [Finset.sum_congr rfl fun h _ => hint h, ← ENNReal.toReal_sum fun h _ =>
    hK.lintegral_ofReal_numberMeasure_ne_top hac hk hS h, hK.sum_lintegral_ofReal_numberMeasure
      (fun h => (hac h).ae_le ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => hz.1.le))
      hk hS, measureReal_def]

end IsHadronComplete

/-- **Completeness of the hadron sum implies the momentum sum rule.** Suppose that for every flavour
`i` and scale `Q` the hadron sum of the correlators `C h i Q` is complete, that the complete final
states are normalized to total probability one, and that their hadrons together carry the light-cone
momentum `k · n` of the parton. Then the collinear densities, when they exist (`hac`), satisfy the
momentum sum rule. -/
theorem momentumSumRule_collinearDensity {H F : Type} [Fintype H] [DecidableEq H]
    {C : H → F → ℝ → FragCorrelator H F} {m : H → F → ℝ → Measure X}
    {p : H → F → ℝ → X → Lorentz.Vector} {B : FragCorrelator H F → ℝ → X → E}
    {ν : F → ℝ → Measure Y} [∀ i Q, IsProbabilityMeasure (ν i Q)]
    {S : F → ℝ → Y → Multiset (H × Lorentz.Vector)} {k n : F → ℝ → Lorentz.Vector}
    (hC : ∀ i Q, IsHadronComplete (fun h => C h i Q) (fun h => m h i Q) (fun h => p h i Q) B
      (ν i Q) (S i Q) (k i Q) (n i Q))
    (hac : ∀ h i Q, (C h i Q).fractionMeasure (m h i Q) (p h i Q) B ≪
      volume.restrict (Ioc (0 : ℝ) 1))
    (hk : ∀ i Q, ⟪k i Q, n i Q⟫ₘ ≠ 0)
    (hS : ∀ i Q, ∀ᵐ y ∂ν i Q, ⟪((S i Q y).map Prod.snd).sum, n i Q⟫ₘ = ⟪k i Q, n i Q⟫ₘ) :
    MomentumSumRule fun h i z Q => (C h i Q).collinearDensity (m h i Q) (p h i Q) B z := by
  refine (momentumSumRule_iff _).2 fun i Q =>
    ⟨(hC i Q).integrableOn_mul_collinearDensity (hac · i Q) (hk i Q) (hS i Q), ?_⟩
  simpa only [zMoment, pow_one, probReal_univ] using
    (hC i Q).sum_setIntegral_mul_collinearDensity (hac · i Q) (hk i Q) (hS i Q)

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

private def twoHadronCorrelator (h : Fin 2) : FragCorrelator (Fin 2) Unit where
  hadron := h
  flavor := ()
  scaleSq := 0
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

private theorem frequency_recoil (h : Fin 2) (z : ℝ) :
    (twoHadronCorrelator h).frequency (recoil z) = z⁻¹ := by
  rw [FragCorrelator.frequency_eq_one_add]
  simp [twoHadronCorrelator, recoil, collinearMomentum_nullDirection]

private theorem fraction_recoil (h : Fin 2) (z : ℝ) :
    (twoHadronCorrelator h).fraction (recoil z) = z := by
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
    Measurable fun z : ℝ => ![2 * z, 2 * (1 - z)] h := by
  fin_cases h
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

private theorem ae_mem_twoHadronMeasure (h : Fin 2) :
    ∀ᵐ z ∂twoHadronMeasure h, z ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem measurable_stateWeight (h : Fin 2) :
    Measurable ((twoHadronCorrelator h).stateWeight twoHadronAmplitude) := by
  refine FragCorrelator.measurable_stateWeight _ _ ?_
  unfold twoHadronAmplitude
  simp only [neg_zero, zero_mul]
  fun_prop

private theorem fractionMeasure_eq (h : Fin 2) :
    (twoHadronCorrelator h).fractionMeasure (twoHadronMeasure h) recoil twoHadronAmplitude =
      (twoHadronMeasure h).withDensity fun z =>
        ((twoHadronCorrelator h).stateWeight twoHadronAmplitude z : ℝ≥0∞) := by
  rw [FragCorrelator.fractionMeasure_eq_map _ _ _ _ (by
    simp only [frequency_recoil]; fun_prop)]
  simp only [fraction_recoil, Measure.map_id']

private theorem numberMeasure_eq (h : Fin 2) :
    (twoHadronCorrelator h).numberMeasure (twoHadronMeasure h) recoil twoHadronAmplitude =
      twoHadronMeasure h := by
  have := measurable_stateWeight h
  rw [FragCorrelator.numberMeasure_def, fractionMeasure_eq,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [ae_mem_twoHadronMeasure h] with z hz
  have hz3 : 0 < z ^ 3 := pow_pos hz.1 3
  rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_coe_nnreal, FragCorrelator.coe_stateWeight,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [twoHadronAmplitude, Real.sq_sqrt hz3.le, hz3.ne']

private def twoHadronState (y : ℝ) : Multiset (Fin 2 × Lorentz.Vector) :=
  {(0, y • collinearMomentum), (1, (1 - y) • collinearMomentum)}

private theorem sum_twoHadronState (y : ℝ) :
    ((twoHadronState y).map Prod.snd).sum = collinearMomentum := by
  simp [twoHadronState, ← add_smul]

private theorem hadronFractions_twoHadronState (y : ℝ) (h : Fin 2) :
    hadronFractions collinearMomentum nullDirection (twoHadronState y) h = {![y, 1 - y] h} := by
  fin_cases h <;>
    simp [twoHadronState, hadronFractions_def, collinearMomentum_nullDirection,
      Multiset.filter_singleton]

private theorem map_one_sub_twoHadronMeasure :
    (twoHadronMeasure 0).map (fun y => 1 - y) = twoHadronMeasure 1 := by
  have hmp : MeasurePreserving (fun y : ℝ => 1 - y) (volume.restrict (Ioc 0 1))
      (volume.restrict (Ioc 0 1)) := by
    have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
    rwa [preimage_const_sub_Ioc, sub_self, sub_zero,
      Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  ext t ht
  simp only [twoHadronMeasure_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Measure.map_apply hmp.measurable ht, withDensity_apply _ (hmp.measurable ht),
    withDensity_apply _ ht, ← hmp.setLIntegral_comp_preimage ht (by fun_prop)]
  simp only [sub_sub_cancel]

private theorem isProbabilityMeasure_twoHadronMeasure :
    IsProbabilityMeasure (twoHadronMeasure 0) := by
  have hint : ∫ z in Ioc (0 : ℝ) 1, 2 * z = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  rw [twoHadronMeasure_eq, isProbabilityMeasure_withDensity_iff]
  simp only [Matrix.cons_val_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal, hint, ENNReal.ofReal_one]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    simpa using hz.1.le

private theorem isHadronComplete_twoHadron :
    IsHadronComplete twoHadronCorrelator twoHadronMeasure (fun _ => recoil) twoHadronAmplitude
      (twoHadronMeasure 0) twoHadronState collinearMomentum nullDirection := by
  have hm : ∀ h : Fin 2, Measurable fun y : ℝ => ![y, 1 - y] h := by
    intro h
    fin_cases h
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  constructor
  · intro h
    simp only [hadronFractions_twoHadronState, Multiset.map_singleton, Multiset.sum_singleton]
    exact (Measure.measurable_dirac.comp (hm h)).aemeasurable
  · intro h
    simp only [hadronFractions_twoHadronState, Multiset.map_singleton, Multiset.sum_singleton]
    have hbind := Measure.bind_map (m := twoHadronMeasure 0) (hm h).aemeasurable
      Measure.measurable_dirac.aemeasurable
    rw [Measure.bind_dirac] at hbind
    rw [numberMeasure_eq, ← hbind]
    fin_cases h
    · simp
    · simpa using map_one_sub_twoHadronMeasure.symm

/-- **Two-hadron final states realize the family `twoSpeciesFrag`.** There are correlators for two
hadron species, with future-causal unobserved momenta and the light-cone phase of a
translation-covariant field, and normalized momentum-conserving complete final states, for which the
hadron sum is complete and the collinear densities are `2z` and `2(1 - z)` almost everywhere on
`(0, 1]`. -/
theorem exists_isHadronComplete_collinearDensity_eq_twoSpeciesFrag :
    ∃ (K : Fin 2 → FragCorrelator (Fin 2) Unit) (μ : Fin 2 → Measure ℝ)
      (r : Fin 2 → ℝ → Lorentz.Vector) (A : FragCorrelator (Fin 2) Unit → ℝ → ℝ → ℂ)
      (ν : Measure ℝ) (S : ℝ → Multiset (Fin 2 × Lorentz.Vector)) (k n : Lorentz.Vector),
      IsProbabilityMeasure ν ∧ IsHadronComplete K μ r A ν S k n ∧ ⟪k, n⟫ₘ ≠ 0 ∧
      (∀ y, ((S y).map Prod.snd).sum = k) ∧
      (∀ h, ∀ᵐ x ∂μ h, causallyFollows 0 (r h x)) ∧
      (∀ h s x, A (K h) s x =
        Complex.exp (↑(-s * (K h).frequency (r h x)) * Complex.I) • A (K h) 0 x) ∧
      (∀ h, (K h).fractionMeasure (μ h) (r h) A ≪ volume.restrict (Ioc (0 : ℝ) 1)) ∧
      ∀ h Q, (K h).collinearDensity (μ h) (r h) A =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun z => twoSpeciesFrag h () z Q := by
  have hac : ∀ h, (twoHadronCorrelator h).fractionMeasure (twoHadronMeasure h) recoil
      twoHadronAmplitude ≪ volume.restrict (Ioc (0 : ℝ) 1) := fun h => by
    rw [fractionMeasure_eq]
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have hk : ⟪collinearMomentum, nullDirection⟫ₘ ≠ 0 := by simp [collinearMomentum_nullDirection]
  refine ⟨twoHadronCorrelator, twoHadronMeasure, fun _ => recoil, twoHadronAmplitude,
    twoHadronMeasure 0, twoHadronState, collinearMomentum, nullDirection,
    isProbabilityMeasure_twoHadronMeasure, isHadronComplete_twoHadron, hk, sum_twoHadronState,
    fun h => ?_, fun h s x => ?_, hac, fun h Q => ?_⟩
  · filter_upwards [ae_mem_twoHadronMeasure h] with z hz
    exact causallyFollows_smul_collinearMomentum (sub_nonneg.2 ((one_le_inv₀ hz.1).2 hz.2))
  · simp [twoHadronAmplitude]
  · have := isProbabilityMeasure_twoHadronMeasure
    have := isHadronComplete_twoHadron.sigmaFinite_fractionMeasure hac hk
      (ae_of_all _ fun y => by rw [sum_twoHadronState]) h
    have hD : (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun z => ENNReal.ofReal
        ((twoHadronCorrelator h).collinearDensity (twoHadronMeasure h) recoil
          twoHadronAmplitude z)) =
        (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
          fun z => ENNReal.ofReal (![2 * z, 2 * (1 - z)] h) := by
      rw [← FragCorrelator.numberMeasure_eq_withDensity_collinearDensity _ _ _ _ (hac h),
        numberMeasure_eq, twoHadronMeasure_eq]
    rw [withDensity_eq_iff_of_sigmaFinite (by fun_prop)
      (measurable_twoHadronDensity h).ennreal_ofReal.aemeasurable] at hD
    filter_upwards [hD, ae_restrict_mem measurableSet_Ioc] with z hz hmem
    have hz01 : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hmem
    have hnn := assumptions_twoSpeciesFrag.nonneg h () z Q hz01.1 hz01.2
    rw [twoSpeciesFrag_def, indicatorUnitInterval_of_mem _ hz01] at hnn ⊢
    exact (ENNReal.ofReal_eq_ofReal_iff (FragCorrelator.collinearDensity_nonneg _ _ _ _ z) hnn).1 hz

end TwoHadron

end EpsilonEridani.Particles.Fragmentation
