/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Basic
public import EpsilonEridani.Particles.Parton.PDF.FinalStateSum
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.LightCone
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity

/-!
# Diffractive parton distributions as restricted final-state sums

The quark density of a target of momentum `P` is a sum over hadronic final states `X` of the squared
matrix elements `|⟨X| ψ(0) |P⟩|²` of the good, gauge-dressed quark field, at the fraction `x` of the
light-cone momentum of the target that is missing from `X`
(`EpsilonEridani.Particles.Parton.PDF.FinalStateSum`). A diffractive parton distribution is the same
matrix element with the sum restricted to the final states that contain a specified target-like
system of momentum `P'`.

The restriction is explicit data: a measurable set `S` of final states and the momentum `P'`
identified in each of them. The states in `S` are resolved in the fraction `ξ` lost by the target,
in `t = (P - P')²` and in the fraction `β = x / ξ` of the lost momentum carried by the parton. Their
squared matrix elements define a measure in `(β, ξ, t)`, `diffractiveSpectrum`, and its Lebesgue
density is `diffractiveDensity`.

Two properties follow from the final-state sum.

* **Support.** The target-like system and the rest of the final state have future causal momenta.
  Hence the parton carries at most the momentum lost by the target, and the target loses at most all
  of its momentum: `x ≤ ξ ≤ 1`. The states with `x > 0` have `0 < β ≤ 1` and `0 < ξ ≤ 1`.
* **Reduction.** If restriction sets partition the final states, the diffractive distributions add
  up to the inclusive one at `x = ξ β`, `f(x) = ∑ᵢ ∫ dξ dt Dᵢ(x / ξ, ξ, t) / ξ`. Each `Dᵢ` can
  identify its own target-like system.

As for the inclusive density, the dressed, renormalised field and the existence of a Lebesgue
density are inputs, and the states with `x < 0` belong to the antiquark distribution.

## Main definitions

* `diffractiveVariables P n p' p`: the triple `(β, ξ, t)` of a final state of momentum `p` with
  target-like momentum `p'`.
* `diffractiveSpectrum`, `diffractiveDensity`: the diffractive measure in `(β, ξ, t)` and its
  density on the physical region.
* `DiffractivePartonDistributions.ofFinalStates`: the family of diffractive parton distributions of
  a flavour- and scale-dependent family of amplitudes.

## Main results

* `ae_mem_fractionRegion_diffractiveSpectrum`: the support of the quark part of the spectrum.
* `sum_map_restrict_diffractiveSpectrum`, `quarkDensity_ae_eq_sum_integral`: the reduction to the
  inclusive distribution, for the measures and for the densities.
* `restrictedQuarkBilocal_inter_preimage_eq_setIntegral`: the restricted light-cone correlator is
  the Fourier transform of the diffractive spectrum, at every set of values of `(ξ, t)`.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
* J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
  (1998) 3051; erratum Phys. Rev. D **61** (2000) 019902.
* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive hard
  processes in QCD*, Phys. Lett. B **323** (1994) 201.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory Lorentz.Vector Set PDF
open scoped ENNReal Function InnerProductSpace

/-! ### The momentum fractions of a final state -/

variable {P n : Lorentz.Vector}

/-- The diffractive variables `(β, ξ, t)` of a final state of total momentum `p` that contains a
target-like system of momentum `p'`: `ξ` is the light-cone fraction lost by the target, `β = x / ξ`
the share of the parton in it, and `t = (P - p')²`. -/
def diffractiveVariables (P n p' p : Lorentz.Vector) : ℝ × ℝ × ℝ :=
  (lightConeFractionLost P n p / lightConeFractionLost P n p', lightConeFractionLost P n p',
    ⟪P - p', P - p'⟫ₘ)

theorem diffractiveVariables_def (P n p' p : Lorentz.Vector) :
    diffractiveVariables P n p' p =
      (lightConeFractionLost P n p / lightConeFractionLost P n p', lightConeFractionLost P n p',
        ⟪P - p', P - p'⟫ₘ) := (rfl)

open QFT.Scattering.DIS.Kinematics (DisKinematics) in
open QFT.Scattering.DIS.Diffractive.Kinematics (xiLC tMom) in
/-- For a diffractive event and the light-cone direction `n₋` of a light-cone basis, `ξ` and `t` are
the light-cone fraction `xiLC` and the momentum transfer `tMom` of the diffractive kinematics. -/
theorem diffractiveVariables_snd_eq
    (L : LinearMap.BilinForm.LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)
    (K : DisKinematics Lorentz.Vector) (p : Lorentz.Vector) :
    (diffractiveVariables K.p L.nMinus K.pPrime p).2 =
      (xiLC L K, tMom (minkowskiProduct (d := 3)).toBilinForm K) := by
  simp [diffractiveVariables_def, lightConeFractionLost_def,
    QFT.Scattering.DIS.Diffractive.Kinematics.xiLC_def,
    QFT.Scattering.DIS.Diffractive.Kinematics.tMom_def,
    QFT.Scattering.DIS.Diffractive.Kinematics.deltaLost_def, minkowskiProduct_symm _ L.nMinus,
    LinearMap.BilinForm.LightConeBasis.plus_apply]

/-- **The identity `x = ξ β`**, for a target that loses a non-zero fraction. -/
theorem diffractiveVariables_mul_eq {p' : Lorentz.Vector} (p : Lorentz.Vector)
    (h : lightConeFractionLost P n p' ≠ 0) :
    (diffractiveVariables P n p' p).2.1 * (diffractiveVariables P n p' p).1 =
      lightConeFractionLost P n p :=
  mul_div_cancel₀ _ h

/-- **The support of a diffractive final state.** When the target-like system and the rest of the
final state have future causal momenta, the variables `(β, ξ, t)` are physical exactly for the
final states from which a positive momentum fraction `x` is missing. -/
theorem diffractiveVariables_mem_fractionRegion_iff (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    {p p' : Lorentz.Vector} (hp' : causallyFollows 0 p') (h : causallyFollows p' p) :
    diffractiveVariables P n p' p ∈ fractionRegion ↔
      lightConeFractionLost P n p ∈ Ioc (0 : ℝ) 1 := by
  have h₁ := lightConeFractionLost_le_one hn hP hp'
  have h₂ := lightConeFractionLost_le_of_causallyFollows hn hP h
  rw [diffractiveVariables_def]
  constructor
  · intro hmem
    exact ⟨((div_mem_fractionRegion_iff (mem_fractionRegion_iff.1 hmem).2.1 _).1 hmem).1,
      h₂.trans h₁⟩
  · exact fun hx => (div_mem_fractionRegion_iff (hx.1.trans_le h₂) _).2 ⟨hx.1, h₂, h₁⟩

/-! ### The spectra of the final-state sum -/

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  (P n) (μ : Measure Ω) (p : Ω → Lorentz.Vector) (a : Ω → E) (S : Set Ω) (p' : Ω → Lorentz.Vector)

/-- The diffractive spectrum: the weight of the final states in `S`, each with an identified
target-like system of momentum `p' ω`, in the diffractive variables `(β, ξ, t)`. -/
def diffractiveSpectrum : Measure (ℝ × ℝ × ℝ) :=
  ((finalStateMeasure μ a).restrict S).map fun ω => diffractiveVariables P n (p' ω) (p ω)

theorem diffractiveSpectrum_def : diffractiveSpectrum P n μ p a S p' =
    ((finalStateMeasure μ a).restrict S).map fun ω => diffractiveVariables P n (p' ω) (p ω) :=
  (rfl)

/-- The diffractive quark density `D(β, ξ, t)`: the Lebesgue density of the diffractive spectrum on
the physical region `0 < β ≤ 1`, `0 < ξ ≤ 1`, extended by zero. -/
def diffractiveDensity (q : ℝ × ℝ × ℝ) : ℝ :=
  fractionRegion.indicator (fun r =>
    (((diffractiveSpectrum P n μ p a S p').restrict fractionRegion).rnDeriv volume r).toReal) q

theorem diffractiveDensity_def : diffractiveDensity P n μ p a S p' =
    fractionRegion.indicator fun r =>
      (((diffractiveSpectrum P n μ p a S p').restrict fractionRegion).rnDeriv volume r).toReal :=
  (rfl)

@[simp]
theorem diffractiveDensity_of_notMem {q : ℝ × ℝ × ℝ} (hq : q ∉ fractionRegion) :
    diffractiveDensity P n μ p a S p' q = 0 := by
  rw [diffractiveDensity_def, indicator_of_notMem hq]

/-- The diffractive density is non-negative, as a density of squared amplitudes. -/
theorem diffractiveDensity_nonneg (q : ℝ × ℝ × ℝ) : 0 ≤ diffractiveDensity P n μ p a S p' q := by
  rw [diffractiveDensity_def]
  exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) q

@[fun_prop]
theorem measurable_diffractiveDensity : Measurable (diffractiveDensity P n μ p a S p') := by
  rw [diffractiveDensity_def]
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.indicator measurableSet_fractionRegion

/-- The diffractive density is the density of the diffractive spectrum on the physical region. -/
theorem withDensity_diffractiveDensity
    [SigmaFinite ((diffractiveSpectrum P n μ p a S p').restrict fractionRegion)]
    (hac : (diffractiveSpectrum P n μ p a S p').restrict fractionRegion ≪ volume) :
    volume.withDensity (fun q => ENNReal.ofReal (diffractiveDensity P n μ p a S p' q)) =
      (diffractiveSpectrum P n μ p a S p').restrict fractionRegion := by
  rw [diffractiveDensity_def]
  exact withDensity_ofReal_indicator_toReal_rnDeriv measurableSet_fractionRegion hac

/-- **The diffractive parton distributions of a target.** The amplitude `A f μ²` is the matrix
element of the field of flavour `f`, renormalised at the scale `μ²`, between the target and the
final states, and the sum over final states is restricted to the set `S` of states with an
identified target-like system of momentum `p'`. -/
def DiffractivePartonDistributions.ofFinalStates {Flavor : Type} (A : Flavor → ℝ → Ω → E) :
    DiffractivePartonDistributions Flavor where
  val f β μ2 ξ t := diffractiveDensity P n μ p (A f μ2) S p' (β, ξ, t)
  support _ _ _ _ _ h := diffractiveDensity_of_notMem _ _ _ _ _ _ _ h

@[simp]
theorem DiffractivePartonDistributions.val_ofFinalStates {Flavor : Type} (A : Flavor → ℝ → Ω → E)
    (f : Flavor) (β μ2 ξ t : ℝ) :
    (ofFinalStates P n μ p S p' A).val f β μ2 ξ t =
      diffractiveDensity P n μ p (A f μ2) S p' (β, ξ, t) := (rfl)

/-! ### Support -/

variable {P n μ p a S p'}

/-- **Support of the diffractive spectrum.** When the target-like system and the rest of the final
state have future causal momenta, the part of the spectrum with a positive parton fraction `x = ξ β`
is concentrated on `0 < β ≤ 1`, `0 < ξ ≤ 1`. The restriction to this region in `diffractiveDensity`
therefore only removes the states with `x ≤ 0`. -/
theorem ae_mem_fractionRegion_diffractiveSpectrum (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hS : MeasurableSet S) (hv : Measurable fun ω => diffractiveVariables P n (p' ω) (p ω))
    (hstate : ∀ᵐ ω ∂μ, ω ∈ S → causallyFollows 0 (p' ω) ∧ causallyFollows (p' ω) (p ω)) :
    ∀ᵐ q ∂diffractiveSpectrum P n μ p a S p', 0 < q.2.1 * q.1 → q ∈ fractionRegion := by
  rw [diffractiveSpectrum_def, ae_map_iff hv.aemeasurable (by
    simp only [imp_iff_not_or, not_lt]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).union measurableSet_fractionRegion)]
  filter_upwards [ae_restrict_of_ae ((finalStateMeasure_absolutelyContinuous μ a).ae_le hstate),
    ae_restrict_mem hS] with ω hω hωS hpos
  obtain ⟨hp', hp⟩ := hω hωS
  have hξ : lightConeFractionLost P n (p' ω) ≠ 0 := fun h0 => by
    simp [diffractiveVariables_def, h0] at hpos
  rw [diffractiveVariables_mul_eq _ hξ] at hpos
  exact (diffractiveVariables_mem_fractionRegion_iff hn hP hp' hp).2
    ⟨hpos, (lightConeFractionLost_le_of_causallyFollows hn hP hp).trans
      (lightConeFractionLost_le_one hn hP hp')⟩

/-! ### Reduction to the inclusive distribution -/

/-- The part of the diffractive spectrum in the physical region, as a measure in `x = ξ β`, is the
spectrum in the missing fraction `x ∈ (0, 1]` of the final states in `S`. -/
theorem map_restrict_diffractiveSpectrum (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hS : MeasurableSet S) (hv : Measurable fun ω => diffractiveVariables P n (p' ω) (p ω))
    (hx : Measurable fun ω => lightConeFractionLost P n (p ω))
    (hstate : ∀ᵐ ω ∂μ, ω ∈ S → causallyFollows 0 (p' ω) ∧ causallyFollows (p' ω) (p ω)) :
    ((diffractiveSpectrum P n μ p a S p').restrict fractionRegion).map (fun q => q.2.1 * q.1) =
      (((finalStateMeasure μ a).restrict S).map
        fun ω => lightConeFractionLost P n (p ω)).restrict (Ioc 0 1) := by
  have hstate' : ∀ᵐ ω ∂(finalStateMeasure μ a).restrict S,
      causallyFollows 0 (p' ω) ∧ causallyFollows (p' ω) (p ω) := by
    filter_upwards [ae_restrict_of_ae ((finalStateMeasure_absolutelyContinuous μ a).ae_le hstate),
      ae_restrict_mem hS] with ω hω hωS using hω hωS
  have hregion : (fun ω => diffractiveVariables P n (p' ω) (p ω)) ⁻¹' fractionRegion
      =ᵐ[(finalStateMeasure μ a).restrict S]
        (fun ω => lightConeFractionLost P n (p ω)) ⁻¹' Ioc 0 1 := by
    filter_upwards [hstate'] with ω hω
    exact diffractiveVariables_mem_fractionRegion_iff hn hP hω.1 hω.2
  rw [diffractiveSpectrum_def, Measure.restrict_map hv measurableSet_fractionRegion,
    Measure.map_map (by fun_prop) hv, Measure.restrict_map hx measurableSet_Ioc,
    ← Measure.restrict_congr_set hregion]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (hv measurableSet_fractionRegion)] with ω hω
  exact diffractiveVariables_mul_eq _ (mem_fractionRegion_iff.1 hω).2.1.ne'

/-- As a measure in `x = ξ β`, the diffractive spectrum in the physical region has the density
`∫ dξ dt D(x / ξ, ξ, t) / ξ`, where `1 / ξ` converts the density in `β` into a density in `x`. -/
theorem map_restrict_diffractiveSpectrum_eq_withDensity
    [SigmaFinite ((diffractiveSpectrum P n μ p a S p').restrict fractionRegion)]
    (hac : (diffractiveSpectrum P n μ p a S p').restrict fractionRegion ≪ volume) :
    ((diffractiveSpectrum P n μ p a S p').restrict fractionRegion).map (fun q => q.2.1 * q.1) =
      volume.withDensity fun x => ∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (q.1⁻¹ * diffractiveDensity P n μ p a S p' (x / q.1, q)) := by
  have hne : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, q.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  rw [← withDensity_diffractiveDensity _ _ _ _ _ _ _ hac]
  refine (map_mul_withDensity_prod measurable_fst hne
    (measurable_diffractiveDensity _ _ _ _ _ _ _).ennreal_ofReal).trans ?_
  congr 1 with x
  refine lintegral_congr fun q => ?_
  -- The integrand is supported at `ξ > 0`, where `|ξ⁻¹| = ξ⁻¹`.
  by_cases hq : (x / q.1, q) ∈ fractionRegion
  · have hξ := inv_pos.2 (mem_fractionRegion_iff.1 hq).2.1
    rw [abs_of_pos hξ, ENNReal.ofReal_mul hξ.le]
  · simp [diffractiveDensity_of_notMem _ _ _ _ _ _ _ hq]

variable {ι : Type*} {S : ι → Set Ω} {p' : ι → Ω → Lorentz.Vector}

/-- **Reduction to the inclusive spectrum.** Let the restriction sets `S i` partition the final
states up to null sets, each with its own identified target-like system. Then the diffractive
spectra in the physical region, as measures in `x = ξ β`, add up to the inclusive spectrum on
`(0, 1]`. -/
theorem sum_map_restrict_diffractiveSpectrum [Countable ι] (hn : causallyFollows 0 n)
    (hP : 0 < ⟪P, n⟫ₘ) (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (AEDisjoint μ on S))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ S i)
    (hv : ∀ i, Measurable fun ω => diffractiveVariables P n (p' i ω) (p ω))
    (hx : Measurable fun ω => lightConeFractionLost P n (p ω))
    (hstate : ∀ i, ∀ᵐ ω ∂μ, ω ∈ S i →
      causallyFollows 0 (p' i ω) ∧ causallyFollows (p' i ω) (p ω)) :
    Measure.sum (fun i => ((diffractiveSpectrum P n μ p a (S i) (p' i)).restrict
      fractionRegion).map fun q => q.2.1 * q.1) =
        (partonSpectrum P n μ p a).restrict (Ioc 0 1) := by
  have hac := finalStateMeasure_absolutelyContinuous μ a
  have hsum : Measure.sum (fun i => (finalStateMeasure μ a).restrict (S i)) =
      finalStateMeasure μ a := by
    rw [← Measure.restrict_iUnion_ae (fun i j hij => hac (hdisj hij))
      fun i => (hS i).nullMeasurableSet]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hac.ae_le hcover] with ω hω using mem_iUnion.2 hω
  simp_rw [fun i => map_restrict_diffractiveSpectrum (a := a) hn hP (hS i) (hv i) hx (hstate i)]
  rw [← Measure.restrict_sum _ measurableSet_Ioc, ← Measure.map_sum hx.aemeasurable, hsum,
    partonSpectrum_def]

/-- **Reduction to the inclusive parton density.** Let finitely many restriction sets `S i`
partition the final states up to null sets, each with its own identified target-like system. If the
diffractive spectra have Lebesgue densities, then the inclusive quark density is the sum of the
diffractive ones at `β = x / ξ`, integrated over `ξ` and `t`:
`f(x) = ∑ᵢ ∫ dξ dt Dᵢ(x / ξ, ξ, t) / ξ` for almost every `x`. The factor `1 / ξ` converts the
density in `β` into a density in `x`. -/
theorem quarkDensity_ae_eq_sum_integral [Fintype ι] (hn : causallyFollows 0 n)
    (hP : 0 < ⟪P, n⟫ₘ) (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (AEDisjoint μ on S))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ S i)
    (hv : ∀ i, Measurable fun ω => diffractiveVariables P n (p' i ω) (p ω))
    (hx : Measurable fun ω => lightConeFractionLost P n (p ω))
    (hstate : ∀ i, ∀ᵐ ω ∂μ, ω ∈ S i →
      causallyFollows 0 (p' i ω) ∧ causallyFollows (p' i ω) (p ω))
    [SigmaFinite ((partonSpectrum P n μ p a).restrict (Ioc 0 1))]
    (hac : ∀ i, (diffractiveSpectrum P n μ p a (S i) (p' i)).restrict fractionRegion ≪ volume) :
    ∀ᵐ x, quarkDensity P n μ p a x =
      ∑ i, ∫ q : ℝ × ℝ, q.1⁻¹ * diffractiveDensity P n μ p a (S i) (p' i) (x / q.1, q) := by
  let g : ι → ℝ → ℝ≥0∞ := fun i x => ∫⁻ q : ℝ × ℝ,
    ENNReal.ofReal (q.1⁻¹ * diffractiveDensity P n μ p a (S i) (p' i) (x / q.1, q))
  have hg : ∀ i, Measurable (g i) := fun i =>
    Measurable.lintegral_prod_right' (f := fun r : ℝ × ℝ × ℝ => ENNReal.ofReal
      (r.2.1⁻¹ * diffractiveDensity P n μ p a (S i) (p' i) (r.1 / r.2.1, r.2))) (by fun_prop)
  have hsum := sum_map_restrict_diffractiveSpectrum (a := a) hn hP hS hdisj hcover hv hx hstate
  -- Each diffractive spectrum, as a measure in `x`, has the density `g i`.
  have hmap : ∀ i, ((diffractiveSpectrum P n μ p a (S i) (p' i)).restrict fractionRegion).map
      (fun q => q.2.1 * q.1) = volume.withDensity (g i) := fun i => by
    have : SigmaFinite ((diffractiveSpectrum P n μ p a (S i) (p' i)).restrict fractionRegion) := by
      refine SigmaFinite.of_map _ (f := fun q => q.2.1 * q.1) (by fun_prop) ?_
      exact Measure.sigmaFinite_of_le ((partonSpectrum P n μ p a).restrict (Ioc 0 1))
        (hsum ▸ Measure.le_sum (fun i => ((diffractiveSpectrum P n μ p a (S i) (p' i)).restrict
          fractionRegion).map fun q => q.2.1 * q.1) i)
    exact map_restrict_diffractiveSpectrum_eq_withDensity (hac i)
  simp_rw [hmap] at hsum
  rw [← withDensity_tsum hg, tsum_fintype] at hsum
  -- Compare the densities of the two sides.
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (measurable_quarkDensity P n μ p a).ennreal_ofReal.aemeasurable
    (by fun_prop : Measurable (∑ i, g i)).aemeasurable).1
    ((withDensity_quarkDensity P n μ p a
      (hsum ▸ withDensity_absolutelyContinuous _ _)).trans hsum.symm)
  filter_upwards [hae] with x hfx
  rw [Finset.sum_apply] at hfx
  rw [← ENNReal.toReal_ofReal (quarkDensity_nonneg P n μ p a x), hfx,
    ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (hfx ▸ ENNReal.ofReal_ne_top))]
  refine Finset.sum_congr rfl fun i _ => (integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun q => ?_) (Measurable.aestronglyMeasurable (by fun_prop))).symm
  by_cases hq : (x / q.1, q) ∈ fractionRegion
  · exact mul_nonneg (inv_pos.2 (mem_fractionRegion_iff.1 hq).2.1).le
      (diffractiveDensity_nonneg _ _ _ _ _ _ _ _)
  · simp [diffractiveDensity_of_notMem _ _ _ _ _ _ _ hq]

/-! ### The operator matrix element -/

/-- **The diffractive spectrum is the spectrum of a light-cone operator matrix element.** For every
measurable set `B` of values of `(ξ, t)`, the light-cone correlator restricted to the final states
in `S` with `(ξ, t) ∈ B` is the Fourier transform of the diffractive spectrum over `B`, with the
phase `exp(-i s P·n ξ β)`. The target is assumed to lose a non-zero momentum fraction in `S`, since
`β` is not defined otherwise. -/
theorem restrictedQuarkBilocal_inter_preimage_eq_setIntegral {C H : Type*} [Fintype C]
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : C → Lorentz.Vector → Module.End ℂ H)
    {T : Representation ℂ (Multiplicative Lorentz.Vector) H} (hP : ⟪P, n⟫ₘ ≠ 0)
    (X : (ω : Ω) → MomentumEigenstate T (p ω)) (u : MomentumEigenstate T P)
    (hT : ∀ b (z w : H), ⟪T (Multiplicative.ofAdd b) z, T (Multiplicative.ofAdd b) w⟫_ℂ = ⟪z, w⟫_ℂ)
    (hψ : ∀ c b w, ψ c b (T (Multiplicative.ofAdd b) w) = T (Multiplicative.ofAdd b) (ψ c 0 w))
    {S : Set Ω} {p' : Ω → Lorentz.Vector} (hS : MeasurableSet S)
    (hv : Measurable fun ω => diffractiveVariables P n (p' ω) (p ω))
    (hA : AEMeasurable (fun ω => ‖quarkMatrixElement ψ (X ω).val u.val 0‖ₑ) μ)
    (hξ : ∀ᵐ ω ∂μ, ω ∈ S → lightConeFractionLost P n (p' ω) ≠ 0)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (s : ℝ) :
    restrictedQuarkBilocal ψ n μ (fun ω => (X ω).val) u.val
        (S ∩ (fun ω => (diffractiveVariables P n (p' ω) (p ω)).2) ⁻¹' B) s =
      ∫ q in Prod.snd ⁻¹' B, Complex.exp (↑(-(s * ⟪P, n⟫ₘ * (q.2.1 * q.1))) * Complex.I)
        ∂diffractiveSpectrum P n μ p (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) S p' := by
  have hpre : MeasurableSet ((fun ω => (diffractiveVariables P n (p' ω) (p ω)).2) ⁻¹' B) :=
    hv.snd hB
  rw [restrictedQuarkBilocal_eq_setIntegral ψ hP X u hT hψ hA (hS.inter hpre),
    diffractiveSpectrum_def, setIntegral_map (measurable_snd hB) (by fun_prop) hv.aemeasurable,
    Measure.restrict_restrict (hv (measurable_snd hB)), inter_comm S]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ((finalStateMeasure_absolutelyContinuous μ _).ae_le hξ),
    ae_restrict_mem (hpre.inter hS)] with ω hω hωS
  rw [diffractiveVariables_mul_eq _ (hω hωS.2)]

end EpsilonEridani.Particles.Parton.Diffractive
