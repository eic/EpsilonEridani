/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Broadening.Admissibility
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Identity
import EpsilonEridani.Mathematics.Analysis.Fourier.L2MultiplierExtensions
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Multiplication.MeasureLp.Generator

/-!
# The generator of transverse-momentum broadening

A parton with transverse-momentum density `f ∈ L²` crosses a path length `t` of a
medium with admissible dipole cross section `σDip`. Its transverse momentum is smeared with the law
`μ` of the momentum transfer, whose characteristic function is the dipole S-matrix `exp (-t σDip)`,
so that `f` becomes the convolution `p ↦ ∫ q, f (p - q) ∂μ`. This file shows that these operators
form a strongly continuous contraction semigroup in path length on `L²`, the
`broadeningSemigroup`, and identifies its generator: in the variable conjugate to transverse
momentum, the transverse size of a dipole, the generator is multiplication by `-σDip`. Its domain is
exactly the set of `f` for which this product is again square integrable; the dipole cross section
may be unbounded.

The Fourier transform on `L²` is Mathlib's, `𝓕 f ξ = ∫ p, exp (-2πi ⟪p, ξ⟫) f p`, whereas a dipole
of size `r` carries the phase `exp (i ⟪p, r⟫)`. The two variables are related by `r = -2π ξ`, and
an admissible dipole cross section is even, which is why `σDip` is evaluated at `2π ξ` throughout.

The general theory of semigroups then applies to the generator. It is dissipative
(`TauCeti.Semigroups.ContractionSemigroup.isDissipative_generator`), and the evolution equation
`∂ₜ u = A u` has a unique classical solution from every `f` in the domain and a unique mild solution
from every `f ∈ L²`, namely the orbit of the semigroup
(`TauCeti.Semigroups.IsClassicalSolution.eq_realOperator`,
`TauCeti.Semigroups.IsMildSolution.eq_realOperator`). In the harmonic-oscillator approximation
`σDip r = qhat ‖r‖² / 4` the generator is `(qhat / 4) Δ`, with `Δ` the Laplacian in transverse
momentum in the sense of tempered distributions: broadening is transverse diffusion.

A parton of definite transverse momentum is described by the point mass `δ₀`, which is not in `L²`.
Its evolution is treated on finite measures, through characteristic functions: the equation
`∂ₜ ν̂ₜ(r) = -σDip(r) ν̂ₜ(r)` at every size `r` holds if and only if `νₜ` is the convolution of `ν₀`
with the law of the momentum transfer. Here conservation of the total probability is the condition
`σDip 0 = 0`. A model dipole cross section with `σDip 0 > 0` describes absorption as well as
broadening.

## Main definitions

* `broadeningSemigroup`: the contraction semigroup on `L²` of an admissible dipole cross section.

## Main results

* `coeFn_fourier_broadeningSemigroup`: it multiplies the Fourier transform by the dipole S-matrix.
* `coeFn_broadeningSemigroup_of_charFun_eq`: it is convolution with the law of the momentum
  transfer.
* `broadeningSemigroup_zero`: in the vacuum it is the identity semigroup.
* `mem_domain_broadeningSemigroup_iff`, `coeFn_fourier_generator_broadeningSemigroup`: its
  generator is multiplication by `-σDip` in the dipole variable, on the maximal domain.
  `mem_graph_generator_broadeningSemigroup_iff` states both as a description of its graph.
* `mem_graph_generator_broadeningSemigroup_qhat_mul_norm_sq_div_four_iff`: in the
  harmonic-oscillator approximation the generator is `(qhat / 4) Δ`.
* `forall_isProbabilityMeasure_iff_apply_zero_eq_zero`: probability is conserved if and only if
  `σDip 0 = 0`.
* `forall_hasDerivWithinAt_charFun_iff`: the evolution equation on finite measures and its unique
  solution.

## References

* B. G. Zakharov, *Fully quantum treatment of the Landau–Pomeranchuk–Migdal effect in QED and
  QCD*, JETP Lett. 63 (1996) 952.
* J.-P. Blaizot, F. Dominguez, E. Iancu, Y. Mehtar-Tani, *Medium-induced gluon branching*,
  JHEP 1301 (2013) 143.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Sections I.4 and II.2, for multiplication semigroups
  and similar semigroups.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal NNReal FourierTransform Laplacian Real SchwartzMap

namespace EpsilonEridani.Nuclear.Medium

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] {σDip : V → ℝ}

/-! ### The broadening semigroup on `L²` -/

section Semigroup

variable [FiniteDimensional ℝ V]

/-- Multiplication by `exp (-t σDip (2π ξ))` in the variable `ξ` conjugate to transverse momentum
in Mathlib's normalisation of the Fourier transform. -/
private def dipoleSemigroup (h : IsAdmissibleDipoleCrossSection σDip) :
    ContractionSemigroup (Lp ℂ 2 (volume : Measure V)) :=
  .ofMeasureLpMultiplication (m := fun ξ => (σDip ((2 * π) • ξ)).toNNReal)
    (h.continuous.comp (continuous_const_smul (2 * π))).measurable.real_toNNReal.aemeasurable
    ENNReal.ofNat_ne_top

/-- The inverse Fourier transform on `L²`, as a real-linear equivalence. -/
private def fourierInvEquiv : Lp ℂ 2 (volume : Measure V) ≃L[ℝ] Lp ℂ 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.restrictScalars ℝ

private lemma fourierInvEquiv_apply (f : Lp ℂ 2 (volume : Measure V)) :
    fourierInvEquiv f = 𝓕⁻ f := rfl

private lemma fourierInvEquiv_symm_apply (f : Lp ℂ 2 (volume : Measure V)) :
    fourierInvEquiv.symm f = 𝓕 f := rfl

private lemma norm_similar_dipoleSemigroup_le (h : IsAdmissibleDipoleCrossSection σDip) (t : ℝ≥0) :
    ‖(dipoleSemigroup h).toStronglyContinuousSemigroup.similar fourierInvEquiv t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [StronglyContinuousSemigroup.similar_apply_apply, fourierInvEquiv_apply,
    fourierInvEquiv_symm_apply, ← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq,
    ← Lp.norm_fourier_eq f]
  exact ContinuousLinearMap.le_of_opNorm_le _ ((dipoleSemigroup h).contracting t) _

/-- **The broadening semigroup** of an admissible dipole cross section `σDip`: the strongly
continuous contraction semigroup on `L²` of transverse momentum that multiplies the Fourier
transform by the dipole S-matrix `exp (-t σDip)` at path length `t`
(`coeFn_fourier_broadeningSemigroup`). Equivalently, it is convolution with the
transverse-momentum law of the medium (`coeFn_broadeningSemigroup_of_charFun_eq`). -/
def broadeningSemigroup (h : IsAdmissibleDipoleCrossSection σDip) :
    ContractionSemigroup (Lp ℂ 2 (volume : Measure V)) where
  toStronglyContinuousSemigroup :=
    (dipoleSemigroup h).toStronglyContinuousSemigroup.similar fourierInvEquiv
  contracting := norm_similar_dipoleSemigroup_le h

private lemma toStronglyContinuousSemigroup_broadeningSemigroup
    (h : IsAdmissibleDipoleCrossSection σDip) :
    (broadeningSemigroup h).toStronglyContinuousSemigroup =
      (dipoleSemigroup h).toStronglyContinuousSemigroup.similar fourierInvEquiv := rfl

/-- The broadening semigroup multiplies the Fourier transform by the dipole S-matrix: the Fourier
transform of the evolved `f` at `ξ` is `exp (-t σDip (2π ξ))` times that of `f`. -/
theorem coeFn_fourier_broadeningSemigroup (h : IsAdmissibleDipoleCrossSection σDip) (t : ℝ≥0)
    (f : Lp ℂ 2 (volume : Measure V)) :
    ⇑(𝓕 (broadeningSemigroup h t f) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume]
      fun ξ => Real.exp (-t * σDip ((2 * π) • ξ)) • (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ := by
  rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    toStronglyContinuousSemigroup_broadeningSemigroup,
    StronglyContinuousSemigroup.similar_apply_apply, fourierInvEquiv_apply,
    fourierInvEquiv_symm_apply, FourierTransform.fourier_fourierInv_eq,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  filter_upwards [ContractionSemigroup.ofMeasureLpMultiplication_apply_apply_ae (p := 2)
    (m := fun ξ => (σDip ((2 * π) • ξ)).toNNReal) _ ENNReal.ofNat_ne_top t
    (𝓕 f : Lp ℂ 2 (volume : Measure V))] with ξ hξ
  rw [dipoleSemigroup, hξ, Real.coe_toNNReal _ (h.nonneg _), neg_mul]

/-- **Broadening is convolution with the transverse-momentum law.** If `μ` is the law of the
transverse momentum acquired over the path length `t`, that is, its dipole S-matrix is
`exp (-t σDip)`, then the broadening semigroup takes `f ∈ L²` to `p ↦ ∫ q, f (p - q) ∂μ`. -/
theorem coeFn_broadeningSemigroup_of_charFun_eq (h : IsAdmissibleDipoleCrossSection σDip)
    {t : ℝ≥0} {μ : Measure V} [IsFiniteMeasure μ]
    (hμ : charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ))
    (f : Lp ℂ 2 (volume : Measure V)) :
    broadeningSemigroup h t f =ᵐ[volume] fun p => ∫ q, f (p - q) ∂μ := by
  have heq : broadeningSemigroup h t f = ∫ q, volume.translateLp 2 (-q) f ∂μ := by
    refine Lp.eq_of_coeFn_fourier_ae_eq ?_
    refine (coeFn_fourier_broadeningSemigroup h t f).trans
      (.trans (.of_forall fun ξ => ?_) (Lp.coeFn_fourier_integral_translateLp μ f).symm)
    simp only [hμ, neg_mul, neg_smul, h.even _, Complex.real_smul, smul_eq_mul]
  rw [heq]
  exact Lp.coeFn_integral_translateLp ENNReal.ofNat_ne_top μ f

/-- In the vacuum, where the dipole cross section vanishes, there is no broadening: the semigroup
is the identity. -/
@[simp]
theorem broadeningSemigroup_zero (h : IsAdmissibleDipoleCrossSection (0 : V → ℝ)) :
    broadeningSemigroup h = ContractionSemigroup.id (Lp ℂ 2 (volume : Measure V)) := by
  refine ContractionSemigroup.ext fun t => ContinuousLinearMap.ext fun f => ?_
  rw [ContractionSemigroup.id_apply_apply]
  refine Lp.eq_of_coeFn_fourier_ae_eq ((coeFn_fourier_broadeningSemigroup h t f).trans ?_)
  exact .of_forall fun ξ => by simp

/-! ### The generator -/

/-- The domain of the generator of broadening consists of all `f ∈ L²` whose Fourier transform,
multiplied by the dipole cross section, is again square integrable. -/
theorem mem_domain_broadeningSemigroup_iff (h : IsAdmissibleDipoleCrossSection σDip)
    {f : Lp ℂ 2 (volume : Measure V)} :
    f ∈ (broadeningSemigroup h).toStronglyContinuousSemigroup.domain ↔
      MemLp (fun ξ => σDip ((2 * π) • ξ) • (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) 2 volume := by
  rw [toStronglyContinuousSemigroup_broadeningSemigroup,
    StronglyContinuousSemigroup.mem_similar_domain_iff, fourierInvEquiv_symm_apply,
    dipoleSemigroup, ContractionSemigroup.ofMeasureLpMultiplication_mem_domain_iff]
  simp only [Real.coe_toNNReal _ (h.nonneg _)]

/-- **In the dipole variable the generator of broadening is multiplication by `-σDip`**: the
Fourier transform of `A f` at `ξ` is `-σDip (2π ξ)` times that of `f`. -/
theorem coeFn_fourier_generator_broadeningSemigroup (h : IsAdmissibleDipoleCrossSection σDip)
    (f : (broadeningSemigroup h).toStronglyContinuousSemigroup.generator.domain) :
    ⇑(𝓕 ((broadeningSemigroup h).toStronglyContinuousSemigroup.generator f) :
        Lp ℂ 2 (volume : Measure V)) =ᵐ[volume]
      fun ξ => -(σDip ((2 * π) • ξ) • (𝓕 (f : Lp ℂ 2 (volume : Measure V)) :
        Lp ℂ 2 (volume : Measure V)) ξ) := by
  obtain ⟨f, hf⟩ := f
  have hf' : f ∈ ((dipoleSemigroup h).toStronglyContinuousSemigroup.similar
      fourierInvEquiv).domain := by
    rwa [StronglyContinuousSemigroup.generator_domain] at hf
  -- The semigroup underlying `broadeningSemigroup h` is the similar semigroup by construction; the
  -- domain proof inside the argument prevents rewriting with this equation.
  have hgen : (broadeningSemigroup h).toStronglyContinuousSemigroup.generator ⟨f, hf⟩ = _ :=
    (dipoleSemigroup h).toStronglyContinuousSemigroup.similar_generator_apply fourierInvEquiv hf'
  rw [hgen, fourierInvEquiv_apply, FourierTransform.fourier_fourierInv_eq]
  refine (ContractionSemigroup.ofMeasureLpMultiplication_generator_apply_ae (p := 2)
    (m := fun ξ => (σDip ((2 * π) • ξ)).toNNReal) _ ENNReal.ofNat_ne_top _).trans
    (.of_forall fun ξ => ?_)
  simp only [Real.coe_toNNReal _ (h.nonneg _), fourierInvEquiv_symm_apply]

/-- The graph of the generator of broadening: `A f = g` if and only if the Fourier transform of `g`
at `ξ` is `-σDip (2π ξ)` times that of `f`. -/
theorem mem_graph_generator_broadeningSemigroup_iff (h : IsAdmissibleDipoleCrossSection σDip)
    {f g : Lp ℂ 2 (volume : Measure V)} :
    (f, g) ∈ (broadeningSemigroup h).toStronglyContinuousSemigroup.generator.graph ↔
      ⇑(𝓕 g : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume]
        fun ξ => -(σDip ((2 * π) • ξ) • (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) := by
  refine ⟨fun hfg => ?_, fun hg => ?_⟩
  · obtain ⟨f', rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hfg
    exact coeFn_fourier_generator_broadeningSemigroup h f'
  · have hf : f ∈ (broadeningSemigroup h).toStronglyContinuousSemigroup.generator.domain := by
      rw [StronglyContinuousSemigroup.generator_domain, mem_domain_broadeningSemigroup_iff]
      simpa only [Pi.neg_def, neg_neg] using ((memLp_congr_ae hg).1 (Lp.memLp _)).neg
    refine (LinearPMap.mem_graph_iff _).2 ⟨⟨f, hf⟩, rfl, Lp.eq_of_coeFn_fourier_ae_eq ?_⟩
    exact (coeFn_fourier_generator_broadeningSemigroup h ⟨f, hf⟩).trans hg.symm

end Semigroup

-- TauCeti's `TauCeti.weakLaplacianLp` is this Laplacian as an operator on `L²`. Importing its
-- module would also import `TauCeti.Analysis.Distribution.TemperateGrowth`, whose
-- `Function.HasTemperateGrowth.prod` clashes with Physlib's once every module is imported together.
/-- **Broadening by multiple soft scattering is transverse diffusion.** In the harmonic-oscillator
approximation, with dipole cross section `qhat ‖r‖² / 4`, the generator `A` of broadening is
`qhat / 4` times the Laplacian in transverse momentum: for `f, g ∈ L²`, `f` is in the domain of `A`
with `A f = g` if and only if `(qhat / 4) Δ f = g` as tempered distributions. -/
theorem mem_graph_generator_broadeningSemigroup_qhat_mul_norm_sq_div_four_iff {qhat : ℝ}
    (hq : 0 ≤ qhat) {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))} :
    (f, g) ∈ (broadeningSemigroup (isAdmissibleDipoleCrossSection_qhat_mul_norm_sq_div_four
      hq)).toStronglyContinuousSemigroup.generator.graph ↔
      (qhat / 4) • Δ (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) =
        (g : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
  have hm : (fun ξ : EuclideanSpace ℝ (Fin 2) =>
      Complex.ofReal (‖ξ‖ ^ 2)).HasTemperateGrowth := by fun_prop
  have hΔ : (qhat / 4) • Δ (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (((-(π ^ 2 * qhat) : ℝ) : ℂ) • fun ξ : EuclideanSpace ℝ (Fin 2) =>
          Complex.ofReal (‖ξ‖ ^ 2)) (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_smul hm, smul_apply, Complex.coe_smul, smul_smul]
    congr 1
    ring
  rw [mem_graph_generator_broadeningSemigroup_iff, hΔ,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq_iff (by fun_prop)]
  refine Filter.EventuallyEq.congr_right (.of_forall fun ξ => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

/-! ### Conservation of probability and the evolution of measures -/

omit [BorelSpace V] in
/-- The total mass of a measure with characteristic function `exp (-t σDip)` is
`exp (-t σDip 0)`, the dipole S-matrix at zero size. -/
theorem measureReal_univ_of_charFun_eq {t : ℝ} {μ : Measure V}
    (hμ : charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)) :
    μ.real univ = Real.exp (-t * σDip 0) := by
  have h0 := congrFun hμ 0
  rw [charFun_zero] at h0
  exact_mod_cast h0

omit [BorelSpace V] in
/-- **Broadening conserves probability if and only if the dipole cross section vanishes at zero
size.** Here `law t` is a measure with characteristic function `exp (-t σDip)` at every path length
`t ≥ 0`. -/
theorem forall_isProbabilityMeasure_iff_apply_zero_eq_zero {law : ℝ → Measure V}
    (hlaw : ∀ t : ℝ, 0 ≤ t →
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)) :
    (∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t)) ↔ σDip 0 = 0 := by
  refine ⟨fun h => ?_, fun h t ht => ?_⟩
  · have := h 1 zero_le_one
    have h1 := measureReal_univ_of_charFun_eq (hlaw 1 zero_le_one)
    rwa [probReal_univ, eq_comm, Real.exp_eq_one_iff, neg_one_mul, neg_eq_zero] at h1
  · rw [isProbabilityMeasure_iff_real, measureReal_univ_of_charFun_eq (hlaw t ht), h]
    simp

/-- **The evolution equation of broadening and its unique solution.** Let `law t` be the
transverse-momentum law of a medium with dipole cross section `σDip`. A family `ν` of finite
measures satisfies `∂ₜ ν̂ₜ(r) = -σDip(r) ν̂ₜ(r)` at every transverse size `r` and every path length
`t ≥ 0`, with a one-sided derivative at `t = 0`, if and only if `ν t` is the convolution of the
initial distribution `ν 0` with `law t`. For a parton of definite transverse momentum, `ν 0 = δ₀`,
the solution is `law` itself. -/
theorem forall_hasDerivWithinAt_charFun_iff [CompleteSpace V] [SecondCountableTopology V]
    {law ν : ℝ → Measure V}
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t) ∧
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ))
    (hν : ∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (ν t)) :
    (∀ r t, 0 ≤ t →
      HasDerivWithinAt (fun s => charFun (ν s) r) (-σDip r • charFun (ν t) r) (Ici 0) t) ↔
      ∀ t : ℝ, 0 ≤ t → ν t = law t ∗ ν 0 := by
  have hν0 := hν 0 le_rfl
  have hconv (t : ℝ) (ht : 0 ≤ t) (r : V) :
      charFun (law t ∗ ν 0) r = Real.exp (-σDip r * t) • charFun (ν 0) r := by
    have := (hlaw t ht).1
    rw [charFun_conv, (hlaw t ht).2, Complex.real_smul]
    ring_nf
  refine ⟨fun h t ht => ?_, fun h r t ht => ?_⟩
  · have := (hlaw t ht).1
    have := hν t ht
    refine Measure.ext_of_charFun (funext fun r => ?_)
    rw [hconv t ht]
    have hsub : uIcc 0 t ⊆ Ici 0 := uIcc_of_le ht ▸ Icc_subset_Ici_self
    simpa using TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul
      fun s hs => (h r s (hsub hs)).mono hsub
  · have hexp : HasDerivAt (fun s => Real.exp (-σDip r * s) • charFun (ν 0) r)
        (-σDip r • charFun (ν t) r) t := by
      rw [h t ht, hconv t ht, smul_smul, mul_comm (-σDip r)]
      simpa using (((hasDerivAt_id t).const_mul (-σDip r)).exp).smul_const (charFun (ν 0) r)
    exact hexp.hasDerivWithinAt.congr (fun s hs => by rw [h s hs, hconv s hs])
      (by rw [h t ht, hconv t ht])

end EpsilonEridani.Nuclear.Medium
