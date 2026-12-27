/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Multiplication.MeasureLp.Generator

/-!
# Contraction semigroups of Fourier multipliers on L²

Let `E` be a finite-dimensional real inner product space, `F` a complex Hilbert space and
`m : E → ℝ≥0` an almost everywhere measurable symbol. The Fourier multipliers with symbols
`exp (-t m)`, `t ≥ 0`, form a strongly continuous contraction semigroup on `L²(E; F)`, the
`fourierMultiplierSemigroup`. Its generator is the Fourier multiplier with symbol `-m`, on the
domain of all `f` for which `m • 𝓕 f` is again square integrable. The symbol may be unbounded and
need not be smooth. For `m ξ = 4π² ‖ξ‖²` this is the heat semigroup.

The semigroup is TauCeti's multiplication semigroup on `L²`
(`TauCeti.Semigroups.ContractionSemigroup.ofMeasureLpMultiplication`), transported by the Fourier
transform.

## Main definitions

* `fourierMultiplierSemigroup`: the contraction semigroup on `L²` with symbols `exp (-t m)`.

## Main results

* `coeFn_fourier_fourierMultiplierSemigroup`: it multiplies the Fourier transform by `exp (-t m)`.
* `mem_domain_fourierMultiplierSemigroup_iff`, `coeFn_fourier_generator_fourierMultiplierSemigroup`:
  its generator multiplies the Fourier transform by `-m`, on the maximal domain.
  `mem_graph_generator_fourierMultiplierSemigroup_iff` states both as a description of its graph.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Sections I.4 and II.2, for multiplication semigroups
  and similar semigroups.
-/

public section

noncomputable section

open MeasureTheory TauCeti.Semigroups
open scoped ENNReal NNReal FourierTransform

namespace EpsilonEridani

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m : E → ℝ≥0}

/-- Multiplication by `exp (-t m)` on `L²`. -/
private def multiplicationSemigroup (hm : AEMeasurable m volume) :
    ContractionSemigroup (Lp F 2 (volume : Measure E)) :=
  .ofMeasureLpMultiplication hm ENNReal.ofNat_ne_top

omit [CompleteSpace F] in
private lemma coeFn_generator_multiplicationSemigroup (hm : AEMeasurable m volume)
    (f : (multiplicationSemigroup (F := F) hm).toStronglyContinuousSemigroup.generator.domain) :
    ⇑((multiplicationSemigroup hm).toStronglyContinuousSemigroup.generator f) =ᵐ[volume]
      fun ξ => -((m ξ : ℝ) • (f : Lp F 2 (volume : Measure E)) ξ) :=
  ContractionSemigroup.ofMeasureLpMultiplication_generator_apply_ae hm ENNReal.ofNat_ne_top f

/-- The inverse Fourier transform on `L²`, as a real-linear equivalence. -/
private def fourierInvEquiv : Lp F 2 (volume : Measure E) ≃L[ℝ] Lp F 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv.restrictScalars ℝ

private lemma fourierInvEquiv_apply (f : Lp F 2 (volume : Measure E)) :
    fourierInvEquiv f = 𝓕⁻ f := rfl

private lemma fourierInvEquiv_symm_apply (f : Lp F 2 (volume : Measure E)) :
    fourierInvEquiv.symm f = 𝓕 f := rfl

private lemma norm_similar_fourierInvEquiv_le
    (S : ContractionSemigroup (Lp F 2 (volume : Measure E))) (t : ℝ≥0) :
    ‖S.toStronglyContinuousSemigroup.similar fourierInvEquiv t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [StronglyContinuousSemigroup.similar_apply_apply, fourierInvEquiv_apply,
    fourierInvEquiv_symm_apply, ← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq,
    ← Lp.norm_fourier_eq f]
  exact ContinuousLinearMap.le_of_opNorm_le _ (S.contracting t) _

variable (F) in
/-- The strongly continuous contraction semigroup on `L²(E; F)` that multiplies the Fourier
transform by `exp (-t m)` at time `t`, for an almost everywhere measurable symbol `m ≥ 0`
(`coeFn_fourier_fourierMultiplierSemigroup`). -/
def fourierMultiplierSemigroup (hm : AEMeasurable m volume) :
    ContractionSemigroup (Lp F 2 (volume : Measure E)) where
  toStronglyContinuousSemigroup :=
    (multiplicationSemigroup hm).toStronglyContinuousSemigroup.similar fourierInvEquiv
  contracting := norm_similar_fourierInvEquiv_le (multiplicationSemigroup hm)

private lemma toStronglyContinuousSemigroup_fourierMultiplierSemigroup
    (hm : AEMeasurable m volume) :
    (fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup =
      (multiplicationSemigroup hm).toStronglyContinuousSemigroup.similar fourierInvEquiv := rfl

/-- The semigroup multiplies the Fourier transform by `exp (-t m)`. -/
theorem coeFn_fourier_fourierMultiplierSemigroup (hm : AEMeasurable m volume) (t : ℝ≥0)
    (f : Lp F 2 (volume : Measure E)) :
    ⇑(𝓕 (fourierMultiplierSemigroup F hm t f) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ => Real.exp (-t * m ξ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    toStronglyContinuousSemigroup_fourierMultiplierSemigroup,
    StronglyContinuousSemigroup.similar_apply_apply, fourierInvEquiv_apply,
    fourierInvEquiv_symm_apply, FourierTransform.fourier_fourierInv_eq,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  simpa only [multiplicationSemigroup, neg_mul] using
    ContractionSemigroup.ofMeasureLpMultiplication_apply_apply_ae (p := 2) hm
      ENNReal.ofNat_ne_top t (𝓕 f : Lp F 2 (volume : Measure E))

/-! ### The generator -/

/-- The domain of the generator consists of all `f ∈ L²` whose Fourier transform, multiplied by the
symbol `m`, is again square integrable. -/
theorem mem_domain_fourierMultiplierSemigroup_iff (hm : AEMeasurable m volume)
    {f : Lp F 2 (volume : Measure E)} :
    f ∈ (fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup.domain ↔
      MemLp (fun ξ => (m ξ : ℝ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  rw [toStronglyContinuousSemigroup_fourierMultiplierSemigroup,
    StronglyContinuousSemigroup.mem_similar_domain_iff, fourierInvEquiv_symm_apply,
    multiplicationSemigroup, ContractionSemigroup.ofMeasureLpMultiplication_mem_domain_iff]

/-- The generator multiplies the Fourier transform by `-m`. -/
theorem coeFn_fourier_generator_fourierMultiplierSemigroup (hm : AEMeasurable m volume)
    (f : (fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup.generator.domain) :
    ⇑(𝓕 ((fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup.generator f) :
        Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ => -((m ξ : ℝ) • (𝓕 (f : Lp F 2 (volume : Measure E)) :
        Lp F 2 (volume : Measure E)) ξ) := by
  obtain ⟨f, hf⟩ := f
  have hf' : f ∈ ((multiplicationSemigroup hm).toStronglyContinuousSemigroup.similar
      fourierInvEquiv).domain := by
    rwa [StronglyContinuousSemigroup.generator_domain] at hf
  -- The semigroup underlying `fourierMultiplierSemigroup F hm` is the similar semigroup by
  -- construction; the domain proof inside the argument prevents rewriting with this equation.
  have hgen : (fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup.generator ⟨f, hf⟩ =
      _ := (multiplicationSemigroup hm).toStronglyContinuousSemigroup.similar_generator_apply
    (fourierInvEquiv (E := E) (F := F)) hf'
  rw [hgen, fourierInvEquiv_apply, FourierTransform.fourier_fourierInv_eq]
  simpa only [fourierInvEquiv_symm_apply] using coeFn_generator_multiplicationSemigroup hm _

/-- The graph of the generator `A`: `A f = g` if and only if the Fourier transform of `g` is `-m`
times that of `f`. -/
theorem mem_graph_generator_fourierMultiplierSemigroup_iff (hm : AEMeasurable m volume)
    {f g : Lp F 2 (volume : Measure E)} :
    (f, g) ∈ (fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup.generator.graph ↔
      ⇑(𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ => -((m ξ : ℝ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) := by
  refine ⟨fun hfg => ?_, fun hg => ?_⟩
  · obtain ⟨f', rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hfg
    exact coeFn_fourier_generator_fourierMultiplierSemigroup hm f'
  · have hf : f ∈
        (fourierMultiplierSemigroup F hm).toStronglyContinuousSemigroup.generator.domain := by
      rw [StronglyContinuousSemigroup.generator_domain, mem_domain_fourierMultiplierSemigroup_iff]
      simpa only [Pi.neg_def, neg_neg] using ((memLp_congr_ae hg).1 (Lp.memLp _)).neg
    refine (LinearPMap.mem_graph_iff _).2
      ⟨⟨f, hf⟩, rfl, (Lp.fourierTransformₗᵢ E F).injective (Lp.ext ?_)⟩
    exact (coeFn_fourier_generator_fourierMultiplierSemigroup hm ⟨f, hf⟩).trans hg.symm

end EpsilonEridani
