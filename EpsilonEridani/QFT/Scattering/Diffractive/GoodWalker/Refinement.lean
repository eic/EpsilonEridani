/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2

/-!
# Refining the target configurations cannot decrease incoherent diffraction

The Good–Walker cross sections of `EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker.Basic`
depend on how finely the target configurations are resolved. A nucleus may be described by the
positions of its nucleons alone, or by those positions together with the internal state of each
nucleon (say, the positions of its sub-nucleonic hot spots). The two descriptions are related by a
measurable map `π : Ω → Ω'` from the fine configuration space to the coarse one, the coarse
configuration measure is the image `μ.map π` of the fine one, and the coarse amplitude `A'` is the
fine amplitude `A` averaged over the fine configurations that look the same at the coarse level:
`A' ∘ π` is the conditional expectation `μ[A | mΩ'.comap π]`.

Coarse-graining in this way leaves the coherent cross section unchanged
(`coherentCrossSection_map_of_ae_eq_condExp`), and lowers the incoherent cross section by exactly
the mean squared deviation of the fine amplitude from its coarse average
(`incoherentCrossSection_map_add_integral_norm_sub_sq`):

`σ_incoh(μ.map π, A') + ∫ ‖A - A' ∘ π‖² dμ = σ_incoh(μ, A)`.

Hence the incoherent cross section cannot decrease when the description of the target is refined
(`incoherentCrossSection_map_le`): fluctuations that the coarse description averages away only add
incoherent diffraction. This is the law of total variance for the amplitude, from the Pythagorean
identity for the conditional expectation,
`TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp`.

The statements are first proved for a sub-σ-algebra `m` of the configuration σ-algebra, which
encodes a coarse description without naming a coarse space, with the coarse amplitude
`μ[A | m]`. There the two incoherent cross sections agree exactly when the fine amplitude is
already almost everywhere `m`-measurable (`incoherentCrossSection_condExp_eq_iff`), and refining
`m₁ ≤ m₂` gives `σ_incoh(μ[A | m₁]) ≤ σ_incoh(μ[A | m₂])`
(`incoherentCrossSection_condExp_mono`). For a probability measure and `m = ⊥`, the coarse
amplitude is the constant `∫ A dμ`, which produces no incoherent diffraction, and the
decomposition reduces to the Good–Walker identity.

## Main results

* `coherentCrossSection_condExp`, `coherentCrossSection_map_of_ae_eq_condExp`: coarse-graining
  preserves the coherent cross section.
* `incoherentCrossSection_condExp_add_integral_norm_sub_condExp_sq`,
  `incoherentCrossSection_map_add_integral_norm_sub_sq`: the incoherent cross section lost under
  coarse-graining is the mean squared deviation of the fine amplitude from its coarse average.
* `incoherentCrossSection_condExp_le`, `incoherentCrossSection_condExp_mono`,
  `incoherentCrossSection_map_le`: refinement does not decrease incoherent diffraction.
* `incoherentCrossSection_condExp_eq_iff`, `incoherentCrossSection_map_eq_iff`: it stays the same
  exactly when the fine amplitude does not resolve the finer configurations.

## References

* M. L. Good and W. D. Walker, *Diffraction dissociation of beam particles*, Phys. Rev. **120**
  (1960) 1857.
* H. I. Miettinen and J. Pumplin, *Diffraction scattering and the parton structure of hadrons*,
  Phys. Rev. D **18** (1978) 1696.
* H. Mäntysaari and B. Schenke, *Evidence of strong proton shape fluctuations from incoherent
  diffraction*, Phys. Rev. Lett. **117** (2016) 052301.
-/

public section

open MeasureTheory

namespace EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [IsFiniteMeasure μ] {A : Ω → E}

section SubSigmaAlgebra

/-- **Coarse-graining preserves coherent diffraction.** Replacing the amplitude by its
conditional expectation on a coarser σ-algebra `m` leaves the coherent cross section unchanged. -/
@[simp]
theorem coherentCrossSection_condExp [NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ mΩ)
    (A : Ω → E) : coherentCrossSection μ (μ[A | m]) = coherentCrossSection μ A := by
  rw [coherentCrossSection_def, coherentCrossSection_def, integral_condExp hm]

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The incoherent cross section lost under coarse-graining.** For a square-integrable
amplitude `A` and a coarser σ-algebra `m`, the incoherent cross section of the coarse amplitude
`μ[A | m]` falls short of that of `A` by the mean squared deviation `∫ ‖A - μ[A | m]‖² dμ`. -/
theorem incoherentCrossSection_condExp_add_integral_norm_sub_condExp_sq (hm : m ≤ mΩ)
    (hA : MemLp A 2 μ) :
    incoherentCrossSection μ (μ[A | m]) + ∫ ω, ‖A ω - μ[A | m] ω‖ ^ 2 ∂μ =
      incoherentCrossSection μ A := by
  have h := TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp hm
    (f := fun _ ↦ (0 : E)) aestronglyMeasurable_const MemLp.zero' hA
  simp only [zero_sub, norm_neg] at h
  simp_rw [norm_sub_rev (μ[A | m] _)] at h
  rw [incoherentCrossSection_def, incoherentCrossSection_def, coherentCrossSection_condExp hm,
    totalDiffractiveCrossSection_def, totalDiffractiveCrossSection_def, h]
  ring

/-- **Refinement does not decrease incoherent diffraction.** For a square-integrable amplitude
`A` and a coarser σ-algebra `m`, the coarse amplitude `μ[A | m]` has at most the incoherent cross
section of `A`. -/
theorem incoherentCrossSection_condExp_le (hm : m ≤ mΩ) (hA : MemLp A 2 μ) :
    incoherentCrossSection μ (μ[A | m]) ≤ incoherentCrossSection μ A := by
  rw [← incoherentCrossSection_condExp_add_integral_norm_sub_condExp_sq hm hA]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity)

/-- A square-integrable amplitude `A` has the same incoherent cross section as its coarse
average `μ[A | m]` if and only if it is already almost everywhere `m`-measurable, that is, it does
not resolve the configurations that `m` identifies. -/
theorem incoherentCrossSection_condExp_eq_iff (hm : m ≤ mΩ) (hA : MemLp A 2 μ) :
    incoherentCrossSection μ (μ[A | m]) = incoherentCrossSection μ A ↔
      AEStronglyMeasurable[m] A μ := by
  have hsub : MemLp (fun ω ↦ A ω - μ[A | m] ω) 2 μ := hA.sub (hA.condExp one_le_two)
  have hint : Integrable (fun ω ↦ ‖A ω - μ[A | m] ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  rw [← incoherentCrossSection_condExp_add_integral_norm_sub_condExp_sq hm hA, left_eq_add,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
  constructor
  · intro h
    refine ⟨μ[A | m], stronglyMeasurable_condExp, ?_⟩
    filter_upwards [h] with ω hω
    simpa [sub_eq_zero] using hω
  · intro h
    filter_upwards [condExp_of_aestronglyMeasurable' hm h (hA.integrable one_le_two)] with ω hω
    simp [hω]

/-- **Monotonicity under refinement.** For a square-integrable amplitude `A` and σ-algebras
`m₁ ≤ m₂` describing the target ever more finely, the coarse amplitudes satisfy
`σ_incoh(μ[A | m₁]) ≤ σ_incoh(μ[A | m₂])`. -/
theorem incoherentCrossSection_condExp_mono (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) (hA : MemLp A 2 μ) :
    incoherentCrossSection μ (μ[A | m₁]) ≤ incoherentCrossSection μ (μ[A | m₂]) := by
  rw [← incoherentCrossSection_congr_ae (condExp_condExp_of_le hm₁₂ hm₂)]
  exact incoherentCrossSection_condExp_le (hm₁₂.trans hm₂) (hA.condExp one_le_two)

end SubSigmaAlgebra

section Pushforward

/-! ### A coarse configuration space -/

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {π : Ω → Ω'} {A' : Ω' → E}

/-- **Coarse-graining preserves coherent diffraction.** Let `π : Ω → Ω'` map fine target
configurations to coarse ones, and let the coarse amplitude `A'` be the fibre average of the fine
amplitude `A`, i.e. `A' ∘ π = μ[A | mΩ'.comap π]` almost everywhere. Then the coherent cross
section off the coarse target `μ.map π` is that off the fine target. -/
theorem coherentCrossSection_map_of_ae_eq_condExp [NormedSpace ℝ E] [CompleteSpace E]
    (hπ : Measurable π)
    (hA' : AEStronglyMeasurable A' (μ.map π))
    (hA'A : (fun ω ↦ A' (π ω)) =ᵐ[μ] μ[A | mΩ'.comap π]) :
    coherentCrossSection (μ.map π) A' = coherentCrossSection μ A := by
  rw [coherentCrossSection_map hπ.aemeasurable hA', coherentCrossSection_congr_ae hA'A,
    coherentCrossSection_condExp hπ.comap_le]

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The incoherent cross section lost under coarse-graining.** Let `π : Ω → Ω'` map fine target
configurations to coarse ones, and let the coarse amplitude `A'` be the fibre average of the
square-integrable fine amplitude `A`, i.e. `A' ∘ π = μ[A | mΩ'.comap π]` almost everywhere. Then
the incoherent cross section off the coarse target `μ.map π` falls short of that off the fine
target by the mean squared deviation `∫ ‖A - A' ∘ π‖² dμ`. -/
theorem incoherentCrossSection_map_add_integral_norm_sub_sq (hπ : Measurable π)
    (hA' : AEStronglyMeasurable A' (μ.map π))
    (hA'A : (fun ω ↦ A' (π ω)) =ᵐ[μ] μ[A | mΩ'.comap π]) (hA : MemLp A 2 μ) :
    incoherentCrossSection (μ.map π) A' + ∫ ω, ‖A ω - A' (π ω)‖ ^ 2 ∂μ =
      incoherentCrossSection μ A := by
  have hdev : ∫ ω, ‖A ω - A' (π ω)‖ ^ 2 ∂μ = ∫ ω, ‖A ω - μ[A | mΩ'.comap π] ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hA'A.mono fun ω hω ↦ by simp only [hω])
  rw [incoherentCrossSection_map hπ.aemeasurable hA', incoherentCrossSection_congr_ae hA'A, hdev]
  exact incoherentCrossSection_condExp_add_integral_norm_sub_condExp_sq hπ.comap_le hA

/-- **Refinement does not decrease incoherent diffraction.** Let `π : Ω → Ω'` map fine target
configurations to coarse ones, and let the coarse amplitude `A'` be the fibre average of the
square-integrable fine amplitude `A`, i.e. `A' ∘ π = μ[A | mΩ'.comap π]` almost everywhere. Then
the incoherent cross section off the coarse target `μ.map π` is at most that off the fine
target. -/
theorem incoherentCrossSection_map_le (hπ : Measurable π)
    (hA' : AEStronglyMeasurable A' (μ.map π))
    (hA'A : (fun ω ↦ A' (π ω)) =ᵐ[μ] μ[A | mΩ'.comap π]) (hA : MemLp A 2 μ) :
    incoherentCrossSection (μ.map π) A' ≤ incoherentCrossSection μ A := by
  rw [← incoherentCrossSection_map_add_integral_norm_sub_sq hπ hA' hA'A hA]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity)

/-- Let `π : Ω → Ω'` map fine target configurations to coarse ones, and let the coarse amplitude
`A'` be the fibre average of the square-integrable fine amplitude `A`, i.e.
`A' ∘ π = μ[A | mΩ'.comap π]` almost everywhere. Then the incoherent cross section off the coarse
target `μ.map π` equals that off the fine target if and only if `A = A' ∘ π` almost everywhere,
that is, the fine amplitude does not resolve the configurations that `π` identifies. -/
theorem incoherentCrossSection_map_eq_iff (hπ : Measurable π)
    (hA' : AEStronglyMeasurable A' (μ.map π))
    (hA'A : (fun ω ↦ A' (π ω)) =ᵐ[μ] μ[A | mΩ'.comap π]) (hA : MemLp A 2 μ) :
    incoherentCrossSection (μ.map π) A' = incoherentCrossSection μ A ↔
      A =ᵐ[μ] fun ω ↦ A' (π ω) := by
  have hsub : MemLp (fun ω ↦ A ω - A' (π ω)) 2 μ :=
    (hA.sub (hA.condExp (m := mΩ'.comap π) one_le_two)).ae_eq
      (hA'A.mono fun ω hω ↦ by simp only [Pi.sub_apply, hω])
  have hint : Integrable (fun ω ↦ ‖A ω - A' (π ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  rw [← incoherentCrossSection_map_add_integral_norm_sub_sq hπ hA' hA'A hA, left_eq_add,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
  exact Filter.eventually_congr (.of_forall fun ω ↦ by simp [sub_eq_zero])

end Pushforward

end EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker
