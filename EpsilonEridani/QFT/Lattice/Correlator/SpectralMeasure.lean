/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Probability.Moments.LaplaceDeterminacy
public import EpsilonEridani.QFT.Lattice.Correlator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# The spectral measure of a Euclidean two-point correlator

The two-point correlator `C₂(t) = ∑ₙ |Z n|² e^{-E n t}` of `SpectralData` is a sum over states.
Grouping the states by energy, it is the Laplace transform of the positive *spectral measure*

`ρ = ∑ₙ |Z n|² δ_{E n}`

on the energy axis, which puts the weight `∑_{E n = E} |Z n|²` at each energy `E`. This file
defines `ρ` (`SpectralData.spectralMeasure`) and proves the two statements that make it the
natural object behind the correlator:

* the correlator *is* its Laplace transform, `C₂(t) = ∫ e^{-E t} dρ(E)` at every real `t`
  (`SpectralData.twoPoint_eq_integral`), and the spectral sum converges at `t` exactly when the
  kernel `e^{-E t}` is `ρ`-integrable (`SpectralData.integrable_exp_spectralMeasure_iff`);
* the spectral measure is determined by the correlator on any half-line `t > t₀`: two spectral
  decompositions, possibly over different index types, whose two-point correlators converge and
  agree at all times `t > t₀` have the same spectral measure
  (`SpectralData.spectralMeasure_eq_of_eqOn_Ioi`). A correlator known only at large Euclidean
  times therefore still fixes the energies of all states with a nonzero overlap, and the summed
  squared overlap at each of these energies.

For nonnegative energies, the case of a spectrum measured from the vacuum, the spectral measure
pushed forward to `ℝ≥0` represents `C₂` in the sense of `TauCeti.RepresentsLaplaceOnIoi`
(`SpectralData.representsLaplaceOnIoi_twoPoint`). The measure need not be finite; it is finite
exactly when the squared overlaps are summable (`SpectralData.isFiniteMeasure_spectralMeasure_iff`).
Only the convergence of the spectral sum at positive times is assumed, matching the conventions of
`EpsilonEridani.QFT.Lattice.Correlator.Basic`. Through this representation the easy direction of
Bernstein's theorem makes the correlator completely monotone on `(0, ∞)`
(`SpectralData.isCompletelyMonotoneOnIoi_twoPoint`). Positivity of the spectral weights is part of
the data here, not derived from a reflection-positive construction.

The uniqueness statement needs no lower bound on the energies: it is the uniqueness of the
bilateral Laplace transform of a measure on `ℝ` on a half-line
(`EpsilonEridani.Measure.ext_of_integral_exp_eqOn_Ioi`), which rests on the determinacy of a finite
measure by its moment-generating function near `0` (`TauCeti.Measure.ext_of_mgf`).

## References

* C. Gattringer and C. B. Lang, *Quantum Chromodynamics on the Lattice*, Lecture Notes in
  Physics 788, Springer (2010), Chapter 6.
* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter IV.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Lattice
namespace Correlator
namespace SpectralData

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {ι κ F : Type*} [NormedAddCommGroup F] (S : SpectralData ι)

/-- The spectral measure `ρ = ∑ₙ |Z n|² δ_{E n}` of the spectral data on the energy axis: the
weight it gives a set of energies is the summed squared overlap of the states whose energy lies in
it. -/
noncomputable def spectralMeasure : Measure ℝ :=
  Measure.sum fun n => ((‖S.overlap n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (S.energy n)

/-- The spectral measure as a sum of weighted Dirac masses. -/
theorem spectralMeasure_def :
    S.spectralMeasure =
      Measure.sum fun n => ((‖S.overlap n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (S.energy n) :=
  (rfl)

/-- The spectral measure of a measurable set of energies is the summed squared overlap of the
states with energy in it. -/
theorem spectralMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    S.spectralMeasure s =
      ∑' n, ((‖S.overlap n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (S.energy n) := by
  simp [spectralMeasure_def, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs]

/-- The lower integral against the spectral measure is the weighted sum over states. -/
@[simp]
theorem lintegral_spectralMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ E, f E ∂S.spectralMeasure =
      ∑' n, ((‖S.overlap n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * f (S.energy n) := by
  simp [spectralMeasure_def, lintegral_sum_measure, lintegral_dirac]

/-- A measurable property holds almost everywhere for the spectral measure exactly when it holds
at the energy of every state with a nonzero overlap. -/
theorem ae_spectralMeasure_iff {p : ℝ → Prop} (hp : MeasurableSet {E | p E}) :
    (∀ᵐ E ∂S.spectralMeasure, p E) ↔ ∀ n, S.overlap n ≠ 0 → p (S.energy n) := by
  rw [ae_iff, ← compl_ofPred, S.spectralMeasure_apply hp.compl, tsum_eq_zero_iff]
  refine forall_congr' fun n => ?_
  by_cases h : p (S.energy n) <;> simp [h]

/-- A function is integrable for the spectral measure exactly when the sum over states of the
squared overlaps times its norm at the energies converges. Unlike `integrable_sum_dirac_iff`, this
needs no countability of the index type of the states. -/
theorem integrable_spectralMeasure_iff {f : ℝ → F}
    (hf : AEStronglyMeasurable f S.spectralMeasure) :
    Integrable f S.spectralMeasure ↔ Summable fun n => ‖S.overlap n‖ ^ 2 * ‖f (S.energy n)‖ := by
  have h : HasFiniteIntegral f S.spectralMeasure ↔
      Summable fun n => ‖S.overlap n‖ ^ 2 * ‖f (S.energy n)‖ := by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_spectralMeasure, lt_top_iff_ne_top]
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.tsum_coe_ne_top_iff_summable,
      ← NNReal.summable_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
  exact ⟨fun hi => h.1 hi.hasFiniteIntegral, fun hs => ⟨hf, h.2 hs⟩⟩

/-- The spectral measure is finite exactly when the squared overlaps are summable, its total mass
being `∑ₙ |Z n|²`. -/
theorem isFiniteMeasure_spectralMeasure_iff :
    IsFiniteMeasure S.spectralMeasure ↔ Summable fun n => ‖S.overlap n‖ ^ 2 := by
  rw [← integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ)),
    S.integrable_spectralMeasure_iff aestronglyMeasurable_const]
  simp

/-- The integral of a function against the spectral measure is the weighted sum over states of
its values at the energies. Both sides are `0` when the sum does not converge absolutely; the
codomain is finite-dimensional so that a convergent sum converges absolutely. -/
theorem integral_spectralMeasure [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : ℝ → F}
    (hf : AEStronglyMeasurable f S.spectralMeasure) :
    ∫ E, f E ∂S.spectralMeasure = ∑' n, ‖S.overlap n‖ ^ 2 • f (S.energy n) := by
  by_cases hi : Integrable f S.spectralMeasure
  · rw [spectralMeasure_def] at hi ⊢
    rw [integral_sum_measure hi]
    simp [integral_smul_measure]
  · rw [integral_undef hi, tsum_eq_zero_of_not_summable]
    rw [S.integrable_spectralMeasure_iff hf] at hi
    exact fun h => hi (by simpa only [norm_smul, norm_pow, norm_norm] using h.norm)

/-- The spectral sum of the two-point correlator converges at time `t` exactly when the Laplace
kernel `e^{-E t}` is integrable for the spectral measure. -/
theorem integrable_exp_spectralMeasure_iff (t : ℝ) :
    Integrable (fun E => Real.exp (-(E * t))) S.spectralMeasure ↔
      Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * t)) := by
  rw [S.integrable_spectralMeasure_iff (by fun_prop)]
  simp

/-- **The two-point correlator is the Laplace transform of the spectral measure**,
`C₂(t) = ∫ e^{-E t} dρ(E)`, at every real time `t` (both sides being `0` where the spectral sum
diverges). -/
theorem twoPoint_eq_integral (t : ℝ) :
    S.twoPoint t = ∫ E, Real.exp (-(E * t)) ∂S.spectralMeasure := by
  rw [S.integral_spectralMeasure (f := fun E => Real.exp (-(E * t))) (by fun_prop), twoPoint_def]
  simp_rw [smul_eq_mul]

/-- For nonnegative energies, the spectral measure is concentrated on `[0, ∞)`. -/
theorem ae_nonneg_spectralMeasure (hE : ∀ n, 0 ≤ S.energy n) :
    ∀ᵐ E ∂S.spectralMeasure, 0 ≤ E :=
  (S.ae_spectralMeasure_iff measurableSet_Ici).2 fun n _ => hE n

/-- For nonnegative energies, the two-point correlator is, at every real time, the Laplace
transform `TauCeti.laplaceTransform` of the spectral measure pushed forward to `ℝ≥0`. -/
theorem laplaceTransform_map_toNNReal_spectralMeasure (hE : ∀ n, 0 ≤ S.energy n) (t : ℝ) :
    laplaceTransform (S.spectralMeasure.map Real.toNNReal) t = S.twoPoint t := by
  rw [laplaceTransform_apply, integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    S.integral_spectralMeasure (by fun_prop), twoPoint_def]
  simp_rw [smul_eq_mul, Real.coe_toNNReal _ (hE _), mul_comm t]

/-- For nonnegative energies and a spectral sum converging at every positive time, the spectral
measure pushed forward to `ℝ≥0` represents the two-point correlator by its Laplace transform on
`(0, ∞)`. -/
theorem representsLaplaceOnIoi_twoPoint (hE : ∀ n, 0 ≤ S.energy n)
    (hS : ∀ t, 0 < t → Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * t))) :
    RepresentsLaplaceOnIoi (S.spectralMeasure.map Real.toNNReal) S.twoPoint := by
  refine representsLaplaceOnIoi_iff.2
    ⟨fun t ht => ?_, fun t _ => (S.laplaceTransform_map_toNNReal_spectralMeasure hE t).symm⟩
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable,
    S.integrable_spectralMeasure_iff (by fun_prop)]
  simpa [Real.coe_toNNReal _ (hE _), mul_comm t] using hS t ht

/-- For nonnegative energies and a spectral sum converging at every positive time, the two-point
correlator is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_twoPoint (hE : ∀ n, 0 ≤ S.energy n)
    (hS : ∀ t, 0 < t → Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * t))) :
    IsCompletelyMonotoneOnIoi S.twoPoint :=
  (S.representsLaplaceOnIoi_twoPoint hE hS).isCompletelyMonotoneOnIoi

/-- **The spectral measure is determined by the correlator on any half-line.** Two spectral
decompositions, possibly over different index types, whose two-point correlators converge and
agree at every time `t > t₀` have the same spectral measure. No lower bound on the energies is
needed. -/
theorem spectralMeasure_eq_of_eqOn_Ioi {S' : SpectralData κ} {t₀ : ℝ}
    (hS : ∀ t, t₀ < t → Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * t)))
    (hS' : ∀ t, t₀ < t → Summable fun n => ‖S'.overlap n‖ ^ 2 * Real.exp (-(S'.energy n * t)))
    (h : EqOn S.twoPoint S'.twoPoint (Ioi t₀)) :
    S.spectralMeasure = S'.spectralMeasure :=
  Measure.ext_of_integral_exp_eqOn_Ioi
    (fun t ht => (S.integrable_exp_spectralMeasure_iff t).2 (hS t ht))
    (fun t ht => (S'.integrable_exp_spectralMeasure_iff t).2 (hS' t ht))
    fun t ht => by
      simp only [← twoPoint_eq_integral]
      exact h ht

end SpectralData
end Correlator
end Lattice
end QFT
end EpsilonEridani
