/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Lattice.Correlator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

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
  decompositions with energies bounded below, possibly over different index types, whose
  two-point correlators converge and agree at all times `t > t₀` have the same spectral measure
  (`SpectralData.spectralMeasure_eq_of_eqOn_Ioi`). A correlator known only at large Euclidean
  times therefore still fixes the energies of all states with a nonzero overlap, and the summed
  squared overlap at each of these energies.

For nonnegative energies, the case of a spectrum measured from the vacuum, the spectral measure
pushed forward to `ℝ≥0` represents `C₂` in the sense of `TauCeti.RepresentsLaplaceOnIoi`
(`SpectralData.representsLaplaceOnIoi_twoPoint`). The measure need not be finite: only the
convergence of the spectral sum at positive times is assumed, matching the conventions of
`EpsilonEridani.QFT.Lattice.Correlator.Basic`. Through this representation the uniqueness
statement reduces to the uniqueness of Laplace-representing measures,
`TauCeti.RepresentsLaplaceOnIoi.unique`, and the easy direction of Bernstein's theorem makes the
correlator completely monotone on `(0, ∞)` (`SpectralData.isCompletelyMonotoneOnIoi_twoPoint`).
Positivity of the spectral weights is part of the data here, not derived from a
reflection-positive construction.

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

variable {ι κ : Type*} (S : SpectralData ι)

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
theorem integrable_spectralMeasure_iff {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f S.spectralMeasure) :
    Integrable f S.spectralMeasure ↔ Summable fun n => ‖S.overlap n‖ ^ 2 * ‖f (S.energy n)‖ := by
  rw [Integrable, and_iff_right hf, HasFiniteIntegral, lintegral_spectralMeasure,
    lt_top_iff_ne_top]
  simp_rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.tsum_coe_ne_top_iff_summable,
    ← NNReal.summable_coe]
  simp

/-- The integral of a function against the spectral measure is the weighted sum over states of
its values at the energies. Both sides are `0` when the sum does not converge absolutely. -/
theorem integral_spectralMeasure {f : ℝ → ℝ} (hf : AEStronglyMeasurable f S.spectralMeasure) :
    ∫ E, f E ∂S.spectralMeasure = ∑' n, ‖S.overlap n‖ ^ 2 * f (S.energy n) := by
  by_cases hi : Integrable f S.spectralMeasure
  · rw [spectralMeasure_def] at hi ⊢
    rw [integral_sum_measure hi]
    simp [integral_smul_measure]
  · rw [integral_undef hi, tsum_eq_zero_of_not_summable]
    rw [S.integrable_spectralMeasure_iff hf] at hi
    exact fun h => hi (by simpa using h.norm)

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
  rw [S.integral_spectralMeasure (by fun_prop), twoPoint_def]

/-- For nonnegative energies, the spectral measure is concentrated on `[0, ∞)`. -/
theorem ae_nonneg_spectralMeasure (hE : ∀ n, 0 ≤ S.energy n) :
    ∀ᵐ E ∂S.spectralMeasure, 0 ≤ E :=
  (S.ae_spectralMeasure_iff measurableSet_Ici).2 fun n _ => hE n

/-- For nonnegative energies, the spectral measure is recovered from its pushforward to `ℝ≥0`. -/
theorem map_coe_map_toNNReal_spectralMeasure (hE : ∀ n, 0 ≤ S.energy n) :
    (S.spectralMeasure.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = S.spectralMeasure := by
  rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  conv_rhs => rw [← Measure.map_id (μ := S.spectralMeasure)]
  refine Measure.map_congr ?_
  filter_upwards [S.ae_nonneg_spectralMeasure hE] with E hE using Real.coe_toNNReal E hE

/-- For nonnegative energies, the two-point correlator is, at every real time, the Laplace
transform `TauCeti.laplaceTransform` of the spectral measure pushed forward to `ℝ≥0`. -/
theorem laplaceTransform_map_toNNReal_spectralMeasure (hE : ∀ n, 0 ≤ S.energy n) (t : ℝ) :
    laplaceTransform (S.spectralMeasure.map Real.toNNReal) t = S.twoPoint t := by
  rw [laplaceTransform_apply, integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    S.integral_spectralMeasure (by fun_prop), twoPoint_def]
  simp_rw [Real.coe_toNNReal _ (hE _), mul_comm t]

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

/-- The spectral data with energies measured from `E₀` and the interpolating operator evolved by
half the Euclidean time `s`, that is with energies `E n - E₀` and overlaps `Z n e^{-E n s / 2}`:
its two-point correlator is `t ↦ e^{E₀ t} C₂(t + s)` (`twoPoint_shift`). -/
private noncomputable def shift (E₀ s : ℝ) : SpectralData ι where
  energy n := S.energy n - E₀
  overlap n := S.overlap n * (Real.exp (-(S.energy n * s / 2)) : ℂ)

private theorem energy_shift (E₀ s : ℝ) (n : ι) : (S.shift E₀ s).energy n = S.energy n - E₀ :=
  (rfl)

private theorem sq_norm_overlap_shift (E₀ s : ℝ) (n : ι) :
    ‖(S.shift E₀ s).overlap n‖ ^ 2 = ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * s)) := by
  simp only [shift, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow,
    ← Real.exp_nat_mul]
  ring_nf

private theorem summand_shift (E₀ s t : ℝ) (n : ι) :
    ‖(S.shift E₀ s).overlap n‖ ^ 2 * Real.exp (-((S.shift E₀ s).energy n * t)) =
      Real.exp (E₀ * t) * (‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * (t + s)))) := by
  rw [sq_norm_overlap_shift, energy_shift, mul_assoc, ← Real.exp_add, mul_left_comm,
    ← Real.exp_add]
  ring_nf

private theorem twoPoint_shift (E₀ s t : ℝ) :
    (S.shift E₀ s).twoPoint t = Real.exp (E₀ * t) * S.twoPoint (t + s) := by
  simp only [twoPoint_def, summand_shift, tsum_mul_left]

/-- The spectral measure is recovered from that of the shifted data by translating the energies
back by `E₀` and dividing out the weight `e^{-E s}`. -/
private theorem spectralMeasure_apply_eq_lintegral_shift (E₀ s : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    S.spectralMeasure A =
      ∫⁻ E, ((· + E₀) ⁻¹' A).indicator (fun E => ENNReal.ofReal (Real.exp ((E + E₀) * s))) E
        ∂(S.shift E₀ s).spectralMeasure := by
  rw [S.spectralMeasure_apply hA, lintegral_spectralMeasure]
  refine tsum_congr fun n => ?_
  have hw : ∀ z : ℂ, ((‖z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ENNReal.ofReal_coe_nnreal]
    simp
  by_cases hn : S.energy n ∈ A
  · have hn' : (S.shift E₀ s).energy n ∈ (· + E₀) ⁻¹' A := by simpa [energy_shift] using hn
    rw [indicator_of_mem hn, indicator_of_mem hn', hw, hw, sq_norm_overlap_shift, energy_shift,
      sub_add_cancel, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp
  · have hn' : (S.shift E₀ s).energy n ∉ (· + E₀) ⁻¹' A := by simpa [energy_shift] using hn
    simp [indicator_of_notMem hn, indicator_of_notMem hn']

/-- **The spectral measure is determined by the correlator on any half-line.** Two spectral
decompositions with energies bounded below by a common `E₀`, possibly over different index types,
whose two-point correlators converge and agree at every time `t > t₀` have the same spectral
measure. -/
theorem spectralMeasure_eq_of_eqOn_Ioi {S' : SpectralData κ} {E₀ t₀ : ℝ}
    (hE : ∀ n, E₀ ≤ S.energy n) (hE' : ∀ n, E₀ ≤ S'.energy n)
    (hS : ∀ t, t₀ < t → Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * t)))
    (hS' : ∀ t, t₀ < t → Summable fun n => ‖S'.overlap n‖ ^ 2 * Real.exp (-(S'.energy n * t)))
    (h : EqOn S.twoPoint S'.twoPoint (Ioi t₀)) :
    S.spectralMeasure = S'.spectralMeasure := by
  -- Measure energies from `E₀` and shift time by `s = max t₀ 0 ≥ 0`: the shifted data have
  -- nonnegative energies, and agreement on `(t₀, ∞)` becomes agreement of the shifted correlators
  -- on `(0, ∞)`, where Laplace-representing measures are unique.
  set s := max t₀ 0
  have hlt : ∀ {t : ℝ}, 0 < t → t₀ < t + s := fun ht => by
    have := le_max_left t₀ 0
    linarith
  have hT : ∀ n, 0 ≤ (S.shift E₀ s).energy n := fun n => by simpa [energy_shift] using hE n
  have hT' : ∀ n, 0 ≤ (S'.shift E₀ s).energy n := fun n => by simpa [energy_shift] using hE' n
  have hmap := ((S.shift E₀ s).representsLaplaceOnIoi_twoPoint hT
      fun t ht => by simpa only [summand_shift] using (hS (t + s) (hlt ht)).mul_left _).unique
    (((S'.shift E₀ s).representsLaplaceOnIoi_twoPoint hT'
      fun t ht => by simpa only [summand_shift] using (hS' (t + s) (hlt ht)).mul_left _).congr
        fun t ht => by
      rw [twoPoint_shift, twoPoint_shift, h (hlt ht)])
  have hshift : (S.shift E₀ s).spectralMeasure = (S'.shift E₀ s).spectralMeasure := by
    rw [← (S.shift E₀ s).map_coe_map_toNNReal_spectralMeasure hT,
      ← (S'.shift E₀ s).map_coe_map_toNNReal_spectralMeasure hT', hmap]
  ext A hA
  rw [S.spectralMeasure_apply_eq_lintegral_shift E₀ s hA,
    S'.spectralMeasure_apply_eq_lintegral_shift E₀ s hA, hshift]

end SpectralData
end Correlator
end Lattice
end QFT
end EpsilonEridani
