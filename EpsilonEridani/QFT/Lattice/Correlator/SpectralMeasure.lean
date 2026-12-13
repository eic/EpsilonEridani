/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Lattice.Correlator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Moments.ComplexMGF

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
(`SpectralData.representsLaplaceOnIoi_twoPoint`). The measure need not be finite: only the
convergence of the spectral sum at positive times is assumed, matching the conventions of
`EpsilonEridani.QFT.Lattice.Correlator.Basic`. Through this representation the easy direction of
Bernstein's theorem makes the correlator completely monotone on `(0, ∞)`
(`SpectralData.isCompletelyMonotoneOnIoi_twoPoint`). Positivity of the spectral weights is part of
the data here, not derived from a reflection-positive construction.

The uniqueness statement needs no lower bound on the energies. Weighting the spectral measure by
`e^{-E s}` at a time `s > t₀` gives a finite measure whose moment-generating function
`u ↦ C₂(s - u)` is finite near `0`. Analytic continuation (`TauCeti.eqOn_complexMGF_of_eqOn_mgf`)
extends agreement of these functions to the imaginary axis, where finite measures are separated by
their characteristic functions (`MeasureTheory.Measure.ext_of_charFun`).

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
  rw [Integrable, and_iff_right hf, HasFiniteIntegral, lintegral_spectralMeasure,
    lt_top_iff_ne_top]
  simp_rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.tsum_coe_ne_top_iff_summable,
    ← NNReal.summable_coe]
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

/-- The spectral data with the interpolating operator evolved by half the Euclidean time `s`,
that is with overlaps `Z n e^{-E n s / 2}`: its two-point correlator is `t ↦ C₂(t + s)`
(`twoPoint_evolve`), and its spectral measure is `e^{-E s} dρ(E)`. -/
private noncomputable def evolve (s : ℝ) : SpectralData ι where
  energy := S.energy
  overlap n := S.overlap n * (Real.exp (-(S.energy n * s / 2)) : ℂ)

private theorem energy_evolve (s : ℝ) : (S.evolve s).energy = S.energy :=
  (rfl)

private theorem sq_norm_overlap_evolve (s : ℝ) (n : ι) :
    ‖(S.evolve s).overlap n‖ ^ 2 = ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * s)) := by
  simp only [evolve, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow,
    ← Real.exp_nat_mul]
  ring_nf

/-- Dividing the evolved squared overlap by its weight `e^{-E s}` recovers the original one. -/
private theorem sq_norm_overlap_evolve_mul_exp (s : ℝ) (n : ι) :
    ‖(S.evolve s).overlap n‖ ^ 2 * Real.exp (S.energy n * s) = ‖S.overlap n‖ ^ 2 := by
  rw [sq_norm_overlap_evolve, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Evolving by `s` and then by `t` is evolving by `t + s`. -/
private theorem exp_mul_exp_eq (E s t : ℝ) :
    Real.exp (-(E * s)) * Real.exp (-(E * t)) = Real.exp (-(E * (t + s))) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem summand_evolve (s t : ℝ) (n : ι) :
    ‖(S.evolve s).overlap n‖ ^ 2 * Real.exp (-((S.evolve s).energy n * t)) =
      ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * (t + s))) := by
  rw [sq_norm_overlap_evolve, energy_evolve, mul_assoc, exp_mul_exp_eq]

private theorem twoPoint_evolve (s t : ℝ) : (S.evolve s).twoPoint t = S.twoPoint (t + s) := by
  simp only [twoPoint_def, summand_evolve]

/-- If the spectral sum converges at time `s`, the evolved spectral measure is finite. -/
private theorem isFiniteMeasure_spectralMeasure_evolve {s : ℝ}
    (hs : Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * s))) :
    IsFiniteMeasure (S.evolve s).spectralMeasure := by
  have h : Integrable (fun _ => (1 : ℝ)) (S.evolve s).spectralMeasure := by
    rw [integrable_spectralMeasure_iff _ aestronglyMeasurable_const]
    simpa [sq_norm_overlap_evolve] using hs
  exact (integrable_const_iff.1 h).resolve_left one_ne_zero

/-- The exponential moment `e^{u E}` of the evolved spectral measure is integrable when the
spectral sum converges at time `s - u`. -/
private theorem mem_integrableExpSet_evolve {s u : ℝ}
    (hs : Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * (s - u)))) :
    u ∈ ProbabilityTheory.integrableExpSet id (S.evolve s).spectralMeasure := by
  have h := ((S.evolve s).integrable_exp_spectralMeasure_iff (-u)).2
    (by simpa only [summand_evolve, neg_add_eq_sub] using hs)
  simp only [mul_neg, neg_neg, mul_comm _ u] at h
  exact h

/-- The moment-generating function of the evolved spectral measure is the time-reversed
correlator, `u ↦ C₂(s - u)`. -/
private theorem mgf_spectralMeasure_evolve (s u : ℝ) :
    ProbabilityTheory.mgf id (S.evolve s).spectralMeasure u = S.twoPoint (s - u) := by
  rw [← neg_add_eq_sub, ← twoPoint_evolve, twoPoint_eq_integral, ProbabilityTheory.mgf]
  simp only [id, mul_neg, neg_neg, mul_comm u]

/-- The spectral measure is recovered from the evolved one by dividing out the weight
`e^{-E s}`. -/
private theorem spectralMeasure_apply_eq_lintegral_evolve (s : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    S.spectralMeasure A =
      ∫⁻ E, A.indicator (fun E => ENNReal.ofReal (Real.exp (E * s))) E
        ∂(S.evolve s).spectralMeasure := by
  rw [S.spectralMeasure_apply hA, lintegral_spectralMeasure]
  refine tsum_congr fun n => ?_
  have hw : ∀ z : ℂ, ((‖z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ENNReal.ofReal_coe_nnreal]
    simp
  by_cases hn : S.energy n ∈ A
  · rw [indicator_of_mem hn, indicator_of_mem (by exact hn), Pi.one_apply, mul_one, hw, hw,
      ← ENNReal.ofReal_mul (by positivity), energy_evolve, sq_norm_overlap_evolve_mul_exp]
  · simp [indicator_of_notMem hn, indicator_of_notMem (show (S.evolve s).energy n ∉ A from hn)]

/-- **The spectral measure is determined by the correlator on any half-line.** Two spectral
decompositions, possibly over different index types, whose two-point correlators converge and
agree at every time `t > t₀` have the same spectral measure. No lower bound on the energies is
needed. -/
theorem spectralMeasure_eq_of_eqOn_Ioi {S' : SpectralData κ} {t₀ : ℝ}
    (hS : ∀ t, t₀ < t → Summable fun n => ‖S.overlap n‖ ^ 2 * Real.exp (-(S.energy n * t)))
    (hS' : ∀ t, t₀ < t → Summable fun n => ‖S'.overlap n‖ ^ 2 * Real.exp (-(S'.energy n * t)))
    (h : EqOn S.twoPoint S'.twoPoint (Ioi t₀)) :
    S.spectralMeasure = S'.spectralMeasure := by
  -- Weight both spectral measures by `e^{-E s}` at the time `s = t₀ + 1`. The weighted measures
  -- are finite, and their moment-generating functions `u ↦ C₂(s - u)` are finite and agree for
  -- `u < 1`. By analytic continuation their complex moment-generating functions agree on the
  -- strip `re z < 1`, which contains the imaginary axis, so their characteristic functions agree.
  set s := t₀ + 1
  have hu : ∀ {u : ℝ}, u ∈ Iio 1 → t₀ < s - u := fun hu => by
    rw [mem_Iio] at hu
    linarith
  have := S.isFiniteMeasure_spectralMeasure_evolve (hS s (by linarith))
  have := S'.isFiniteMeasure_spectralMeasure_evolve (hS' s (by linarith))
  have hI : Iio 1 ⊆ ProbabilityTheory.integrableExpSet id (S.evolve s).spectralMeasure :=
    fun _ hu' => S.mem_integrableExpSet_evolve (hS _ (hu hu'))
  have hI' : Iio 1 ⊆ ProbabilityTheory.integrableExpSet id (S'.evolve s).spectralMeasure :=
    fun _ hu' => S'.mem_integrableExpSet_evolve (hS' _ (hu hu'))
  have hc := eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio 1) hI
    (ProbabilityTheory.analyticOnNhd_complexMGF.mono fun _ hz =>
      interior_maximal hI' isOpen_Iio hz)
    fun u hu' => by
      rw [ProbabilityTheory.complexMGF_ofReal, mgf_spectralMeasure_evolve,
        mgf_spectralMeasure_evolve, h (hu hu')]
  have hevolve : (S.evolve s).spectralMeasure = (S'.evolve s).spectralMeasure :=
    Measure.ext_of_charFun <| funext fun t => by
      rw [← ProbabilityTheory.complexMGF_id_mul_I, ← ProbabilityTheory.complexMGF_id_mul_I]
      exact hc (by simp)
  ext A hA
  rw [S.spectralMeasure_apply_eq_lintegral_evolve s hA,
    S'.spectralMeasure_apply_eq_lintegral_evolve s hA, hevolve]

end SpectralData
end Correlator
end Lattice
end QFT
end EpsilonEridani
