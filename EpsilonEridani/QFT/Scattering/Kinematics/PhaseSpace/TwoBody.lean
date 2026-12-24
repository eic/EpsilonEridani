/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.Basic
public import EpsilonEridani.QFT.Scattering.Kinematics.TwoBody
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Two-body phase space in the rest frame

For nonnegative masses and total energy `M > m₁ + m₂` the two spatial momenta are opposite
and have common norm `√(λ(M²,m₁²,m₂²)) / (2M)`. The remaining variable is a direction
on the unit sphere. The two-body measure is the pushforward of the solid-angle measure scaled by
`|p| / (16π² M)`. The energy disintegration theorem derives this coefficient from the two
one-body weights after eliminating the second spatial momentum by momentum conservation.
The factors of `2π` follow the convention in which each leg contributes `(2π)⁻³` and the
four-momentum constraint contributes `(2π)⁴`.

## Main results

* `twoBodyRestMomenta` parametrizes the pair of final momenta by direction.
* `twoBodyRestMeasure` transports the scaled solid-angle measure to the momentum pair.
* `lintegral_twoBodyRestMeasure` expresses integration against the measure as an angular integral.
* `ae_add_eq_and_onShell_twoBodyRestMeasure` gives momentum conservation and both mass-shell
  conditions almost everywhere.
* `setLIntegral_Ioi_lintegral_twoBodyRestMeasure` recovers the product of the one-body weights
  on the chart `(p,-p)` by integrating over the total rest energy.
* `twoBodyRestMeasure_apply_univ` and `twoBodyRestMeasure_zero_zero_apply_univ` give the
  total mass above threshold and its value for two massless particles.

## References

* E. Byckling and K. Kajantie, *Particle Kinematics* (1973), for the two-body phase-space formula.
* TauCeti's polar integration theorem `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`
  and square-root derivative `Real.hasDerivAt_sqrt_sq_add`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal Lorentz.Vector

namespace EpsilonEridani.QFT.Scattering.Kinematics

/-- The momentum formula is measurable in the rest energy for fixed masses. -/
@[fun_prop]
theorem measurable_twoBodyMomentum (m₁ m₂ : ℝ) : Measurable (twoBodyMomentum · m₁ m₂) := by
  simp only [twoBodyMomentum_def, kallen_def]
  fun_prop

namespace PhaseSpace

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev Direction := sphere (0 : Spatial) 1

private theorem sqrt_sq_add_sq_pos (m : ℝ) {r : ℝ} (hr : 0 < r) : 0 < √(m ^ 2 + r ^ 2) := by
  positivity

private theorem hasDerivAt_sqrt_sq_add_sq (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => √(m ^ 2 + r ^ 2)) (r / √(m ^ 2 + r ^ 2)) r := by
  simpa only [add_comm] using
    Real.hasDerivAt_sqrt_sq_add (p := m ^ 2) r (by positivity)

/-- The on-shell pair for a rest energy `M` above threshold. The first spatial momentum
points along `u` and the second points in the opposite direction. -/
def twoBodyRestMomenta (M m₁ m₂ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Lorentz.Vector 3 × Lorentz.Vector 3 :=
  let p := twoBodyMomentum M m₁ m₂ • u.val
  (onShellMomentum m₁ p, onShellMomentum m₂ (-p))

/-- The on-shell pair in terms of its common spatial momentum magnitude and direction. -/
theorem twoBodyRestMomenta_def (M m₁ m₂ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twoBodyRestMomenta M m₁ m₂ u =
      (onShellMomentum m₁ (twoBodyMomentum M m₁ m₂ • u.val),
        onShellMomentum m₂ (-(twoBodyMomentum M m₁ m₂ • u.val))) := (rfl)

/-- The pair parametrization is jointly measurable in the rest energy and direction. -/
@[fun_prop]
theorem measurable_twoBodyRestMomenta (m₁ m₂ : ℝ) :
    Measurable (fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      twoBodyRestMomenta x.1 m₁ m₂ x.2) := by
  simp only [twoBodyRestMomenta_def]
  fun_prop

/-- At fixed rest energy the pair parametrization is measurable in the direction. -/
@[fun_prop]
theorem measurable_twoBodyRestMomenta_left (M m₁ m₂ : ℝ) :
    Measurable (twoBodyRestMomenta M m₁ m₂) :=
  (measurable_twoBodyRestMomenta m₁ m₂).comp measurable_prodMk_left

/-- At rest energy `M`, scale the solid-angle measure by `|p| / (16π² M)` and transport
it to the pair of final four-momenta. The measure vanishes at and below threshold. -/
def twoBodyRestMeasure (M m₁ m₂ : ℝ) : Measure (Lorentz.Vector 3 × Lorentz.Vector 3) :=
  if m₁ + m₂ < M then
    ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) •
      (volume : Measure Spatial).toSphere.map (twoBodyRestMomenta M m₁ m₂)
  else 0

/-- The solid-angle representation of the two-body rest-frame measure above threshold. -/
theorem twoBodyRestMeasure_eq_smul_map {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M) :
    twoBodyRestMeasure M m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map (twoBodyRestMomenta M m₁ m₂) :=
  ite_eq_left hM

/-- The phase-space measure is zero at or below threshold. -/
@[simp]
theorem twoBodyRestMeasure_eq_zero_of_le {M m₁ m₂ : ℝ} (hM : M ≤ m₁ + m₂) :
    twoBodyRestMeasure M m₁ m₂ = 0 :=
  ite_eq_right (not_lt.mpr hM)

instance (M m₁ m₂ : ℝ) : IsFiniteMeasure (twoBodyRestMeasure M m₁ m₂) := by
  by_cases hM : m₁ + m₂ < M
  · rw [twoBodyRestMeasure_eq_smul_map hM]
    have := Measure.isFiniteMeasure_map ((volume : Measure Spatial).toSphere)
      (twoBodyRestMomenta M m₁ m₂)
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  · rw [twoBodyRestMeasure_eq_zero_of_le (le_of_not_gt hM)]
    infer_instance

/-- The integral of an observable in two-body phase space is its angular integral
at the corresponding momentum magnitude, times the phase-space coefficient. -/
theorem lintegral_twoBodyRestMeasure {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
        ∫⁻ u, F (twoBodyRestMomenta M m₁ m₂ u) ∂(volume : Measure
          (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [twoBodyRestMeasure_eq_smul_map hM, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hF (measurable_twoBodyRestMomenta_left M m₁ m₂)]

/-- Every angular direction gives an on-shell pair whose sum is the prescribed rest momentum. -/
theorem twoBodyRestMomenta_fst_add_snd {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (twoBodyRestMomenta M m₁ m₂ u).1 + (twoBodyRestMomenta M m₁ m₂ u).2 =
      Lorentz.Vector.ofTimeAndSpatial M 0 := by
  have hM' := (add_nonneg h₁ h₂).trans_lt hM
  rw [twoBodyRestMomenta_def]
  simp only [onShellMomentum_def, ← Lorentz.Vector.ofTimeAndSpatial_add, add_neg_cancel,
    onShellEnergy_def, norm_neg,
    TauCeti.norm_smul_of_mem_sphere (twoBodyMomentum_nonneg hM'.le m₁ m₂) u]
  exact congrArg (fun E => Lorentz.Vector.ofTimeAndSpatial E 0)
    (sqrt_add_sqrt_twoBodyMomentum_eq_of_lt h₁ h₂ hM)

/-- Almost every momentum pair in the rest-frame measure conserves momentum and lies on both
mass shells. -/
theorem ae_add_eq_and_onShell_twoBodyRestMeasure {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    ∀ᵐ q ∂twoBodyRestMeasure M m₁ m₂,
      q.1 + q.2 = Lorentz.Vector.ofTimeAndSpatial M 0 ∧
        ⟪q.1, q.1⟫ₘ = m₁ ^ 2 ∧ ⟪q.2, q.2⟫ₘ = m₂ ^ 2 := by
  by_cases hM : m₁ + m₂ < M
  · rw [twoBodyRestMeasure_eq_smul_map hM]
    have hsq : Measurable (fun p : Lorentz.Vector 3 => ⟪p, p⟫ₘ) :=
      (Lorentz.Vector.minkowskiProduct.continuous.clm_apply continuous_id).measurable
    refine Measure.ae_smul_measure ((ae_map_iff
      (measurable_twoBodyRestMomenta_left M m₁ m₂).aemeasurable ?_).2 ?_) _
    · exact (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).inter
        ((measurableSet_eq_fun (hsq.comp measurable_fst) measurable_const).inter
          (measurableSet_eq_fun (hsq.comp measurable_snd) measurable_const))
    · exact Filter.Eventually.of_forall fun u => ⟨twoBodyRestMomenta_fst_add_snd h₁ h₂ hM u,
        by simp [twoBodyRestMomenta_def]⟩
  · rw [twoBodyRestMeasure_eq_zero_of_le (le_of_not_gt hM)]
    simp

private theorem lintegral_radialWeight {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal
        (r ^ 2 / (16 * π ^ 2 * √(m₁ ^ 2 + r ^ 2) * √(m₂ ^ 2 + r ^ 2))) * f r) =
      ∫⁻ M in Ioi (m₁ + m₂),
        ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
          f (twoBodyMomentum M m₁ m₂) := by
  rw [← image_sqrt_add_sqrt_sq_Ioi h₁ h₂, lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun r => √(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2))
    measurableSet_Ioi (fun r hr =>
      ((hasDerivAt_sqrt_sq_add_sq m₁ hr).add (hasDerivAt_sqrt_sq_add_sq m₂ hr)).hasDerivWithinAt)
    ((strictMonoOn_sqrt_add_sqrt_sq m₁ m₂).mono Ioi_subset_Ici_self).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hE₁ := sqrt_sq_add_sq_pos m₁ hr
  have hE₂ := sqrt_sq_add_sq_pos m₂ hr
  have hr' : 0 < r := hr
  have hd : 0 < r / √(m₁ ^ 2 + r ^ 2) + r / √(m₂ ^ 2 + r ^ 2) := by positivity
  rw [twoBodyMomentum_sqrt_add_sqrt hr, ← mul_assoc, abs_of_pos hd,
    ← ENNReal.ofReal_mul hd.le]
  congr 2
  field_simp [Real.pi_ne_zero, hE₁.ne', hE₂.ne', (add_pos hE₁ hE₂).ne']
  ring

/-- Integrating in the total rest energy gives the weight `d³p / (2E₁) · (2π)⁻² / (2E₂)`
on the chart `(p,-p)` obtained by spatial momentum conservation. -/
theorem setLIntegral_Ioi_lintegral_twoBodyRestMeasure {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ M in Ioi (m₁ + m₂), (∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂)) =
      ∫⁻ p, ENNReal.ofReal (((2 * π) ^ 2 * (2 * onShellEnergy m₂ (-p)))⁻¹) *
        F (onShellMomentum m₁ p, onShellMomentum m₂ (-p))
          ∂(oneBodyMeasure (d := 3) m₁) := by
  let G (M : ℝ) (u : Direction) :=
    ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
      F (twoBodyRestMomenta M m₁ m₂ u)
  have hG : Measurable (fun x : ℝ × Direction => G x.1 x.2) := by
    have hcoeff : Measurable (fun M => ENNReal.ofReal
        (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M))) := by fun_prop
    exact (hcoeff.comp measurable_fst).mul (hF.comp (measurable_twoBodyRestMomenta m₁ m₂))
  have hangular (M : ℝ) (hM : M ∈ Ioi (m₁ + m₂)) :
      ∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂ = ∫⁻ u, G M u ∂(volume : Measure Spatial).toSphere := by
    rw [lintegral_twoBodyRestMeasure hM hF]
    exact (lintegral_const_mul _ (hF.comp (measurable_twoBodyRestMomenta_left M m₁ m₂))).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi hangular, ← lintegral_prod _ hG.aemeasurable,
    lintegral_prod_symm _ hG.aemeasurable, lintegral_oneBodyMeasure,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure Spatial))
      (by fun_prop)]
  refine lintegral_congr fun u => ?_
  simp only [G, twoBodyRestMomenta_def]
  rw [← lintegral_radialWeight h₁ h₂
    (fun r => F (onShellMomentum m₁ (r • u.val), onShellMomentum m₂ (-(r • u.val))))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, onShellEnergy_def, norm_neg,
    TauCeti.norm_smul_of_mem_sphere hr.le u]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r),
    ← ENNReal.ofReal_mul (by
      have := sqrt_sq_add_sq_pos m₁ hr
      positivity)]
  congr 2
  field_simp [Real.pi_ne_zero, (sqrt_sq_add_sq_pos m₁ hr).ne', (sqrt_sq_add_sq_pos m₂ hr).ne']
  ring

/-- The total two-body phase space above threshold is the angular weight times `4π`. -/
theorem twoBodyRestMeasure_apply_univ {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M) :
    twoBodyRestMeasure M m₁ m₂ univ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (4 * π * M)) := by
  rw [twoBodyRestMeasure_eq_smul_map hM, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_twoBodyRestMomenta_left M m₁ m₂) MeasurableSet.univ,
    preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3),
    ← ENNReal.ofReal_mul' (by positivity)]
  congr 1
  by_cases h : M = 0
  · simp [h]
  · field_simp
    ring

/-- In the massless case the integrated two-body phase space is `1 / (8π)`. -/
theorem twoBodyRestMeasure_zero_zero_apply_univ {M : ℝ} (hM : 0 < M) :
    twoBodyRestMeasure M 0 0 univ = ENNReal.ofReal (1 / (8 * π)) := by
  rw [twoBodyRestMeasure_apply_univ (by simpa using hM), twoBodyMomentum_zero_zero]
  congr 1
  field_simp
  norm_num

end PhaseSpace
end EpsilonEridani.QFT.Scattering.Kinematics
