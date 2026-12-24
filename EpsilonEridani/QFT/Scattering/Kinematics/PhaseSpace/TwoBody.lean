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

The polar change of variables uses `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`.
For the two-body phase-space formula see E. Byckling and K. Kajantie, *Particle Kinematics* (1973).
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal Lorentz.Vector

namespace EpsilonEridani.QFT.Scattering.Kinematics

namespace PhaseSpace

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev Direction := sphere (0 : Spatial) 1

private def radialEnergy (m r : ℝ) : ℝ := √(m ^ 2 + r ^ 2)

private def totalEnergy (m₁ m₂ r : ℝ) : ℝ := radialEnergy m₁ r + radialEnergy m₂ r

private theorem radialEnergy_pos (m : ℝ) {r : ℝ} (hr : 0 < r) : 0 < radialEnergy m r :=
  Real.sqrt_pos.2 (by positivity)

private theorem hasDerivAt_radialEnergy (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialEnergy m) (r / radialEnergy m r) r := by
  have h : m ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hE := radialEnergy_pos m hr
  unfold radialEnergy at hE ⊢
  convert ((hasDerivAt_pow 2 r).const_add (m ^ 2)).sqrt h using 1
  norm_num
  field_simp

private theorem radialEnergy_lt_radialEnergy (m : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    radialEnergy m r < radialEnergy m s :=
  Real.sqrt_lt_sqrt (by positivity)
    (add_lt_add_right ((sq_lt_sq₀ hr (hr.trans hrs.le)).2 hrs) _)

private theorem strictMonoOn_totalEnergy (m₁ m₂ : ℝ) :
    StrictMonoOn (totalEnergy m₁ m₂) (Ici 0) :=
  fun _ hr _ _ hrs => add_lt_add (radialEnergy_lt_radialEnergy m₁ hr hrs)
    (radialEnergy_lt_radialEnergy m₂ hr hrs)

private theorem radialEnergy_twoBodyMomentum {M m₁ m₂ : ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hM : m₁ + m₂ < M) :
    radialEnergy m₁ (twoBodyMomentum M m₁ m₂) = twoBodyEnergy M m₁ m₂ := by
  have hM' : 0 < M := by linarith
  have h₂M : m₂ < M := by linarith
  have h₂sq := (sq_lt_sq₀ h₂ hM'.le).2 h₂M
  have hdiff : m₂ ^ 2 - m₁ ^ 2 < M ^ 2 := by linarith [sq_nonneg m₁]
  have hE := twoBodyEnergy_pos hM' hdiff
  unfold radialEnergy
  rw [← Real.sqrt_sq hE.le]
  congr 1
  rw [twoBodyMomentum_def, twoBodyEnergy_def, div_pow, Real.sq_sqrt
    (kallen_sq_sq_pos h₁ h₂ hM).le, kallen_def]
  field_simp
  ring

private theorem totalEnergy_twoBodyMomentum {M m₁ m₂ : ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hM : m₁ + m₂ < M) :
    totalEnergy m₁ m₂ (twoBodyMomentum M m₁ m₂) = M := by
  have hM' : M ≠ 0 := by linarith
  unfold totalEnergy
  rw [radialEnergy_twoBodyMomentum h₁ h₂ hM, twoBodyMomentum_comm M m₁ m₂,
    radialEnergy_twoBodyMomentum h₂ h₁ (by simpa [add_comm] using hM)]
  exact twoBodyEnergy_add_twoBodyEnergy hM' m₁ m₂

private theorem totalEnergy_mem_Ioi {m₁ m₂ r : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hr : 0 < r) :
    totalEnergy m₁ m₂ r ∈ Ioi (m₁ + m₂) := by
  have h := strictMonoOn_totalEnergy m₁ m₂ (le_rfl : (0 : ℝ) ≤ 0) hr.le hr
  simpa [totalEnergy, radialEnergy, Real.sqrt_sq, h₁, h₂] using h

private theorem twoBodyMomentum_totalEnergy {m₁ m₂ r : ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hr : 0 < r) :
    twoBodyMomentum (totalEnergy m₁ m₂ r) m₁ m₂ = r := by
  have hM := totalEnergy_mem_Ioi h₁ h₂ hr
  exact (strictMonoOn_totalEnergy m₁ m₂).injOn (twoBodyMomentum_pos h₁ h₂ hM).le hr.le
    (totalEnergy_twoBodyMomentum h₁ h₂ hM)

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
  simp only [twoBodyRestMomenta_def, twoBodyMomentum_def, kallen_def]
  fun_prop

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
    have hm : Measurable (twoBodyRestMomenta M m₁ m₂) :=
      (measurable_twoBodyRestMomenta m₁ m₂).comp measurable_prodMk_left
    exact ⟨by
      rw [smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  · rw [twoBodyRestMeasure_eq_zero_of_le (le_of_not_gt hM)]
    infer_instance

/-- The integral of an observable in two-body phase space is its angular integral
at the corresponding momentum magnitude, times the phase-space coefficient. -/
theorem lintegral_twoBodyRestMeasure_eq_lintegral_toSphere {M m₁ m₂ : ℝ} (hM : m₁ + m₂ < M)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂ =
      ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
        ∫⁻ u, F (twoBodyRestMomenta M m₁ m₂ u) ∂(volume : Measure
          (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have hm : Measurable (twoBodyRestMomenta M m₁ m₂) :=
    (measurable_twoBodyRestMomenta m₁ m₂).comp measurable_prodMk_left
  rw [twoBodyRestMeasure_eq_smul_map hM, lintegral_smul_measure, lintegral_map hF hm]
  rfl

private theorem norm_smul_direction (u : Direction) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (u : Spatial)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp u.property,
    mul_one]

/-- Every angular direction gives an on-shell pair whose sum is the prescribed rest momentum. -/
theorem twoBodyRestMomenta_add {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (twoBodyRestMomenta M m₁ m₂ u).1 + (twoBodyRestMomenta M m₁ m₂ u).2 =
      Lorentz.Vector.ofTimeAndSpatial M 0 := by
  rw [twoBodyRestMomenta_def]
  simp only [onShellMomentum_def, ← Lorentz.Vector.ofTimeAndSpatial_add, add_neg_cancel,
    onShellEnergy_def, norm_neg, norm_smul_direction u (twoBodyMomentum_pos h₁ h₂ hM).le]
  exact congrArg (fun E => Lorentz.Vector.ofTimeAndSpatial E 0)
    (totalEnergy_twoBodyMomentum h₁ h₂ hM)

private theorem image_totalEnergy_Ioi {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    totalEnergy m₁ m₂ '' Ioi 0 = Ioi (m₁ + m₂) := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hr => totalEnergy_mem_Ioi h₁ h₂ hr) ?_
  exact fun M hM => ⟨twoBodyMomentum M m₁ m₂, twoBodyMomentum_pos h₁ h₂ hM,
    totalEnergy_twoBodyMomentum h₁ h₂ hM⟩

private theorem lintegral_radialWeight {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal
        (r ^ 2 / (16 * π ^ 2 * radialEnergy m₁ r * radialEnergy m₂ r)) * f r) =
      ∫⁻ M in Ioi (m₁ + m₂),
        ENNReal.ofReal (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M)) *
          f (twoBodyMomentum M m₁ m₂) := by
  rw [← image_totalEnergy_Ioi h₁ h₂, lintegral_image_eq_lintegral_abs_deriv_mul
    (f := totalEnergy m₁ m₂)
    measurableSet_Ioi (fun r hr =>
      ((hasDerivAt_radialEnergy m₁ hr).add (hasDerivAt_radialEnergy m₂ hr)).hasDerivWithinAt)
    ((strictMonoOn_totalEnergy m₁ m₂).mono Ioi_subset_Ici_self).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hE₁ := radialEnergy_pos m₁ hr
  have hE₂ := radialEnergy_pos m₂ hr
  have hE : 0 < totalEnergy m₁ m₂ r := add_pos hE₁ hE₂
  have hr' : 0 < r := hr
  have hd : 0 < r / radialEnergy m₁ r + r / radialEnergy m₂ r := by positivity
  rw [twoBodyMomentum_totalEnergy h₁ h₂ hr, ← mul_assoc, abs_of_pos hd,
    ← ENNReal.ofReal_mul hd.le]
  congr 2
  have hsum : radialEnergy m₁ r + radialEnergy m₂ r ≠ 0 := hE.ne'
  unfold totalEnergy
  field_simp [Real.pi_ne_zero, hE₁.ne', hE₂.ne', hsum]
  ring

/-- Integrating the rest-frame measures in the total energy recovers the product of the
one-body weights on the chart `(p,-p)` obtained by spatial momentum conservation. -/
theorem lintegral_twoBodyRestMeasure {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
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
        (twoBodyMomentum M m₁ m₂ / (16 * π ^ 2 * M))) := by
      simp only [twoBodyMomentum_def, kallen_def]
      fun_prop
    exact (hcoeff.comp measurable_fst).mul (hF.comp (measurable_twoBodyRestMomenta m₁ m₂))
  have hangular (M : ℝ) (hM : M ∈ Ioi (m₁ + m₂)) :
      ∫⁻ q, F q ∂twoBodyRestMeasure M m₁ m₂ = ∫⁻ u, G M u ∂(volume : Measure Spatial).toSphere := by
    have hm : Measurable (twoBodyRestMomenta M m₁ m₂) :=
      (measurable_twoBodyRestMomenta m₁ m₂).comp measurable_prodMk_left
    rw [lintegral_twoBodyRestMeasure_eq_lintegral_toSphere hM hF]
    exact (lintegral_const_mul _ (hF.comp hm)).symm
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
    norm_smul_direction u hr.le, ← radialEnergy.eq_def]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r),
    ← ENNReal.ofReal_mul (by
      have := radialEnergy_pos m₁ hr
      positivity)]
  congr 2
  field_simp [Real.pi_ne_zero, (radialEnergy_pos m₁ hr).ne', (radialEnergy_pos m₂ hr).ne']
  ring

/-- In the massless case the integrated two-body phase space is `1 / (8π)`. -/
theorem twoBodyRestMeasure_zero_zero_univ {M : ℝ} (hM : 0 < M) :
    twoBodyRestMeasure M 0 0 univ = ENNReal.ofReal (1 / (8 * π)) := by
  have hm : Measurable (twoBodyRestMomenta M 0 0) :=
    (measurable_twoBodyRestMomenta 0 0).comp measurable_prodMk_left
  rw [twoBodyRestMeasure_eq_smul_map (by simpa using hM), smul_apply, smul_eq_mul,
    Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.toSphere_apply_univ,
    EuclideanSpace.volume_ball_fin_three, twoBodyMomentum_zero_zero hM]
  simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  field_simp
  ring

end PhaseSpace
end EpsilonEridani.QFT.Scattering.Kinematics
