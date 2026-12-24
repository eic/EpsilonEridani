/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Sphere.Profile
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Directional averages on the Euclidean two-sphere

This transports PhyslibAlpha's Archimedes projection from `Space 3` to Mathlib's
`EuclideanSpace ℝ (Fin 3)` by the orthonormal coordinate isometry, using TauCeti's
`LinearIsometryEquiv.map_toSphere` to transport the sphere measure.
-/

public section

namespace EpsilonEridani

open MeasureTheory Metric Set
open scoped InnerProductSpace

/-- The normalized directional average on the unit two-sphere is the interval average
over the range of the directional coordinate. -/
theorem average_inner_toSphere_three {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf : Continuous f)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    (⨍ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f ⟪z, n.val⟫_ℝ ∂volume.toSphere) = (2 * ‖z‖)⁻¹ • ∫ s in (-‖z‖)..‖z‖, f s := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] Space 3 := Space.basis.repr.symm
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Sphere3.Sph :=
    Subtype.map e (fun x hx => by simpa using hx)
  have hg : Measurable g := e.continuous.measurable.subtype_map _
  have hmap : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).map g =
      Sphere3.sphereMeasure := by
    rw [e.map_toSphere volume, e.measurePreserving.map_eq]
  have hmass := congrArg (fun μ : Measure Sphere3.Sph => μ univ) hmap
  rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ] at hmass
  have hez : e z ≠ 0 := by simpa using hz
  simp only [average_eq, Measure.real, hmass]
  have hi :
      (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ⟪e z, e n.val⟫_ℝ ∂volume.toSphere) =
        ∫ n : Sphere3.Sph, f ⟪e z, n.val⟫_ℝ ∂Sphere3.sphereMeasure := by
    rw [← hmap]
    exact (integral_map hg.aemeasurable (f := fun n : Sphere3.Sph => f ⟪e z, n.val⟫_ℝ)
      (by fun_prop)).symm
  simp_rw [← e.inner_map_map z]
  rw [hi, Sphere3.sphereIntegral_dir hf hez, e.norm_map, Sphere3.sphereMeasure_univ,
    ENNReal.toReal_ofReal (by positivity), smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero, norm_ne_zero_iff.mpr hz]
  ring

end EpsilonEridani
