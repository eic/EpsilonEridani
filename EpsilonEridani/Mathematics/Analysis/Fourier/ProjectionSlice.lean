/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import PhyslibAlpha.Mathematics.Geometry.Sphere.Polar
import EpsilonEridani.Mathematics.Geometry.Sphere.PolarExtensions
import EpsilonEridani.SpaceAndTime.Space.SliceExtensions

/-!
# The projection-slice theorem

Integrating a function on `Space d.succ` along the lines parallel to a coordinate axis projects it
to a function on `Space d`. The Fourier transform of the projection is the restriction of the
Fourier transform of the function to the frequencies orthogonal to the axis
(`Space.fourier_integral_slice_symm`). It is Fubini's theorem over the coordinate slice, applied to
the function times a plane wave that does not depend on the coordinate along the axis.
-/

public section

open MeasureTheory
open scoped FourierTransform

namespace Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}

/-- **The projection-slice theorem.** The Fourier transform of the integral of `f` along the lines
parallel to the `i`-th coordinate axis is the Fourier transform of `f` at the frequencies whose
`i`-th coordinate vanishes. -/
theorem fourier_integral_slice_symm {f : Space d.succ → E} (hf : Integrable f) (i : Fin d.succ)
    (ξ : Space d) :
    𝓕 (fun b : Space d ↦ ∫ z : ℝ, f ((slice i).symm (z, b))) ξ =
      𝓕 f ((slice i).symm (0, ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_integral_slice_symm
    ((Real.fourierIntegral_convergent_iff _).2 hf) i]
  simp [inner_slice_symm, Circle.smul_def, integral_smul]

end Space
