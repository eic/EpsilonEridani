/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Measurability of the opening angle

On a finite-dimensional momentum space with its canonical topology, the cosine of the opening angle
of two momenta is continuous in the pair wherever both spatial norms are nonzero
(`Frame.continuousAt_cosAngle`); where one of them vanishes, continuity can fail. The cosine is
nevertheless measurable in the pair of momenta (`Frame.measurable_cosAngle`), and so is the opening
angle (`Frame.measurable_angle`).
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)
  [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The cosine of the opening angle is measurable in the pair of momenta. -/
@[fun_prop]
theorem measurable_cosAngle : Measurable fun x : V × V => F.cosAngle x.1 x.2 := by
  have := TauCeti.ModuleTopology.secondCountableTopology (Module.finBasis ℝ V)
  have hg := g.continuous_orthogonalProjectionCompl_pairing F.n
    (IsModuleTopology.continuous_bilinear_of_finite_left g)
  simp_rw [cosAngle_def, spatialPart_def]
  exact hg.measurable.neg.div
    ((F.continuous_spatialNorm.measurable.comp measurable_fst).mul
      (F.continuous_spatialNorm.measurable.comp measurable_snd))

/-- The opening angle is measurable in the pair of momenta. -/
@[fun_prop]
theorem measurable_angle : Measurable fun x : V × V => F.angle x.1 x.2 := by
  simp_rw [angle_def]
  exact Real.measurable_arccos.comp F.measurable_cosAngle

end EpsilonEridani.QFT.Jets.Frame
