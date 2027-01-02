/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic
public import Physlib.Mathematics.Calculus.Divergence
import EpsilonEridani.Mathematics.Analysis.Real.Sqrt.Extensions
import EpsilonEridani.Relativity.LightConeBasis
import TauCeti.Analysis.Calculus.FDeriv.Smul

/-! # The spectator potential in Lorenz gauge -/

public section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open LightFront Lorentz.Vector LinearMap.BilinForm.LightConeBasis

/-- The raised model potential satisfies the Lorenz condition: its divergence vanishes at every
spacetime point. -/
@[simp]
theorem divergence_gaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    divergence ℝ (gaugePotential q sMinus) z = 0 := by
  let f := minkowskiProduct (minkowskiAxis (2 : Fin 3)).nPlus
  have hf (w : Lorentz.Vector) : f w = minusComponent w := by simp [f]
  have h := (contDiff_div_sqrt_one_add_sq.differentiable_one (f z - sMinus)).hasFDerivAt.comp z
    ((f.hasFDerivAt (x := z)).sub_const sMinus)
  simp only [Function.comp_def, hf] at h
  rw [funext (gaugePotential_def q sMinus), divergence,
    TauCeti.trace_fderiv_smul_const h.differentiableAt, h.fderiv]
  simp [hf]

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel
