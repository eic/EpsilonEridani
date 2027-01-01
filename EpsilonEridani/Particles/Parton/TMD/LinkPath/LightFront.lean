/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.TMD.LinkPath.Basic
public import EpsilonEridani.Relativity.LightConeBasis

/-!
# Light-front cutoff geometry

The normalized minus direction changes only the minus coordinate of a light-front endpoint.
-/

public section

namespace EpsilonEridani.Particles.Parton.TMD.LinkPath

open LightFront Lorentz.Vector LinearMap.BilinForm.LightConeBasis

/-- Moving along the light-front minus direction to cutoff `Λ` replaces only the minus
component. -/
@[simp]
theorem cutoffEndpoint_ofLightFront_minus (a t Λ : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) :
    cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0) Λ
        (ofLightFront a t kT) = ofLightFront a Λ kT := by
  simp only [cutoffEndpoint_def, minkowskiAxis_two_minus_eq_minusComponent,
    minusComponent_ofLightFront, div_one, ofLightFront_add_smul_minus]

end EpsilonEridani.Particles.Parton.TMD.LinkPath
