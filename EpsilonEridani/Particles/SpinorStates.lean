/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Relativity.Fermions.Dirac.SolutionSpace

/-!
# Spin-half states labelled by spinors

The states `|p, u⟩` of a spin-half particle of mass `m` and four-momentum `p` are labelled by the
solutions `u` of the Dirac equation `/p u = m u`, and depend linearly on `u`. A
`SpinorStates T p m` is such a family in a representation `T` of the spacetime translations. For an
injective family at an on-shell momentum with `m ≠ 0`, the two spin states of the particle are the
values at two independent spinors.

The matrix elements of an operator between two such families form a sesquilinear form on the
solutions at the outgoing and the incoming momentum, to which the classification of
`EpsilonEridani.Relativity.Fermions.Dirac.SolutionSpace` applies.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz.Vector

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The states `|p, u⟩` of a spin-half particle of four-momentum `p` and mass `m`, linear in the
solution `u` of the Dirac equation `/p u = m u`. Translations by `a` act with the phase
`exp(i p · a)`. The mass-shell condition `p² = m²`, injectivity in `u` and a normalisation of the
states are not imposed, and the zero family is included. -/
@[ext]
structure SpinorStates (T : Representation ℂ (Multiplicative Lorentz.Vector) H)
    (p : Lorentz.Vector) (m : ℝ) where
  /-- The state with a given spinor, as a linear map. -/
  toLinearMap : diracSolutionSpace p m →ₗ[ℂ] H
  /-- Every state has four-momentum `p`. -/
  map_translation : ∀ (a : Lorentz.Vector) (u : diracSolutionSpace p m),
    T (Multiplicative.ofAdd a) (toLinearMap u) =
      Complex.exp (↑⟪p, a⟫ₘ * Complex.I) • toLinearMap u

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector} {m : ℝ}

/-- The momentum eigenstate `|p, u⟩` with the spinor `u`. -/
def SpinorStates.state (Φ : SpinorStates T p m) (u : diracSolutionSpace p m) :
    MomentumEigenstate T p :=
  ⟨Φ.toLinearMap u, fun a => Φ.map_translation a u⟩

@[simp]
theorem SpinorStates.val_state (Φ : SpinorStates T p m) (u : diracSolutionSpace p m) :
    (Φ.state u).val = Φ.toLinearMap u := (rfl)

end EpsilonEridani
