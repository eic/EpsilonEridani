/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.PlanePairingTensor
public import EpsilonEridani.Mathematics.LinearAlgebra.Multilinear.Parity
public import EpsilonEridani.Particles.Parton.GTMD.Transverse

/-!
# Transverse tensor structures of twist-three three-gluon correlators

For a forward collinear matrix element, each `F^{+i}` supplies one polar transverse slot.
In the part linear in transverse spin, the fourth slot takes the polar vector
`ε_T S_T` in the oriented transverse plane. The orientation sign of the transverse
Levi-Civita tensor cancels that of the axial spin under a reflection. In these variables
the transverse covariance law is simultaneous orthogonal invariance in four slots.
There are exactly three metric pairings, and the same kinematic classification applies in
each colour channel at any fixed pair of momentum fractions and link choice.
The geometric classification is `EpsilonEridani.existsUnique_eq_planePairingTensor_iff`.
Its coefficients use the slot order `01|23`, `02|13`, `03|12`.

The tensor structures are those of Beppu, Koike, Tanaka and Yoshida, *Contribution of twist-3
multi-gluon correlation functions to single spin asymmetry in semi-inclusive deep inelastic
scattering*, Phys. Rev. D **82** (2010), 054005, equations (7) and (8), arXiv:1007.2034.
The classification here precedes relations between coefficients at different momentum
fractions from permuting the insertions.
-/

public section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open GTMD (Transverse)

/-- A twist-three three-gluon tensor in an unpolarised or longitudinally polarised
state vanishes by half-turn invariance. The half-turn fixes these target polarisation
data, and negates each of the three transverse arguments. -/
theorem eq_zero_of_threeGluon_halfTurn_invariant
    (T : (Fin 3 → Transverse) →ₘₗ[ℝ] ℂ)
    (h : ∀ v, T (fun i => -v i) = T v) : T = 0 :=
  EpsilonEridani.MultilinearMap.eq_zero_of_forall_map_neg_eq T
    ⟨1, rfl⟩ (nsmul_right_injective (by decide)) h

end EpsilonEridani.Particles.Parton.HigherTwist
