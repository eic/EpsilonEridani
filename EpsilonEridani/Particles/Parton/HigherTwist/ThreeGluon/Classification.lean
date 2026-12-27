/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Transverse
import EpsilonEridani.Mathematics.LinearAlgebra.Multilinear.Parity

/-!
# Half-turn vanishing for twist-three three-gluon tensors

For a forward collinear matrix element, each `F^{+i}` supplies one polar transverse slot.
For unpolarised and longitudinally polarised targets, this module proves that the
resulting three-slot form vanishes under simultaneous negation of the transverse arguments.

For transverse spin, the fourth slot takes the polar vector `ε_T S_T`. The three metric
pairings in this sector are the dimension-two case of `existsUnique_eq_pairingTensor_iff`
in `EpsilonEridani.Mathematics.Analysis.InnerProductSpace.PairingTensor`. They give the
tensor structures of Beppu, Koike, Tanaka and Yoshida, *Contribution of twist-3
multi-gluon correlation functions to single spin asymmetry in semi-inclusive deep inelastic
scattering*, Phys. Rev. D **82** (2010), 054005, equations (7) and (8), arXiv:1007.2034.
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
  multilinearMap_eq_zero_of_forall_map_neg_eq T
    ⟨1, rfl⟩ (nsmul_right_injective (by decide)) h

end EpsilonEridani.Particles.Parton.HigherTwist
