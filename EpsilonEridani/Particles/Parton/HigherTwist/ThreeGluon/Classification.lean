/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.PairingTensor
public import EpsilonEridani.Mathematics.LinearAlgebra.Multilinear.Parity
public import EpsilonEridani.Particles.Parton.GTMD.Transverse

/-!
# Transverse pairing classification for three-gluon kinematics

An orthogonally invariant complex-valued four-linear form on the transverse plane has
a unique expansion in the three metric pairings. For the transverse-spin tensor structures,
the first three slots are transverse vectors and the fourth is interpreted as `ε_T S_T`.
The pairings are the ones used by Beppu, Koike, Tanaka and Yoshida, *Contribution of twist-3
multi-gluon correlation functions to single spin asymmetry in semi-inclusive deep inelastic
scattering*, Phys. Rev. D **82** (2010), 054005, equations (7) and (8), arXiv:1007.2034.

For three-linear forms on the transverse plane,
`EpsilonEridani.multilinearMap_eq_zero_of_forall_map_neg_eq` in
`EpsilonEridani.Mathematics.LinearAlgebra.Multilinear.Parity` gives vanishing under
simultaneous-negation invariance.
-/

public section

namespace EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon

open GTMD (Transverse)
open scoped InnerProductSpace

/-- Orthogonal invariance characterizes the transverse four-linear forms that admit a unique
metric-pairing expansion with three transverse vectors `v` and a fourth transverse vector `s`. -/
theorem existsUnique_transverse_pairing_expansion_iff (T : (Fin 4 → Transverse) →ₘₗ[ℝ] ℂ) :
    (∃! c : Fin 3 → ℂ, ∀ (v : Fin 3 → Transverse) (s : Transverse),
      T (Fin.snoc v s) =
        (⟪v 0, v 1⟫_ℝ * ⟪v 2, s⟫_ℝ) • c 0 +
        (⟪v 0, v 2⟫_ℝ * ⟪v 1, s⟫_ℝ) • c 1 +
        (⟪v 0, s⟫_ℝ * ⟪v 1, v 2⟫_ℝ) • c 2) ↔
      ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) v, T (R ∘ v) = T v := by
  rw [← existsUnique_eq_pairingTensor_iff (by simp [Transverse]) T]
  refine existsUnique_congr fun c => ?_
  have h₁ (v : Fin 3 → Transverse) (s : Transverse) :
      (Fin.snoc v s : Fin 4 → Transverse) 1 = v 1 :=
    Fin.snoc_castSucc (α := fun _ => Transverse) s v 1
  have h₂ (v : Fin 3 → Transverse) (s : Transverse) :
      (Fin.snoc v s : Fin 4 → Transverse) 2 = v 2 :=
    Fin.snoc_castSucc (α := fun _ => Transverse) s v 2
  have hlast (v : Fin 3 → Transverse) (s : Transverse) :
      (Fin.snoc v s : Fin 4 → Transverse) 3 = s :=
    Fin.snoc_last (α := fun _ => Transverse) s v
  have hEval : (∀ (v : Fin 3 → Transverse) (s : Transverse),
      T (Fin.snoc v s) = pairingTensor c (Fin.snoc v s)) ↔ T = pairingTensor c := by
    constructor
    · intro h
      ext v
      simpa only [Fin.snoc_init_self] using h (Fin.init v) (v (Fin.last 3))
    · rintro rfl v s
      rfl
  simpa only [pairingTensor_apply, Fin.snoc_apply_zero, h₁, h₂, hlast] using hEval

end EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon
