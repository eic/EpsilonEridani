/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightConeFraction
import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.MomentumTransferBound
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Target-like systems in a final state

In a diffractive event the target of momentum `P` is found again in the final state, as itself or as
a system of low mass into which it dissociated. `IsTargetLike` states this for a part of momentum
`p'` of a final state of momentum `p`. The mass threshold `P² ≤ p'²` makes the momentum transfer
`t = (P - p')²` non-positive (`IsTargetLike.minkowskiProduct_sub_self_nonpos`), by the bound
`tMom_nonpos` on the momentum transfer.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
open Lorentz.Vector

variable {P n : Lorentz.Vector}

/-- The momentum `p'` is that of a target-like part of a final state of total momentum `p`, for a
massive target of momentum `P`. It is future causal, as is the momentum `p - p'` of the rest of the
final state, and its invariant mass squared lies between that of the target and `maxSqMass`. For
`maxSqMass = P²` the system has the mass of the target, as when the target is found again as
itself. -/
structure IsTargetLike (P : Lorentz.Vector) (maxSqMass : ℝ) (p' p : Lorentz.Vector) : Prop where
  /-- The target is massive. -/
  target_pos : 0 < ⟪P, P⟫ₘ
  /-- The target-like system has a future causal momentum. -/
  causallyFollows_zero : causallyFollows 0 p'
  /-- The target-like system is part of the final state: the rest has a future causal momentum. -/
  causallyFollows_total : causallyFollows p' p
  /-- The target-like system is at least as heavy as the target. -/
  target_le : ⟪P, P⟫ₘ ≤ ⟪p', p'⟫ₘ
  /-- The target-like system is at most as heavy as the selection allows. -/
  le_maxSqMass : ⟪p', p'⟫ₘ ≤ maxSqMass

/-- When the maximal mass is that of the target, the target-like system has the target's mass. -/
theorem IsTargetLike.minkowskiProduct_self_eq {p' p : Lorentz.Vector}
    (h : IsTargetLike P ⟪P, P⟫ₘ p' p) : ⟪p', p'⟫ₘ = ⟪P, P⟫ₘ :=
  h.le_maxSqMass.antisymm h.target_le

/-- **The momentum transfer to a target-like system is non-positive**, `t = (P - p')² ≤ 0`, when the
target does not gain light-cone momentum. -/
theorem IsTargetLike.minkowskiProduct_sub_self_nonpos {maxSqMass : ℝ} {p' p : Lorentz.Vector}
    (h : IsTargetLike P maxSqMass p' p) (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hξ : 0 ≤ lightConeFractionLost P n p') : ⟪P - p', P - p'⟫ₘ ≤ 0 := by
  set ξ := lightConeFractionLost P n p' with hξdef
  have hn0 : n ≠ 0 := fun h0 => by simp [h0] at hP
  have horth : ⟪n, P - p' - ξ • P⟫ₘ = 0 := by
    rw [minkowskiProduct_symm, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hξdef,
      lightConeFractionLost_def, div_mul_cancel₀ _ hP.ne', sub_self]
  -- `P - p' - ξ P` is orthogonal to the light-cone direction, so its square is non-positive.
  have hw := minkowskiProduct_self_nonpos_of_causal_of_orthogonal _
    (causallyFollows_zero_iff.1 hn).1 hn0 horth
  -- At `ξ = 1` the vector `P - p' - ξ P` is `-p'`, whose square is positive.
  have hξ1 : ξ < 1 := (lightConeFractionLost_le_one hn hP h.causallyFollows_zero).lt_of_ne
    fun (h1 : ξ = 1) => by
      have hneg : P - p' - ξ • P = -p' := by rw [h1]; module
      rw [hneg] at hw
      simp only [map_neg, _root_.neg_apply, neg_neg] at hw
      exact (h.target_pos.trans_le h.target_le).not_ge hw
  let K : DisKinematics Lorentz.Vector := ⟨P, p', 0, 0, 0, by simp⟩
  have hM := h.target_pos.le
  have hMY := hM.trans h.target_le
  have ht := tMom_nonpos (g := (minkowskiProduct (d := 3)).toBilinForm) K (M := √⟪P, P⟫ₘ)
    (MY := √⟪p', p'⟫ₘ) hξ1 (by simp [K, Real.sq_sqrt hM])
    (by simp [K, MY2_def, Real.sq_sqrt hMY]) (by simpa [K, deltaLost_def] using hw) hξ (by
      rw [Real.sq_sqrt hM, Real.sq_sqrt hMY]
      exact (mul_le_of_le_one_left hM (sub_le_self 1 hξ)).trans h.target_le)
  simpa [K, tMom_def, deltaLost_def] using ht

end EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics
