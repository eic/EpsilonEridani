/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic

/-!
# The momentum of given mass and spatial part

In a frame with vector `n`, a mass `m` and a spatial momentum `x` determine one momentum of
nonnegative energy, `(√(m² + |x|²) / √(g n n)) • n + x_s`. This file defines it as
`Frame.onShellMomentum m x` and computes its energy and spatial part; for a symmetric `g`
nonpositive on spatial momenta, as for a Minkowski form, it also has invariant mass `m`
(`Frame.apply_onShellMomentum_self`). Only `m²` enters, so `m` and `-m` give the same momentum
(`Frame.onShellMomentum_neg_left`), and for `m = 0` the energy is the spatial norm
(`Frame.onShellMomentum_zero_left`). Conversely, for a symmetric
`g` nonpositive on spatial momenta, a momentum is the one determined by `m` and its own spatial part
exactly when it has invariant mass `m` and nonnegative energy
(`Frame.onShellMomentum_eq_self_iff`).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-- The momentum with the spatial part of `x` and the nonnegative energy `√(m² + |x_s|²)`. For `g`
symmetric and nonpositive on the spatial part of `x`, as for a Minkowski form, it has invariant
mass `m` (`Frame.apply_onShellMomentum_self`). -/
def onShellMomentum (m : ℝ) (x : V) : V :=
  (Real.sqrt (m ^ 2 + F.spatialNorm x ^ 2) / Real.sqrt (g F.n F.n)) • F.n + F.spatialPart x

theorem onShellMomentum_def (m : ℝ) (x : V) :
    F.onShellMomentum m x =
      (Real.sqrt (m ^ 2 + F.spatialNorm x ^ 2) / Real.sqrt (g F.n F.n)) • F.n +
      F.spatialPart x :=
  (rfl)

/-- The case `m = 0`: the momentum is the spatial part of `x` with the spatial norm as its
energy. -/
theorem onShellMomentum_zero_left (x : V) :
    F.onShellMomentum 0 x =
      (F.spatialNorm x / Real.sqrt (g F.n F.n)) • F.n + F.spatialPart x := by
  rw [onShellMomentum_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (F.spatialNorm_nonneg x)]

/-- The momentum `F.onShellMomentum m x` does not depend on the sign of `m`. -/
@[simp]
theorem onShellMomentum_neg_left (m : ℝ) (x : V) :
    F.onShellMomentum (-m) x = F.onShellMomentum m x := by
  rw [onShellMomentum_def, onShellMomentum_def, neg_sq]

@[simp]
theorem energy_onShellMomentum (m : ℝ) (x : V) :
    F.energy (F.onShellMomentum m x) = Real.sqrt (m ^ 2 + F.spatialNorm x ^ 2) := by
  simp [onShellMomentum_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr F.timelike).ne']

@[simp]
theorem spatialPart_onShellMomentum (m : ℝ) (x : V) :
    F.spatialPart (F.onShellMomentum m x) = F.spatialPart x := by
  simp [onShellMomentum_def]

@[simp]
theorem spatialNorm_onShellMomentum (m : ℝ) (x : V) :
    F.spatialNorm (F.onShellMomentum m x) = F.spatialNorm x := by
  rw [← spatialNorm_spatialPart, spatialPart_onShellMomentum, spatialNorm_spatialPart]

/-- The momentum `F.onShellMomentum m x` only sees the spatial part of `x`. -/
@[simp]
theorem onShellMomentum_spatialPart (m : ℝ) (x : V) :
    F.onShellMomentum m (F.spatialPart x) = F.onShellMomentum m x := by
  simp [onShellMomentum_def]

/-- The component of `F.onShellMomentum m x` along a direction `v` of zero energy is that of `x`. -/
theorem apply_onShellMomentum_of_energy_eq_zero {v : V} (hv : F.energy v = 0) (m : ℝ) (x : V) :
    g v (F.onShellMomentum m x) = g v x := by
  rw [onShellMomentum_def, map_add, map_smul, F.energy_eq_zero_iff.1 hv, smul_zero, zero_add,
    F.apply_spatialPart_of_energy_eq_zero hv]

/-- For `g` symmetric and nonpositive on the spatial part of `x`, as for a Minkowski form, the
momentum `F.onShellMomentum m x` has invariant mass `m`: `g p p = m²`. -/
theorem apply_onShellMomentum_self (hg : g.IsSymm) {x : V}
    (hx : g (F.spatialPart x) (F.spatialPart x) ≤ 0) (m : ℝ) :
    g (F.onShellMomentum m x) (F.onShellMomentum m x) = m ^ 2 := by
  have h := F.spatialPart_pairing_spatialPart hg (F.onShellMomentum m x) (F.onShellMomentum m x)
  rw [spatialPart_onShellMomentum, energy_onShellMomentum, Real.mul_self_sqrt (by positivity),
    F.spatialNorm_sq hx] at h
  linear_combination -h

/-- For `g` symmetric and nonpositive on the spatial part of `p`, a momentum `p` is
`F.onShellMomentum m` of itself exactly when it has invariant mass `m` and nonnegative
energy. -/
theorem onShellMomentum_eq_self_iff (hg : g.IsSymm) {p : V}
    (hp : g (F.spatialPart p) (F.spatialPart p) ≤ 0) (m : ℝ) :
    F.onShellMomentum m p = p ↔ g p p = m ^ 2 ∧ 0 ≤ F.energy p := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hm, hE⟩ => F.eq_of_energy_eq_of_spatialPart_eq ?_ (by simp)⟩
  · rw [← F.apply_onShellMomentum_self hg hp m, h]
  · rw [← h, energy_onShellMomentum]
    exact Real.sqrt_nonneg _
  · rw [energy_onShellMomentum, F.spatialNorm_sq hp, F.spatialPart_pairing_spatialPart hg, hm,
      show m ^ 2 + -(m ^ 2 - F.energy p * F.energy p) = F.energy p ^ 2 by ring, Real.sqrt_sq hE]

/-- With the canonical topology on a finite-dimensional momentum space, `F.onShellMomentum m x` is
continuous in `x`. -/
@[fun_prop]
theorem continuous_onShellMomentum [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    (m : ℝ) : Continuous (F.onShellMomentum m) := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  rw [funext (F.onShellMomentum_def m)]
  fun_prop

end EpsilonEridani.QFT.Jets.Frame
