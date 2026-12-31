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
`Frame.onShell m x` and computes its energy, spatial part and invariant mass. Only `m²` enters, so
`m` and `-m` give the same momentum.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-- The momentum with mass `m`, the spatial part of `x` and the nonnegative energy
`√(m² + |x_s|²)`. -/
def onShell (m : ℝ) (x : V) : V :=
  (Real.sqrt (m ^ 2 + F.spatialNorm x ^ 2) / Real.sqrt (g F.n F.n)) • F.n + F.spatialPart x

theorem onShell_def (m : ℝ) (x : V) :
    F.onShell m x = (Real.sqrt (m ^ 2 + F.spatialNorm x ^ 2) / Real.sqrt (g F.n F.n)) • F.n +
      F.spatialPart x :=
  (rfl)

@[simp]
theorem energy_onShell (m : ℝ) (x : V) :
    F.energy (F.onShell m x) = Real.sqrt (m ^ 2 + F.spatialNorm x ^ 2) := by
  simp [onShell_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr F.timelike).ne']

@[simp]
theorem spatialPart_onShell (m : ℝ) (x : V) :
    F.spatialPart (F.onShell m x) = F.spatialPart x := by
  simp [onShell_def]

/-- The momentum `F.onShell m x` has invariant mass `m`: `g p p = m²`. -/
theorem apply_onShell_self (hg : g.IsSymm) {x : V}
    (hx : g (F.spatialPart x) (F.spatialPart x) ≤ 0) (m : ℝ) :
    g (F.onShell m x) (F.onShell m x) = m ^ 2 := by
  have h := F.spatialPart_pairing_spatialPart hg (F.onShell m x) (F.onShell m x)
  rw [spatialPart_onShell, energy_onShell, Real.mul_self_sqrt (by positivity),
    F.spatialNorm_sq hx] at h
  linear_combination -h

/-- With the canonical topology on a finite-dimensional momentum space, `F.onShell m x` is
continuous in `x`. -/
@[fun_prop]
theorem continuous_onShell [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    (m : ℝ) : Continuous (F.onShell m) := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  rw [funext (F.onShell_def m)]
  fun_prop

end EpsilonEridani.QFT.Jets.Frame
