/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Breit
public import EpsilonEridani.QFT.Jets.Frame.Coordinates
public import EpsilonEridani.QFT.Jets.Frame.Recombination
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.Data.Matrix.DotProduct

/-!
# A witness for reference frames

The `+--` Minkowski form `gWit` on `ℝ × ℝ × ℝ`, already used as the DIS tensor witness, carries
the rest frame `n = (1, 0, 0)`. In it the energy of `p` is its time component, and two
back-to-back photons have opening angle `π`. Their sum `(2, 0, 0)` has no spatial part, so the
`p` scheme merges them into the zero momentum and the `E₀` scheme into a massive pseudojet at rest.
In this frame neither scheme is additive.

The same rest frame is the Breit frame of a leading-order configuration with the third coordinate
as the `z` axis: a massless target `p = (1, 0, 1)` moving along `+z`, struck by the momentum
transfer `q = (0, 0, -2)` of a lepton backscattered from `k = (1, 0, -1)` to `k' = (1, 0, 1)`.
There `Q² = 4` and `x = 1`, and the struck quark `x p + q = (1, 0, -1)` moves along `-z` with
energy `Q / 2 = 1`.

The `+---` Minkowski form `gFour` on `ℝ⁴` carries the rest frame `n = (1, 0, 0, 0)`, with three
spatial directions, in which the energy, the spatial norm and `cos θ` are the Euclidean
expressions in the components.

## Main statements

* `Frame.Witness.apply_spatialPart_self_restFrameWit_nonpos`: the Minkowski form is nonpositive on
  the spatial parts of its rest frame, so the bounds `|cos θ| ≤ 1` and the Durham-distance bounds
  apply to it.
* `Frame.Witness.cosAngle_backToBack_restFrameWit_eq_neg_one`: in the rest frame of the `+--`
  Minkowski form, two back-to-back photons have `cos θ = -1`.
* `Frame.Witness.pScheme_merge_backToBack_restFrameWit`: the `p` scheme merges the back-to-back
  photons into `0`.
* `Frame.Witness.e0Scheme_merge_backToBack_restFrameWit`: the `E₀` scheme merges them into
  `(2, 0, 0)`.
* `Frame.Witness.not_isAdditive_pScheme_restFrameWit`,
  `Frame.Witness.not_isAdditive_e0Scheme_restFrameWit`: in the rest frame neither the `p` nor the
  `E₀` scheme is additive.
* `Frame.Witness.isBreit_restFrameWit`: the rest frame is the Breit frame of `disKinWit`.
* `Frame.Witness.energy_xBj_smul_p_add_q_restFrameWit`,
  `Frame.Witness.spatialPart_xBj_smul_p_add_q_restFrameWit`: the struck quark has energy `1 = Q / 2`
  and spatial part `(0, 0, -1)`.
* `Frame.Witness.cosAngle_restFrameFour_apply`: in the rest frame of `gFour`, `cos θ` is the
  Euclidean cosine of the angle between the spatial components.
* `Frame.Witness.isSpatialCoordinates_restFrameFour`: those components are spatial coordinates.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets
namespace Frame
namespace Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gFour gFour_apply gWit gWit_apply
  gWit_isSymm)

/-- The rest frame `n = (1, 0, 0)` of the Minkowski form `gWit`. -/
def restFrameWit : Frame gWit where
  n := (1, 0, 0)
  timelike := by norm_num

/-- The rest frame vector is the time direction `(1, 0, 0)`. -/
@[simp]
theorem restFrameWit_n : restFrameWit.n = ((1, 0, 0) : ℝ × ℝ × ℝ) :=
  (rfl)

/-- In the rest frame the energy of a momentum is its time component. -/
@[simp]
theorem energy_restFrameWit_apply (p : ℝ × ℝ × ℝ) : restFrameWit.energy p = p.1 := by
  simp [energy_apply, restFrameWit_n]

/-- The Minkowski form is nonpositive on the spatial parts of the rest frame: the hypothesis under
which `cos θ` lies in `[-1, 1]` (`Frame.abs_cosAngle_le_one`) holds for `gWit`. -/
theorem apply_spatialPart_self_restFrameWit_nonpos (v : ℝ × ℝ × ℝ) :
    gWit (restFrameWit.spatialPart v) (restFrameWit.spatialPart v) ≤ 0 := by
  simp only [spatialPart_apply, restFrameWit_n, gWit_apply]
  norm_num
  nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]

/-- Two back-to-back photons, `(1, 1, 0)` and `(1, -1, 0)`, have `cos θ = -1` in the rest
frame. -/
theorem cosAngle_backToBack_restFrameWit_eq_neg_one :
    restFrameWit.cosAngle ((1, 1, 0) : ℝ × ℝ × ℝ) (1, -1, 0) = -1 := by
  have h := restFrameWit.one_sub_cosAngle_of_massless gWit_isSymm
    (a := ((1, 1, 0) : ℝ × ℝ × ℝ)) (b := (1, -1, 0)) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- The sum of two back-to-back photons is at rest. -/
private theorem backToBack_add_eq_smul_n :
    ((1, 1, 0) : ℝ × ℝ × ℝ) + (1, -1, 0) = (2 : ℝ) • restFrameWit.n := by
  simp only [restFrameWit_n, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  norm_num

/-- The `p` scheme merges two back-to-back photons, `(1, 1, 0)` and `(1, -1, 0)`, into the zero
momentum. Each of them is massless of positive energy, so the `p` scheme merges it with a
vanishing momentum into itself (`Frame.isCollinearExactOn_pScheme`): the merged pseudojet of the
pair is not the sum `(2, 0, 0)` of the merged pseudojets
(`Frame.Witness.not_isAdditive_pScheme_restFrameWit`). -/
theorem pScheme_merge_backToBack_restFrameWit :
    restFrameWit.pScheme.merge ((1, 1, 0) : ℝ × ℝ × ℝ) (1, -1, 0) = 0 := by
  rw [pScheme_merge, backToBack_add_eq_smul_n]
  simp [-restFrameWit_n]

/-- The `E₀` scheme merges two back-to-back photons, `(1, 1, 0)` and `(1, -1, 0)`, into their
sum `(2, 0, 0)`, a massive pseudojet at rest. -/
theorem e0Scheme_merge_backToBack_restFrameWit :
    restFrameWit.e0Scheme.merge ((1, 1, 0) : ℝ × ℝ × ℝ) (1, -1, 0) = (2, 0, 0) := by
  rw [e0Scheme_merge, backToBack_add_eq_smul_n]
  simp only [map_smul, energy_n, spatialPart_n, smul_zero, add_zero, smul_eq_mul,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 restFrameWit.timelike).ne']
  simp

/-- In the rest frame the `p` scheme is not additive: by additivity the merged pseudojet of the
back-to-back photons would be the sum of their merged pseudojets with a vanishing momentum, which
are the photons themselves (`Frame.isCollinearExactOn_pScheme`), but it is `0`. -/
theorem not_isAdditive_pScheme_restFrameWit : ¬ restFrameWit.pScheme.IsAdditive := fun h => by
  have hm := h.merge_add_add ((1, 1, 0) : ℝ × ℝ × ℝ) 0 0 (1, -1, 0)
  have hS := restFrameWit.isCollinearExactOn_pScheme gWit_isSymm
  rw [add_zero, zero_add, pScheme_merge_backToBack_restFrameWit,
    hS.merge_zero_right ⟨by norm_num, by simp⟩, restFrameWit.pScheme.merge_comm 0,
    hS.merge_zero_right ⟨by norm_num, by simp⟩] at hm
  norm_num [Prod.ext_iff] at hm

/-- The spatial direction `(0, 1, 0)` has nonzero spatial norm in the rest frame. -/
private theorem spatialNorm_restFrameWit_pos :
    0 < restFrameWit.spatialNorm ((0, 1, 0) : ℝ × ℝ × ℝ) := by
  rw [spatialNorm_pos_iff, restFrameWit.spatialPart_eq_self_iff.2 (by norm_num)]
  norm_num

/-- In the rest frame the `E₀` scheme is not additive, since the momentum `(0, 1, 0)` has nonzero
spatial norm (`Frame.isAdditive_e0Scheme_iff`). -/
theorem not_isAdditive_e0Scheme_restFrameWit : ¬ restFrameWit.e0Scheme.IsAdditive := fun h =>
  spatialNorm_restFrameWit_pos.ne' (restFrameWit.isAdditive_e0Scheme_iff.1 h _)

/-- A leading-order deep-inelastic configuration over `ℝ × ℝ × ℝ`: a massless target
`p = (1, 0, 1)` along `+z`, and a lepton backscattered from `k = (1, 0, -1)` to `k' = (1, 0, 1)`,
so that `q = (0, 0, -2)`. The outgoing hadron momentum is not used and is set to `p`. -/
def disKinWit : DisKinematics (ℝ × ℝ × ℝ) where
  p := (1, 0, 1)
  pPrime := (1, 0, 1)
  k := (1, 0, -1)
  kPrime := (1, 0, 1)
  q := (0, 0, -2)
  hq := by norm_num

/-- The target of `disKinWit` is `p = (1, 0, 1)`. -/
@[simp]
theorem disKinWit_p : disKinWit.p = ((1, 0, 1) : ℝ × ℝ × ℝ) :=
  (rfl)

/-- The momentum transfer of `disKinWit` is `q = (0, 0, -2)`. -/
@[simp]
theorem disKinWit_q : disKinWit.q = ((0, 0, -2) : ℝ × ℝ × ℝ) :=
  (rfl)

@[simp]
theorem Q2_disKinWit : disKinWit.Q2 gWit = 4 := by
  norm_num [DisKinematics.Q2_def]

@[simp]
theorem xBj_disKinWit : disKinWit.xBj gWit = 1 := by
  rw [DisKinematics.xBj_def, Q2_disKinWit]
  norm_num

/-- The rest frame of `gWit` is a Breit frame of `disKinWit`: `q` has no time component and the
frame vector `(1, 0, 0) = p + q / 2` lies in the plane of `p` and `q`. -/
theorem isBreit_restFrameWit : restFrameWit.IsBreit disKinWit where
  apply_q_n_eq_zero := by norm_num
  n_mem_span_pair := Submodule.mem_span_pair.mpr ⟨1, 1 / 2, by norm_num⟩
  apply_p_n_pos := by norm_num

/-- The struck quark `x p + q = (1, 0, -1)` has energy `Q / 2 = 1` in the Breit frame. -/
theorem energy_xBj_smul_p_add_q_restFrameWit :
    restFrameWit.energy (disKinWit.xBj gWit • disKinWit.p + disKinWit.q) = 1 := by
  rw [isBreit_restFrameWit.energy_add_q,
    isBreit_restFrameWit.energy_xBj_smul_p_of_massless gWit_isSymm (by simp)
      (by norm_num) (by norm_num [DisKinematics.M2_def]),
    Q2_disKinWit]
  norm_num

/-- The struck quark recoils along `-z` in the Breit frame: its spatial part is `(0, 0, -1)`. -/
theorem spatialPart_xBj_smul_p_add_q_restFrameWit :
    restFrameWit.spatialPart (disKinWit.xBj gWit • disKinWit.p + disKinWit.q) = (0, 0, -1) := by
  rw [isBreit_restFrameWit.spatialPart_xBj_smul_p_add_q gWit_isSymm (by simp)
    (by norm_num), breitAxis_def, Q2_disKinWit]
  norm_num

/-! ### The rest frame of the `+---` Minkowski form -/

/-- The rest frame `n = (1, 0, 0, 0)` of the `+---` Minkowski form `gFour` on `ℝ⁴`, which has three
spatial directions. -/
def restFrameFour : Frame gFour where
  n := ![1, 0, 0, 0]
  timelike := by simp

/-- The rest frame vector of `gFour` is the time direction `(1, 0, 0, 0)`. -/
@[simp]
theorem restFrameFour_n : restFrameFour.n = ![1, 0, 0, 0] :=
  (rfl)

/-- In the rest frame of `gFour` the energy of a momentum is its time component. -/
@[simp]
theorem energy_restFrameFour_apply (p : Fin 4 → ℝ) : restFrameFour.energy p = p 0 := by
  simp [energy_apply]

/-- In the rest frame of `gFour` the spatial part of a momentum is its last three components. -/
@[simp]
theorem spatialPart_restFrameFour_apply (p : Fin 4 → ℝ) :
    restFrameFour.spatialPart p = ![0, p 1, p 2, p 3] := by
  ext i
  fin_cases i <;> simp [spatialPart_apply]

/-- The last three components of a momentum are spatial coordinates for the rest frame of
`gFour`. -/
theorem isSpatialCoordinates_restFrameFour :
    restFrameFour.IsSpatialCoordinates (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 3 → Fin 4)) := by
  refine isSpatialCoordinates_iff.2 fun a b => ?_
  simp [dotProduct, Fin.sum_univ_three, LinearMap.funLeft_apply]
  ring

/-- In the rest frame of `gFour` the spatial norm of a momentum is the Euclidean norm of its last
three components. -/
theorem spatialNorm_restFrameFour_apply (p : Fin 4 → ℝ) :
    restFrameFour.spatialNorm p = Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
  rw [← Real.sqrt_sq (spatialNorm_nonneg _ p), isSpatialCoordinates_restFrameFour.spatialNorm_sq]
  simp [dotProduct, Fin.sum_univ_three, LinearMap.funLeft_apply, sq]

/-- In the rest frame of `gFour`, `cos θ` is the Euclidean cosine of the angle between the last
three components. -/
theorem cosAngle_restFrameFour_apply (a b : Fin 4 → ℝ) :
    restFrameFour.cosAngle a b = (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) /
      (Real.sqrt (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * Real.sqrt (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2)) := by
  rw [cosAngle_def, isSpatialCoordinates_restFrameFour.neg_apply_spatialPart,
    spatialNorm_restFrameFour_apply, spatialNorm_restFrameFour_apply]
  simp [dotProduct, Fin.sum_univ_three, LinearMap.funLeft_apply]

/-- The Minkowski form `gFour` is nonpositive on the spatial parts of its rest frame, so the
bounds `|cos θ| ≤ 1` and the Durham-distance bounds apply to it. -/
theorem apply_spatialPart_self_restFrameFour_nonpos (v : Fin 4 → ℝ) :
    gFour (restFrameFour.spatialPart v) (restFrameFour.spatialPart v) ≤ 0 := by
  rw [← neg_nonneg, isSpatialCoordinates_restFrameFour.neg_apply_spatialPart]
  exact Matrix.dotProduct_self_nonneg _

end Witness
end Frame
end Jets
end QFT
end EpsilonEridani
