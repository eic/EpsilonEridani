/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Recombination
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness

/-!
# A witness for reference frames

The `+--` Minkowski form `gWit` on `ℝ × ℝ × ℝ`, already used as the DIS tensor witness, carries
the rest frame `n = (1, 0, 0)`. In it the energy of `p` is its time component, and two
back-to-back photons have opening angle `π`. Their sum `(2, 0, 0)` has no spatial part, so the
`p` scheme merges them into the zero momentum and the `E₀` scheme into a massive pseudojet at rest.
In this frame neither scheme is additive.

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
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets
namespace Frame
namespace Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gWit gWit_apply gWit_isSymm)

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

end Witness
end Frame
end Jets
end QFT
end EpsilonEridani
