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

## Main statements

* `Frame.Witness.cosAngle_backToBack_restFrameWit_eq_neg_one`: in the rest frame of the `+--`
  Minkowski form, two back-to-back photons have `cos θ = -1`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets
namespace Frame
namespace Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gWit gWit_isSymm)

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
pair is not the sum `(2, 0, 0)` of the merged pseudojets. -/
theorem pScheme_merge_backToBack_restFrameWit :
    restFrameWit.pScheme.merge ((1, 1, 0) : ℝ × ℝ × ℝ) (1, -1, 0) = 0 := by
  rw [pScheme_merge, backToBack_add_eq_smul_n, spatialNorm_smul, spatialNorm_n, map_smul,
    spatialPart_n]
  simp

/-- The `E₀` scheme merges two back-to-back photons, `(1, 1, 0)` and `(1, -1, 0)`, into their
sum `(2, 0, 0)`, a massive pseudojet at rest. -/
theorem e0Scheme_merge_backToBack_restFrameWit :
    restFrameWit.e0Scheme.merge ((1, 1, 0) : ℝ × ℝ × ℝ) (1, -1, 0) = (2, 0, 0) := by
  rw [e0Scheme_merge, backToBack_add_eq_smul_n, map_smul restFrameWit.spatialPart, spatialPart_n,
    smul_zero, smul_zero, add_zero, map_smul, energy_n, smul_eq_mul,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 restFrameWit.timelike).ne']
  simp

end Witness
end Frame
end Jets
end QFT
end EpsilonEridani
