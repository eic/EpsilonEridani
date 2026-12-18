/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Mathlib.Analysis.Real.Sqrt

/-!
# Invariant relative speed

For two timelike momenta `p` and `q`, their relative speed is
`√(1 - p² q² / (p · q)²)`, the magnitude of the velocity of either particle
in the rest frame of the other. It is unchanged by a simultaneous Lorentz transformation
and lies strictly between zero and one when the momenta have nonzero relative velocity.
This is the speed entering the angular coefficient of soft radiation.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz.Vector Set
open scoped Lorentz.Vector

variable {d : ℕ}

/-- The invariant relative speed of two timelike momenta, expressed through Minkowski products. -/
def invariantRelativeSpeed (p q : Lorentz.Vector d) : ℝ :=
  Real.sqrt (1 - ⟪p, p⟫ₘ * ⟪q, q⟫ₘ / ⟪p, q⟫ₘ ^ 2)

/-- The relative speed in terms of the two squared masses and their Minkowski product. -/
lemma invariantRelativeSpeed_def (p q : Lorentz.Vector d) :
    invariantRelativeSpeed p q = Real.sqrt (1 - ⟪p, p⟫ₘ * ⟪q, q⟫ₘ / ⟪p, q⟫ₘ ^ 2) := (rfl)

lemma invariantRelativeSpeed_nonneg (p q : Lorentz.Vector d) :
    0 ≤ invariantRelativeSpeed p q := Real.sqrt_nonneg _

/-- The relative speed vanishes when the product of the squared masses equals the square of
the nonzero Minkowski product. -/
lemma invariantRelativeSpeed_eq_zero {p q : Lorentz.Vector d} (hcross : ⟪p, q⟫ₘ ≠ 0)
    (hrel : ⟪p, p⟫ₘ * ⟪q, q⟫ₘ = ⟪p, q⟫ₘ ^ 2) : invariantRelativeSpeed p q = 0 := by
  simp [invariantRelativeSpeed_def, hrel, hcross]

/-- Exchanging the two momenta preserves their relative speed. -/
theorem invariantRelativeSpeed_comm (p q : Lorentz.Vector d) :
    invariantRelativeSpeed p q = invariantRelativeSpeed q p := by
  rw [invariantRelativeSpeed_def, invariantRelativeSpeed_def, minkowskiProduct_symm p q,
    mul_comm ⟪p, p⟫ₘ ⟪q, q⟫ₘ]

/-- A simultaneous Lorentz transformation of the two momenta preserves their relative speed. -/
@[simp] theorem invariantRelativeSpeed_invariant (p q : Lorentz.Vector d) (Λ : LorentzGroup d) :
    invariantRelativeSpeed (Λ • p) (Λ • q) = invariantRelativeSpeed p q := by
  simp only [invariantRelativeSpeed_def, minkowskiProduct_invariant]

/-- For timelike momenta with strictly positive relative speed, that speed belongs to `(0, 1)`.
The strict inequality of Minkowski products excludes vanishing relative velocity. -/
theorem invariantRelativeSpeed_mem_Ioo {p q : Lorentz.Vector d}
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ)
    (hrel : ⟪p, p⟫ₘ * ⟪q, q⟫ₘ < ⟪p, q⟫ₘ ^ 2) :
    invariantRelativeSpeed p q ∈ Ioo (0 : ℝ) 1 := by
  rw [invariantRelativeSpeed_def]
  have hprod := mul_pos hp hq
  have hcross := hprod.trans hrel
  have hratio : 0 < ⟪p, p⟫ₘ * ⟪q, q⟫ₘ / ⟪p, q⟫ₘ ^ 2 := div_pos hprod hcross
  have hrad := sub_pos.mpr ((div_lt_one hcross).mpr hrel)
  refine ⟨Real.sqrt_pos.mpr hrad, (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
  rw [one_pow]
  exact sub_lt_self _ hratio

end EpsilonEridani
