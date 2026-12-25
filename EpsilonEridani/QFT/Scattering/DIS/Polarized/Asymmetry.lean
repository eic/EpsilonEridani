/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Helicity combinations and asymmetries of four polarisation-state cross sections

With a polarised beam and a polarised target there are four cross sections `σ(λ, λ_N)`, one for
each pair of beam helicity `λ` and target helicity `λ_N`. This file forms the four
combinations of them, each even or odd under reversal of either helicity, and the two
asymmetries obtained by dividing a beam-odd combination by the polarisation sum. Nothing here
depends on the dynamics: the cross section is any `σ : Bool → Bool → ℝ` of the beam helicity
(first argument) and the target helicity (second argument).

* `polarizationSum σ = σ₊₊ + σ₊₋ + σ₋₊ + σ₋₋`, even under both reversals;
* `beamOddTargetEven σ = σ₊₊ + σ₊₋ - σ₋₊ - σ₋₋`, odd under beam and even under target reversal;
* `beamEvenTargetOdd σ = σ₊₊ - σ₊₋ + σ₋₊ - σ₋₋`, even under beam and odd under target reversal;
* `beamOddTargetOdd σ = σ₊₊ - σ₊₋ - σ₋₊ + σ₋₋`, odd under both reversals;

and the asymmetries are `beamSpinAsymmetry σ = beamOddTargetEven σ / polarizationSum σ`, the
beam-helicity asymmetry with the target spin averaged, and
`doubleSpinAsymmetry σ = beamOddTargetOdd σ / polarizationSum σ`, in which both helicities are
reversed. The `_not_left`, `_not_right` and `_not_not` lemmas record the behaviour of each
combination and each asymmetry under reversal of the beam helicity, the target helicity, or
both.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

section combinations

variable (σ : Bool → Bool → ℝ)

/-- The sum `σ₊₊ + σ₊₋ + σ₋₊ + σ₋₋` of the four polarisation-state cross sections, for `σ` a
function of the beam helicity and the target helicity. -/
def polarizationSum : ℝ :=
  σ true true + σ true false + σ false true + σ false false

/-- The combination `σ₊₊ + σ₊₋ - σ₋₊ - σ₋₋` of the four polarisation-state cross sections, odd
under reversal of the beam helicity (the first argument) and even under reversal of the target
helicity (the second). -/
def beamOddTargetEven : ℝ :=
  σ true true + σ true false - σ false true - σ false false

/-- The combination `σ₊₊ - σ₊₋ + σ₋₊ - σ₋₋` of the four polarisation-state cross sections, even
under reversal of the beam helicity (the first argument) and odd under reversal of the target
helicity (the second). -/
def beamEvenTargetOdd : ℝ :=
  σ true true - σ true false + σ false true - σ false false

/-- The combination `σ₊₊ - σ₊₋ - σ₋₊ + σ₋₋` of the four polarisation-state cross sections, odd
under reversal of the beam helicity (the first argument) and odd under reversal of the target
helicity (the second). -/
def beamOddTargetOdd : ℝ :=
  σ true true - σ true false - σ false true + σ false false

theorem polarizationSum_def :
    polarizationSum σ = σ true true + σ true false + σ false true + σ false false :=
  (rfl)

theorem beamOddTargetEven_def :
    beamOddTargetEven σ = σ true true + σ true false - σ false true - σ false false :=
  (rfl)

theorem beamEvenTargetOdd_def :
    beamEvenTargetOdd σ = σ true true - σ true false + σ false true - σ false false :=
  (rfl)

theorem beamOddTargetOdd_def :
    beamOddTargetOdd σ = σ true true - σ true false - σ false true + σ false false :=
  (rfl)

/-- The polarisation sum is invariant under reversal of the beam helicity. -/
theorem polarizationSum_not_left : polarizationSum (fun h hN => σ (!h) hN) = polarizationSum σ := by
  simp only [polarizationSum_def, Bool.not_true, Bool.not_false]
  ring

/-- The polarisation sum is invariant under reversal of the target helicity. -/
theorem polarizationSum_not_right :
    polarizationSum (fun h hN => σ h (!hN)) = polarizationSum σ := by
  simp only [polarizationSum_def, Bool.not_true, Bool.not_false]
  ring

/-- The beam-odd target-even combination is odd under reversal of the beam helicity. -/
theorem beamOddTargetEven_not_left :
    beamOddTargetEven (fun h hN => σ (!h) hN) = -beamOddTargetEven σ := by
  simp only [beamOddTargetEven_def, Bool.not_true, Bool.not_false]
  ring

/-- The beam-odd target-even combination is invariant under reversal of the target helicity. -/
theorem beamOddTargetEven_not_right :
    beamOddTargetEven (fun h hN => σ h (!hN)) = beamOddTargetEven σ := by
  simp only [beamOddTargetEven_def, Bool.not_true, Bool.not_false]
  ring

/-- The beam-even target-odd combination is invariant under reversal of the beam helicity. -/
theorem beamEvenTargetOdd_not_left :
    beamEvenTargetOdd (fun h hN => σ (!h) hN) = beamEvenTargetOdd σ := by
  simp only [beamEvenTargetOdd_def, Bool.not_true, Bool.not_false]
  ring

/-- The beam-even target-odd combination is odd under reversal of the target helicity. -/
theorem beamEvenTargetOdd_not_right :
    beamEvenTargetOdd (fun h hN => σ h (!hN)) = -beamEvenTargetOdd σ := by
  simp only [beamEvenTargetOdd_def, Bool.not_true, Bool.not_false]
  ring

/-- The beam-odd target-odd combination is odd under reversal of the beam helicity. -/
theorem beamOddTargetOdd_not_left :
    beamOddTargetOdd (fun h hN => σ (!h) hN) = -beamOddTargetOdd σ := by
  simp only [beamOddTargetOdd_def, Bool.not_true, Bool.not_false]
  ring

/-- The beam-odd target-odd combination is odd under reversal of the target helicity. -/
theorem beamOddTargetOdd_not_right :
    beamOddTargetOdd (fun h hN => σ h (!hN)) = -beamOddTargetOdd σ := by
  simp only [beamOddTargetOdd_def, Bool.not_true, Bool.not_false]
  ring

/-- The polarisation sum is invariant under reversal of both helicities. -/
theorem polarizationSum_not_not :
    polarizationSum (fun h hN => σ (!h) (!hN)) = polarizationSum σ := by
  rw [polarizationSum_not_left (fun h hN => σ h (!hN)), polarizationSum_not_right]

/-- The beam-odd target-even combination is odd under reversal of both helicities. -/
theorem beamOddTargetEven_not_not :
    beamOddTargetEven (fun h hN => σ (!h) (!hN)) = -beamOddTargetEven σ := by
  rw [beamOddTargetEven_not_left (fun h hN => σ h (!hN)), beamOddTargetEven_not_right]

/-- The beam-even target-odd combination is odd under reversal of both helicities. -/
theorem beamEvenTargetOdd_not_not :
    beamEvenTargetOdd (fun h hN => σ (!h) (!hN)) = -beamEvenTargetOdd σ := by
  rw [beamEvenTargetOdd_not_left (fun h hN => σ h (!hN)), beamEvenTargetOdd_not_right]

/-- The beam-odd target-odd combination is invariant under reversal of both helicities. -/
theorem beamOddTargetOdd_not_not :
    beamOddTargetOdd (fun h hN => σ (!h) (!hN)) = beamOddTargetOdd σ := by
  rw [beamOddTargetOdd_not_left (fun h hN => σ h (!hN)), beamOddTargetOdd_not_right, neg_neg]

/-- The beam-spin asymmetry `(σ₊₊ + σ₊₋ - σ₋₊ - σ₋₋) / (σ₊₊ + σ₊₋ + σ₋₊ + σ₋₋)`: the beam
helicity (the first argument of `σ`) is reversed and the target helicity is summed over. -/
def beamSpinAsymmetry : ℝ :=
  beamOddTargetEven σ / polarizationSum σ

/-- The double-spin asymmetry `(σ₊₊ - σ₊₋ - σ₋₊ + σ₋₋) / (σ₊₊ + σ₊₋ + σ₋₊ + σ₋₋)`: both the beam
helicity (the first argument of `σ`) and the target helicity (the second) are reversed. -/
def doubleSpinAsymmetry : ℝ :=
  beamOddTargetOdd σ / polarizationSum σ

theorem beamSpinAsymmetry_def : beamSpinAsymmetry σ = beamOddTargetEven σ / polarizationSum σ :=
  (rfl)

theorem doubleSpinAsymmetry_def :
    doubleSpinAsymmetry σ = beamOddTargetOdd σ / polarizationSum σ :=
  (rfl)

/-- The beam-spin asymmetry is odd under reversal of the beam helicity. -/
theorem beamSpinAsymmetry_not_left :
    beamSpinAsymmetry (fun h hN => σ (!h) hN) = -beamSpinAsymmetry σ := by
  rw [beamSpinAsymmetry_def, beamSpinAsymmetry_def, beamOddTargetEven_not_left,
    polarizationSum_not_left, neg_div]

/-- The beam-spin asymmetry is invariant under reversal of the target helicity. -/
theorem beamSpinAsymmetry_not_right :
    beamSpinAsymmetry (fun h hN => σ h (!hN)) = beamSpinAsymmetry σ := by
  rw [beamSpinAsymmetry_def, beamSpinAsymmetry_def, beamOddTargetEven_not_right,
    polarizationSum_not_right]

/-- The beam-spin asymmetry is odd under reversal of both helicities. -/
theorem beamSpinAsymmetry_not_not :
    beamSpinAsymmetry (fun h hN => σ (!h) (!hN)) = -beamSpinAsymmetry σ := by
  rw [beamSpinAsymmetry_not_left (fun h hN => σ h (!hN)), beamSpinAsymmetry_not_right]

/-- The double-spin asymmetry is odd under reversal of the beam helicity. -/
theorem doubleSpinAsymmetry_not_left :
    doubleSpinAsymmetry (fun h hN => σ (!h) hN) = -doubleSpinAsymmetry σ := by
  rw [doubleSpinAsymmetry_def, doubleSpinAsymmetry_def, beamOddTargetOdd_not_left,
    polarizationSum_not_left, neg_div]

/-- The double-spin asymmetry is odd under reversal of the target helicity. -/
theorem doubleSpinAsymmetry_not_right :
    doubleSpinAsymmetry (fun h hN => σ h (!hN)) = -doubleSpinAsymmetry σ := by
  rw [doubleSpinAsymmetry_def, doubleSpinAsymmetry_def, beamOddTargetOdd_not_right,
    polarizationSum_not_right, neg_div]

/-- The double-spin asymmetry is invariant under reversal of both helicities. -/
theorem doubleSpinAsymmetry_not_not :
    doubleSpinAsymmetry (fun h hN => σ (!h) (!hN)) = doubleSpinAsymmetry σ := by
  rw [doubleSpinAsymmetry_not_left (fun h hN => σ h (!hN)), doubleSpinAsymmetry_not_right,
    neg_neg]

end combinations

end EpsilonEridani.QFT.Scattering.DIS.Polarized
