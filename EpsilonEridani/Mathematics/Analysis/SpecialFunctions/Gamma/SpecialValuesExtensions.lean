/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues

/-!
# A cubic reciprocal series from the polygamma value at one half

The polygamma series and the special value at `1/2` from Tau Ceti evaluate the real series
`∑ₙ 2 / (n + 1/2)³` as `14 ζ(3)`.
-/

public section

open Complex

namespace EpsilonEridani

/-- The series of doubled reciprocal cubes over the positive half-integers sums to `14 ζ(3)`. -/
theorem hasSum_two_div_nat_add_half_pow_three :
    HasSum (fun n : ℕ ↦ 2 / (n + 1 / 2 : ℝ) ^ 3) (14 * (riemannZeta 3).re) := by
  have h := hasSum_polygamma (n := 2) (z := 1 / 2) (by norm_num)
    (ne_neg_natCast_of_re_pos (by norm_num))
  rw [polygamma_apply_one_half one_le_two] at h
  have h' : HasSum (fun n : ℕ ↦ ((2 / (n + 1 / 2 : ℝ) ^ 3 : ℝ) : ℂ))
      (14 * riemannZeta 3) := by
    convert h.neg using 1
    · ext n
      push_cast
      norm_num [neg_div]
    · norm_num
  have hre := hasSum_re h'
  simp only [ofReal_re] at hre
  norm_num [mul_re] at hre
  exact hre

end EpsilonEridani
