/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The Neumann iteration for an equation of the second kind

For a bounded operator `C` on a normed space `E` and a datum `y : E`, the equation of the second
kind `x + C x = y` is solved by iterating the affine map `x ↦ y - C x`, starting from `y`:

`x₀ = y`, `xₙ₊₁ = y - C xₙ`.

The `n`-th iterate is the `n`-th partial sum `∑ k ≤ n, (-C)ᵏ y` of the Neumann series of
`(1 + C)⁻¹ y`. When `‖C‖ < 1` the step map is a contraction with constant `‖C‖`. Whenever the
equation has a solution, the iteration converges to it from every starting point, and the iterates
started at `y` do so at the geometric rate `‖C‖ⁿ⁺¹ ‖y‖ / (1 - ‖C‖)`. When moreover `E` is
complete, the unique fixed point of the step map exists, is the solution of the equation, and
equals `Ring.inverse (1 + C) y`.

This is the "correct the data, re-extract, repeat" scheme by which a Born cross section `x` is
recovered from an observed one `y = (1 + C) x` when the radiative-correction operator is a small
perturbation `C` of the identity; the statements here need only the norm bound on `C`.

The operator-level Neumann series itself is Mathlib's: `hasSum_geom_series_inverse` and
`NormedRing.inverse_one_sub` give `(1 - T)⁻¹ = ∑ Tⁿ` for `‖T‖ < 1` in a complete normed ring, and
`isUnit_one_sub_of_norm_lt_one` gives invertibility. The contraction mapping principle is
`Mathlib.Topology.MetricSpace.Contracting`.

## Main definitions

- `ContinuousLinearMap.neumannIterate C y n`: the `n`-th iterate of `x ↦ y - C x` from `y`.

## Main results

- `ContinuousLinearMap.neumannIterate_eq_sum`: the iterates are the partial sums of the Neumann
  series, `C.neumannIterate y n = ∑ k ∈ range (n + 1), (-C) ^ k y`.
- `ContinuousLinearMap.neumannIterate_sub_eq`: for any solution `x` of `x + C x = y`, the error
  of the `n`-th iterate is `-(-C) ^ (n + 1) x`.
- `ContinuousLinearMap.norm_neumannIterate_succ_sub_le`: successive iterates differ by at most
  `q ^ (n + 1) * ‖y‖` when `‖C‖ ≤ q`, with no solution or completeness assumed.
- `ContinuousLinearMap.norm_le_div_of_add_apply_eq`: the a priori bound
  `‖x‖ ≤ ‖y‖ / (1 - q)` on a solution, for `‖C‖ ≤ q < 1`.
- `ContinuousLinearMap.norm_neumannIterate_sub_le`: the geometric error bound
  `‖C.neumannIterate y n - x‖ ≤ q ^ (n + 1) / (1 - q) * ‖y‖`.
- `ContinuousLinearMap.iterate_sub_apply_sub_eq`: from any starting point `x₀`, the error of the
  `n`-th iterate against a solution `x` is `(-C) ^ n (x₀ - x)`.
- `ContinuousLinearMap.tendsto_iterate_sub_apply_of_add_apply_eq`: for `‖C‖ < 1`, the iteration
  converges to any solution from every starting point, with no completeness assumed;
  `ContinuousLinearMap.tendsto_neumannIterate_of_add_apply_eq` is the case of the start `y`.
- `ContinuousLinearMap.contractingWith_sub_apply`: `x ↦ y - C x` is a contraction with constant
  `‖C‖` when `‖C‖ < 1`.
- `ContinuousLinearMap.ringInverse_one_add_apply_add_apply`: `Ring.inverse (1 + C) y` solves the
  equation when `‖C‖ < 1`, if geometric series of operators on `E` are summable (e.g. `E`
  complete).
- `ContinuousLinearMap.fixedPoint_sub_apply_eq_ringInverse_apply`: for complete `E`, the fixed
  point of the contraction is `Ring.inverse (1 + C) y`, the image of `y` under the inverse operator.
- `ContinuousLinearMap.tendsto_iterate_sub_apply_ringInverse`: if geometric series of operators
  on `E` are summable, the iteration converges to `Ring.inverse (1 + C) y` from every starting
  point; `ContinuousLinearMap.tendsto_neumannIterate_ringInverse` is the case of the start `y`.

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer (1996).
* J. Blümlein, "Leading log radiative corrections to deep inelastic scattering at HERA",
  Z. Phys. C 65 (1995) 293, for the iterative radiative-correction scheme.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `n`-th iterate of the Neumann iteration `x ↦ y - C x` for the equation of the second kind
`x + C x = y`, started at the datum `y`. -/
def neumannIterate (C : E →L[𝕜] E) (y : E) (n : ℕ) : E :=
  (fun x ↦ y - C x)^[n] y

variable (C : E →L[𝕜] E) (y : E)

/-- The Neumann iterate is the `n`-th iterate of the step map `x ↦ y - C x` applied to `y`. -/
theorem neumannIterate_def (n : ℕ) : C.neumannIterate y n = (fun x ↦ y - C x)^[n] y :=
  (rfl)

@[simp]
theorem neumannIterate_zero : C.neumannIterate y 0 = y :=
  (rfl)

@[simp]
theorem neumannIterate_succ (n : ℕ) :
    C.neumannIterate y (n + 1) = y - C (C.neumannIterate y n) := by
  rw [neumannIterate_def, neumannIterate_def, Function.iterate_succ_apply']

/-- The Neumann iterates are the partial sums of the Neumann series of `(1 + C)⁻¹ y`. -/
theorem neumannIterate_eq_sum (n : ℕ) :
    C.neumannIterate y n = ∑ k ∈ Finset.range (n + 1), ((-C) ^ k) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [ih, Finset.sum_range_succ' _ (n + 1), pow_succ', Finset.sum_neg_distrib, sub_eq_neg_add]

/-- A point is fixed by the step map `x ↦ y - C x` exactly when it solves `x + C x = y`. -/
theorem isFixedPt_sub_apply_iff {x : E} :
    Function.IsFixedPt (fun x ↦ y - C x) x ↔ x + C x = y := by
  rw [Function.IsFixedPt, sub_eq_iff_eq_add, eq_comm]

variable {C y}

/-- The error of the iteration `z ↦ y - C z` after `n` steps from any starting point `x₀`, against
any solution `x` of `x + C x = y`, is `(-C) ^ n (x₀ - x)`. -/
theorem iterate_sub_apply_sub_eq {x : E} (hx : x + C x = y) (x₀ : E) (n : ℕ) :
    (fun z ↦ y - C z)^[n] x₀ - x = ((-C) ^ n) (x₀ - x) := by
  subst hx
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ← ih]
    simp only [_root_.neg_apply, map_sub]
    abel

/-- The error of the `n`-th Neumann iterate against any solution `x` of `x + C x = y` is
`-(-C) ^ (n + 1) x`. -/
theorem neumannIterate_sub_eq {x : E} (hx : x + C x = y) (n : ℕ) :
    C.neumannIterate y n - x = -(((-C) ^ (n + 1)) x) := by
  subst hx
  simp [neumannIterate_def, iterate_sub_apply_sub_eq rfl, pow_succ, mul_apply_eq_comp]

variable (y) in
/-- Consecutive Neumann iterates differ by the next term `(-C) ^ (n + 1) y` of the Neumann
series. -/
theorem neumannIterate_succ_sub (n : ℕ) :
    C.neumannIterate y (n + 1) - C.neumannIterate y n = ((-C) ^ (n + 1)) y := by
  rw [neumannIterate_eq_sum, neumannIterate_eq_sum, Finset.sum_range_succ]
  abel

/-- The operator-norm bound `‖(-C) ^ (n + 1)‖ ≤ q ^ (n + 1)` from `‖C‖ ≤ q`. -/
private theorem norm_neg_pow_succ_le {q : ℝ} (hC : ‖C‖ ≤ q) (n : ℕ) :
    ‖(-C) ^ (n + 1)‖ ≤ q ^ (n + 1) :=
  (norm_pow_le' (-C) n.succ_pos).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_neg C).trans_le hC) _)

variable (y) in
/-- The geometric bound on successive Neumann iterates: if `‖C‖ ≤ q`, then
`‖C.neumannIterate y (n + 1) - C.neumannIterate y n‖ ≤ q ^ (n + 1) * ‖y‖`. This needs neither a
solution of the equation nor completeness. -/
theorem norm_neumannIterate_succ_sub_le {q : ℝ} (hC : ‖C‖ ≤ q) (n : ℕ) :
    ‖C.neumannIterate y (n + 1) - C.neumannIterate y n‖ ≤ q ^ (n + 1) * ‖y‖ := by
  rw [neumannIterate_succ_sub]
  exact (le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_neg_pow_succ_le hC n) (norm_nonneg _))

variable (y) in
/-- If `‖C‖ < 1`, the step map `x ↦ y - C x` of the Neumann iteration is a contraction with
constant `‖C‖`. -/
theorem contractingWith_sub_apply (hC : ‖C‖ < 1) :
    ContractingWith ‖C‖₊ (fun x ↦ y - C x) := by
  refine ⟨by exact_mod_cast hC, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  simpa [dist_eq_norm, ← map_sub, norm_sub_rev] using C.le_opNorm (b - a)

/-- The a priori bound for the equation of the second kind: if `‖C‖ ≤ q < 1`, every solution of
`x + C x = y` satisfies `‖x‖ ≤ ‖y‖ / (1 - q)`. In particular the solution is unique. -/
theorem norm_le_div_of_add_apply_eq {q : ℝ} (hC : ‖C‖ ≤ q) (hq : q < 1) {x : E}
    (hx : x + C x = y) : ‖x‖ ≤ ‖y‖ / (1 - q) := by
  have h : ‖x‖ ≤ ‖y‖ / (1 - ‖C‖) := by
    simpa using (contractingWith_sub_apply y (hC.trans_lt hq)).dist_le_of_fixedPoint 0
      ((isFixedPt_sub_apply_iff C y).mpr hx)
  exact h.trans (div_le_div_of_nonneg_left (norm_nonneg y) (sub_pos.mpr hq) (sub_le_sub_left hC 1))

/-- The geometric error bound of the Neumann iteration: if `‖C‖ ≤ q < 1` and `x + C x = y`, then
`‖C.neumannIterate y n - x‖ ≤ q ^ (n + 1) / (1 - q) * ‖y‖`. -/
theorem norm_neumannIterate_sub_le {q : ℝ} (hC : ‖C‖ ≤ q) (hq : q < 1) {x : E}
    (hx : x + C x = y) (n : ℕ) :
    ‖C.neumannIterate y n - x‖ ≤ q ^ (n + 1) / (1 - q) * ‖y‖ := by
  have hq₀ : 0 ≤ q := (norm_nonneg C).trans hC
  rw [neumannIterate_sub_eq hx, norm_neg]
  calc ‖((-C) ^ (n + 1)) x‖ ≤ ‖(-C) ^ (n + 1)‖ * ‖x‖ := le_opNorm _ _
    _ ≤ q ^ (n + 1) * (‖y‖ / (1 - q)) :=
      mul_le_mul (norm_neg_pow_succ_le hC n) (norm_le_div_of_add_apply_eq hC hq hx)
        (norm_nonneg _) (by positivity)
    _ = q ^ (n + 1) / (1 - q) * ‖y‖ := by ring

/-- If `‖C‖ < 1`, the iteration `z ↦ y - C z` converges from every starting point to any solution
of `x + C x = y`. This needs no completeness. -/
theorem tendsto_iterate_sub_apply_of_add_apply_eq (hC : ‖C‖ < 1) {x : E} (hx : x + C x = y)
    (x₀ : E) : Tendsto (fun n ↦ (fun z ↦ y - C z)^[n] x₀) atTop (𝓝 x) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := -C) (by simpa using hC)
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [iterate_sub_apply_sub_eq hx]
  simpa only [map_zero, Function.comp_def, apply_apply] using
    ((apply 𝕜 E (x₀ - x)).continuous.tendsto 0).comp hpow

/-- If `‖C‖ < 1`, the Neumann iterates converge to any solution of `x + C x = y`. -/
theorem tendsto_neumannIterate_of_add_apply_eq (hC : ‖C‖ < 1) {x : E} (hx : x + C x = y) :
    Tendsto (C.neumannIterate y) atTop (𝓝 x) := by
  simpa only [← neumannIterate_def] using tendsto_iterate_sub_apply_of_add_apply_eq hC hx y

variable (y) in
/-- If `‖C‖ < 1` and geometric series of operators on `E` are summable (for instance, if `E` is a
Banach space), then `Ring.inverse (1 + C) y` solves `x + C x = y`. -/
theorem ringInverse_one_add_apply_add_apply [HasSummableGeomSeries (E →L[𝕜] E)] (hC : ‖C‖ < 1) :
    Ring.inverse (1 + C) y + C (Ring.inverse (1 + C) y) = y := by
  have hu : IsUnit (1 + C) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -C) (by simpa)
  have h := congrArg (fun T : E →L[𝕜] E ↦ T y) (Ring.mul_inverse_cancel _ hu)
  simpa only [mul_apply_eq_comp, _root_.add_apply, one_apply_eq_self] using h

variable (y) in
/-- If `‖C‖ < 1` and geometric series of operators on `E` are summable (for instance, if `E` is a
Banach space), the iteration `x ↦ y - C x` converges to `Ring.inverse (1 + C) y` from every
starting point. -/
theorem tendsto_iterate_sub_apply_ringInverse [HasSummableGeomSeries (E →L[𝕜] E)] (hC : ‖C‖ < 1)
    (x₀ : E) :
    Tendsto (fun n ↦ (fun x ↦ y - C x)^[n] x₀) atTop (𝓝 (Ring.inverse (1 + C) y)) :=
  tendsto_iterate_sub_apply_of_add_apply_eq hC (ringInverse_one_add_apply_add_apply y hC) x₀

variable (y) in
/-- If `‖C‖ < 1` and geometric series of operators on `E` are summable (for instance, if `E` is a
Banach space), the Neumann iterates converge to `Ring.inverse (1 + C) y`. -/
theorem tendsto_neumannIterate_ringInverse [HasSummableGeomSeries (E →L[𝕜] E)] (hC : ‖C‖ < 1) :
    Tendsto (C.neumannIterate y) atTop (𝓝 (Ring.inverse (1 + C) y)) :=
  tendsto_neumannIterate_of_add_apply_eq hC (ringInverse_one_add_apply_add_apply y hC)

section Complete

variable [CompleteSpace E]

variable (y) in
/-- The fixed point of the contraction `x ↦ y - C x` is `Ring.inverse (1 + C) y`: the Neumann
iteration computes the inverse of `1 + C` applied to the datum. -/
theorem fixedPoint_sub_apply_eq_ringInverse_apply (hC : ‖C‖ < 1) :
    ContractingWith.fixedPoint (fun x ↦ y - C x) (contractingWith_sub_apply y hC) =
      Ring.inverse (1 + C) y :=
  (ContractingWith.fixedPoint_unique _
    ((isFixedPt_sub_apply_iff C y).mpr (ringInverse_one_add_apply_add_apply y hC))).symm

end Complete

end ContinuousLinearMap
