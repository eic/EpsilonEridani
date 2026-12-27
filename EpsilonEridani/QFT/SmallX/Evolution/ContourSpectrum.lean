/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.CharacteristicFunction
import EpsilonEridani.Mathematics.NumberTheory.LSeries.ComplexHurwitz.SeriesExtensions
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# The BFKL characteristic function on the forward Mellin contour

On the contour `γ = 1/2 + iν`, the leading-order characteristic function is real and strictly
decreases with `|ν|`. Its maximum is `4 log 2` at `ν = 0`. The Gauss series gives both a uniform
gap outside each neighborhood of the maximum and a quadratic approximation with an explicit
quartic error, for controlling the inverse Mellin integral at large rapidity.

The candidate eigenvalue for BFKL evolution is `αbar χ(1/2 + iν)`. This file evaluates the
maximum of this scaled contour value for nonnegative coupling.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, chapter 3, for the BFKL
spectral representation.
-/

public section

open Complex Set
open scoped ComplexConjugate

namespace EpsilonEridani.QFT.SmallX

/-- The real value of the leading-order BFKL characteristic function on `Re γ = 1/2`
at contour height `ν`. -/
noncomputable def bfklContourChi (ν : ℝ) : ℝ :=
  (bfklChiComplex (1 / 2 + ν * I)).re

/-- The contour characteristic function is the real part of `bfklChiComplex` at height `ν`. -/
theorem bfklContourChi_def (ν : ℝ) : bfklContourChi ν = (bfklChiComplex (1 / 2 + ν * I)).re := (rfl)

private theorem one_sub_half_add_mul_I (ν : ℝ) :
    (1 - (1 / 2 + ν * I) : ℂ) = conj (1 / 2 + ν * I) := by
  apply Complex.ext <;> norm_num [mul_re, mul_im]

/-- The complex BFKL characteristic function on the forward Mellin contour is real
and equals `bfklContourChi ν`. -/
@[simp, norm_cast]
theorem ofReal_bfklContourChi (ν : ℝ) :
    (bfklContourChi ν : ℂ) = bfklChiComplex (1 / 2 + ν * I) := by
  apply conj_eq_iff_re.mp
  rw [← bfklChiComplex_conj, ← one_sub_half_add_mul_I, bfklChiComplex_one_sub]

/-- At zero height the contour meets the real axis at `γ = 1/2`. -/
@[simp]
theorem bfklContourChi_zero : bfklContourChi 0 = bfklChi (1 / 2) := by
  apply ofReal_injective
  rw [ofReal_bfklContourChi, ofReal_bfklChi]
  norm_num

/-- The loss from the central contour value is a convergent sum of nonnegative terms. -/
theorem hasSum_bfklChi_one_half_sub_bfklContourChi (ν : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * ν ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + ν ^ 2)))
      (bfklChi (1 / 2) - bfklContourChi ν) := by
  have hoff := hasSum_re <| hasSum_gaussSeries (s := 1 / 2 + ν * I)
    (ne_neg_natCast_of_re_pos (by norm_num [mul_re]))
  have hcenter := hasSum_re <| hasSum_gaussSeries (s := 1 / 2)
    (ne_neg_natCast_of_re_pos (by norm_num))
  -- The common terms of the two Gauss series cancel.
  convert (hoff.sub hcenter).mul_left (2 : ℝ) using 1
  · ext n
    let a : ℝ := n + 1 / 2
    have ha : 0 < a := by dsimp [a]; positivity
    simp only [sub_re, sub_sub_sub_cancel_left]
    norm_num [one_div, inv_re, add_re, add_im, mul_re, mul_im, normSq_apply]
    field_simp [ha.ne']
    ring
  · rw [← bfklContourChi_zero]
    simp only [bfklContourChi, ofReal_zero, zero_mul, add_zero, bfklChiComplex_def,
      one_sub_half_add_mul_I, sub_half, digamma_conj, sub_re, conj_re, add_re, ofReal_re]
    ring

/-- The contour characteristic function is continuous in the contour height. -/
@[fun_prop] theorem continuous_bfklContourChi : Continuous bfklContourChi := by
  have hψ := continuous_digamma_ofReal_add_mul_I (σ := 1 / 2) (by norm_num)
  push_cast at hψ
  unfold bfklContourChi
  simp only [bfklChiComplex_def, one_sub_half_add_mul_I, digamma_conj]
  exact continuous_re.comp ((continuous_const.sub hψ).sub (continuous_conj.comp hψ))

/-- Opposite heights give the same value of the contour characteristic function. -/
@[simp] theorem bfklContourChi_neg (ν : ℝ) : bfklContourChi (-ν) = bfklContourChi ν := by
  apply ofReal_injective
  rw [ofReal_bfklContourChi, ofReal_bfklContourChi, ← bfklChiComplex_one_sub (1 / 2 + ν * I)]
  rw [ofReal_neg, neg_mul, sub_add_eq_sub_sub, sub_half, sub_eq_add_neg]

-- Simplify comparisons before rewriting `bfklContourChi 0` to its real-axis value.
/-- The contour characteristic function decreases strictly with distance from the center. -/
@[simp↓] theorem bfklContourChi_lt_bfklContourChi_iff {μ ν : ℝ} :
    bfklContourChi μ < bfklContourChi ν ↔ |ν| < |μ| := by
  have hlt : ∀ {s t : ℝ}, |s| < |t| → bfklContourChi t < bfklContourChi s := by
    intro s t hst
    have hterm (n : ℕ) :
        2 * s ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + s ^ 2)) <
        2 * t ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + t ^ 2)) := by
      set a : ℝ := n + 1 / 2
      have ha : 0 < a := by dsimp [a]; positivity
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      have ha₃ : 0 < 2 * a ^ 3 := by positivity
      nlinarith [mul_pos (sub_pos.mpr (sq_lt_sq.mpr hst)) ha₃]
    have h := hasSum_lt (i := 0) (fun n ↦ (hterm n).le) (hterm 0)
      (hasSum_bfklChi_one_half_sub_bfklContourChi s)
      (hasSum_bfklChi_one_half_sub_bfklContourChi t)
    linarith
  refine ⟨?_, hlt⟩
  intro h
  rcases lt_trichotomy |ν| |μ| with hνμ | heq | hμν
  · exact hνμ
  · rcases abs_eq_abs.mp heq with heq | hneg
    · simp [heq] at h
    · simp [hneg] at h
  · exact (h.asymm (hlt hμν)).elim

/-- The contour characteristic function at `μ` is at most its value at `ν` exactly when
`|ν| ≤ |μ|`. -/
@[simp↓] theorem bfklContourChi_le_bfklContourChi_iff {μ ν : ℝ} :
    bfklContourChi μ ≤ bfklContourChi ν ↔ |ν| ≤ |μ| := by
  rw [← not_lt, bfklContourChi_lt_bfklContourChi_iff, not_lt]

/-- The contour characteristic function is bounded above by its value at the center. -/
@[simp↓] theorem bfklContourChi_le_bfklChi_one_half (ν : ℝ) :
    bfklContourChi ν ≤ bfklChi (1 / 2) := by
  rw [← bfklContourChi_zero, bfklContourChi_le_bfklContourChi_iff]
  simp

/-- The contour characteristic function is strictly below its central value exactly at nonzero
height. -/
@[simp↓] theorem bfklContourChi_lt_bfklChi_one_half_iff {ν : ℝ} :
    bfklContourChi ν < bfklChi (1 / 2) ↔ ν ≠ 0 := by
  rw [← bfklContourChi_zero, bfklContourChi_lt_bfklContourChi_iff]
  simp

/-- For nonnegative `αbar`, the maximum of `αbar χ(1/2 + iν)` is `4 αbar log 2` and is
attained at `ν = 0`. -/
theorem isGreatest_range_mul_bfklContourChi {αbar : ℝ} (hαbar : 0 ≤ αbar) :
    IsGreatest (range fun ν ↦ αbar * bfklContourChi ν) (4 * αbar * Real.log 2) := by
  rw [mul_comm 4 αbar, mul_assoc, ← bfklChi_one_half, ← bfklContourChi_zero]
  refine ⟨mem_range_self 0, ?_⟩
  rintro _ ⟨ν, rfl⟩
  rw [bfklContourChi_zero]
  exact mul_le_mul_of_nonneg_left (bfklContourChi_le_bfklChi_one_half ν) hαbar

/-- For nonnegative `αbar`, the supremum of `αbar χ(1/2 + iν)` over real `ν` is
`4 αbar log 2`. -/
theorem sSup_range_mul_bfklContourChi {αbar : ℝ} (hαbar : 0 ≤ αbar) :
    sSup (range fun ν ↦ αbar * bfklContourChi ν) = 4 * αbar * Real.log 2 :=
  (isGreatest_range_mul_bfklContourChi hαbar).csSup_eq

/-! ### Quadratic approximation at the contour maximum -/

/-- Bounds for the drop in the characteristic function from its value at the contour center.
With `c = 14 ζ(3)`, they are `c ν² / (1 + 4 ν²) ≤ χ(1/2) - χ(1/2 + iν) ≤ c ν²`. -/
theorem bfklChi_one_half_sub_bfklContourChi_bounds (ν : ℝ) :
    (14 * (riemannZeta 3).re) * (ν ^ 2 / (1 + 4 * ν ^ 2)) ≤
        bfklChi (1 / 2) - bfklContourChi ν ∧
      bfklChi (1 / 2) - bfklContourChi ν ≤ (14 * (riemannZeta 3).re) * ν ^ 2 := by
  have hgap := hasSum_bfklChi_one_half_sub_bfklContourChi ν
  have hquad : HasSum (fun n : ℕ ↦ 2 / (n + 1 / 2 : ℝ) ^ 3) (14 * (riemannZeta 3).re) := by
    convert (hasSum_one_div_nat_add_half_pow (k := 3) (by norm_num)).mul_left (2 : ℝ) using 1
    · ext n
      rw [← mul_div_assoc, mul_one]
    · norm_num [← mul_assoc]
  have hterm (n : ℕ) :
      2 * ν ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + ν ^ 2)) =
        (2 / (n + 1 / 2) ^ 3) * (ν ^ 2 / (1 + ν ^ 2 / (n + 1 / 2) ^ 2)) := by
    set a : ℝ := n + 1 / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have hdenom : 0 < 1 + ν ^ 2 / a ^ 2 := by positivity
    field_simp [ha.ne', hdenom]
  -- Bound the denominator factor using n + 1/2 ≥ 1/2.
  constructor
  · refine hasSum_le (fun n ↦ ?_) (hquad.mul_right _) hgap
    rw [hterm]
    have ha : (1 / 2 : ℝ) ≤ n + 1 / 2 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hinv : ν ^ 2 / (n + 1 / 2 : ℝ) ^ 2 ≤ 4 * ν ^ 2 := by
      calc
        _ ≤ ν ^ 2 / (1 / 2 : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (by linarith)) (by positivity)
  · refine hasSum_le (fun n ↦ ?_) hgap (hquad.mul_right _)
    rw [hterm]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (by positivity))) (by positivity)

/-- The quadratic approximation to the contour characteristic function has a quartic remainder
bounded by `56 ζ(3) ν⁴` on the entire contour. -/
theorem abs_bfklContourChi_sub_quadratic_le (ν : ℝ) :
    |bfklContourChi ν - (bfklChi (1 / 2) - (14 * (riemannZeta 3).re) * ν ^ 2)| ≤
      (56 * (riemannZeta 3).re) * ν ^ 4 := by
  obtain ⟨hl, hu⟩ := bfklChi_one_half_sub_bfklContourChi_bounds ν
  rw [abs_of_nonneg (by linarith)]
  calc
    _ ≤ (14 * (riemannZeta 3).re) * ν ^ 2 -
        (14 * (riemannZeta 3).re) * (ν ^ 2 / (1 + 4 * ν ^ 2)) := by linarith
    _ = ((56 * (riemannZeta 3).re) * ν ^ 4) / (1 + 4 * ν ^ 2) := by
      field_simp
      ring
    _ ≤ _ := by
      have hζ : 0 < (riemannZeta 3).re :=
        by simpa using riemannZeta_re_pos_of_one_lt (x := 3) (by norm_num)
      exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

end EpsilonEridani.QFT.SmallX
