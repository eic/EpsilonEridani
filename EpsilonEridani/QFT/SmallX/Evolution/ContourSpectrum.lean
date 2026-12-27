/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.CharacteristicFunction
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.SpecialValuesExtensions
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# The BFKL characteristic function on the forward Mellin contour

On the contour `γ = 1/2 + iν`, the leading-order characteristic function is real and strictly
decreases with `|ν|`. Its maximum is `4 log 2` at `ν = 0`, which determines the largest
exponential rate of the forward spectral multiplier. The Gauss series gives both a uniform
gap outside each neighborhood of the maximum and a quadratic approximation with an explicit
quartic error, for controlling the inverse Mellin integral at large rapidity.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, chapter 3, for the BFKL
spectral representation. The reality and series proofs use Tau Ceti's `Complex.digamma_conj`
and `Complex.hasSum_gaussSeries`.
-/

public section

open Complex Set
open scoped ComplexConjugate

namespace EpsilonEridani.QFT.SmallX

/-- The real value of the leading-order BFKL characteristic function on `Re γ = 1/2`
at contour height `ν`. -/
noncomputable def bfklContourChi (ν : ℝ) : ℝ :=
  (bfklChiComplex (1 / 2 + ν * I)).re

private theorem one_sub_half_add_mul_I (ν : ℝ) :
    (1 - (1 / 2 + ν * I) : ℂ) = conj (1 / 2 + ν * I) := by
  apply Complex.ext <;> norm_num [mul_re, mul_im]

/-- The complex BFKL characteristic function on the forward Mellin contour is real
and equals `bfklContourChi ν`. -/
theorem ofReal_bfklContourChi (ν : ℝ) :
    (bfklContourChi ν : ℂ) = bfklChiComplex (1 / 2 + ν * I) := by
  apply conj_eq_iff_re.mp
  rw [bfklChiComplex_def, one_sub_half_add_mul_I, digamma_conj]
  have h₁ : conj (digamma 1) = digamma 1 := by rw [← digamma_conj, map_one]
  simp only [map_sub, map_mul, map_ofNat, h₁, conj_conj]
  ring

/-- At zero height the contour meets the real axis at `γ = 1/2`. -/
@[simp] theorem bfklContourChi_zero : bfklContourChi 0 = bfklChi (1 / 2) := by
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
  have hp := continuous_digamma_ofReal_add_mul_I (σ := 1 / 2) (by norm_num)
  have hm := hp.comp continuous_neg
  simp only [Function.comp_def, ofReal_neg, neg_mul, ← sub_eq_add_neg] at hm
  push_cast at hp hm
  have hc : Continuous (fun _ : ℝ ↦ (2 * digamma 1 : ℂ)) := continuous_const
  unfold bfklContourChi
  simpa only [Function.comp_def, bfklChiComplex_def, sub_add_eq_sub_sub, sub_half]
    using continuous_re.comp ((hc.fun_sub hp).fun_sub hm)

/-- Opposite heights give the same contour eigenvalue. -/
@[simp] theorem bfklContourChi_neg (ν : ℝ) : bfklContourChi (-ν) = bfklContourChi ν := by
  apply ofReal_injective
  rw [ofReal_bfklContourChi, ofReal_bfklContourChi, ← bfklChiComplex_one_sub (1 / 2 + ν * I)]
  rw [ofReal_neg, neg_mul, sub_add_eq_sub_sub, sub_half, sub_eq_add_neg]

/-- The eigenvalue on the contour decreases strictly with distance from its center. -/
@[simp] theorem bfklContourChi_lt_bfklContourChi_iff {μ ν : ℝ} :
    bfklContourChi μ < bfklContourChi ν ↔ |ν| < |μ| := by
  have hlt : ∀ {s t : ℝ}, |s| < |t| → bfklContourChi t < bfklContourChi s := by
    intro s t hst
    have hterm (n : ℕ) :
        2 * s ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + s ^ 2)) <
        2 * t ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + t ^ 2)) := by
      set a : ℝ := n + 1 / 2
      have ha : 0 < a := by dsimp [a]; positivity
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_pos (sub_pos.mpr (sq_lt_sq.mpr hst)) (show 0 < 2 * a ^ 3 by positivity)]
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

/-- The contour eigenvalue at `μ` is at most that at `ν` exactly when `|ν| ≤ |μ|`. -/
@[simp] theorem bfklContourChi_le_bfklContourChi_iff {μ ν : ℝ} :
    bfklContourChi μ ≤ bfklContourChi ν ↔ |ν| ≤ |μ| := by
  rw [← not_lt, bfklContourChi_lt_bfklContourChi_iff, not_lt]

/-- The contour eigenvalue is bounded above by its value at the center. -/
theorem bfklContourChi_le_bfklChi_one_half (ν : ℝ) : bfklContourChi ν ≤ bfklChi (1 / 2) := by
  rw [← bfklContourChi_zero, bfklContourChi_le_bfklContourChi_iff]
  simp

/-- The contour eigenvalue is strictly below its central value exactly at nonzero height. -/
theorem bfklContourChi_lt_bfklChi_one_half_iff {ν : ℝ} :
    bfklContourChi ν < bfklChi (1 / 2) ↔ ν ≠ 0 := by
  rw [← bfklContourChi_zero, bfklContourChi_lt_bfklContourChi_iff]
  simp

/-- At nonnegative coupling the forward contour attains its largest growth exponent at the center,
where it equals the hard Pomeron intercept `4 αbar log 2`. -/
theorem isGreatest_range_mul_bfklContourChi {αbar : ℝ} (hαbar : 0 ≤ αbar) :
    IsGreatest (range fun ν ↦ αbar * bfklContourChi ν) (4 * αbar * Real.log 2) := by
  rw [mul_comm 4 αbar, mul_assoc, ← bfklChi_one_half, ← bfklContourChi_zero]
  refine ⟨mem_range_self 0, ?_⟩
  rintro _ ⟨ν, rfl⟩
  rw [bfklContourChi_zero]
  exact mul_le_mul_of_nonneg_left (bfklContourChi_le_bfklChi_one_half ν) hαbar

/-- The supremum of the forward contour growth exponents at nonnegative coupling is
`4 αbar log 2`. -/
theorem sSup_range_mul_bfklContourChi {αbar : ℝ} (hαbar : 0 ≤ αbar) :
    sSup (range fun ν ↦ αbar * bfklContourChi ν) = 4 * αbar * Real.log 2 :=
  (isGreatest_range_mul_bfklContourChi hαbar).csSup_eq

/-! ### Quadratic approximation at the contour maximum -/

/-- Bounds for the loss in eigenvalue from the contour center. With
`c = 14 ζ(3)`, they are `c ν² / (1 + 4 ν²) ≤ χ(1/2) - χ(1/2 + iν) ≤ c ν²`. -/
theorem bfklChi_one_half_sub_bfklContourChi_bounds (ν : ℝ) :
    (14 * (riemannZeta 3).re) * (ν ^ 2 / (1 + 4 * ν ^ 2)) ≤
        bfklChi (1 / 2) - bfklContourChi ν ∧
      bfklChi (1 / 2) - bfklContourChi ν ≤ (14 * (riemannZeta 3).re) * ν ^ 2 := by
  have hgap := hasSum_bfklChi_one_half_sub_bfklContourChi ν
  have hquad := hasSum_two_div_nat_add_half_pow_three
  have hterm (n : ℕ) :
      2 * ν ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + ν ^ 2)) =
        (2 / (n + 1 / 2) ^ 3) * (ν ^ 2 / (1 + ν ^ 2 / (n + 1 / 2) ^ 2)) := by
    set a : ℝ := n + 1 / 2
    have ha : 0 < a := by dsimp [a]; positivity
    field_simp [ha.ne', show 0 < 1 + ν ^ 2 / a ^ 2 by positivity]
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

/-- The quadratic approximation to the contour eigenvalue has a quartic remainder bounded by
`56 ζ(3) ν⁴`. The bound is valid on the entire contour. -/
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
