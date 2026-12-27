/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.CharacteristicFunction
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues

/-!
# The BFKL characteristic function on the forward Mellin contour

On the contour `γ = 1/2 + iν`, the leading-order characteristic function is real and strictly
decreases with `|ν|`. Its maximum is `4 log 2` at `ν = 0`, which determines the largest
exponential rate of the forward spectral multiplier. The Gauss series gives both a uniform
gap outside each neighborhood of the maximum and a quadratic approximation with an explicit
quartic error, for controlling the inverse Mellin integral at large rapidity.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, chapter 3, for the BFKL
spectral representation. The series proof uses Tau Ceti's `Complex.hasSum_gaussSeries`
and `Complex.hasSum_polygamma`.
-/

public section

open Complex Set

namespace EpsilonEridani.QFT.SmallX

/-- The real value of the leading-order BFKL characteristic function on `Re γ = 1/2`
at contour height `ν`. -/
noncomputable def bfklContourChi (ν : ℝ) : ℝ :=
  (2 * digamma 1 - digamma (1 / 2 + ν * I) - digamma (1 / 2 - ν * I)).re

private theorem hasSum_bfklContourChi_complex_gap (ν : ℝ) :
    HasSum (fun n : ℕ ↦ ((2 * ν ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + ν ^ 2)) : ℝ) : ℂ))
      ((bfklChi (1 / 2) : ℂ) -
        (2 * digamma 1 - digamma (1 / 2 + ν * I) - digamma (1 / 2 - ν * I))) := by
  let z (t : ℝ) : ℂ := 1 / 2 + t * I
  have hz (t : ℝ) : (z t).re = 1 / 2 := by norm_num [z, mul_re]
  have h (t : ℝ) :=
    hasSum_gaussSeries (s := z t) (ne_neg_natCast_of_re_pos (by rw [hz]; norm_num))
  -- Subtract the central values before summing so the Euler constants cancel.
  have hneg : z (-ν) = 1 / 2 - ν * I := by simp [z, sub_eq_add_neg]
  have hzero : z 0 = 1 / 2 := by simp [z]
  have hsum := ((h ν).add (h (-ν))).sub ((h 0).add (h 0))
  rw [hneg, hzero] at hsum
  rw [ofReal_bfklChi]
  push_cast
  rw [sub_half]
  convert hsum using 1
  · ext n
    let a : ℝ := n + 1 / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have hap : (a : ℂ) + ν * I ≠ 0 := by
      apply ne_of_apply_ne re
      simpa [mul_re] using ha.ne'
    have ham : (a : ℂ) - ν * I ≠ 0 := by
      apply ne_of_apply_ne re
      simpa [mul_re] using ha.ne'
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hd : ((a ^ 2 + ν ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hterm :
        2 * (ν : ℂ) ^ 2 / ((a : ℂ) * ((a : ℂ) ^ 2 + (ν : ℂ) ^ 2)) =
          1 / (a : ℂ) + 1 / (a : ℂ) - 1 / ((a : ℂ) + ν * I) - 1 / ((a : ℂ) - ν * I) := by
      push_cast at hd
      field_simp [ha', hap, ham, hd]
      linear_combination (2 * (a : ℂ) ^ 2 * (ν : ℂ) ^ 2) * I_sq
    have hadd : (z ν + n) = (a : ℂ) + ν * I := by push_cast [a, z]; ring
    have hsub : ((1 / 2 : ℂ) - ν * I + n) = (a : ℂ) - ν * I := by push_cast [a]; ring
    have hhalf : ((1 / 2 : ℂ) + n) = (a : ℂ) := by push_cast [a]; ring
    rw [hadd, hsub, hhalf]
    calc
      _ = 1 / (a : ℂ) + 1 / (a : ℂ) - 1 / ((a : ℂ) + ν * I) - 1 / ((a : ℂ) - ν * I) := by
        simpa [a] using hterm
      _ = _ := by ring
  · ring

/-- The complex digamma formula on the forward Mellin contour equals the real contour value. -/
theorem ofReal_bfklContourChi (ν : ℝ) :
    (bfklContourChi ν : ℂ) =
      2 * digamma 1 - digamma (1 / 2 + ν * I) - digamma (1 / 2 - ν * I) := by
  have h := hasSum_bfklContourChi_complex_gap ν
  have hre := hasSum_re h
  simp only [ofReal_re, sub_re] at hre
  rw [← hasSum_ofReal] at hre
  have heq := h.unique hre
  rw [ofReal_sub] at heq
  exact (sub_right_inj.mp heq).symm

/-- The loss from the central contour value is a convergent sum of nonnegative terms. -/
theorem hasSum_bfklChi_one_half_sub_bfklContourChi (ν : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * ν ^ 2 / ((n + 1 / 2) * ((n + 1 / 2) ^ 2 + ν ^ 2)))
      (bfklChi (1 / 2) - bfklContourChi ν) := by
  simpa only [ofReal_re, sub_re, bfklContourChi] using
    hasSum_re (hasSum_bfklContourChi_complex_gap ν)

/-- The contour characteristic function is continuous in the contour height. -/
@[fun_prop] theorem continuous_bfklContourChi : Continuous bfklContourChi := by
  have hp := continuous_digamma_ofReal_add_mul_I (σ := 1 / 2) (by norm_num)
  have hm := hp.comp continuous_neg
  simp only [Function.comp_def, ofReal_neg, neg_mul, ← sub_eq_add_neg] at hm
  push_cast at hp hm
  have hc : Continuous (fun _ : ℝ ↦ (2 * digamma 1 : ℂ)) := continuous_const
  exact continuous_re.comp ((hc.fun_sub hp).fun_sub hm)

/-- At zero height the contour meets the real axis at `γ = 1/2`. -/
@[simp] theorem bfklContourChi_zero : bfklContourChi 0 = bfklChi (1 / 2) := by
  apply ofReal_injective
  rw [ofReal_bfklContourChi, ofReal_bfklChi]
  norm_num

/-- Opposite heights give the same contour eigenvalue. -/
@[simp] theorem bfklContourChi_neg (ν : ℝ) : bfklContourChi (-ν) = bfklContourChi ν := by
  apply ofReal_injective
  simp only [ofReal_bfklContourChi, ofReal_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The eigenvalue on the contour decreases strictly with distance from its center. -/
theorem bfklContourChi_lt_bfklContourChi_iff {μ ν : ℝ} :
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

/-- All heights outside radius `δ` have eigenvalue at most the value at `δ`. -/
theorem bfklContourChi_le_bfklContourChi_iff {μ ν : ℝ} :
    bfklContourChi μ ≤ bfklContourChi ν ↔ |ν| ≤ |μ| := by
  rw [← not_lt, bfklContourChi_lt_bfklContourChi_iff, not_lt]

/-- At nonnegative coupling the largest growth exponent on the forward Mellin contour is
the hard Pomeron intercept `4 αbar log 2`. -/
theorem sSup_range_mul_bfklContourChi {αbar : ℝ} (hαbar : 0 ≤ αbar) :
    sSup (range fun ν ↦ αbar * bfklContourChi ν) = 4 * αbar * Real.log 2 := by
  have hmax :
      IsGreatest (range fun ν ↦ αbar * bfklContourChi ν) (αbar * bfklContourChi 0) := by
    refine ⟨mem_range_self 0, ?_⟩
    rintro _ ⟨ν, rfl⟩
    exact mul_le_mul_of_nonneg_left
      (bfklContourChi_le_bfklContourChi_iff.2 (by simp)) hαbar
  rw [hmax.csSup_eq, bfklContourChi_zero, bfklChi_one_half]
  ring

/-! ### Quadratic approximation at the contour maximum -/

private theorem hasSum_bfklContourChi_quadraticCoeff :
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

/-- Bounds for the loss in eigenvalue from the contour center. With
`c = 14 ζ(3)`, they are `c ν² / (1 + 4 ν²) ≤ χ(1/2) - χ(1/2 + iν) ≤ c ν²`. -/
theorem bfklContourChi_gap_bounds (ν : ℝ) :
    (14 * (riemannZeta 3).re) * (ν ^ 2 / (1 + 4 * ν ^ 2)) ≤
        bfklChi (1 / 2) - bfklContourChi ν ∧
      bfklChi (1 / 2) - bfklContourChi ν ≤ (14 * (riemannZeta 3).re) * ν ^ 2 := by
  have hgap := hasSum_bfklChi_one_half_sub_bfklContourChi ν
  have hquad := hasSum_bfklContourChi_quadraticCoeff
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
  obtain ⟨hl, hu⟩ := bfklContourChi_gap_bounds ν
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
