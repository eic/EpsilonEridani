/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Sqrt

/-!
# The two Breit-Wigner conventions

Two constant-width Breit-Wigner denominators are in common use: the nonrelativistic
`M - √s - iΓ/2` and the relativistic `M² - s - iMΓ`. The same pair of numbers therefore names
two different poles in `√s`,

* `nonrelativisticPole M Γ = M - iΓ/2`, and
* `relativisticPole M Γ = √(M² - iMΓ)`, on the principal branch, which for `M > 0` has positive
  real part.

A table that prints `M` and `Γ` without saying which of these two denominators they belong to
leaves the pole mass undetermined by the *convention shift*

  `conventionShift M Γ = Re √(M² - iMΓ) - M`,

which is positive for every `M > 0` and `Γ ≠ 0`. This file proves the facts needed to decide,
for measured `M` and `Γ`, whether that shift is larger than the uncertainty quoted on `M`.
Breit-Wigner forms whose width depends on the energy, which are also in common use — notably
for the Z mass — are not covered here, and the convention shift is not the relevant discrepancy
for them.

For `M ≥ 0`, the comparison of the shift with a number `u ≥ 0` is exact and needs no square root:
`u < conventionShift M Γ` holds exactly when `(2 (M + u)² - M²)² < M² (M² + Γ²)`, a polynomial
inequality that is decidable on rationals. The shift is strictly increasing in `Γ ≥ 0` for fixed
`M > 0`, and strictly decreasing in `M` on `|Γ| ≤ 2M` for fixed `Γ ≠ 0`, so on a box of masses and
widths with `0 < Γ ≤ M` the comparison throughout the box reduces to the comparison at one corner.

The leading term of the shift is `Γ² / (8M)`, and for `M > 0` and `Γ ≠ 0` it is a strict upper
bound. The leading term lying below an uncertainty therefore bounds the shift, but the leading
term exceeding it proves nothing about the shift: for `M = 1 ± 0.11` and `Γ = 1` the leading term
exceeds `0.11` at every mass in the interval, while the shift itself does not.

## Main definitions

* `BreitWigner.nonrelativisticPole M Γ`: the pole `M - iΓ/2` of `M - √s - iΓ/2`.
* `BreitWigner.relativisticPole M Γ`: the pole `√(M² - iMΓ)` of `M² - s - iMΓ` in `√s`.
* `BreitWigner.conventionShift M Γ`: the difference of the real parts of the two poles.

## Main statements

* `BreitWigner.eq_relativisticPole_iff`: for `M ≠ 0` the relativistic pole is the unique zero of
  `M² - s - iMΓ` in `√s` with positive real part.
* `BreitWigner.re_relativisticPole`: the real part in closed form, for `M ≥ 0`.
* `BreitWigner.lt_re_relativisticPole`, `BreitWigner.im_relativisticPole_mem_Ioo`: for
  `M, Γ > 0` the relativistic pole has real part above `M` and imaginary part in `(-Γ/2, 0)`.
* `BreitWigner.lt_conventionShift_iff`, `BreitWigner.conventionShift_lt_iff`,
  `BreitWigner.conventionShift_le_iff`: the exact polynomial comparison with `u ≥ 0`, for `M ≥ 0`.
* `BreitWigner.strictMonoOn_conventionShift_right`,
  `BreitWigner.strictAntiOn_conventionShift_left`: the shift strictly increases with the width
  `Γ ≥ 0` for fixed `M > 0`, and strictly decreases with the mass on `|Γ| ≤ 2M` for fixed
  `Γ ≠ 0`.
* `BreitWigner.conventionShift_lt_sq_div`: for `M > 0` and `Γ ≠ 0` the shift is strictly below
  `Γ² / (8M)`.
* `BreitWigner.norm_relativisticPole_sub_le`, `BreitWigner.norm_relativisticPole_sub_le_of_le`:
  `√(M² - iMΓ) = M - iΓ/2 + Γ²/(8M) + R` with `‖R‖ ≤ 9 |Γ|³ / (128 M²)` for `|Γ| ≤ M`.
* `BreitWigner.conventionShift_one_right_le_and_lt_one_sq_div_of_mem_Icc`: the leading term
  exceeds `0.11` throughout `M ∈ [0.89, 1.11]` at `Γ = 1`, while the shift does not.

## References

* S. Willenbrock and G. Valencia, *On the definition of the Z-boson mass*, Phys. Lett. B259
  (1991) 373.
* A. Bohm and Y. Sato, *Relativistic resonances: their masses, widths, lifetimes, superposition,
  and causal evolution*, Phys. Rev. D71 (2005) 085018.
* Particle Data Group, *Review of Particle Physics* (2026), review "Resonances".
-/

public section

open Complex Set

namespace EpsilonEridani.Particles.Catalogue.BreitWigner

variable {M Γ u : ℝ}

/-! ### The two poles -/

/-- The pole `M - iΓ/2` in `√s` of the nonrelativistic Breit-Wigner denominator
`M - √s - iΓ/2`. -/
noncomputable def nonrelativisticPole (M Γ : ℝ) : ℂ := M - Γ / 2 * I

theorem nonrelativisticPole_def (M Γ : ℝ) : nonrelativisticPole M Γ = M - Γ / 2 * I := (rfl)

@[simp]
theorem re_nonrelativisticPole (M Γ : ℝ) : (nonrelativisticPole M Γ).re = M := by
  simp [nonrelativisticPole_def]

@[simp]
theorem im_nonrelativisticPole (M Γ : ℝ) : (nonrelativisticPole M Γ).im = -(Γ / 2) := by
  simp [nonrelativisticPole_def]

/-- The pole `√(M² - iMΓ)` in `√s` of the relativistic Breit-Wigner denominator `M² - s - iMΓ`,
on the principal branch of the square root. For `M > 0` this is the root with positive real
part. -/
noncomputable def relativisticPole (M Γ : ℝ) : ℂ := Complex.sqrt (M ^ 2 - M * Γ * I)

theorem relativisticPole_def (M Γ : ℝ) :
    relativisticPole M Γ = Complex.sqrt (M ^ 2 - M * Γ * I) := (rfl)

/-- The square of the relativistic pole is `M² - iMΓ`, so it is a zero of `M² - s - iMΓ` as a
function of `√s`. -/
@[simp]
theorem relativisticPole_sq (M Γ : ℝ) : relativisticPole M Γ ^ 2 = M ^ 2 - M * Γ * I :=
  Complex.sq_sqrt _

/-- For `M ≥ 0`, the real part of the relativistic pole in closed form. -/
theorem re_relativisticPole (hM : 0 ≤ M) (Γ : ℝ) :
    (relativisticPole M Γ).re = √((M * √(M ^ 2 + Γ ^ 2) + M ^ 2) / 2) := by
  have hnorm : ‖(M : ℂ) ^ 2 - M * Γ * I‖ = M * √(M ^ 2 + Γ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M * √(M ^ 2 + Γ ^ 2)),
      Complex.norm_eq_sqrt_sq_add_sq, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    simp [pow_two]
    ring
  rw [relativisticPole_def, Complex.sqrt_eq_real_add_ite, hnorm]
  split_ifs <;> simp [pow_two]

/-- For `M ≠ 0`, the real part of the relativistic pole is positive. -/
theorem re_relativisticPole_pos (hM : M ≠ 0) (Γ : ℝ) : 0 < (relativisticPole M Γ).re := by
  rw [relativisticPole_def, Complex.sqrt_re_pos_iff, mem_slitPlane_iff]
  left
  simpa [pow_two] using hM

/-- For `M ≠ 0`, the relativistic pole is the unique zero of `M² - s - iMΓ`, as a function of
`√s`, with positive real part. -/
theorem eq_relativisticPole_iff (hM : M ≠ 0) {z : ℂ} :
    z = relativisticPole M Γ ↔ z ^ 2 = M ^ 2 - M * Γ * I ∧ 0 < z.re := by
  have hpos := re_relativisticPole_pos hM Γ
  refine ⟨?_, fun ⟨hz, hre⟩ => ?_⟩
  · rintro rfl
    exact ⟨relativisticPole_sq M Γ, hpos⟩
  · rw [← relativisticPole_sq, sq_eq_sq_iff_eq_or_eq_neg] at hz
    refine hz.resolve_right ?_
    rintro rfl
    rw [neg_re] at hre
    linarith

/-! ### The convention shift -/

/-- The *convention shift*: the real part of the relativistic pole minus that of the
nonrelativistic one, `Re √(M² - iMΓ) - M`. It is the amount by which the pole mass changes when
the same Breit-Wigner parameters are read against the other denominator. -/
noncomputable def conventionShift (M Γ : ℝ) : ℝ := (relativisticPole M Γ).re - M

theorem conventionShift_def (M Γ : ℝ) :
    conventionShift M Γ = (relativisticPole M Γ).re - M := (rfl)

/-- The convention shift is the difference of the real parts of the two poles. -/
theorem conventionShift_eq_re_sub_re (M Γ : ℝ) :
    conventionShift M Γ = (relativisticPole M Γ).re - (nonrelativisticPole M Γ).re := by
  simp [conventionShift_def]

/-- For `M ≥ 0`, the convention shift in closed form. -/
theorem conventionShift_eq_sqrt_sub (hM : 0 ≤ M) (Γ : ℝ) :
    conventionShift M Γ = √((M * √(M ^ 2 + Γ ^ 2) + M ^ 2) / 2) - M := by
  rw [conventionShift_def, re_relativisticPole hM]

/-- The facts shared by the two polynomial comparisons of the shift with `u ≥ 0`, for `M ≥ 0`: the
polynomial side `2 (M + u)² - M²` is nonnegative, and `M √(M² + Γ²)` squares to `M² (M² + Γ²)`. -/
private theorem comparison_aux (hM : 0 ≤ M) (hu : 0 ≤ u) :
    0 ≤ 2 * (M + u) ^ 2 - M ^ 2 ∧ (M * √(M ^ 2 + Γ ^ 2)) ^ 2 = M ^ 2 * (M ^ 2 + Γ ^ 2) :=
  ⟨by nlinarith, by rw [mul_pow, Real.sq_sqrt (by positivity)]⟩

/-- For `M ≥ 0`, the convention shift exceeds `u ≥ 0` exactly when a polynomial inequality holds;
no square root is approximated, and on rational `M`, `Γ` and `u` the comparison is decidable. -/
theorem lt_conventionShift_iff (hM : 0 ≤ M) (hu : 0 ≤ u) :
    u < conventionShift M Γ ↔ (2 * (M + u) ^ 2 - M ^ 2) ^ 2 < M ^ 2 * (M ^ 2 + Γ ^ 2) := by
  obtain ⟨hP, hS2⟩ := comparison_aux (Γ := Γ) hM hu
  rw [conventionShift_eq_sqrt_sub hM, lt_sub_iff_add_lt', Real.lt_sqrt (by positivity), ← hS2,
    pow_lt_pow_iff_left₀ hP (by positivity) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- For `M ≥ 0`, the convention shift is below `u ≥ 0` exactly when a polynomial inequality
holds. -/
theorem conventionShift_lt_iff (hM : 0 ≤ M) (hu : 0 ≤ u) :
    conventionShift M Γ < u ↔ M ^ 2 * (M ^ 2 + Γ ^ 2) < (2 * (M + u) ^ 2 - M ^ 2) ^ 2 := by
  obtain ⟨hP, hS2⟩ := comparison_aux (Γ := Γ) hM hu
  rw [conventionShift_eq_sqrt_sub hM, sub_lt_iff_lt_add',
    Real.sqrt_lt (by positivity) (by positivity), ← hS2,
    pow_lt_pow_iff_left₀ (by positivity) hP two_ne_zero]
  constructor <;> intro h <;> linarith

/-- For `M ≥ 0`, the convention shift is at most `u ≥ 0` exactly when a polynomial inequality
holds. -/
theorem conventionShift_le_iff (hM : 0 ≤ M) (hu : 0 ≤ u) :
    conventionShift M Γ ≤ u ↔ M ^ 2 * (M ^ 2 + Γ ^ 2) ≤ (2 * (M + u) ^ 2 - M ^ 2) ^ 2 := by
  rw [← not_lt, lt_conventionShift_iff hM hu, not_lt]

/-- The convention shift is nonnegative. -/
theorem conventionShift_nonneg (M Γ : ℝ) : 0 ≤ conventionShift M Γ := by
  rcases lt_or_ge M 0 with hM | hM
  · -- The principal square root has nonnegative real part.
    rw [conventionShift_def, relativisticPole_def]
    linarith [Complex.sqrt_re_nonneg ((M : ℂ) ^ 2 - M * Γ * I)]
  rw [conventionShift_eq_sqrt_sub hM, sub_nonneg, Real.le_sqrt hM (by positivity)]
  have : M ≤ √(M ^ 2 + Γ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  nlinarith

/-- For `M > 0` and `Γ ≠ 0` the convention shift is positive. -/
theorem conventionShift_pos (hM : 0 < M) (hΓ : Γ ≠ 0) : 0 < conventionShift M Γ := by
  rw [lt_conventionShift_iff hM.le le_rfl]
  nlinarith [pow_pos hM 2, sq_pos_of_ne_zero hΓ]

/-- For `M > 0` the convention shift vanishes exactly at zero width. -/
@[simp]
theorem conventionShift_eq_zero_iff (hM : 0 < M) : conventionShift M Γ = 0 ↔ Γ = 0 := by
  refine ⟨fun h => by_contra fun hΓ => (conventionShift_pos hM hΓ).ne' h, ?_⟩
  rintro rfl
  exact le_antisymm ((conventionShift_le_iff hM.le le_rfl).2 (le_of_eq (by ring)))
    (conventionShift_nonneg M 0)

/-- The real part of the relativistic pole is at least `M`. -/
theorem le_re_relativisticPole (M Γ : ℝ) : M ≤ (relativisticPole M Γ).re := by
  simpa [conventionShift_def] using conventionShift_nonneg M Γ

/-- For `M > 0` and `Γ ≠ 0` the real part of the relativistic pole exceeds `M`. -/
theorem lt_re_relativisticPole (hM : 0 < M) (hΓ : Γ ≠ 0) : M < (relativisticPole M Γ).re := by
  simpa [conventionShift_def] using conventionShift_pos hM hΓ

/-- The imaginary part of the relativistic pole in terms of its real part. -/
theorem im_relativisticPole (M Γ : ℝ) :
    (relativisticPole M Γ).im = -(M * Γ) / (2 * (relativisticPole M Γ).re) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [relativisticPole_def]
  have h := congrArg Complex.im (relativisticPole_sq M Γ)
  simp only [pow_two, mul_im, sub_im, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h
  have hre := (re_relativisticPole_pos hM Γ).ne'
  field_simp
  linarith

/-- For `M, Γ > 0` the imaginary part of the relativistic pole lies strictly between `-Γ/2` and
zero. -/
theorem im_relativisticPole_mem_Ioo (hM : 0 < M) (hΓ : 0 < Γ) :
    (relativisticPole M Γ).im ∈ Ioo (-Γ / 2) 0 := by
  have hlt := lt_re_relativisticPole hM hΓ.ne'
  have hre : 0 < (relativisticPole M Γ).re := hM.trans hlt
  rw [im_relativisticPole]
  constructor
  · rw [div_lt_div_iff₀ two_pos (by positivity)]
    nlinarith [mul_pos hM hΓ]
  · exact div_neg_of_neg_of_pos (by simpa using mul_pos hM hΓ) (by positivity)

/-! ### Monotonicity -/

/-- At fixed positive mass, the convention shift is strictly increasing in the width `Γ ≥ 0`. -/
theorem strictMonoOn_conventionShift_right (hM : 0 < M) :
    StrictMonoOn (conventionShift M) (Ici 0) := by
  intro Γ₁ hΓ₁ Γ₂ _ h
  rw [conventionShift_eq_sqrt_sub hM.le, conventionShift_eq_sqrt_sub hM.le]
  have : Γ₁ ^ 2 < Γ₂ ^ 2 := pow_lt_pow_left₀ h hΓ₁ two_ne_zero
  gcongr

/-- The derivative in the mass of the closed form `√((M √(M² + Γ²) + M²) / 2) - M` of the
convention shift, at `M > 0`. -/
private theorem hasDerivAt_conventionShift_aux (hM : 0 < M) (Γ : ℝ) :
    HasDerivAt (fun M => √((M * √(M ^ 2 + Γ ^ 2) + M ^ 2) / 2) - M)
      ((√(M ^ 2 + Γ ^ 2) + M) ^ 2 / (2 * √(M ^ 2 + Γ ^ 2)) /
        (2 * √((M * √(M ^ 2 + Γ ^ 2) + M ^ 2) / 2)) - 1) M := by
  have hS0 : 0 < √(M ^ 2 + Γ ^ 2) := by positivity
  have hS : HasDerivAt (fun M => √(M ^ 2 + Γ ^ 2)) (2 * M / (2 * √(M ^ 2 + Γ ^ 2))) M := by
    simpa using ((hasDerivAt_pow 2 M).add_const (Γ ^ 2)).sqrt (by positivity)
  have hA : HasDerivAt (fun M => (M * √(M ^ 2 + Γ ^ 2) + M ^ 2) / 2)
      ((√(M ^ 2 + Γ ^ 2) + M) ^ 2 / (2 * √(M ^ 2 + Γ ^ 2))) M := by
    convert (((hasDerivAt_id' M).mul hS).add (hasDerivAt_pow 2 M)).div_const 2 using 1
    field_simp
    ring
  exact (hA.sqrt (by positivity)).sub (hasDerivAt_id' M)

/-- The inequality behind the mass monotonicity of the shift: for `S = √(M² + Γ²)` with
`0 < Γ² < 4M²`, `(S + M)³ < 8 M S²`. -/
private theorem add_pow_three_lt_aux {S : ℝ} (hM : 0 < M) (hS : 0 ≤ S)
    (hS2 : S ^ 2 = M ^ 2 + Γ ^ 2) (hΓ : Γ ≠ 0) (hΓM : Γ ^ 2 < 4 * M ^ 2) :
    (S + M) ^ 3 < 8 * M * S ^ 2 := by
  have hMS : M < S := by nlinarith [sq_pos_of_ne_zero hΓ]
  -- `(S + M)³ - 8 M S² = (S - M) (Γ² - 4 S M)`, and `Γ² < 4 M² < 4 S M`.
  nlinarith [mul_pos (sub_pos.2 hMS) (hM.trans hMS)]

/-- At fixed nonzero width, the convention shift is strictly decreasing in the mass on
`|Γ| ≤ 2M`. In particular it is strictly decreasing on `|Γ| ≤ M`. -/
theorem strictAntiOn_conventionShift_left (hΓ : Γ ≠ 0) :
    StrictAntiOn (conventionShift · Γ) (Ici (|Γ| / 2)) := by
  have hΓ' : 0 < |Γ| := abs_pos.2 hΓ
  have hpos : ∀ M ∈ Ici (|Γ| / 2), 0 < M := fun M hM => lt_of_lt_of_le (by positivity) hM
  refine StrictAntiOn.congr ?_ fun M hM => (conventionShift_eq_sqrt_sub (hpos M hM).le Γ).symm
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _) (by fun_prop)
    (fun M hM => (hasDerivAt_conventionShift_aux
      (hpos M (interior_subset hM)) Γ).hasDerivWithinAt) ?_
  rw [interior_Ici]
  intro M hM
  have hM0 := hpos M (le_of_lt hM)
  set S := √(M ^ 2 + Γ ^ 2)
  have hS0 : 0 < S := by positivity
  have hΓM : Γ ^ 2 < 4 * M ^ 2 := by
    have : |Γ| < 2 * M := by linarith [mem_Ioi.1 hM]
    nlinarith [sq_abs Γ, abs_nonneg Γ]
  have key := add_pow_three_lt_aux hM0 hS0.le (Real.sq_sqrt (by positivity)) hΓ hΓM
  have hR2 : √((M * S + M ^ 2) / 2) ^ 2 = (M * S + M ^ 2) / 2 := Real.sq_sqrt (by positivity)
  rw [sub_neg, div_lt_one (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, hR2, div_pow, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (add_pos hS0 hM0) hS0]

/-! ### The leading term -/

/-- For `M > 0` and `Γ ≠ 0`, the leading term `Γ² / (8M)` of the convention shift is a strict
upper bound for it. An interval for the leading term lying above an uncertainty therefore
certifies nothing about the shift. -/
theorem conventionShift_lt_sq_div (hM : 0 < M) (hΓ : Γ ≠ 0) :
    conventionShift M Γ < Γ ^ 2 / (8 * M) := by
  rw [conventionShift_lt_iff hM.le (by positivity)]
  have hexp : 2 * (M + Γ ^ 2 / (8 * M)) ^ 2 - M ^ 2 =
      M ^ 2 + Γ ^ 2 / 2 + (Γ ^ 2) ^ 2 / (32 * M ^ 2) := by
    field_simp
    ring
  rw [hexp]
  have h1 : 0 ≤ (Γ ^ 2) ^ 2 / (32 * M ^ 2) := by positivity
  have h2 : 0 < Γ ^ 2 := sq_pos_of_ne_zero hΓ
  nlinarith [sq_nonneg M]

/-- For `M > 0`, the expansion `√(M² - iMΓ) = M - iΓ/2 + Γ²/(8M) + R` of the relativistic pole
about the nonrelativistic one, with the remainder bounded for every width. -/
theorem norm_relativisticPole_sub_le (hM : 0 < M) (Γ : ℝ) :
    ‖relativisticPole M Γ - (nonrelativisticPole M Γ + (Γ ^ 2 / (8 * M) : ℝ))‖ ≤
      |Γ| ^ 3 / (16 * M ^ 2) + Γ ^ 4 / (128 * M ^ 3) := by
  set a : ℝ := Γ ^ 2 / (8 * M) with ha
  set w := relativisticPole M Γ
  set c := nonrelativisticPole M Γ + (a : ℂ)
  have ha0 : 0 ≤ a := by positivity
  -- `w² - c² = -a² + i a Γ`, since `2 M a = Γ² / 4`.
  have hsq : (w - c) * (w + c) = -(a : ℂ) ^ 2 + a * Γ * I := by
    have h₀ : (2 : ℂ) * M * a = Γ ^ 2 / 4 := by
      rw [ha]
      push_cast
      field_simp
      ring
    have : (w - c) * (w + c) = w ^ 2 - c ^ 2 := by ring
    rw [this, relativisticPole_sq]
    simp only [c, nonrelativisticPole_def]
    linear_combination (-(Γ : ℂ) ^ 2 / 4) * I_sq - h₀
  -- `‖w + c‖ ≥ Re (w + c) ≥ 2 M`.
  have hre : 2 * M ≤ ‖w + c‖ := by
    refine le_trans ?_ (re_le_norm _)
    have := le_re_relativisticPole M Γ
    simp only [add_re, re_nonrelativisticPole, ofReal_re, c]
    linarith
  have hnorm : ‖w - c‖ * ‖w + c‖ ≤ a ^ 2 + a * |Γ| := by
    rw [← norm_mul, hsq]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [abs_of_nonneg ha0]
  have hc : 0 < ‖w + c‖ := by linarith
  have hbound : a ^ 2 + a * |Γ| = (|Γ| ^ 3 / (16 * M ^ 2) + Γ ^ 4 / (128 * M ^ 3)) * (2 * M) := by
    rw [ha, pow_succ |Γ|, sq_abs]
    field_simp
    ring
  rw [← le_div_iff₀ hc, hbound] at hnorm
  refine hnorm.trans ?_
  rw [div_le_iff₀ hc]
  gcongr

/-- For `|Γ| ≤ M` the remainder of the expansion `√(M² - iMΓ) = M - iΓ/2 + Γ²/(8M) + R` is of
third order: `‖R‖ ≤ 9 |Γ|³ / (128 M²)`. -/
theorem norm_relativisticPole_sub_le_of_le (hΓ : |Γ| ≤ M) :
    ‖relativisticPole M Γ - (nonrelativisticPole M Γ + (Γ ^ 2 / (8 * M) : ℝ))‖ ≤
      9 * |Γ| ^ 3 / (128 * M ^ 2) := by
  rcases ((abs_nonneg Γ).trans hΓ).eq_or_lt with hM | hM
  · -- At `M = 0` the hypothesis forces `Γ = 0`, and both poles vanish.
    have hΓ0 : Γ = 0 := abs_eq_zero.1 (le_antisymm (hM ▸ hΓ) (abs_nonneg Γ))
    simp [← hM, hΓ0, relativisticPole_def, nonrelativisticPole_def]
  refine (norm_relativisticPole_sub_le hM Γ).trans ?_
  have h4 : Γ ^ 4 = |Γ| ^ 3 * |Γ| := by
    rw [← pow_succ, ← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Γ ^ 4)]
  rw [h4]
  have : |Γ| ^ 3 * |Γ| / (128 * M ^ 3) ≤ |Γ| ^ 3 / (128 * M ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_nonneg (abs_nonneg Γ) 3
    nlinarith [mul_le_mul_of_nonneg_left hΓ this, pow_pos hM 2]
  calc |Γ| ^ 3 / (16 * M ^ 2) + |Γ| ^ 3 * |Γ| / (128 * M ^ 3)
      ≤ |Γ| ^ 3 / (16 * M ^ 2) + |Γ| ^ 3 / (128 * M ^ 2) := by gcongr
    _ = 9 * |Γ| ^ 3 / (128 * M ^ 2) := by
        field_simp
        ring

/-! ### The leading term exceeding an uncertainty proves nothing -/

/-- The shift at `M = Γ = 1` is below `0.0987`. -/
theorem conventionShift_one_one_lt : conventionShift 1 1 < 0.0987 := by
  rw [conventionShift_lt_iff zero_le_one (by norm_num)]
  norm_num

/-- For `M = 1 ± 0.11` and `Γ = 1` the leading term `Γ² / (8M)` exceeds the mass uncertainty
`0.11` at every mass in the interval, while the convention shift does not exceed it at any. -/
theorem conventionShift_one_right_le_and_lt_one_sq_div_of_mem_Icc (hM : M ∈ Icc (0.89 : ℝ) 1.11) :
    conventionShift M 1 ≤ 0.11 ∧ 0.11 < 1 ^ 2 / (8 * M) := by
  obtain ⟨h₁, h₂⟩ := hM
  have hM0 : 0 < M := by linarith
  refine ⟨(conventionShift_le_iff hM0.le (by norm_num)).2 ?_, ?_⟩
  · -- The difference of the two sides is `0.88 M³ - 0.758 M² + 0.021296 M + 0.00058564`, and
    -- `M² (0.88 M - 0.758) ≥ 0` because `M ≥ 0.89 > 0.758 / 0.88`.
    nlinarith [mul_nonneg (mul_nonneg hM0.le hM0.le) (by linarith : (0 : ℝ) ≤ 0.88 * M - 0.758)]
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith

end EpsilonEridani.Particles.Catalogue.BreitWigner
