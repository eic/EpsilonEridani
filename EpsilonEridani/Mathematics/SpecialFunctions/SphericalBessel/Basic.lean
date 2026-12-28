/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import EpsilonEridani.Mathematics.Calculus.EvenFunction
public import EpsilonEridani.Mathematics.Topology.Algebra.GroupWithZero
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Spherical Bessel functions of the first kind

The spherical Bessel function of the first kind of order `l` is given by the Rayleigh formula

  `j_l(x) = x ^ l * (-(1 / x) d/dx) ^ l (sin x / x)`.

The function `sin x / x` is `Real.sinc`. The iterates of `-(1 / x) d/dx` are taken with the
operator `f ↦ -dslope (deriv f) 0`, which maps analytic functions to analytic functions
(`AnalyticAt.dslope`), so every iterate, and with it every `sphericalBesselJ l`, is
real analytic on the whole line. Every iterate is moreover even, so its derivative vanishes at the
origin. For such `f` the operator agrees with `-f' x / x` for `x ≠ 0`, and at `x = 0` it takes the
value `-f''(0)`, the limit of `-f' x / x` as `x → 0`.

Mathlib's `Complex.besselJ` is the Bessel function of the first kind of complex order and
argument. The spherical functions are its half-integer-order special case: `j_l(x)` is
`√(π / (2 * x)) * Complex.besselJ (l + 1 / 2) x` for `x > 0` (DLMF §10.47); on the negative
half-line the principal branches of the two half-integer powers make that product `-j_l(x)`. That
development is not the basis here: its analyticity is available on the slit plane
`Complex.slitPlane` (`Complex.analyticAt_besselJ`), with the whole-plane form
(`Complex.analyticAt_besselJ_int`) restricted to integer order, and it is complex-valued, so it
provides neither the whole-line real analyticity of `j_l` nor its value at the removable
singularity `x = 0`. The Rayleigh formula above supplies both directly.

## Main definitions

* `EpsilonEridani.sphericalBesselJ l x`: the spherical Bessel function `j_l(x)`; the Rayleigh
  formula defining it is `sphericalBesselJ_def` together with `sphericalBesselJDivPow_def`.
* `EpsilonEridani.sphericalBesselJDivPow l x`: the even analytic factor
  `(-(1 / x) d/dx) ^ l (sin x / x)`, with `j_l(x) = x ^ l * sphericalBesselJDivPow l x`; it is
  `j_l(x) / x ^ l` for `x ≠ 0` (`sphericalBesselJDivPow_eq_div_of_ne_zero`) and its limit
  `1 / (2 l + 1)‼` at the origin.

## Main statements

* `sphericalBesselJ_zero`: `j_0(x) = sinc x`, and `sphericalBesselJ_one` gives the closed
  form `j_1(x) = sin x / x ^ 2 - cos x / x`.
* `pow_three_mul_sphericalBesselJDivPow_one`: the closed form
  `x ^ 3 * sphericalBesselJDivPow 1 x = sin x - x cos x` of the order-one factor on the whole
  line, and `sphericalBesselJDivPow_one_of_ne_zero`: its form solved for the factor, for `x ≠ 0`.
* `analyticAt_sphericalBesselJ`: each `j_l` is real analytic on the whole line.
* `sphericalBesselJ_apply_zero`: `j_0(0) = 1` and `j_l(0) = 0` for `l ≠ 0`.
* `tendsto_sphericalBesselJ_div_pow_nhdsNE_zero`: the leading behaviour
  `j_l(x) / x ^ l → 1 / (2 l + 1)‼` at the origin.
* `sphericalBesselJ_neg`: the parity `j_l(-x) = (-1) ^ l j_l(x)`.
* `sphericalBesselJDivPow_zero` and `sphericalBesselJDivPow_succ`: `sphericalBesselJDivPow 0`
  is `sinc`, and `sphericalBesselJDivPow (l + 1)` is `-(1 / x) d/dx` of
  `sphericalBesselJDivPow l`; for `x ≠ 0` these factors equal `j_l(x) / x ^ l`.
* `sphericalBesselJDivPow_apply_zero`: the value of `sphericalBesselJDivPow l` at the origin, the
  limiting value `1 / (2 l + 1)‼` of `j_l(x) / x ^ l` as `x → 0`, and
  `hasDerivAt_sphericalBesselJDivPow` with `deriv_sphericalBesselJDivPow`: its Rayleigh step, the
  derivative of `sphericalBesselJDivPow l` is `-x` times `sphericalBesselJDivPow (l + 1)`.
* `sq_mul_sphericalBesselJDivPow_add_two`: the three-term recurrence of the factors
  `sphericalBesselJDivPow l`, which equal `j_l(x) / x ^ l` for `x ≠ 0`, on the whole line; it is
  the even factor of `mul_sphericalBesselJ_add_two` and stays informative at the origin.
* `mul_sphericalBesselJ_add_two`: the three-term recurrence in the order on the whole line, and
  `sphericalBesselJ_add_two_of_ne_zero`: its form solved for `j_{l + 2}(x)`, for `x ≠ 0`.
* `mul_deriv_sphericalBesselJ` and `mul_deriv_sphericalBesselJ_succ'`: the two derivative
  relations, which raise and lower the order. They form a ladder pair. They hold on the whole
  line but degenerate to `0 = 0` at the origin; `hasDerivAt_sphericalBesselJ_of_ne_zero` and
  `hasDerivAt_sphericalBesselJ_succ'_of_ne_zero` are their forms for `x ≠ 0`, and the derivative
  at the origin is `hasDerivAt_sphericalBesselJ_apply_zero`. With the recurrence they give
  `two_mul_add_three_mul_deriv_sphericalBesselJ_succ`, the symmetric form
  `(2 l + 3) j_{l + 1}' = (l + 1) j_l - (l + 2) j_{l + 2}`, which keeps its content at the origin,
  and its derivative forms `hasDerivAt_sphericalBesselJ_succ` and `deriv_sphericalBesselJ_succ`.
* `hasDerivAt_sphericalBesselJ` with `deriv_sphericalBesselJ`: the derivative of `j_l` on the
  whole line, the origin included, by the product rule for
  `j_l(x) = x ^ l * sphericalBesselJDivPow l x`. At order zero it is the ladder relation
  `j_0' = -j_1` on the whole line, `hasDerivAt_sphericalBesselJ_zero`.
* `hasDerivAt_sphericalBesselJ_apply_zero`: the derivative at the origin, `j_1'(0) = 1 / 3` and
  `j_l'(0) = 0` for `l ≠ 1`; `deriv_deriv_sphericalBesselJ_apply_zero`: the second derivative
  there, `j_0''(0) = -1 / 3`, `j_2''(0) = 2 / 15` and `j_l''(0) = 0` otherwise.
* `hasDerivAt_deriv_sphericalBesselJ` with `deriv_deriv_sphericalBesselJ`: the second derivative
  of `j_l` on the whole line, the origin included, by the product rule; for `x ≠ 0`,
  `hasDerivAt_deriv_sphericalBesselJ_of_ne_zero` and `deriv_deriv_sphericalBesselJ_of_ne_zero`
  give it as `j_l'' = -(2 / x) j_l' + (l (l + 1) / x ^ 2 - 1) j_l`.
* `sphericalBesselJ_equation`: `j_l` solves the spherical Bessel equation
  `x ^ 2 y'' + 2 x y' + (x ^ 2 - l (l + 1)) y = 0` on the whole line; at the origin it
  degenerates to `0 = 0`.

## References

* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, §10.1.
* NIST Digital Library of Mathematical Functions, §10.47 (the equation), §10.49(ii) (Rayleigh's
  formula), §10.51 (recurrence and derivatives) and §10.52 (limiting forms).
* The Hermite function ladder of the TauCeti library (`TauCeti.mul_hermiteFunction`,
  `TauCeti.hasDerivAt_hermiteFunction` and `TauCeti.deriv_hermiteFunction` in
  `TauCeti/Analysis/SpecialFunctions/Hermite/Function/Ladder.lean`), the template the statements
  of the ladder pair follow.
-/

public section

open Filter Topology Real
open scoped Nat

namespace EpsilonEridani

/-- The function `(-(1 / x) d/dx) ^ l (sin x / x)`, the even analytic factor in
`j_l(x) = x ^ l * sphericalBesselJDivPow l x` (`sphericalBesselJ_def`): it equals `j_l(x) / x ^ l`
for `x ≠ 0` (`sphericalBesselJDivPow_eq_div_of_ne_zero`), and at the origin it takes the limiting
value `1 / (2 l + 1)‼` (`sphericalBesselJDivPow_apply_zero`). The operator `-(1 / x) d/dx` is
`f ↦ -dslope (deriv f) 0` (`sphericalBesselJDivPow_def`), which agrees with
`-f' x / x` for `x ≠ 0` on the even functions it is applied to and takes the limiting value at
`x = 0`. -/
noncomputable def sphericalBesselJDivPow (l : ℕ) : ℝ → ℝ :=
  (fun f : ℝ → ℝ => -dslope (deriv f) 0)^[l] sinc

/-- `sphericalBesselJDivPow l`, which equals `j_l(x) / x ^ l` for `x ≠ 0`, is the `l`-th
iterate of `-(1 / x) d/dx` on `sin x / x`, with `-(1 / x) d/dx` taken as
`f ↦ -dslope (deriv f) 0`. -/
theorem sphericalBesselJDivPow_def (l : ℕ) :
    sphericalBesselJDivPow l = (fun f : ℝ → ℝ => -dslope (deriv f) 0)^[l] sinc :=
  (rfl)

local notation "G" => sphericalBesselJDivPow

/-- `sphericalBesselJDivPow` of order zero is `sin x / x`. -/
@[simp]
theorem sphericalBesselJDivPow_zero (x : ℝ) : sphericalBesselJDivPow 0 x = sinc x := (rfl)

/-- The Rayleigh step: `sphericalBesselJDivPow (l + 1)` is `-(1 / x) d/dx` applied to
`sphericalBesselJDivPow l`, with `-(1 / x) d/dx` taken as `f ↦ -dslope (deriv f) 0`; for
`x ≠ 0` these equal `j_{l + 1}(x) / x ^ (l + 1)` and `j_l(x) / x ^ l`. -/
theorem sphericalBesselJDivPow_succ (l : ℕ) :
    sphericalBesselJDivPow (l + 1) = -dslope (deriv (sphericalBesselJDivPow l)) 0 :=
  Function.iterate_succ_apply' _ l sinc

/-- The spherical Bessel function of the first kind of order `l`, given by the Rayleigh formula
`j_l(x) = x ^ l * (-(1 / x) d/dx) ^ l (sin x / x)` (`sphericalBesselJ_def` and
`sphericalBesselJDivPow_def`). The resulting function is analytic on the whole line
(`analyticAt_sphericalBesselJ`). -/
noncomputable def sphericalBesselJ (l : ℕ) (x : ℝ) : ℝ := x ^ l * sphericalBesselJDivPow l x

/-- The spherical Bessel function `j_l(x)` is `x ^ l` times `sphericalBesselJDivPow l x`. -/
theorem sphericalBesselJ_def (l : ℕ) (x : ℝ) :
    sphericalBesselJ l x = x ^ l * sphericalBesselJDivPow l x :=
  (rfl)

/-- For `x ≠ 0`, the even analytic factor `sphericalBesselJDivPow l x` is `j_l(x) / x ^ l`. -/
theorem sphericalBesselJDivPow_eq_div_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJDivPow l x = sphericalBesselJ l x / x ^ l := by
  rw [sphericalBesselJ_def, mul_div_cancel_left₀ _ (pow_ne_zero l hx)]

/-- Every `sphericalBesselJDivPow l` is real analytic on the whole line. -/
@[fun_prop]
theorem analyticAt_sphericalBesselJDivPow (l : ℕ) (x : ℝ) :
    AnalyticAt ℝ (sphericalBesselJDivPow l) x := by
  induction l generalizing x with
  | zero => exact analyticAt_sinc x
  | succ l ih =>
    rw [sphericalBesselJDivPow_succ]
    exact ((ih x).deriv.dslope 0).neg

/-- Every `sphericalBesselJDivPow l` is smooth. -/
@[fun_prop]
theorem contDiff_sphericalBesselJDivPow (l : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sphericalBesselJDivPow l) :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_sphericalBesselJDivPow l x

/-- Every `sphericalBesselJDivPow l` is differentiable. -/
@[fun_prop]
theorem differentiable_sphericalBesselJDivPow (l : ℕ) :
    Differentiable ℝ (sphericalBesselJDivPow l) :=
  fun x => (analyticAt_sphericalBesselJDivPow l x).differentiableAt

/-- Every `sphericalBesselJDivPow l` is continuous. -/
@[fun_prop]
theorem continuous_sphericalBesselJDivPow (l : ℕ) : Continuous (sphericalBesselJDivPow l) :=
  (differentiable_sphericalBesselJDivPow l).continuous

/-- Every `sphericalBesselJDivPow l` is even. -/
@[simp]
theorem sphericalBesselJDivPow_neg (l : ℕ) (x : ℝ) :
    sphericalBesselJDivPow l (-x) = sphericalBesselJDivPow l x := by
  induction l generalizing x with
  | zero => simp only [sphericalBesselJDivPow_zero, sinc_neg]
  | succ l ih =>
    -- the derivative of the even function `G l` is odd
    have hodd : ∀ y, deriv (G l) (-y) = -deriv (G l) y := Function.Even.odd_deriv ih
    have h0 : deriv (G l) 0 = 0 := (Function.Even.odd_deriv ih).map_zero
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp only [sphericalBesselJDivPow_succ, Pi.neg_apply, dslope_of_ne _ hx,
        dslope_of_ne _ (neg_ne_zero.mpr hx), slope_def_field, h0, hodd x]
      ring

/-- `sphericalBesselJDivPow l` depends only on the absolute value of its argument. -/
@[simp]
theorem sphericalBesselJDivPow_abs (l : ℕ) (x : ℝ) :
    sphericalBesselJDivPow l |x| = sphericalBesselJDivPow l x := by
  rcases abs_choice x with h | h <;> simp [h]

/-- The derivative of `G l` vanishes at the origin, as it is even. -/
private lemma deriv_sphericalBesselJDivPow_apply_zero (l : ℕ) : deriv (G l) 0 = 0 :=
  (Function.Even.odd_deriv (sphericalBesselJDivPow_neg l)).map_zero

/-- The Rayleigh step on the whole line: the derivative of `sphericalBesselJDivPow l` is `-x`
times `sphericalBesselJDivPow (l + 1)`. -/
theorem hasDerivAt_sphericalBesselJDivPow (l : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselJDivPow l) (-x * sphericalBesselJDivPow (l + 1) x) x := by
  have h := sub_smul_dslope_of_zero (deriv_sphericalBesselJDivPow_apply_zero l) x
  rw [sub_zero, smul_eq_mul] at h
  -- h: x * dslope (deriv (G l)) 0 x = deriv (G l) x
  rw [sphericalBesselJDivPow_succ, Pi.neg_apply]
  have : (-x) * (-dslope (deriv (G l)) 0 x) = x * dslope (deriv (G l)) 0 x := by ring
  rw [this, h]
  exact (differentiable_sphericalBesselJDivPow l x).hasDerivAt

/-- The derivative of `sphericalBesselJDivPow l` is `-x` times `sphericalBesselJDivPow (l + 1)`,
on the whole line. -/
@[simp, grind =]
theorem deriv_sphericalBesselJDivPow (l : ℕ) (x : ℝ) :
    deriv (sphericalBesselJDivPow l) x = -x * sphericalBesselJDivPow (l + 1) x :=
  (hasDerivAt_sphericalBesselJDivPow l x).deriv

/-- The first derivative of `x G 0 = sin x`: `G 0 - x ^ 2 G 1 = cos x`. -/
private lemma sphericalBesselJDivPow_zero_sub_eq_cos (x : ℝ) : G 0 x - x ^ 2 * G 1 x = cos x := by
  have h : ∀ y, y * G 0 y = sin y := fun y => by rw [sphericalBesselJDivPow_zero, mul_sinc]
  linear_combination ((hasDerivAt_id' x).mul (hasDerivAt_sphericalBesselJDivPow 0 x)).unique
    ((hasDerivAt_sin x).congr_of_eventuallyEq (.of_forall h))

/-- The base case of the recurrence: `x ^ 2 G 2 = 3 G 1 - G 0`. -/
private lemma sq_mul_sphericalBesselJDivPow_two (x : ℝ) :
    x ^ 2 * G 2 x = 3 * G 1 x - G 0 x := by
  -- second derivative: `x (x ^ 2 G 2 - 3 G 1 + G 0) = 0`
  have h2 : ∀ y, y * (y ^ 2 * G 2 y - 3 * G 1 y + G 0 y) = 0 := by
    intro y
    linear_combination ((hasDerivAt_sphericalBesselJDivPow 0 y).sub
      ((hasDerivAt_pow 2 y).mul (hasDerivAt_sphericalBesselJDivPow 1 y))).unique
      ((hasDerivAt_cos y).congr_of_eventuallyEq
        (.of_forall sphericalBesselJDivPow_zero_sub_eq_cos)) +
      y * sphericalBesselJDivPow_zero y + mul_sinc y
  -- the bracket vanishes off the origin, hence everywhere by continuity
  linear_combination (by fun_prop : Continuous fun y => y ^ 2 * G 2 y - 3 * G 1 y +
    G 0 y).continuousAt.eq_zero_of_forall_id_mul_eq_zero h2 x

/-- The three-term recurrence of the functions `sphericalBesselJDivPow l`, which equal
`j_l(x) / x ^ l` for `x ≠ 0`, on the whole line:
`x ^ 2 * sphericalBesselJDivPow (l + 2) x =
(2 * l + 3) * sphericalBesselJDivPow (l + 1) x - sphericalBesselJDivPow l x`. Unlike
`mul_sphericalBesselJ_add_two`, which multiplies it by `x ^ (l + 1)`, it does not degenerate to
`0 = 0` at the origin. -/
theorem sq_mul_sphericalBesselJDivPow_add_two (l : ℕ) (x : ℝ) :
    x ^ 2 * sphericalBesselJDivPow (l + 2) x =
      (2 * l + 3) * sphericalBesselJDivPow (l + 1) x - sphericalBesselJDivPow l x := by
  induction l generalizing x with
  | zero => simpa using sq_mul_sphericalBesselJDivPow_two x
  | succ l ih =>
    -- differentiating the recurrence of order `l` gives `-x` times the one of order `l + 1`
    have h : ∀ y, y * (y ^ 2 * G (l + 3) y - (2 * (l + 1 : ℕ) + 3) * G (l + 2) y
        + G (l + 1) y) = 0 := by
      intro y
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have hstep : 2 * y * G (l + 2) y + y ^ 2 * (-y * G (l + 3) y) =
          (2 * l + 3) * (-y * G (l + 2) y) - -y * G (l + 1) y :=
        (hsq.mul (hasDerivAt_sphericalBesselJDivPow (l + 2) y)).unique
          ((((hasDerivAt_sphericalBesselJDivPow (l + 1) y).const_mul (2 * (l : ℝ) + 3)).sub
            (hasDerivAt_sphericalBesselJDivPow l y)).congr_of_eventuallyEq (.of_forall ih))
      push_cast
      linear_combination -hstep
    -- the bracket vanishes off the origin, hence everywhere by continuity
    have hc : Continuous fun y => y ^ 2 * G (l + 3) y - (2 * (l + 1 : ℕ) + 3) * G (l + 2) y +
        G (l + 1) y := by fun_prop
    push_cast at hc h ⊢
    linear_combination hc.continuousAt.eq_zero_of_forall_id_mul_eq_zero h x

/-- The value of `sphericalBesselJDivPow l` at the origin, the limiting value `1 / (2 l + 1)‼`
of `j_l(x) / x ^ l` as `x → 0`. -/
@[simp]
theorem sphericalBesselJDivPow_apply_zero (l : ℕ) :
    sphericalBesselJDivPow l 0 = (((2 * l + 1)‼ : ℕ) : ℝ)⁻¹ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := sq_mul_sphericalBesselJDivPow_add_two l 0
    have hl : 2 * (l + 1) + 1 = 2 * l + 1 + 2 := by ring
    rw [hl, Nat.doubleFactorial_add_two, Nat.cast_mul, mul_inv, ← ih]
    push_cast
    field_simp
    linear_combination -h

/-! ### The spherical Bessel functions of the first kind -/

/-- The order-zero spherical Bessel function is `sin x / x`. -/
@[simp]
theorem sphericalBesselJ_zero (x : ℝ) : sphericalBesselJ 0 x = sinc x := by
  rw [sphericalBesselJ_def, pow_zero, one_mul, sphericalBesselJDivPow_zero]

/-- Every spherical Bessel function `j_l` is real analytic on the whole line. -/
@[fun_prop]
theorem analyticAt_sphericalBesselJ (l : ℕ) (x : ℝ) : AnalyticAt ℝ (sphericalBesselJ l) x :=
  (analyticAt_id.pow l).mul (analyticAt_sphericalBesselJDivPow l x)

/-- Every spherical Bessel function `j_l` is smooth. -/
@[fun_prop]
theorem contDiff_sphericalBesselJ (l : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (sphericalBesselJ l) :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_sphericalBesselJ l x

/-- Every spherical Bessel function `j_l` is differentiable. -/
@[fun_prop]
theorem differentiable_sphericalBesselJ (l : ℕ) : Differentiable ℝ (sphericalBesselJ l) :=
  fun x => (analyticAt_sphericalBesselJ l x).differentiableAt

/-- Every spherical Bessel function `j_l` is continuous. -/
@[fun_prop]
theorem continuous_sphericalBesselJ (l : ℕ) : Continuous (sphericalBesselJ l) :=
  (differentiable_sphericalBesselJ l).continuous

/-- The value at the origin: `j_0(0) = 1`, and `j_l(0) = 0` for every `l ≠ 0`. -/
@[simp]
theorem sphericalBesselJ_apply_zero (l : ℕ) :
    sphericalBesselJ l 0 = if l = 0 then 1 else 0 := by
  rcases l with _ | l
  · simp
  · simp [sphericalBesselJ_def]

/-- The leading behaviour at the origin: `j_l(x) / x ^ l → 1 / (2 l + 1)‼` as `x → 0`. -/
theorem tendsto_sphericalBesselJ_div_pow_nhdsNE_zero (l : ℕ) :
    Tendsto (fun x => sphericalBesselJ l x / x ^ l) (𝓝[≠] 0)
      (𝓝 (((2 * l + 1)‼ : ℕ) : ℝ)⁻¹) := by
  rw [← sphericalBesselJDivPow_apply_zero]
  refine (((continuous_sphericalBesselJDivPow l).tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sphericalBesselJDivPow_eq_div_of_ne_zero l hx

/-- The parity of the spherical Bessel functions: `j_l(-x) = (-1) ^ l j_l(x)`. -/
@[simp]
theorem sphericalBesselJ_neg (l : ℕ) (x : ℝ) :
    sphericalBesselJ l (-x) = (-1) ^ l * sphericalBesselJ l x := by
  rw [sphericalBesselJ_def, sphericalBesselJ_def, sphericalBesselJDivPow_neg, neg_pow, mul_assoc]

/-- The three-term recurrence in the order on the whole line:
`x j_{l + 2}(x) = (2 l + 3) j_{l + 1}(x) - x j_l(x)`. -/
@[grind =]
theorem mul_sphericalBesselJ_add_two (l : ℕ) (x : ℝ) :
    x * sphericalBesselJ (l + 2) x =
      (2 * l + 3) * sphericalBesselJ (l + 1) x - x * sphericalBesselJ l x := by
  simp only [sphericalBesselJ_def]
  linear_combination x ^ (l + 1) * sq_mul_sphericalBesselJDivPow_add_two l x

/-- The three-term recurrence in the order:
`j_{l + 2}(x) = (2 l + 3) / x * j_{l + 1}(x) - j_l(x)` for `x ≠ 0`. -/
theorem sphericalBesselJ_add_two_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJ (l + 2) x =
      (2 * l + 3) / x * sphericalBesselJ (l + 1) x - sphericalBesselJ l x := by
  field_simp
  linear_combination mul_sphericalBesselJ_add_two l x

/-- The derivative of `sphericalBesselJ l` on the whole line, by the product rule for
`j_l(x) = x ^ l * sphericalBesselJDivPow l x` (`sphericalBesselJ_def`):
`j_l'(x) = l * x ^ (l - 1) * sphericalBesselJDivPow l x - x ^ (l + 1) *
sphericalBesselJDivPow (l + 1) x`, with `l - 1` truncated `ℕ`-subtraction as in Mathlib's
`hasDerivAt_pow`, so at `l = 0` the first term vanishes and this reads `j_0' = -j_1`
(`hasDerivAt_sphericalBesselJ_zero`). Unlike `hasDerivAt_sphericalBesselJ_of_ne_zero`, which
holds for `x ≠ 0` only, this holds at every point, the origin included. -/
theorem hasDerivAt_sphericalBesselJ (l : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselJ l)
      (l * x ^ (l - 1) * sphericalBesselJDivPow l x -
        x ^ (l + 1) * sphericalBesselJDivPow (l + 1) x) x := by
  refine ((hasDerivAt_pow l x).mul (hasDerivAt_sphericalBesselJDivPow l x)).congr_deriv ?_
  ring

/-- The derivative of `sphericalBesselJ l` on the whole line, by the product rule for
`j_l(x) = x ^ l * sphericalBesselJDivPow l x`: the origin included. -/
theorem deriv_sphericalBesselJ (l : ℕ) (x : ℝ) :
    deriv (sphericalBesselJ l) x =
      l * x ^ (l - 1) * sphericalBesselJDivPow l x -
        x ^ (l + 1) * sphericalBesselJDivPow (l + 1) x :=
  (hasDerivAt_sphericalBesselJ l x).deriv

/-- The ladder relation at order zero, `j_0' = -j_1`, on the whole line, the origin included: the
order-zero case of `hasDerivAt_sphericalBesselJ` (DLMF 10.51.2 at `l = 0`). -/
theorem hasDerivAt_sphericalBesselJ_zero (x : ℝ) :
    HasDerivAt (sphericalBesselJ 0) (-sphericalBesselJ 1 x) x := by
  refine (hasDerivAt_sphericalBesselJ 0 x).congr_deriv ?_
  rw [sphericalBesselJ_def 1 x]
  simp

/-- The ladder relation at order zero, `j_0' = -j_1`, on the whole line, the origin included. -/
theorem deriv_sphericalBesselJ_zero (x : ℝ) :
    deriv (sphericalBesselJ 0) x = -sphericalBesselJ 1 x :=
  (hasDerivAt_sphericalBesselJ_zero x).deriv

/-- The derivative relation raising the order on the whole line,
`x j_l'(x) = l j_l(x) - x j_{l + 1}(x)`. At the origin it degenerates to `0 = 0` and carries no
information about `j_l'(0)`; that is `hasDerivAt_sphericalBesselJ_apply_zero`. -/
@[grind =]
theorem mul_deriv_sphericalBesselJ (l : ℕ) (x : ℝ) :
    x * deriv (sphericalBesselJ l) x =
      l * sphericalBesselJ l x - x * sphericalBesselJ (l + 1) x := by
  rw [deriv_sphericalBesselJ l x]
  simp only [sphericalBesselJ_def]
  rcases l with _ | l
  · ring
  · rw [Nat.add_sub_cancel]
    ring

/-- The derivative relation lowering the order on the whole line,
`x j_{l + 1}'(x) = x j_l(x) - (l + 2) j_{l + 1}(x)`. At the origin it degenerates to `0 = 0` and
carries no information about `j_{l + 1}'(0)`; that is `hasDerivAt_sphericalBesselJ_apply_zero`. -/
@[grind =]
theorem mul_deriv_sphericalBesselJ_succ' (l : ℕ) (x : ℝ) :
    x * deriv (sphericalBesselJ (l + 1)) x =
      x * sphericalBesselJ l x - (l + 2) * sphericalBesselJ (l + 1) x := by
  have h := mul_deriv_sphericalBesselJ (l + 1) x
  push_cast at h
  linear_combination h - mul_sphericalBesselJ_add_two l x

/-- The derivative relation in the symmetric form
`(2 l + 3) j_{l + 1}'(x) = (l + 1) j_l(x) - (l + 2) j_{l + 2}(x)` (DLMF 10.51.2). Unlike
`mul_deriv_sphericalBesselJ` and `mul_deriv_sphericalBesselJ_succ'`, it carries no factor `x`
and holds with full content on the whole line, the origin included. -/
@[grind =]
theorem two_mul_add_three_mul_deriv_sphericalBesselJ_succ (l : ℕ) (x : ℝ) :
    (2 * l + 3) * deriv (sphericalBesselJ (l + 1)) x =
      (l + 1) * sphericalBesselJ l x - (l + 2) * sphericalBesselJ (l + 2) x := by
  rw [deriv_sphericalBesselJ, Nat.add_sub_cancel]
  simp only [sphericalBesselJ_def]
  push_cast
  linear_combination -(l + 1) * x ^ l * sq_mul_sphericalBesselJDivPow_add_two l x

/-- The symmetric derivative relation as a derivative,
`j_{l + 1}'(x) = ((l + 1) j_l(x) - (l + 2) j_{l + 2}(x)) / (2 l + 3)` (DLMF 10.51.2), on the whole
line, the origin included. -/
theorem hasDerivAt_sphericalBesselJ_succ (l : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselJ (l + 1))
      (((l + 1) * sphericalBesselJ l x - (l + 2) * sphericalBesselJ (l + 2) x) / (2 * l + 3))
      x := by
  refine (differentiable_sphericalBesselJ (l + 1) x).hasDerivAt.congr_deriv ?_
  rw [eq_div_iff (by positivity), mul_comm, two_mul_add_three_mul_deriv_sphericalBesselJ_succ]

/-- The symmetric derivative relation solved for the derivative,
`j_{l + 1}'(x) = ((l + 1) j_l(x) - (l + 2) j_{l + 2}(x)) / (2 l + 3)` (DLMF 10.51.2), on the whole
line, the origin included. -/
@[grind =]
theorem deriv_sphericalBesselJ_succ (l : ℕ) (x : ℝ) :
    deriv (sphericalBesselJ (l + 1)) x =
      ((l + 1) * sphericalBesselJ l x - (l + 2) * sphericalBesselJ (l + 2) x) / (2 * l + 3) :=
  (hasDerivAt_sphericalBesselJ_succ l x).deriv

/-- The derivative relation raising the order, `j_l' = l / x * j_l - j_{l + 1}` for `x ≠ 0`. -/
theorem hasDerivAt_sphericalBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselJ l)
      (l / x * sphericalBesselJ l x - sphericalBesselJ (l + 1) x) x := by
  refine (differentiable_sphericalBesselJ l x).hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination mul_deriv_sphericalBesselJ l x

/-- The derivative relation lowering the order,
`j_{l + 1}' = j_l - (l + 2) / x * j_{l + 1}` for `x ≠ 0`. -/
theorem hasDerivAt_sphericalBesselJ_succ'_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselJ (l + 1))
      (sphericalBesselJ l x - (l + 2) / x * sphericalBesselJ (l + 1) x) x := by
  refine (differentiable_sphericalBesselJ (l + 1) x).hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination mul_deriv_sphericalBesselJ_succ' l x

/-- The derivative of `j_l` for `x ≠ 0`, `j_l' = l / x * j_l - j_{l + 1}`. -/
theorem deriv_sphericalBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (sphericalBesselJ l) x = l / x * sphericalBesselJ l x - sphericalBesselJ (l + 1) x :=
  (hasDerivAt_sphericalBesselJ_of_ne_zero l hx).deriv

/-- The derivative of `j_{l + 1}` for `x ≠ 0`, `j_{l + 1}' = j_l - (l + 2) / x * j_{l + 1}`. -/
theorem deriv_sphericalBesselJ_succ'_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (sphericalBesselJ (l + 1)) x =
      sphericalBesselJ l x - (l + 2) / x * sphericalBesselJ (l + 1) x :=
  (hasDerivAt_sphericalBesselJ_succ'_of_ne_zero l hx).deriv

/-- The derivative at the origin: `j_1'(0) = 1 / 3`, and `j_l'(0) = 0` for every `l ≠ 1`. -/
theorem hasDerivAt_sphericalBesselJ_apply_zero (l : ℕ) :
    HasDerivAt (sphericalBesselJ l) (if l = 1 then 3⁻¹ else 0) 0 := by
  refine (hasDerivAt_sphericalBesselJ l 0).congr_deriv ?_
  rcases l with _ | _ | l
  · simp
  · simp [sphericalBesselJDivPow_apply_zero]
  · simp

/-- The derivative at the origin: `j_1'(0) = 1 / 3`, and `j_l'(0) = 0` for every `l ≠ 1`. -/
@[simp]
theorem deriv_sphericalBesselJ_apply_zero (l : ℕ) :
    deriv (sphericalBesselJ l) 0 = if l = 1 then 3⁻¹ else 0 :=
  (hasDerivAt_sphericalBesselJ_apply_zero l).deriv

/-- The order-one spherical Bessel function, `j_1(x) = sin x / x ^ 2 - cos x / x`. -/
@[simp]
theorem sphericalBesselJ_one (x : ℝ) : sphericalBesselJ 1 x = sin x / x ^ 2 - cos x / x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := sphericalBesselJDivPow_zero_sub_eq_cos x
    rw [sphericalBesselJDivPow_zero, sinc_of_ne_zero hx] at h
    rw [sphericalBesselJ_def, pow_one]
    field_simp at h ⊢
    linear_combination -h

/-- The elementary form of the order-one function, on the whole line:
`x ^ 3 * sphericalBesselJDivPow 1 x = sin x - x cos x`. -/
theorem pow_three_mul_sphericalBesselJDivPow_one (x : ℝ) :
    x ^ 3 * sphericalBesselJDivPow 1 x = sin x - x * cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sphericalBesselJDivPow_eq_div_of_ne_zero 1 hx, sphericalBesselJ_one]
    field_simp

/-- For `x ≠ 0`, `sphericalBesselJDivPow 1 x = (sin x - x cos x) / x ^ 3`. -/
theorem sphericalBesselJDivPow_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJDivPow 1 x = (sin x - x * cos x) / x ^ 3 := by
  rw [← pow_three_mul_sphericalBesselJDivPow_one, mul_div_cancel_left₀ _ (pow_ne_zero 3 hx)]

/-- The second derivative of `sphericalBesselJ l` on the whole line, by the product rule applied to
`deriv_sphericalBesselJ`: `j_l''(x) = l (l - 1) x ^ (l - 2) * sphericalBesselJDivPow l x -
(2 l + 1) x ^ l * sphericalBesselJDivPow (l + 1) x +
x ^ (l + 2) * sphericalBesselJDivPow (l + 2) x`, with `l - 1` and `l - 2` truncated
`ℕ`-subtraction as in Mathlib's `hasDerivAt_pow`. Unlike
`hasDerivAt_deriv_sphericalBesselJ_of_ne_zero`, which holds for `x ≠ 0` only, this holds at every
point, the origin included. -/
theorem hasDerivAt_deriv_sphericalBesselJ (l : ℕ) (x : ℝ) :
    HasDerivAt (deriv (sphericalBesselJ l))
      (l * (l - 1 : ℕ) * x ^ (l - 2) * sphericalBesselJDivPow l x -
        (2 * l + 1) * x ^ l * sphericalBesselJDivPow (l + 1) x +
        x ^ (l + 2) * sphericalBesselJDivPow (l + 2) x) x := by
  have hd : deriv (sphericalBesselJ l) =
      fun y => l * y ^ (l - 1) * G l y - y ^ (l + 1) * G (l + 1) y :=
    funext fun y => deriv_sphericalBesselJ l y
  rw [hd]
  refine ((((hasDerivAt_pow (l - 1) x).const_mul (l : ℝ)).mul
    (hasDerivAt_sphericalBesselJDivPow l x)).sub ((hasDerivAt_pow (l + 1) x).mul
      (hasDerivAt_sphericalBesselJDivPow (l + 1) x))).congr_deriv ?_
  rcases l with _ | _ | l
  · simp only [zero_tsub, zero_add, tsub_self]
    push_cast
    ring
  · simp only [zero_add, tsub_self, zero_tsub, Nat.reduceAdd, Nat.add_one_sub_one]
    push_cast
    ring
  · simp only [Nat.add_sub_cancel, show l + 1 + 1 + 1 = l + 3 by omega,
      show l + 1 + 1 = l + 2 by omega]
    push_cast
    ring

/-- The second derivative of `sphericalBesselJ l` on the whole line, the origin included. -/
theorem deriv_deriv_sphericalBesselJ (l : ℕ) (x : ℝ) :
    deriv (deriv (sphericalBesselJ l)) x =
      l * (l - 1 : ℕ) * x ^ (l - 2) * sphericalBesselJDivPow l x -
        (2 * l + 1) * x ^ l * sphericalBesselJDivPow (l + 1) x +
        x ^ (l + 2) * sphericalBesselJDivPow (l + 2) x :=
  (hasDerivAt_deriv_sphericalBesselJ l x).deriv

/-- The second derivative of `j_l` for `x ≠ 0`, as a `HasDerivAt` statement:
`j_l'' = -(2 / x) j_l' + (l (l + 1) / x ^ 2 - 1) j_l`. -/
theorem hasDerivAt_deriv_sphericalBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (sphericalBesselJ l))
      (-(2 / x) * deriv (sphericalBesselJ l) x +
        (l * (l + 1) / x ^ 2 - 1) * sphericalBesselJ l x) x := by
  refine (hasDerivAt_deriv_sphericalBesselJ l x).congr_deriv ?_
  rw [deriv_sphericalBesselJ, sphericalBesselJ_def]
  have h := sq_mul_sphericalBesselJDivPow_add_two l x
  rcases l with _ | _ | l
  · field_simp
    linear_combination x ^ 2 * h
  · field_simp
    linear_combination x ^ 3 * h
  · simp only [Nat.add_sub_cancel, show l + 1 + 1 + 1 = l + 3 by omega,
      show l + 1 + 1 = l + 2 by omega] at h ⊢
    field_simp
    push_cast at h ⊢
    linear_combination x ^ (l + 4) * h

/-- The second derivative of `j_l` for `x ≠ 0`:
`j_l'' = -(2 / x) j_l' + (l (l + 1) / x ^ 2 - 1) j_l`. -/
@[grind =]
theorem deriv_deriv_sphericalBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (sphericalBesselJ l)) x =
      -(2 / x) * deriv (sphericalBesselJ l) x +
        (l * (l + 1) / x ^ 2 - 1) * sphericalBesselJ l x :=
  (hasDerivAt_deriv_sphericalBesselJ_of_ne_zero l hx).deriv

/-- The second derivative at the origin, as a `HasDerivAt` statement: `j_0''(0) = -1 / 3`,
`j_2''(0) = 2 / 15`, and `j_l''(0) = 0` for every other `l`. -/
theorem hasDerivAt_deriv_sphericalBesselJ_apply_zero (l : ℕ) :
    HasDerivAt (deriv (sphericalBesselJ l))
      (if l = 0 then -3⁻¹ else if l = 2 then 2 / 15 else 0) 0 := by
  refine (hasDerivAt_deriv_sphericalBesselJ l 0).congr_deriv ?_
  rcases l with _ | _ | _ | l <;> norm_num [Nat.doubleFactorial]

/-- The second derivative at the origin: `j_0''(0) = -1 / 3`, `j_2''(0) = 2 / 15`, and
`j_l''(0) = 0` for every other `l`. -/
@[simp]
theorem deriv_deriv_sphericalBesselJ_apply_zero (l : ℕ) :
    deriv (deriv (sphericalBesselJ l)) 0 = if l = 0 then -3⁻¹ else if l = 2 then 2 / 15 else 0 :=
  (hasDerivAt_deriv_sphericalBesselJ_apply_zero l).deriv

/-- `j_l` solves the spherical Bessel equation of order `l` on the whole line:
`x ^ 2 j_l'' + 2 x j_l' + (x ^ 2 - l (l + 1)) j_l = 0`. At the origin it degenerates to `0 = 0`
and carries no information about `j_l''(0)` or `j_l'(0)`; those are
`deriv_deriv_sphericalBesselJ_apply_zero` and `deriv_sphericalBesselJ_apply_zero`. -/
theorem sphericalBesselJ_equation (l : ℕ) (x : ℝ) :
    x ^ 2 * deriv (deriv (sphericalBesselJ l)) x + 2 * x * deriv (sphericalBesselJ l) x +
      (x ^ 2 - l * (l + 1)) * sphericalBesselJ l x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases l with _ | l <;> simp
  · rw [deriv_deriv_sphericalBesselJ_of_ne_zero l hx]
    field_simp
    ring

end EpsilonEridani
