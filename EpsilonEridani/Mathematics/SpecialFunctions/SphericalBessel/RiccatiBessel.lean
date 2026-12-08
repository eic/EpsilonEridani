/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.SecondKind

/-!
# Riccati-Bessel functions

The Riccati-Bessel functions of order `l` are the spherical Bessel functions of both kinds
multiplied by their argument (Abramowitz–Stegun §10.3):

  `ψ_l(x) = x j_l(x)`, `φ_l(x) = x y_l(x)`.

Some references use `-x y_l(x)` for the second function instead; here the sign is that of `y_l`.

If `f` solves the spherical Bessel equation `x ^ 2 f'' + 2 x f' + (x ^ 2 - l (l + 1)) f = 0`, then
`u = x f` solves

  `u'' + (1 - l (l + 1) / x ^ 2) u = 0`,

an equation without a first-derivative term. This is the form in which the radial Schrödinger
equation of a partial wave of orbital angular momentum `l` is written: with `u(r) = r R(r)` the
reduced radial wave function, the free radial equation at wave number `k` is the equation above
in the variable `x = k r`, and `ψ_l(k r)` and `φ_l(k r)` are its regular and irregular solutions.

This file gives the translation dictionary between the two forms — the defining relation, its
inverse, and the derivatives of `ψ_l` and `φ_l` in terms of those of `j_l` and `y_l` — and
transports the theory of `j_l` and `y_l` to the Riccati forms: the closed forms at
orders zero and one, the parity, the three-term recurrence, the ladder relations, the
second-order equation without a first-derivative term, and the Wronskian `ψ_l φ_l' - ψ_l' φ_l = 1`.
The large-argument behaviour `ψ_l(x) = sin (x - l π / 2) + O(1 / x)` is not restated here: it is
`isBigO_mul_sphericalBesselJ_sub_sin_inv_cocompact` in
`EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Asymptotics`, which is already
phrased for `x j_l(x)`.

As for `y_l`, the value of `φ_l` at the origin is Lean's junk value `0`
(`riccatiBesselY_apply_zero`). The closed form `φ_0(x) = -cos x`, the regularity and derivative
statements about `φ_l`, the cross product and the Wronskian carry the hypothesis `x ≠ 0`; the
`x`-weighted ladder relations and the Riccati-Bessel equation of `φ_l` hold on the whole line,
trivially at the origin. The first-kind function `ψ_l` is analytic on the whole line and its
statements hold there, the origin included, except those that divide by `x`: the inverse
`j_l = ψ_l / x`, the raising ladder relation solved for `ψ_l'`, and the equation solved for
`ψ_l''`. The lowering ladder relation solved for `ψ_{l + 1}'` holds at the origin too, where
both sides vanish.

## Main definitions

* `EpsilonEridani.riccatiBesselJ l x`: the Riccati-Bessel function `ψ_l(x) = x j_l(x)`.
* `EpsilonEridani.riccatiBesselY l x`: the Riccati-Bessel function `φ_l(x) = x y_l(x)`, for
  `x ≠ 0`.

## Main statements

* The dictionary: `riccatiBesselJ_def` and `riccatiBesselY_def` define the Riccati forms;
  `sphericalBesselJ_eq_riccatiBesselJ_div` and `sphericalBesselY_eq_riccatiBesselY_div` invert
  them; `hasDerivAt_riccatiBesselJ` and `hasDerivAt_riccatiBesselY` translate the
  first derivative, `ψ_l' = j_l + x j_l'` and `φ_l' = y_l + x y_l'`, and
  `hasDerivAt_deriv_riccatiBesselJ` and `hasDerivAt_deriv_riccatiBesselY` the second,
  `ψ_l'' = 2 j_l' + x j_l''` and `φ_l'' = 2 y_l' + x y_l''`.
* `riccatiBesselJ_zero`, `riccatiBesselJ_one`, `riccatiBesselY_zero` and `riccatiBesselY_one`:
  `ψ_0 = sin`, `ψ_1(x) = sinc x - cos x`, `φ_0(x) = -cos x` for `x ≠ 0` and
  `φ_1(x) = -cos x / x - sin x`.
* `mul_riccatiBesselJ_add_two` and `mul_riccatiBesselY_add_two`: the three-term recurrence
  `x u_{l + 2} = (2 l + 3) u_{l + 1} - x u_l`, shared with the spherical forms.
* `mul_deriv_riccatiBesselJ`, `mul_deriv_riccatiBesselJ_succ'`, `mul_deriv_riccatiBesselY` and
  `mul_deriv_riccatiBesselY_succ'`: the ladder relations `x u_l' = (l + 1) u_l - x u_{l + 1}` and
  `x u_{l + 1}' = x u_l - (l + 1) u_{l + 1}`; `hasDerivAt_riccatiBesselJ_of_ne_zero`,
  `hasDerivAt_riccatiBesselJ_succ'` (on the whole line), `hasDerivAt_riccatiBesselY_of_ne_zero`
  and `hasDerivAt_riccatiBesselY_succ'_of_ne_zero` solve them for the derivative,
  `u_l' = (l + 1) / x * u_l - u_{l + 1}` and `u_{l + 1}' = u_l - (l + 1) / x * u_{l + 1}`.
* `riccatiBesselJ_equation` and `riccatiBesselY_equation`: the Riccati-Bessel equation
  `x ^ 2 u'' + (x ^ 2 - l (l + 1)) u = 0`, on the whole line;
  `hasDerivAt_deriv_riccatiBesselJ_of_ne_zero` and
  `hasDerivAt_deriv_riccatiBesselY_of_ne_zero` solve it for `u'' = (l (l + 1) / x ^ 2 - 1) u`.
* `riccatiBesselJ_succ_mul_riccatiBesselY_sub_riccatiBesselJ_mul_riccatiBesselY_succ` and
  `wronskian_riccatiBesselJ_riccatiBesselY`: the cross product
  `ψ_{l + 1} φ_l - ψ_l φ_{l + 1} = 1` and the Wronskian `ψ_l φ_l' - ψ_l' φ_l = 1`.

## References

* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, §10.3 (the
  Riccati-Bessel functions, their equation and their Wronskian).
* NIST Digital Library of Mathematical Functions, §10.47 (the equations), §10.50 (the
  Wronskians) and §10.51 (recurrences and derivatives).
* R. G. Newton, *Scattering Theory of Waves and Particles*, chapter 11 (the Riccati-Bessel
  functions as solutions of the free reduced radial equation).
-/

public section

open Filter Topology Real

namespace EpsilonEridani

/-! ### The Riccati-Bessel function of the first kind -/

/-- The Riccati-Bessel function of the first kind of order `l`, `ψ_l(x) = x j_l(x)`
(`riccatiBesselJ_def`). -/
noncomputable def riccatiBesselJ (l : ℕ) (x : ℝ) : ℝ := x * sphericalBesselJ l x

/-- The Riccati-Bessel function `ψ_l(x)` is `x j_l(x)`. -/
theorem riccatiBesselJ_def (l : ℕ) (x : ℝ) : riccatiBesselJ l x = x * sphericalBesselJ l x :=
  (rfl)

/-- The inverse of the dictionary: `j_l(x) = ψ_l(x) / x` for `x ≠ 0`. -/
theorem sphericalBesselJ_eq_riccatiBesselJ_div (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJ l x = riccatiBesselJ l x / x := by
  rw [riccatiBesselJ_def, mul_div_cancel_left₀ _ hx]

/-- Every `ψ_l` vanishes at the origin. -/
@[simp]
theorem riccatiBesselJ_apply_zero (l : ℕ) : riccatiBesselJ l 0 = 0 := by
  rw [riccatiBesselJ_def, zero_mul]

/-- The order-zero Riccati-Bessel function of the first kind, `ψ_0 = sin`, on the whole line. -/
@[simp]
theorem riccatiBesselJ_zero (x : ℝ) : riccatiBesselJ 0 x = sin x := by
  rw [riccatiBesselJ_def, sphericalBesselJ_zero, mul_sinc]

/-- The order-one Riccati-Bessel function of the first kind, `ψ_1(x) = sinc x - cos x`, which is
`sin x / x - cos x` for `x ≠ 0`, on the whole line. -/
@[simp]
theorem riccatiBesselJ_one (x : ℝ) : riccatiBesselJ 1 x = sinc x - cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [riccatiBesselJ_def, sphericalBesselJ_one, sinc_of_ne_zero hx]
    field_simp

/-- Every `ψ_l` is real analytic on the whole line. -/
@[fun_prop]
theorem analyticAt_riccatiBesselJ (l : ℕ) (x : ℝ) : AnalyticAt ℝ (riccatiBesselJ l) x := by
  have h : riccatiBesselJ l = fun y => y * sphericalBesselJ l y := funext (riccatiBesselJ_def l)
  rw [h]
  fun_prop

/-- Every `ψ_l` is smooth. -/
@[fun_prop]
theorem contDiff_riccatiBesselJ (l : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (riccatiBesselJ l) :=
  contDiff_iff_contDiffAt.2 fun x => (analyticAt_riccatiBesselJ l x).contDiffAt

/-- Every `ψ_l` is differentiable. -/
@[fun_prop]
theorem differentiable_riccatiBesselJ (l : ℕ) : Differentiable ℝ (riccatiBesselJ l) :=
  fun x => (analyticAt_riccatiBesselJ l x).differentiableAt

/-- Every `ψ_l` is continuous. -/
@[fun_prop]
theorem continuous_riccatiBesselJ (l : ℕ) : Continuous (riccatiBesselJ l) :=
  (differentiable_riccatiBesselJ l).continuous

/-- The parity of the Riccati-Bessel functions of the first kind:
`ψ_l(-x) = (-1) ^ (l + 1) ψ_l(x)`. -/
@[simp]
theorem riccatiBesselJ_neg (l : ℕ) (x : ℝ) :
    riccatiBesselJ l (-x) = (-1) ^ (l + 1) * riccatiBesselJ l x := by
  rw [riccatiBesselJ_def, riccatiBesselJ_def, sphericalBesselJ_neg]
  ring

/-- The three-term recurrence in the order:
`x ψ_{l + 2}(x) = (2 l + 3) ψ_{l + 1}(x) - x ψ_l(x)`, the same as that of `j_l`
(`mul_sphericalBesselJ_add_two`). -/
@[grind =]
theorem mul_riccatiBesselJ_add_two (l : ℕ) (x : ℝ) :
    x * riccatiBesselJ (l + 2) x =
      (2 * l + 3) * riccatiBesselJ (l + 1) x - x * riccatiBesselJ l x := by
  simp only [riccatiBesselJ_def]
  linear_combination x * mul_sphericalBesselJ_add_two l x

/-- The dictionary for the derivative: `ψ_l'(x) = j_l(x) + x j_l'(x)` on the whole line. -/
theorem hasDerivAt_riccatiBesselJ (l : ℕ) (x : ℝ) :
    HasDerivAt (riccatiBesselJ l)
      (sphericalBesselJ l x + x * deriv (sphericalBesselJ l) x) x := by
  have h : riccatiBesselJ l = fun y => y * sphericalBesselJ l y := funext (riccatiBesselJ_def l)
  rw [h]
  refine ((hasDerivAt_id' x).mul (differentiable_sphericalBesselJ l x).hasDerivAt).congr_deriv ?_
  ring

/-- The dictionary for the derivative: `ψ_l'(x) = j_l(x) + x j_l'(x)` on the whole line. -/
theorem deriv_riccatiBesselJ (l : ℕ) (x : ℝ) :
    deriv (riccatiBesselJ l) x = sphericalBesselJ l x + x * deriv (sphericalBesselJ l) x :=
  (hasDerivAt_riccatiBesselJ l x).deriv

/-- The ladder relation raising the order, `x ψ_l'(x) = (l + 1) ψ_l(x) - x ψ_{l + 1}(x)`, on the
whole line. -/
@[grind =]
theorem mul_deriv_riccatiBesselJ (l : ℕ) (x : ℝ) :
    x * deriv (riccatiBesselJ l) x =
      (l + 1) * riccatiBesselJ l x - x * riccatiBesselJ (l + 1) x := by
  rw [deriv_riccatiBesselJ]
  simp only [riccatiBesselJ_def]
  linear_combination x * mul_deriv_sphericalBesselJ l x

/-- The ladder relation lowering the order,
`x ψ_{l + 1}'(x) = x ψ_l(x) - (l + 1) ψ_{l + 1}(x)`, on the whole line. -/
@[grind =]
theorem mul_deriv_riccatiBesselJ_succ' (l : ℕ) (x : ℝ) :
    x * deriv (riccatiBesselJ (l + 1)) x =
      x * riccatiBesselJ l x - (l + 1) * riccatiBesselJ (l + 1) x := by
  rw [deriv_riccatiBesselJ]
  simp only [riccatiBesselJ_def]
  linear_combination x * mul_deriv_sphericalBesselJ_succ' l x

/-- The derivative relation raising the order, `ψ_l' = (l + 1) / x * ψ_l - ψ_{l + 1}` for
`x ≠ 0`. -/
theorem hasDerivAt_riccatiBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (riccatiBesselJ l)
      ((l + 1) / x * riccatiBesselJ l x - riccatiBesselJ (l + 1) x) x := by
  refine (differentiable_riccatiBesselJ l x).hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination mul_deriv_riccatiBesselJ l x

/-- The derivative relation lowering the order,
`ψ_{l + 1}' = ψ_l - (l + 1) / x * ψ_{l + 1}`, on the whole line: at the origin both sides
vanish. -/
theorem hasDerivAt_riccatiBesselJ_succ' (l : ℕ) (x : ℝ) :
    HasDerivAt (riccatiBesselJ (l + 1))
      (riccatiBesselJ l x - (l + 1) / x * riccatiBesselJ (l + 1) x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (hasDerivAt_riccatiBesselJ (l + 1) 0).congr_deriv (by simp [sphericalBesselJ_apply_zero])
  refine (differentiable_riccatiBesselJ (l + 1) x).hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination mul_deriv_riccatiBesselJ_succ' l x

/-- The derivative of `ψ_l` for `x ≠ 0`, `ψ_l' = (l + 1) / x * ψ_l - ψ_{l + 1}`. -/
@[grind =]
theorem deriv_riccatiBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (riccatiBesselJ l) x = (l + 1) / x * riccatiBesselJ l x - riccatiBesselJ (l + 1) x :=
  (hasDerivAt_riccatiBesselJ_of_ne_zero l hx).deriv

/-- The derivative of `ψ_{l + 1}` on the whole line,
`ψ_{l + 1}' = ψ_l - (l + 1) / x * ψ_{l + 1}`. -/
@[grind =]
theorem deriv_riccatiBesselJ_succ' (l : ℕ) (x : ℝ) :
    deriv (riccatiBesselJ (l + 1)) x =
      riccatiBesselJ l x - (l + 1) / x * riccatiBesselJ (l + 1) x :=
  (hasDerivAt_riccatiBesselJ_succ' l x).deriv

/-- The dictionary for the second derivative: `ψ_l''(x) = 2 j_l'(x) + x j_l''(x)` on the whole
line. -/
theorem hasDerivAt_deriv_riccatiBesselJ (l : ℕ) (x : ℝ) :
    HasDerivAt (deriv (riccatiBesselJ l))
      (2 * deriv (sphericalBesselJ l) x + x * deriv (deriv (sphericalBesselJ l)) x) x := by
  have h : deriv (riccatiBesselJ l) =
      fun y => sphericalBesselJ l y + y * deriv (sphericalBesselJ l) y :=
    funext (deriv_riccatiBesselJ l)
  rw [h]
  refine ((differentiable_sphericalBesselJ l x).hasDerivAt.add ((hasDerivAt_id' x).mul
    (hasDerivAt_deriv_sphericalBesselJ l x).differentiableAt.hasDerivAt)).congr_deriv ?_
  ring

/-- The dictionary for the second derivative: `ψ_l''(x) = 2 j_l'(x) + x j_l''(x)` on the whole
line. -/
theorem deriv_deriv_riccatiBesselJ (l : ℕ) (x : ℝ) :
    deriv (deriv (riccatiBesselJ l)) x =
      2 * deriv (sphericalBesselJ l) x + x * deriv (deriv (sphericalBesselJ l)) x :=
  (hasDerivAt_deriv_riccatiBesselJ l x).deriv

/-- `ψ_l` solves the Riccati-Bessel equation of order `l` on the whole line:
`x ^ 2 ψ_l'' + (x ^ 2 - l (l + 1)) ψ_l = 0`. It is `x` times the spherical Bessel equation
`sphericalBesselJ_equation` of `j_l`. -/
theorem riccatiBesselJ_equation (l : ℕ) (x : ℝ) :
    x ^ 2 * deriv (deriv (riccatiBesselJ l)) x + (x ^ 2 - l * (l + 1)) * riccatiBesselJ l x =
      0 := by
  rw [deriv_deriv_riccatiBesselJ, riccatiBesselJ_def]
  linear_combination x * sphericalBesselJ_equation l x

/-- The Riccati-Bessel equation solved for the second derivative, as a `HasDerivAt` statement: an
equation without a first-derivative term, `ψ_l'' = (l (l + 1) / x ^ 2 - 1) ψ_l` for `x ≠ 0`. -/
theorem hasDerivAt_deriv_riccatiBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (riccatiBesselJ l)) ((l * (l + 1) / x ^ 2 - 1) * riccatiBesselJ l x) x := by
  refine (hasDerivAt_deriv_riccatiBesselJ l x).congr_deriv ?_
  rw [deriv_deriv_sphericalBesselJ_of_ne_zero l hx, riccatiBesselJ_def]
  field_simp
  ring

/-- The Riccati-Bessel equation solved for the second derivative, an equation without a
first-derivative term: `ψ_l'' = (l (l + 1) / x ^ 2 - 1) ψ_l` for `x ≠ 0`. -/
@[grind =]
theorem deriv_deriv_riccatiBesselJ_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (riccatiBesselJ l)) x = (l * (l + 1) / x ^ 2 - 1) * riccatiBesselJ l x :=
  (hasDerivAt_deriv_riccatiBesselJ_of_ne_zero l hx).deriv

/-! ### The Riccati-Bessel function of the second kind -/

/-- The Riccati-Bessel function of the second kind of order `l`, `φ_l(x) = x y_l(x)`
(`riccatiBesselY_def`). It is meaningful for `x ≠ 0`; at `x = 0` it takes Lean's junk value `0`
(`riccatiBesselY_apply_zero`). -/
noncomputable def riccatiBesselY (l : ℕ) (x : ℝ) : ℝ := x * sphericalBesselY l x

/-- The Riccati-Bessel function `φ_l(x)` is `x y_l(x)`. -/
theorem riccatiBesselY_def (l : ℕ) (x : ℝ) : riccatiBesselY l x = x * sphericalBesselY l x :=
  (rfl)

/-- The inverse of the dictionary: `y_l(x) = φ_l(x) / x`. It holds at `x = 0` too, where both
sides are junk values `0`. -/
theorem sphericalBesselY_eq_riccatiBesselY_div (l : ℕ) (x : ℝ) :
    sphericalBesselY l x = riccatiBesselY l x / x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [riccatiBesselY_def, mul_div_cancel_left₀ _ hx]

/-- The value at the origin is Lean's junk value `0`. -/
@[simp]
theorem riccatiBesselY_apply_zero (l : ℕ) : riccatiBesselY l 0 = 0 := by
  rw [riccatiBesselY_def, zero_mul]

/-- The order-zero Riccati-Bessel function of the second kind, `φ_0(x) = -cos x` for `x ≠ 0`. -/
@[simp]
theorem riccatiBesselY_zero {x : ℝ} (hx : x ≠ 0) : riccatiBesselY 0 x = -cos x := by
  rw [riccatiBesselY_def, sphericalBesselY_zero, mul_div_cancel₀ _ hx]

/-- The order-one Riccati-Bessel function of the second kind, `φ_1(x) = -cos x / x - sin x`. At
`x = 0` both sides vanish, the right-hand side through Lean's convention `cos 0 / 0 = 0`. -/
@[simp]
theorem riccatiBesselY_one (x : ℝ) : riccatiBesselY 1 x = -cos x / x - sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [riccatiBesselY_def, sphericalBesselY_one]
    field_simp

/-- Every `φ_l` is real analytic off the origin. -/
@[fun_prop]
theorem analyticAt_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    AnalyticAt ℝ (riccatiBesselY l) x := by
  have h : riccatiBesselY l = fun y => y * sphericalBesselY l y := funext (riccatiBesselY_def l)
  rw [h]
  exact analyticAt_id.mul (analyticAt_sphericalBesselY l hx)

/-- Every `φ_l` is smooth off the origin. -/
@[fun_prop]
theorem contDiffAt_riccatiBesselY (l : ℕ) {x : ℝ} {n : WithTop ℕ∞} (hx : x ≠ 0) :
    ContDiffAt ℝ n (riccatiBesselY l) x :=
  (analyticAt_riccatiBesselY l hx).contDiffAt

/-- Every `φ_l` is differentiable off the origin. -/
@[fun_prop]
theorem differentiableAt_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (riccatiBesselY l) x :=
  (analyticAt_riccatiBesselY l hx).differentiableAt

/-- Every `φ_l` is continuous off the origin. -/
@[fun_prop]
theorem continuousAt_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (riccatiBesselY l) x :=
  (differentiableAt_riccatiBesselY l hx).continuousAt

/-- The parity of the Riccati-Bessel functions of the second kind:
`φ_l(-x) = (-1) ^ l φ_l(x)`. -/
@[simp]
theorem riccatiBesselY_neg (l : ℕ) (x : ℝ) :
    riccatiBesselY l (-x) = (-1) ^ l * riccatiBesselY l x := by
  rw [riccatiBesselY_def, riccatiBesselY_def, sphericalBesselY_neg]
  ring

/-- The three-term recurrence in the order:
`x φ_{l + 2}(x) = (2 l + 3) φ_{l + 1}(x) - x φ_l(x)`, the same as that of `ψ_l`
(`mul_riccatiBesselJ_add_two`). -/
@[grind =]
theorem mul_riccatiBesselY_add_two (l : ℕ) (x : ℝ) :
    x * riccatiBesselY (l + 2) x =
      (2 * l + 3) * riccatiBesselY (l + 1) x - x * riccatiBesselY l x := by
  simp only [riccatiBesselY_def]
  linear_combination x * mul_sphericalBesselY_add_two l x

/-- The dictionary for the derivative: `φ_l'(x) = y_l(x) + x y_l'(x)` for `x ≠ 0`. The derivative
in terms of the Riccati forms alone is `hasDerivAt_riccatiBesselY_of_ne_zero`. -/
theorem hasDerivAt_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (riccatiBesselY l)
      (sphericalBesselY l x + x * deriv (sphericalBesselY l) x) x := by
  have h : riccatiBesselY l = fun y => y * sphericalBesselY l y := funext (riccatiBesselY_def l)
  rw [h]
  refine ((hasDerivAt_id' x).mul
    (differentiableAt_sphericalBesselY l hx).hasDerivAt).congr_deriv ?_
  ring

/-- The dictionary for the derivative: `φ_l'(x) = y_l(x) + x y_l'(x)` for `x ≠ 0`. The derivative
in terms of the Riccati forms alone is `deriv_riccatiBesselY_of_ne_zero`. -/
theorem deriv_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (riccatiBesselY l) x = sphericalBesselY l x + x * deriv (sphericalBesselY l) x :=
  (hasDerivAt_riccatiBesselY l hx).deriv

/-- The ladder relation raising the order, `x φ_l'(x) = (l + 1) φ_l(x) - x φ_{l + 1}(x)`. It
holds trivially at `x = 0`, where both sides vanish. -/
@[grind =]
theorem mul_deriv_riccatiBesselY (l : ℕ) (x : ℝ) :
    x * deriv (riccatiBesselY l) x =
      (l + 1) * riccatiBesselY l x - x * riccatiBesselY (l + 1) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [deriv_riccatiBesselY l hx, deriv_sphericalBesselY_of_ne_zero l hx]
    simp only [riccatiBesselY_def]
    field_simp
    ring

/-- The ladder relation lowering the order,
`x φ_{l + 1}'(x) = x φ_l(x) - (l + 1) φ_{l + 1}(x)`. It holds trivially at `x = 0`, where both
sides vanish. -/
@[grind =]
theorem mul_deriv_riccatiBesselY_succ' (l : ℕ) (x : ℝ) :
    x * deriv (riccatiBesselY (l + 1)) x =
      x * riccatiBesselY l x - (l + 1) * riccatiBesselY (l + 1) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [deriv_riccatiBesselY (l + 1) hx, deriv_sphericalBesselY_succ'_of_ne_zero l hx]
    simp only [riccatiBesselY_def]
    field_simp
    ring

/-- The derivative relation raising the order, `φ_l' = (l + 1) / x * φ_l - φ_{l + 1}` for
`x ≠ 0`. -/
theorem hasDerivAt_riccatiBesselY_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (riccatiBesselY l)
      ((l + 1) / x * riccatiBesselY l x - riccatiBesselY (l + 1) x) x := by
  refine (differentiableAt_riccatiBesselY l hx).hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination mul_deriv_riccatiBesselY l x

/-- The derivative relation lowering the order,
`φ_{l + 1}' = φ_l - (l + 1) / x * φ_{l + 1}` for `x ≠ 0`. -/
theorem hasDerivAt_riccatiBesselY_succ'_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (riccatiBesselY (l + 1))
      (riccatiBesselY l x - (l + 1) / x * riccatiBesselY (l + 1) x) x := by
  refine (differentiableAt_riccatiBesselY (l + 1) hx).hasDerivAt.congr_deriv ?_
  field_simp
  linear_combination mul_deriv_riccatiBesselY_succ' l x

/-- The derivative of `φ_l` for `x ≠ 0`, `φ_l' = (l + 1) / x * φ_l - φ_{l + 1}`. -/
@[grind =]
theorem deriv_riccatiBesselY_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (riccatiBesselY l) x = (l + 1) / x * riccatiBesselY l x - riccatiBesselY (l + 1) x :=
  (hasDerivAt_riccatiBesselY_of_ne_zero l hx).deriv

/-- The derivative of `φ_{l + 1}` for `x ≠ 0`, `φ_{l + 1}' = φ_l - (l + 1) / x * φ_{l + 1}`. -/
@[grind =]
theorem deriv_riccatiBesselY_succ'_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (riccatiBesselY (l + 1)) x =
      riccatiBesselY l x - (l + 1) / x * riccatiBesselY (l + 1) x :=
  (hasDerivAt_riccatiBesselY_succ'_of_ne_zero l hx).deriv

/-- The dictionary for the second derivative: `φ_l''(x) = 2 y_l'(x) + x y_l''(x)` for `x ≠ 0`. -/
theorem hasDerivAt_deriv_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (riccatiBesselY l))
      (2 * deriv (sphericalBesselY l) x + x * deriv (deriv (sphericalBesselY l)) x) x := by
  -- near `x`, the derivative is given by the first-derivative dictionary
  have hev : (fun y => sphericalBesselY l y + y * deriv (sphericalBesselY l) y) =ᶠ[𝓝 x]
      deriv (riccatiBesselY l) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [deriv_riccatiBesselY l hy]
  have h := (differentiableAt_sphericalBesselY l hx).hasDerivAt.add ((hasDerivAt_id' x).mul
    (hasDerivAt_deriv_sphericalBesselY_of_ne_zero l hx).differentiableAt.hasDerivAt)
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  ring

/-- The dictionary for the second derivative: `φ_l''(x) = 2 y_l'(x) + x y_l''(x)` for `x ≠ 0`. -/
theorem deriv_deriv_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (riccatiBesselY l)) x =
      2 * deriv (sphericalBesselY l) x + x * deriv (deriv (sphericalBesselY l)) x :=
  (hasDerivAt_deriv_riccatiBesselY l hx).deriv

/-- The Riccati-Bessel equation solved for the second derivative, as a `HasDerivAt` statement: an
equation without a first-derivative term, `φ_l'' = (l (l + 1) / x ^ 2 - 1) φ_l` for `x ≠ 0`. -/
theorem hasDerivAt_deriv_riccatiBesselY_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (riccatiBesselY l)) ((l * (l + 1) / x ^ 2 - 1) * riccatiBesselY l x) x := by
  refine (hasDerivAt_deriv_riccatiBesselY l hx).congr_deriv ?_
  rw [deriv_deriv_sphericalBesselY_of_ne_zero l hx, riccatiBesselY_def]
  field_simp
  ring

/-- The Riccati-Bessel equation solved for the second derivative, an equation without a
first-derivative term: `φ_l'' = (l (l + 1) / x ^ 2 - 1) φ_l` for `x ≠ 0`. -/
@[grind =]
theorem deriv_deriv_riccatiBesselY_of_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (riccatiBesselY l)) x = (l * (l + 1) / x ^ 2 - 1) * riccatiBesselY l x :=
  (hasDerivAt_deriv_riccatiBesselY_of_ne_zero l hx).deriv

/-- `φ_l` solves the Riccati-Bessel equation of order `l`:
`x ^ 2 φ_l'' + (x ^ 2 - l (l + 1)) φ_l = 0`. It holds trivially at `x = 0`, where both terms
vanish. -/
theorem riccatiBesselY_equation (l : ℕ) (x : ℝ) :
    x ^ 2 * deriv (deriv (riccatiBesselY l)) x + (x ^ 2 - l * (l + 1)) * riccatiBesselY l x =
      0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [deriv_deriv_riccatiBesselY_of_ne_zero l hx]
  field_simp
  ring

/-! ### The cross product and the Wronskian -/

/-- The cross product of the two kinds, `ψ_{l + 1} φ_l - ψ_l φ_{l + 1} = 1` for `x ≠ 0`. -/
theorem riccatiBesselJ_succ_mul_riccatiBesselY_sub_riccatiBesselJ_mul_riccatiBesselY_succ
    (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    riccatiBesselJ (l + 1) x * riccatiBesselY l x -
      riccatiBesselJ l x * riccatiBesselY (l + 1) x = 1 := by
  have h :=
    sphericalBesselJ_succ_mul_sphericalBesselY_sub_sphericalBesselJ_mul_sphericalBesselY_succ l hx
  simp only [riccatiBesselJ_def, riccatiBesselY_def]
  field_simp at h
  linear_combination h

/-- The Wronskian of the two kinds, `ψ_l φ_l' - ψ_l' φ_l = 1` for `x ≠ 0`, in the convention of
`wronskian_sphericalBesselJ_sphericalBesselY`. It is `x ^ 2` times the Wronskian `x⁻²` of `j_l`
and `y_l`, and has no zero, so `ψ_l` and `φ_l` are linearly independent solutions of the
Riccati-Bessel equation on each half-line. -/
theorem wronskian_riccatiBesselJ_riccatiBesselY (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    riccatiBesselJ l x * deriv (riccatiBesselY l) x -
      deriv (riccatiBesselJ l) x * riccatiBesselY l x = 1 := by
  have h := wronskian_sphericalBesselJ_sphericalBesselY l hx
  rw [deriv_riccatiBesselJ, deriv_riccatiBesselY l hx]
  simp only [riccatiBesselJ_def, riccatiBesselY_def]
  field_simp at h
  linear_combination h

end EpsilonEridani
