/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Asymptotics.Cocompact
public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.SecondKind
public import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.Bounded

/-!
# Large-argument asymptotics of the spherical Bessel functions

The spherical Bessel functions of the first and second kind of order `l` behave for large `|x|`
like a sine and a cosine wave shifted by `l` right angles and damped by `1 / x`:

  `j_l(x) = sin (x - l π / 2) / x + O(1 / x ^ 2)`,
  `y_l(x) = -cos (x - l π / 2) / x + O(1 / x ^ 2)`.

This is the asymptotic form that defines a phase shift in partial-wave scattering: a free radial
solution of angular momentum `l` is a combination of the two kinds, so asymptotically a
combination of these two waves, whose phase lags that of the `s`-wave by `l π / 2`; the phase
shift measures the admixture of the second kind.

The estimates are stated along `cocompact ℝ`, that is as `x → +∞` and as `x → -∞` together; the
statements as `x → +∞` follow by `Asymptotics.IsBigO.mono` with `atTop_le_cocompact`. The same
shifted waves describe both ends of the line because of the parities `j_l(-x) = (-1) ^ l j_l(x)`
(`sphericalBesselJ_neg`) and `y_l(-x) = (-1) ^ (l + 1) y_l(x)` (`sphericalBesselY_neg`).

The proofs work with the Riccati-Bessel forms `x j_l(x)` and `x y_l(x)`, in which the three-term
recurrence `x f_{l + 2}(x) = (2 l + 3) f_{l + 1}(x) - x f_l(x)` common to both kinds
(`mul_sphericalBesselJ_add_two`, `mul_sphericalBesselY_add_two`) holds on the whole line with no
division. Two more right angles in the phase flip the sign of the shifted wave, so the remainders
`x f_l(x) - s_l(x)` satisfy the same recurrence up to the term `(2 l + 3) f_{l + 1}(x)`, which is
`O(1 / x)`. A two-step induction (`isBigO_mul_sub_inv_cocompact_of_sphericalBessel_recurrence`)
from the closed forms of the orders zero and one then bounds every remainder.

## Main statements

* `isBigO_mul_sub_inv_cocompact_of_sphericalBessel_recurrence`: for any family obeying the
  recurrence, an estimate `x f_l(x) = s_l(x) + O(1 / x)` with bounded sign-alternating
  `s_{l + 2} = -s_l` propagates from the orders zero and one to every order.
* `isBigO_deriv_add_div_inv_sq_cocompact_of_sphericalBessel_deriv`: for any family obeying the
  derivative identity `f_l' = (l / x) f_l - f_{l + 1}`, the estimates `f_l(x) = O(1 / x)` and
  `f_{l + 1}(x) = s(x) / x + O(1 / x ^ 2)` yield `f_l'(x) = -s(x) / x + O(1 / x ^ 2)`.
* `isBigO_mul_sphericalBesselJ_sub_sin_inv_cocompact` and
  `isBigO_mul_sphericalBesselY_add_cos_inv_cocompact`: the Riccati-Bessel forms,
  `x j_l(x) - sin (x - l π / 2) = O(1 / x)` and `x y_l(x) + cos (x - l π / 2) = O(1 / x)`.
* `isBigO_sphericalBesselJ_sub_sin_div_inv_sq_cocompact`:
  `j_l(x) - sin (x - l π / 2) / x = O(1 / x ^ 2)`, and
  `isLittleO_sphericalBesselJ_sub_sin_div_inv_cocompact`: its weaker form, the difference decays
  faster than `1 / x`.
* `isBigO_sphericalBesselY_add_cos_div_inv_sq_cocompact`:
  `y_l(x) + cos (x - l π / 2) / x = O(1 / x ^ 2)`, and
  `isLittleO_sphericalBesselY_add_cos_div_inv_cocompact`: its weaker form, the difference decays
  faster than `1 / x`.
* `isBigO_sphericalBesselJ_inv_cocompact`, `isBigO_sphericalBesselY_inv_cocompact`:
  `j_l(x), y_l(x) = O(1 / x)`, and `tendsto_sphericalBesselJ_cocompact`,
  `tendsto_sphericalBesselY_cocompact`: both tend to `0` as `|x| → ∞`.
* `isBigO_deriv_sphericalBesselJ_sub_cos_div_inv_sq_cocompact` and
  `isBigO_deriv_sphericalBesselY_sub_sin_div_inv_sq_cocompact`: the derivatives,
  `j_l'(x) - cos (x - l π / 2) / x = O(1 / x ^ 2)` and
  `y_l'(x) - sin (x - l π / 2) / x = O(1 / x ^ 2)`, with their `o(1 / x)` forms
  `isLittleO_deriv_sphericalBesselJ_sub_cos_div_inv_cocompact` and
  `isLittleO_deriv_sphericalBesselY_sub_sin_div_inv_cocompact`.
* `isBigO_deriv_sphericalBesselJ_inv_cocompact`, `isBigO_deriv_sphericalBesselY_inv_cocompact`:
  `j_l'(x), y_l'(x) = O(1 / x)`.

## References

* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, 10.1.16.
* NIST Digital Library of Mathematical Functions, §10.52(ii) (limiting forms for large argument).
-/

public section

open Filter Topology Real Asymptotics

namespace EpsilonEridani

/-- **Large-argument estimates propagate along the spherical Bessel recurrence.** Let `f_l` be a
family obeying the three-term recurrence `x f_{l + 2}(x) = (2 l + 3) f_{l + 1}(x) - x f_l(x)` of
both kinds of spherical Bessel function, and let `s_l` be bounded functions along `cocompact ℝ`
with `s_{l + 2} = -s_l`. If `x f_l(x) = s_l(x) + O(1 / x)` along `cocompact ℝ` for `l = 0` and
`l = 1`, then it holds for every `l`. -/
theorem isBigO_mul_sub_inv_cocompact_of_sphericalBessel_recurrence {f s : ℕ → ℝ → ℝ}
    (hf : ∀ l x, x * f (l + 2) x = (2 * l + 3) * f (l + 1) x - x * f l x)
    (hs : ∀ l x, s (l + 2) x = -s l x) (hs_bdd : ∀ l, s l =O[cocompact ℝ] fun _ => (1 : ℝ))
    (h₀ : (fun x => x * f 0 x - s 0 x) =O[cocompact ℝ] fun x => x⁻¹)
    (h₁ : (fun x => x * f 1 x - s 1 x) =O[cocompact ℝ] fun x => x⁻¹) (l : ℕ) :
    (fun x => x * f l x - s l x) =O[cocompact ℝ] fun x => x⁻¹ := by
  induction l using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₁
  | more l ih₀ ih₁ =>
    -- `x f_{l + 1}(x)` is within `O(1 / x)` of the bounded `s_{l + 1}`, so `f_{l + 1} = O(1 / x)`
    have hf₁ : f (l + 1) =O[cocompact ℝ] fun x => x⁻¹ := ih₁.inv_of_mul_sub_cocompact (hs_bdd _)
    -- the remainders obey the recurrence up to `(2 l + 3) f_{l + 1}(x)`
    refine ((hf₁.const_mul_left (2 * l + 3)).sub ih₀).congr_left fun x => ?_
    rw [hf l x, hs l x]
    ring

/-- **Large-argument estimates of the derivative from the spherical Bessel derivative identity.**
Let `f_l` be a family whose derivative obeys `f_l'(x) = (l / x) f_l(x) - f_{l + 1}(x)` for
`x ≠ 0`, as both kinds of spherical Bessel function do. If `f_l(x) = O(1 / x)` and
`f_{l + 1}(x) = s(x) / x + O(1 / x ^ 2)` along `cocompact ℝ`, then
`f_l'(x) = -s(x) / x + O(1 / x ^ 2)`. -/
theorem isBigO_deriv_add_div_inv_sq_cocompact_of_sphericalBessel_deriv {f : ℕ → ℝ → ℝ}
    {s : ℝ → ℝ} {l : ℕ} (hderiv : ∀ x, x ≠ 0 → deriv (f l) x = l / x * f l x - f (l + 1) x)
    (hf : f l =O[cocompact ℝ] fun x => x⁻¹)
    (hs : (fun x => f (l + 1) x - s x / x) =O[cocompact ℝ] fun x => (x ^ 2)⁻¹) :
    (fun x => deriv (f l) x + s x / x) =O[cocompact ℝ] fun x => (x ^ 2)⁻¹ := by
  -- the term `(l / x) f_l(x)` is `O(1 / x ^ 2)`
  have h₁ : (fun x => (l : ℝ) * x⁻¹ * f l x) =O[cocompact ℝ] fun x => (x ^ 2)⁻¹ :=
    (hf.inv_mul_inv_sq.const_mul_left (l : ℝ)).congr_left fun x => by ring
  refine (h₁.sub hs).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ne_cocompact 0] with x hx
  rw [hderiv x hx]
  ring

/-! ### The first kind -/

/-- **The Riccati-Bessel form of the large-argument asymptotics**: along `cocompact ℝ`,
`x j_l(x) = sin (x - l π / 2) + O(1 / x)`. -/
theorem isBigO_mul_sphericalBesselJ_sub_sin_inv_cocompact (l : ℕ) :
    (fun x => x * sphericalBesselJ l x - sin (x - l * (π / 2))) =O[cocompact ℝ]
      fun x => x⁻¹ := by
  refine isBigO_mul_sub_inv_cocompact_of_sphericalBessel_recurrence
    (s := fun l x => sin (x - l * (π / 2))) mul_sphericalBesselJ_add_two (fun l x => ?_)
    (fun l => isBigO_sin_comp_one _ _) ?_ ?_ l
  · -- two right angles more in the phase flip the sign of the shifted sine
    rw [show x - ((l + 2 : ℕ) : ℝ) * (π / 2) = x - l * (π / 2) - π by push_cast; ring, sin_sub_pi]
  · -- `x j_0(x) = x sinc x = sin x`
    exact (isBigO_zero _ _).congr_left fun x => by simp
  · -- `x j_1(x) - sin (x - π / 2) = sin x / x` for `x ≠ 0`
    refine (isBigO_sin_comp_one _ fun x => x).div_inv.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ne_cocompact 0] with x hx
    rw [Nat.cast_one, one_mul, sin_sub_pi_div_two, sphericalBesselJ_one]
    field_simp
    ring

/-- **The spherical Bessel functions decay like `1 / x`**: along `cocompact ℝ`,
`j_l(x) = O(1 / x)`. -/
theorem isBigO_sphericalBesselJ_inv_cocompact (l : ℕ) :
    sphericalBesselJ l =O[cocompact ℝ] fun x => x⁻¹ :=
  (isBigO_mul_sphericalBesselJ_sub_sin_inv_cocompact l).inv_of_mul_sub_cocompact
    (isBigO_sin_comp_one _ _)

/-- Every spherical Bessel function tends to zero as `|x| → ∞`. -/
theorem tendsto_sphericalBesselJ_cocompact (l : ℕ) :
    Tendsto (sphericalBesselJ l) (cocompact ℝ) (𝓝 0) :=
  (isBigO_sphericalBesselJ_inv_cocompact l).trans_tendsto tendsto_inv₀_cocompact

/-- **The large-argument asymptotics of the spherical Bessel functions**: along `cocompact ℝ`,
`j_l(x) = sin (x - l π / 2) / x + O(1 / x ^ 2)`. -/
theorem isBigO_sphericalBesselJ_sub_sin_div_inv_sq_cocompact (l : ℕ) :
    (fun x => sphericalBesselJ l x - sin (x - l * (π / 2)) / x) =O[cocompact ℝ]
      fun x => (x ^ 2)⁻¹ := by
  refine (isBigO_mul_sphericalBesselJ_sub_sin_inv_cocompact l).inv_mul_inv_sq.congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_ne_cocompact 0] with x hx
  field_simp

/-- **The large-argument asymptotics of the spherical Bessel functions**, in the form
`j_l(x) - sin (x - l π / 2) / x = o(1 / x)` along `cocompact ℝ`: the difference decays faster
than `1 / x`. -/
theorem isLittleO_sphericalBesselJ_sub_sin_div_inv_cocompact (l : ℕ) :
    (fun x => sphericalBesselJ l x - sin (x - l * (π / 2)) / x) =o[cocompact ℝ]
      fun x => x⁻¹ :=
  (isBigO_sphericalBesselJ_sub_sin_div_inv_sq_cocompact l).trans_isLittleO
    isLittleO_inv_sq_inv_cocompact

/-- **The large-argument asymptotics of the derivative**: along `cocompact ℝ`,
`j_l'(x) = cos (x - l π / 2) / x + O(1 / x ^ 2)`. -/
theorem isBigO_deriv_sphericalBesselJ_sub_cos_div_inv_sq_cocompact (l : ℕ) :
    (fun x => deriv (sphericalBesselJ l) x - cos (x - l * (π / 2)) / x) =O[cocompact ℝ]
      fun x => (x ^ 2)⁻¹ := by
  -- `sin (x - (l + 1) π / 2) = -cos (x - l π / 2)`
  refine (isBigO_deriv_add_div_inv_sq_cocompact_of_sphericalBessel_deriv
    (fun x hx => deriv_sphericalBesselJ_of_ne_zero l hx) (isBigO_sphericalBesselJ_inv_cocompact l)
    (isBigO_sphericalBesselJ_sub_sin_div_inv_sq_cocompact (l + 1))).congr_left fun x => ?_
  rw [show x - ((l + 1 : ℕ) : ℝ) * (π / 2) = x - l * (π / 2) - π / 2 by push_cast; ring,
    sin_sub_pi_div_two]
  ring

/-- **The large-argument asymptotics of the derivative**, in the form
`j_l'(x) - cos (x - l π / 2) / x = o(1 / x)` along `cocompact ℝ`: the difference decays faster
than `1 / x`. -/
theorem isLittleO_deriv_sphericalBesselJ_sub_cos_div_inv_cocompact (l : ℕ) :
    (fun x => deriv (sphericalBesselJ l) x - cos (x - l * (π / 2)) / x) =o[cocompact ℝ]
      fun x => x⁻¹ :=
  (isBigO_deriv_sphericalBesselJ_sub_cos_div_inv_sq_cocompact l).trans_isLittleO
    isLittleO_inv_sq_inv_cocompact

/-- **The derivatives of the spherical Bessel functions decay like `1 / x`**: along
`cocompact ℝ`, `j_l'(x) = O(1 / x)`. -/
theorem isBigO_deriv_sphericalBesselJ_inv_cocompact (l : ℕ) :
    deriv (sphericalBesselJ l) =O[cocompact ℝ] fun x => x⁻¹ := by
  -- `j_l'(x)` is `cos (x - l π / 2) / x = O(1 / x)` up to an `o(1 / x)` remainder
  exact ((isLittleO_deriv_sphericalBesselJ_sub_cos_div_inv_cocompact l).isBigO.add
    (isBigO_cos_comp_one _ _).div_inv).congr_left fun _ => sub_add_cancel _ _

/-! ### The second kind -/

/-- **The Riccati-Bessel form of the large-argument asymptotics of the second kind**: along
`cocompact ℝ`, `x y_l(x) = -cos (x - l π / 2) + O(1 / x)`. -/
theorem isBigO_mul_sphericalBesselY_add_cos_inv_cocompact (l : ℕ) :
    (fun x => x * sphericalBesselY l x + cos (x - l * (π / 2))) =O[cocompact ℝ]
      fun x => x⁻¹ := by
  refine (isBigO_mul_sub_inv_cocompact_of_sphericalBessel_recurrence
    (s := fun l x => -cos (x - l * (π / 2))) mul_sphericalBesselY_add_two (fun l x => ?_)
    (fun l => (isBigO_cos_comp_one _ _).neg_left) ?_ ?_ l).congr_left fun x => sub_neg_eq_add _ _
  · -- two right angles more in the phase flip the sign of the shifted cosine
    rw [show x - ((l + 2 : ℕ) : ℝ) * (π / 2) = x - l * (π / 2) - π by push_cast; ring, cos_sub_pi]
  · -- `x y_0(x) = -cos x` for `x ≠ 0`
    refine (isBigO_zero _ _).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ne_cocompact 0] with x hx
    rw [sphericalBesselY_zero]
    field_simp
    simp
  · -- `x y_1(x) + cos (x - π / 2) = -cos x / x` for `x ≠ 0`
    refine (isBigO_cos_comp_one _ fun x => x).div_inv.neg_left.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ne_cocompact 0] with x hx
    rw [Nat.cast_one, one_mul, cos_sub_pi_div_two, sphericalBesselY_one]
    field_simp
    ring

/-- **The spherical Bessel functions of the second kind decay like `1 / x`**: along
`cocompact ℝ`, `y_l(x) = O(1 / x)`. -/
theorem isBigO_sphericalBesselY_inv_cocompact (l : ℕ) :
    sphericalBesselY l =O[cocompact ℝ] fun x => x⁻¹ :=
  ((isBigO_mul_sphericalBesselY_add_cos_inv_cocompact l).congr_left fun _ =>
    (sub_neg_eq_add _ _).symm).inv_of_mul_sub_cocompact (isBigO_cos_comp_one _ _).neg_left

/-- Every spherical Bessel function of the second kind tends to zero as `|x| → ∞`. -/
theorem tendsto_sphericalBesselY_cocompact (l : ℕ) :
    Tendsto (sphericalBesselY l) (cocompact ℝ) (𝓝 0) :=
  (isBigO_sphericalBesselY_inv_cocompact l).trans_tendsto tendsto_inv₀_cocompact

/-- **The large-argument asymptotics of the spherical Bessel functions of the second kind**:
along `cocompact ℝ`, `y_l(x) = -cos (x - l π / 2) / x + O(1 / x ^ 2)`. -/
theorem isBigO_sphericalBesselY_add_cos_div_inv_sq_cocompact (l : ℕ) :
    (fun x => sphericalBesselY l x + cos (x - l * (π / 2)) / x) =O[cocompact ℝ]
      fun x => (x ^ 2)⁻¹ := by
  refine (isBigO_mul_sphericalBesselY_add_cos_inv_cocompact l).inv_mul_inv_sq.congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_ne_cocompact 0] with x hx
  field_simp

/-- **The large-argument asymptotics of the spherical Bessel functions of the second kind**, in
the form `y_l(x) + cos (x - l π / 2) / x = o(1 / x)` along `cocompact ℝ`: the difference between
`y_l(x)` and `-cos (x - l π / 2) / x` decays faster than `1 / x`. -/
theorem isLittleO_sphericalBesselY_add_cos_div_inv_cocompact (l : ℕ) :
    (fun x => sphericalBesselY l x + cos (x - l * (π / 2)) / x) =o[cocompact ℝ]
      fun x => x⁻¹ :=
  (isBigO_sphericalBesselY_add_cos_div_inv_sq_cocompact l).trans_isLittleO
    isLittleO_inv_sq_inv_cocompact

/-- **The large-argument asymptotics of the derivative of the second kind**: along
`cocompact ℝ`, `y_l'(x) = sin (x - l π / 2) / x + O(1 / x ^ 2)`. -/
theorem isBigO_deriv_sphericalBesselY_sub_sin_div_inv_sq_cocompact (l : ℕ) :
    (fun x => deriv (sphericalBesselY l) x - sin (x - l * (π / 2)) / x) =O[cocompact ℝ]
      fun x => (x ^ 2)⁻¹ := by
  -- `-cos (x - (l + 1) π / 2) = -sin (x - l π / 2)`
  refine (isBigO_deriv_add_div_inv_sq_cocompact_of_sphericalBessel_deriv
    (s := fun x => -cos (x - ((l + 1 : ℕ) : ℝ) * (π / 2)))
    (fun x hx => deriv_sphericalBesselY_of_ne_zero l hx) (isBigO_sphericalBesselY_inv_cocompact l)
    ((isBigO_sphericalBesselY_add_cos_div_inv_sq_cocompact (l + 1)).congr_left fun x => by
      ring)).congr_left fun x => ?_
  rw [show x - ((l + 1 : ℕ) : ℝ) * (π / 2) = x - l * (π / 2) - π / 2 by push_cast; ring,
    cos_sub_pi_div_two]
  ring

/-- **The large-argument asymptotics of the derivative of the second kind**, in the form
`y_l'(x) - sin (x - l π / 2) / x = o(1 / x)` along `cocompact ℝ`: the difference decays faster
than `1 / x`. -/
theorem isLittleO_deriv_sphericalBesselY_sub_sin_div_inv_cocompact (l : ℕ) :
    (fun x => deriv (sphericalBesselY l) x - sin (x - l * (π / 2)) / x) =o[cocompact ℝ]
      fun x => x⁻¹ :=
  (isBigO_deriv_sphericalBesselY_sub_sin_div_inv_sq_cocompact l).trans_isLittleO
    isLittleO_inv_sq_inv_cocompact

/-- **The derivatives of the spherical Bessel functions of the second kind decay like `1 / x`**:
along `cocompact ℝ`, `y_l'(x) = O(1 / x)`. -/
theorem isBigO_deriv_sphericalBesselY_inv_cocompact (l : ℕ) :
    deriv (sphericalBesselY l) =O[cocompact ℝ] fun x => x⁻¹ := by
  -- `y_l'(x)` is `sin (x - l π / 2) / x = O(1 / x)` up to an `o(1 / x)` remainder
  exact ((isLittleO_deriv_sphericalBesselY_sub_sin_div_inv_cocompact l).isBigO.add
    (isBigO_sin_comp_one _ _).div_inv).congr_left fun _ => sub_add_cancel _ _

end EpsilonEridani
