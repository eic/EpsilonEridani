/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Comparisons with `x⁻¹` along a filter, and a ratio of quadratics near `0`

Elementary estimates for functions on a normed division ring (such as `ℝ` or `ℂ`) against powers
of `x⁻¹`, along an arbitrary filter:

* `Asymptotics.IsBigO.inv_of_mul`: if `x f(x)` is bounded along a filter on which `x` is
  eventually nonzero, then `f(x) = O(1 / x)`;
* `Asymptotics.IsBigO.inv_of_mul_sub`: the same when `x f(x)` is within `O(1)` of a bounded
  function;
* `Asymptotics.IsBigO.div_inv`: a bounded function divided by `x` is `O(1 / x)`;
* `Asymptotics.IsBigO.inv_mul_inv_sq`: multiplying an `O(1 / x)` function by `x⁻¹` gives an
  `O(1 / x ^ 2)` function;
* `Asymptotics.isLittleO_inv_sq_inv`: along a filter on which `x⁻¹ → 0`, `1 / x ^ 2 = o(1 / x)`.

They are the estimates by which large-argument asymptotics of special functions, such as the
spherical Bessel functions, are reduced from bounds on `x f(x)` to bounds on `f(x)`; the forms
along `cocompact 𝕜` are in `EpsilonEridani.Mathematics.Analysis.Asymptotics.Cocompact`.

Near `0`, `Asymptotics.isBigO_quadratic_div_quadratic_sub_mul` gives the first-order expansion
`(t a + t² b) / (c + t d + t² e) = t (a / c) + O(t²)` of a ratio of quadratics with `c ≠ 0`, the
form in which a ratio of cross sections expanded in a small coupling or propagator ratio is
linearised.
-/

public section

open Filter Topology

namespace Asymptotics

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] {l : Filter 𝕜}

/-- If `x f(x)` is bounded along a filter on which `x` is eventually nonzero, then
`f(x) = O(1 / x)` there, since `f(x) = x⁻¹ (x f(x))` for `x ≠ 0`. -/
theorem IsBigO.inv_of_mul {f : 𝕜 → 𝕜} (h : (fun x => x * f x) =O[l] fun _ => (1 : 𝕜))
    (h₀ : ∀ᶠ x in l, x ≠ 0) : f =O[l] fun x => x⁻¹ := by
  refine ((isBigO_refl (fun x : 𝕜 => x⁻¹) _).mul h).congr' ?_ (.of_forall fun x => mul_one _)
  filter_upwards [h₀] with x hx
  rw [inv_mul_cancel_left₀ hx]

/-- If `x f(x)` is within `O(1)` of a bounded function `g` along a filter on which `x` is
eventually nonzero, then `f(x) = O(1 / x)`: `x f(x)` is then itself bounded. -/
theorem IsBigO.inv_of_mul_sub {f g : 𝕜 → 𝕜}
    (h : (fun x => x * f x - g x) =O[l] fun _ => (1 : 𝕜)) (hg : g =O[l] fun _ => (1 : 𝕜))
    (h₀ : ∀ᶠ x in l, x ≠ 0) : f =O[l] fun x => x⁻¹ :=
  ((h.add hg).congr_left fun _ => sub_add_cancel _ _).inv_of_mul h₀

/-- A bounded function divided by `x` is `O(1 / x)`. -/
theorem IsBigO.div_inv {f : 𝕜 → 𝕜} (h : f =O[l] fun _ => (1 : 𝕜)) :
    (fun x => f x / x) =O[l] fun x => x⁻¹ :=
  (h.mul (isBigO_refl (fun x : 𝕜 => x⁻¹) _)).congr (fun _ => (div_eq_mul_inv _ _).symm)
    fun _ => one_mul _

/-- Multiplying an `O(1 / x)` function by `x⁻¹` gives an `O(1 / x ^ 2)` function. -/
theorem IsBigO.inv_mul_inv_sq {f : 𝕜 → 𝕜} (h : f =O[l] fun x => x⁻¹) :
    (fun x => x⁻¹ * f x) =O[l] fun x => (x ^ 2)⁻¹ :=
  ((isBigO_refl (fun x : 𝕜 => x⁻¹) _).mul h).congr_right fun x => by rw [← sq, inv_pow]

/-- Along a filter on which `x⁻¹ → 0`, `1 / x ^ 2` decays faster than `1 / x`. -/
theorem isLittleO_inv_sq_inv (h : Tendsto (fun x : 𝕜 => x⁻¹) l (𝓝 0)) :
    (fun x : 𝕜 => (x ^ 2)⁻¹) =o[l] fun x => x⁻¹ :=
  ((isBigO_refl (fun x : 𝕜 => x⁻¹) _).mul_isLittleO ((isLittleO_one_iff 𝕜).2 h)).congr
    (fun x => by rw [← sq, inv_pow]) fun _ => mul_one _

section quadratic

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **A ratio of quadratics to first order.** If `c ≠ 0`, then
`(t a + t² b) / (c + t d + t² e) = t (a / c) + O(t²)` as `t → 0`: the difference is `t²` times
`(b c - a d - t a e) / ((c + t d + t² e) c)`, which is continuous at `0`. -/
theorem isBigO_quadratic_div_quadratic_sub_mul (a b c d e : 𝕜) (hc : c ≠ 0) :
    (fun t => (t * a + t ^ 2 * b) / (c + t * d + t ^ 2 * e) - t * (a / c))
      =O[𝓝 0] fun t => t ^ 2 := by
  have hD : ContinuousAt (fun t : 𝕜 => c + t * d + t ^ 2 * e) 0 := by fun_prop
  have hg : ContinuousAt
      (fun t : 𝕜 => (b * c - a * d - t * a * e) / ((c + t * d + t ^ 2 * e) * c)) 0 :=
    (by fun_prop : Continuous fun t : 𝕜 => b * c - a * d - t * a * e).continuousAt.div
      (hD.mul continuousAt_const) (by simpa using mul_ne_zero hc hc)
  refine isBigO_iff_exists_eq_mul.2 ⟨_, hg.norm.tendsto.isBoundedUnder_le, ?_⟩
  filter_upwards [hD.eventually_ne (by simpa using hc)] with t ht
  simp only [Pi.mul_apply]
  field_simp
  ring

end quadratic

end Asymptotics
