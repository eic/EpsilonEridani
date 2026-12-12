/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.SetIntegralProd
public import EpsilonEridani.QFT.Factorization.Convolution.Algebra

/-!
# Associativity of the Mellin convolution

The Mellin convolution `mellinConv` of
`EpsilonEridani.QFT.Factorization.Convolution.Algebra` is associative,
```
((f ⊗ g) ⊗ h) (x) = (f ⊗ (g ⊗ h)) (x),
```
at every `x ∈ (0,1]` at which the three-fold integrand is jointly integrable. Together with
commutativity and bilinearity this makes the Mellin convolution the product of a commutative,
associative algebra without unit; it is what allows an iterated convolution such as
`C ⊗ P ⊗ f` of a coefficient function, a splitting kernel and a density to be written without
brackets.

Written out, the left-hand side is the iterated integral
```
((f ⊗ g) ⊗ h) (x) = ∫_x^1 dy ∫_y^1 du  f(u) g(y/u) h(x/y) / (u y)
```
over the triangle `x ≤ y ≤ u ≤ 1`. Exchanging the order of integration on that triangle
(`EpsilonEridani.integral_Icc_integral_Icc_swap`) and substituting `y = u v` in the inner
integral gives
```
∫_x^1 du f(u) / u ∫_{x/u}^1 dv  g(v) h(x/(u v)) / v = (f ⊗ (g ⊗ h)) (x).
```
The exchange is Fubini's theorem, so the hypothesis of `mellinConv_assoc_apply` is the
integrability of `(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` on the triangle, with respect to Lebesgue
measure on `ℝ × ℝ`. Unlike commutativity, which holds with no hypothesis at all, associativity
exchanges the order of a double integral: the iterated integrals on either side are Bochner
integrals, set to `0` where they do not converge, and joint integrability is what licenses the
exchange. For densities that are
measurable and bounded on `(0,1]` the hypothesis holds at every point
(`integrableOn_mellinConv_assoc_of_bounded`), and associativity holds without further
assumption (`mellinConv_assoc_of_bounded`).

The group `(0, ∞)` under multiplication with Haar measure `dy / y` carries this convolution, and
Mathlib's `MeasureTheory.convolution_assoc` proves associativity for convolutions on additive
groups. The proof here is direct, by Fubini on the triangle, because `mellinConv` is defined by
an integral over `[x, 1]` with the support in `(0,1]` built in, rather than as a group
convolution.

## Main results

* `mellinConv_assoc_apply`: associativity at a point, under joint integrability on the
  triangle.
* `mellinConv_assoc`: associativity as an identity of functions, under joint integrability at
  every point of `(0,1]`.
* `integrableOn_mellinConv_assoc_of_bounded`, `mellinConv_assoc_of_bounded`: for measurable
  densities bounded on `(0,1]` the joint integrability holds, so the convolution is associative.

## References

- F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

/-- The inner integral of `f ⊗ (g ⊗ h)` at `x`, written in the variable `y = u v` of
`(f ⊗ g) ⊗ h`: for `0 < x ≤ u`,
`∫_{[x,u]} f(u) g(y/u) h(x/y) / (u y) dy = f(u) (g ⊗ h)(x/u) / u`. -/
private theorem setIntegral_Icc_mellinConv_assoc_inner (f g h : ℝ → ℝ) {x u : ℝ}
    (hx : 0 < x) (hu : u ∈ Icc x 1) :
    ∫ y in Icc x u, f u * g (y / u) * h (x / y) / (u * y) =
      f u * mellinConv g h (x / u) / u := by
  have hu0 : 0 < u := hx.trans_le hu.1
  have hxu : x / u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx hu0, (div_le_one hu0).mpr hu.1⟩
  have hle : x / u ≤ 1 := hxu.2
  rw [mellinConv_apply_of_mem g h hxu, mul_div_right_comm, ← integral_const_mul,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.1, ← intervalIntegral.integral_of_le hle]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun y => f u * g (y / u) * h (x / y) / (u * y)) (a := x / u) (b := 1) u
  rw [mul_div_cancel₀ x hu0.ne', mul_one] at hsub
  rw [← hsub, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hle] at hv
  have hv0 : 0 < v := hxu.1.trans_le hv.1
  simp only [mul_div_cancel_left₀ v hu0.ne', div_mul_eq_div_div]
  field_simp

/-- **Associativity of the Mellin convolution** at a point `x`:
`((f ⊗ g) ⊗ h) (x) = (f ⊗ (g ⊗ h)) (x)`, provided that, when `x ∈ (0,1]`, the integrand
`(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` of the iterated integral defining `((f ⊗ g) ⊗ h) (x)` is
integrable on the triangle `x ≤ y ≤ u ≤ 1`. -/
theorem mellinConv_assoc_apply {f g h : ℝ → ℝ} {x : ℝ}
    (hint : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn
      (fun p : ℝ × ℝ => f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1))
      {p | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}) :
    mellinConv (mellinConv f g) h x = mellinConv f (mellinConv g h) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hint' := hint hx
    rw [Measure.volume_eq_prod] at hint'
    rw [mellinConv_apply_of_mem _ _ hx, mellinConv_apply_of_mem _ _ hx]
    -- Write the outer integrand of `(f ⊗ g) ⊗ h` as an integral over the slice `[y, 1]`.
    have hleft : ∀ y ∈ Icc x 1, mellinConv f g y * h (x / y) / y =
        ∫ u in Icc y 1, f u * g (y / u) * h (x / y) / (u * y) := fun y hy => by
      have hy0 : 0 < y := hx.1.trans_le hy.1
      rw [mellinConv_apply_of_mem f g ⟨hy0, hy.2⟩, mul_div_assoc, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hu0 : 0 < u := hy0.trans_le hu.1
      field_simp
    rw [setIntegral_congr_fun measurableSet_Icc hleft,
      integral_Icc_integral_Icc_swap (F := fun p : ℝ × ℝ =>
        f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1)) hint']
    exact setIntegral_congr_fun measurableSet_Icc fun u hu =>
      setIntegral_Icc_mellinConv_assoc_inner f g h hx.1 hu
  · rw [mellinConv_apply_eq_zero_of_notMem _ _ hx, mellinConv_apply_eq_zero_of_notMem _ _ hx]

/-- **Associativity of the Mellin convolution**: `(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)`, provided that at
every `x ∈ (0,1]` the integrand `(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` is integrable on the
triangle `x ≤ y ≤ u ≤ 1`. -/
theorem mellinConv_assoc {f g h : ℝ → ℝ}
    (hint : ∀ x ∈ Ioc (0 : ℝ) 1, IntegrableOn
      (fun p : ℝ × ℝ => f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1))
      {p | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}) :
    mellinConv (mellinConv f g) h = mellinConv f (mellinConv g h) :=
  funext fun x => mellinConv_assoc_apply (hint x)

/-- For measurable densities bounded on `(0,1]`, the integrand
`(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` of `((f ⊗ g) ⊗ h) (x)` is integrable on the triangle
`x ≤ y ≤ u ≤ 1` at every `x ∈ (0,1]`. -/
theorem integrableOn_mellinConv_assoc_of_bounded {f g h : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) {Cf Cg Ch : ℝ}
    (hfC : ∀ y ∈ Ioc (0 : ℝ) 1, |f y| ≤ Cf) (hgC : ∀ y ∈ Ioc (0 : ℝ) 1, |g y| ≤ Cg)
    (hhC : ∀ y ∈ Ioc (0 : ℝ) 1, |h y| ≤ Ch) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun p : ℝ × ℝ => f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1))
      {p | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hfC 1 h1)
  have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hgC 1 h1)
  have hCh : 0 ≤ Ch := (abs_nonneg _).trans (hhC 1 h1)
  have hsub : {p : ℝ × ℝ | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} ⊆ Icc x 1 ×ˢ Icc x 1 :=
    fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have hfin : volume {p : ℝ × ℝ | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  refine Measure.integrableOn_of_bounded (M := Cf * Cg * Ch / (x * x)) hfin
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' ?_).mpr (Filter.Eventually.of_forall fun p hp => ?_)
  · exact measurableSet_triangle x 1
  obtain ⟨hy, hyu, hu⟩ := hp
  have hy0 : 0 < p.1 := hx.1.trans_le hy
  have hu0 : 0 < p.2 := hy0.trans_le hyu
  have hfu := hfC p.2 ⟨hu0, hu⟩
  have hgyu := hgC (p.1 / p.2) ⟨div_pos hy0 hu0, (div_le_one hu0).mpr hyu⟩
  have hhxy := hhC (x / p.1) ⟨div_pos hx.1 hy0, (div_le_one hy0).mpr hy⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hu0 hy0)]
  refine div_le_div₀ (mul_nonneg (mul_nonneg hCf hCg) hCh) ?_ (mul_pos hx.1 hx.1)
    (mul_le_mul (hy.trans hyu) hy hx.1.le hu0.le)
  exact mul_le_mul (mul_le_mul hfu hgyu (abs_nonneg _) hCf) hhxy (abs_nonneg _)
    (mul_nonneg hCf hCg)

/-- **Associativity of the Mellin convolution for bounded densities**: if `f`, `g` and `h` are
measurable and bounded on `(0,1]`, then `(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)`. -/
theorem mellinConv_assoc_of_bounded {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {Cf Cg Ch : ℝ} (hfC : ∀ y ∈ Ioc (0 : ℝ) 1, |f y| ≤ Cf)
    (hgC : ∀ y ∈ Ioc (0 : ℝ) 1, |g y| ≤ Cg) (hhC : ∀ y ∈ Ioc (0 : ℝ) 1, |h y| ≤ Ch) :
    mellinConv (mellinConv f g) h = mellinConv f (mellinConv g h) :=
  mellinConv_assoc fun _ hx =>
    integrableOn_mellinConv_assoc_of_bounded hf hg hh hfC hgC hhC hx

end Convolution
end Factorization
end QFT
end EpsilonEridani
