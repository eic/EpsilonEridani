/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.OrderedTriangle
public import EpsilonEridani.QFT.Factorization.Convolution.Algebra
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Rescale

/-!
# Associativity of the Mellin convolution

The Mellin convolution `mellinConv` of
`EpsilonEridani.QFT.Factorization.Convolution.Algebra` is associative,
```
((f ⊗ g) ⊗ h) (x) = (f ⊗ (g ⊗ h)) (x),
```
at every `x ∈ (0,1]` at which the three-fold integrand is jointly integrable on the triangle
`x ≤ y ≤ u ≤ 1`. This is a statement about functions under an explicit integrability hypothesis
only: no space of densities closed under `mellinConv` is defined here (bounded densities are not
closed, since `1 ⊗ 1 = log (1/x)` on `(0,1]`), and the splitting kernels of the evolution
equations, built from `δ(1 - x)` and plus-prescriptions, are distributions rather than functions,
so they are outside the scope of `mellinConv`.

Written out, the left-hand side is the iterated integral
```
((f ⊗ g) ⊗ h) (x) = ∫_x^1 dy ∫_y^1 du  f(u) g(y/u) h(x/y) / (u y)
```
over the ordered triangle `x ≤ y ≤ u ≤ 1` (`EpsilonEridani.orderedTriangle x 1`). Exchanging
the order of integration on that triangle
(`EpsilonEridani.integral_Icc_integral_Icc_swap_of_integrableOn_orderedTriangle`) and
substituting `y = u v` in the inner integral (`EpsilonEridani.integral_comp_mul_left_Icc`) gives
```
∫_x^1 du f(u) / u ∫_{x/u}^1 dv  g(v) h(x/(u v)) / v = (f ⊗ (g ⊗ h)) (x).
```
The exchange is Fubini's theorem, so the hypothesis of `mellinConv_assoc_apply` is the integrability
of the integrand `mellinConvAssocIntegrand f g h x (y, u) = f(u) g(y/u) h(x/y) / (u y)` on the
triangle, with respect to Lebesgue measure on `ℝ × ℝ`. Unlike commutativity, which holds with no
hypothesis at all, associativity exchanges the order of a double integral: the iterated integrals on
either side are Bochner integrals, set to `0` where they do not converge, and joint integrability is
what licenses the exchange. For measurable densities that are bounded on `[x, 1]` the hypothesis
holds at `x` (`integrableOn_mellinConvAssocIntegrand_of_bounded`); the bound is only needed away
from `0`, so densities singular at small `x`, such as `x ^ (-1 - λ)`, are covered. For measurable
densities bounded on every `[x, 1]` with `0 < x`, associativity holds as an identity of functions
(`mellinConv_assoc_of_bounded`).

Mathlib's `MeasureTheory.mlconvolution_assoc` proves associativity of the convolution on a
multiplicative group, such as `(0, ∞)` with Haar measure `dy / y`, but only for measurable
`ℝ≥0∞`-valued functions. It does not apply here: `mellinConv` acts on real-valued densities, and
its integral over `[x, 1]` builds in the support `(0,1]`, which is only a monoid, so it is not a
group convolution. The proof here is direct, by Fubini on the triangle.

## Main results

* `mellinConvAssocIntegrand`: the integrand `(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` of the
  iterated integral `((f ⊗ g) ⊗ h) (x)` over the triangle `x ≤ y ≤ u ≤ 1`.
* `mellinConv_assoc_apply`: associativity at a point, under joint integrability on the
  triangle.
* `mellinConv_assoc`: associativity as an identity of functions, under joint integrability at
  every point of `(0,1]`.
* `integrableOn_mellinConvAssocIntegrand_of_bounded`, `mellinConv_assoc_of_bounded`: for measurable
  densities bounded on `[x, 1]` the joint integrability holds at `x`, so the convolution of
  densities bounded on every `[x, 1]` is associative.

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

/-- The integrand of the iterated integral
`((f ⊗ g) ⊗ h) (x) = ∫_x^1 dy ∫_y^1 du f(u) g(y/u) h(x/y) / (u y)`, as a function of `p = (y, u)`
on the ordered triangle `x ≤ y ≤ u ≤ 1`. Its integrability on that triangle is the hypothesis of
`mellinConv_assoc_apply`. -/
def mellinConvAssocIntegrand (f g h : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1)

@[simp]
theorem mellinConvAssocIntegrand_apply (f g h : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :
    mellinConvAssocIntegrand f g h x p = f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1) := by
  rw [mellinConvAssocIntegrand]

/-- The inner integral of `f ⊗ (g ⊗ h)` at `x`, written in the variable `y = u v` of
`(f ⊗ g) ⊗ h`: for `0 < x ≤ u`,
`∫_{[x,u]} f(u) g(y/u) h(x/y) / (u y) dy = f(u) (g ⊗ h)(x/u) / u`. -/
private theorem setIntegral_Icc_mellinConv_assoc_inner (f g h : ℝ → ℝ) {x u : ℝ}
    (hx : 0 < x) (hu : u ∈ Icc x 1) :
    ∫ y in Icc x u, mellinConvAssocIntegrand f g h x (y, u) =
      f u * mellinConv g h (x / u) / u := by
  simp only [mellinConvAssocIntegrand_apply]
  have hu0 : 0 < u := hx.trans_le hu.1
  have hxu : x / u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx hu0, (div_le_one hu0).mpr hu.1⟩
  -- Substitute `y = u v`, so that `[x, u]` becomes `[x / u, 1]`.
  have hsub := integral_comp_mul_left_Icc
    (fun y => f u * g (y / u) * h (x / y) / (u * y)) hu0 (x / u) 1
  rw [mul_div_cancel₀ x hu0.ne', mul_one, eq_inv_smul_iff₀ hu0.ne'] at hsub
  rw [← hsub, mellinConv_apply_of_mem g h hxu]
  simp only [smul_eq_mul, ← integral_const_mul, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have hv0 : 0 < v := hxu.1.trans_le hv.1
  field_simp

/-- **Associativity of the Mellin convolution** at a point `x`:
`((f ⊗ g) ⊗ h) (x) = (f ⊗ (g ⊗ h)) (x)`, provided that, when `x ∈ (0,1]`, the integrand
`(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` of the iterated integral defining `((f ⊗ g) ⊗ h) (x)` is
integrable on the triangle `x ≤ y ≤ u ≤ 1`. -/
theorem mellinConv_assoc_apply {f g h : ℝ → ℝ} {x : ℝ}
    (hint : x ∈ Ioc (0 : ℝ) 1 → IntegrableOn
      (mellinConvAssocIntegrand f g h x) (orderedTriangle x 1)) :
    mellinConv (mellinConv f g) h x = mellinConv f (mellinConv g h) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hint' := hint hx
    rw [Measure.volume_eq_prod] at hint'
    rw [mellinConv_apply_of_mem _ _ hx, mellinConv_apply_of_mem _ _ hx]
    -- Write the outer integrand of `(f ⊗ g) ⊗ h` as an integral over the slice `[y, 1]`.
    have hleft : ∀ y ∈ Icc x 1, mellinConv f g y * h (x / y) / y =
        ∫ u in Icc y 1, mellinConvAssocIntegrand f g h x (y, u) := fun y hy => by
      simp only [mellinConvAssocIntegrand_apply]
      have hy0 : 0 < y := hx.1.trans_le hy.1
      rw [mellinConv_apply_of_mem f g ⟨hy0, hy.2⟩, mul_div_assoc, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hu0 : 0 < u := hy0.trans_le hu.1
      field_simp
    rw [setIntegral_congr_fun measurableSet_Icc hleft,
      integral_Icc_integral_Icc_swap_of_integrableOn_orderedTriangle hint']
    exact setIntegral_congr_fun measurableSet_Icc fun u hu =>
      setIntegral_Icc_mellinConv_assoc_inner f g h hx.1 hu
  · rw [mellinConv_apply_eq_zero_of_notMem _ _ hx, mellinConv_apply_eq_zero_of_notMem _ _ hx]

/-- **Associativity of the Mellin convolution**: `(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)`, provided that at
every `x ∈ (0,1]` the integrand `(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` is integrable on the
triangle `x ≤ y ≤ u ≤ 1`. -/
theorem mellinConv_assoc {f g h : ℝ → ℝ}
    (hint : ∀ x ∈ Ioc (0 : ℝ) 1, IntegrableOn
      (mellinConvAssocIntegrand f g h x) (orderedTriangle x 1)) :
    mellinConv (mellinConv f g) h = mellinConv f (mellinConv g h) :=
  funext fun x => mellinConv_assoc_apply (hint x)

/-- For measurable densities bounded on `[x, 1]`, the integrand
`(y, u) ↦ f(u) g(y/u) h(x/y) / (u y)` of `((f ⊗ g) ⊗ h) (x)` is integrable on the triangle
`x ≤ y ≤ u ≤ 1`, for `x ∈ (0,1]`. Only the bounds on `[x, 1]` enter, so the densities may be
unbounded near `0`. -/
theorem integrableOn_mellinConvAssocIntegrand_of_bounded {f g h : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {Cf Cg Ch : ℝ}
    (hfC : ∀ y ∈ Icc x 1, |f y| ≤ Cf) (hgC : ∀ y ∈ Icc x 1, |g y| ≤ Cg)
    (hhC : ∀ y ∈ Icc x 1, |h y| ≤ Ch) :
    IntegrableOn (mellinConvAssocIntegrand f g h x) (orderedTriangle x 1) := by
  rw [show mellinConvAssocIntegrand f g h x =
    fun p : ℝ × ℝ => f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1) from
      funext (mellinConvAssocIntegrand_apply f g h x)]
  have h1 : (1 : ℝ) ∈ Icc x 1 := ⟨hx.2, le_rfl⟩
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hfC 1 h1)
  have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hgC 1 h1)
  have hCh : 0 ≤ Ch := (abs_nonneg _).trans (hhC 1 h1)
  have hfin : volume (orderedTriangle x 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (orderedTriangle_subset_Icc_prod_Icc x 1))
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  refine Measure.integrableOn_of_bounded (M := Cf * Cg * Ch / (x * x)) hfin
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      f p.2 * g (p.1 / p.2) * h (x / p.1) / (p.2 * p.1)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_orderedTriangle x 1)).mpr
    (Filter.Eventually.of_forall fun p hp => ?_)
  obtain ⟨hy, hyu, hu⟩ := mem_orderedTriangle.mp hp
  have hy0 : 0 < p.1 := hx.1.trans_le hy
  have hu0 : 0 < p.2 := hy0.trans_le hyu
  have hfu := hfC p.2 ⟨hy.trans hyu, hu⟩
  have hgyu := hgC (p.1 / p.2)
    ⟨(le_div_iff₀ hu0).mpr (by nlinarith [hx.1]), (div_le_one hu0).mpr hyu⟩
  have hhxy := hhC (x / p.1)
    ⟨(le_div_iff₀ hy0).mpr (by nlinarith [hx.1]), (div_le_one hy0).mpr hy⟩
  rw [norm_div, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ p.2 * p.1)]
  simp only [Real.norm_eq_abs]
  have hx0 : 0 < x := hx.1
  gcongr
  exact hy.trans hyu

/-- **Associativity of the Mellin convolution for locally bounded densities**: if `f`, `g` and
`h` are measurable and bounded on every `[x, 1]` with `x ∈ (0,1]`, then
`(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)`. The densities may be unbounded near `0`. -/
theorem mellinConv_assoc_of_bounded {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hfC : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ y ∈ Icc x 1, |f y| ≤ C)
    (hgC : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ y ∈ Icc x 1, |g y| ≤ C)
    (hhC : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ y ∈ Icc x 1, |h y| ≤ C) :
    mellinConv (mellinConv f g) h = mellinConv f (mellinConv g h) :=
  mellinConv_assoc fun x hx => by
    obtain ⟨Cf, hCf⟩ := hfC x hx
    obtain ⟨Cg, hCg⟩ := hgC x hx
    obtain ⟨Ch, hCh⟩ := hhC x hx
    exact integrableOn_mellinConvAssocIntegrand_of_bounded hf hg hh hx hCf hCg hCh

end Convolution
end Factorization
end QFT
end EpsilonEridani
