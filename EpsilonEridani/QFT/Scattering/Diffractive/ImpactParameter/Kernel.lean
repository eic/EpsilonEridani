/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselJ.Basic

/-!
# The impact-parameter kernel of an azimuthally symmetric amplitude

The two-dimensional Fourier transform `∫ e^{i Δ·b} f(b) d²b` of an amplitude `f` on the
transverse impact-parameter plane, at a transverse momentum-transfer vector `Δ` (so that `t = -|Δ|²`
is the momentum transfer to the target), reduces for an azimuthally symmetric `f`, depending only
on `|b|`, to a radial integral `2π ∫₀^∞ b f(b) K(|Δ|, b) db` against the kernel

  `K(Δ, b) = (2π)⁻¹ ∫₀^{2π} cos (Δ b cos φ) dφ`,

the average over the angle `φ` between the two vectors of the plane wave `e^{i Δ b cos φ}`, whose
odd (sine) part averages to zero. This kernel is the Bessel function `J₀(Δ b)`. This file defines
it as the real part of Mathlib's `Complex.besselJ 0` at `Δ b` and proves the angular-average
formula together with the properties that the forward-slope analysis of the transform uses:

* `impactParameterKernel_eq_integral`: the angular-average formula above;
* `abs_impactParameterKernel_le_one`: `|K(Δ, b)| ≤ 1`;
* `impactParameterKernel_le_one` and `abs_impactParameterKernel_sub_one_le`: `K(Δ, b) ≤ 1` and
  `|K(Δ, b) - 1| ≤ (Δ b)² / 4`;
* `abs_impactParameterKernel_sub_one_div_sq_le`: `|K(Δ, b) - 1| / Δ² ≤ b² / 4`, the
  domination that lets the forward slope be taken under an integral over `b`, and
  `tendsto_impactParameterKernel_sub_one_div_sq`: `(K(Δ, b) - 1) / Δ² → -b² / 4` as `Δ → 0`;
* `impactParameterKernel_zero_left`: `K(0, b) = 1`, so at `t = 0` the transform is the plain
  integral of the profile;
* `contDiff_impactParameterKernel`: `K` is jointly smooth, and its `fun_prop` forms
  `ContDiff.impactParameterKernel` and `Continuous.impactParameterKernel`: `x ↦ K(f x, g x)` is
  smooth (continuous) for smooth (continuous) `f` and `g`, so `fun_prop` proves regularity of `K`
  in `Δ`, in `b`, or jointly;
* `one_sub_sq_div_four_le_impactParameterKernel`,
  `impactParameterKernel_le_one_sub_sq_div_four_add_pow_four_div` and
  `abs_impactParameterKernel_sub_le`: the second-order expansion
  `K(Δ, b) = 1 - (Δ b)² / 4 + O((Δ b)⁴)`, with the explicit two-sided bound
  `0 ≤ K(Δ, b) - (1 - (Δ b)² / 4) ≤ (Δ b)⁴ / 64` for all real `Δ` and `b`.

The quadratic coefficient `1 / 4` is what makes the forward `t`-slope of the transform of a
profile a multiple of the profile's second moment in impact parameter.

## References

* H. Kowalski, L. Motyka and G. Watt, *Exclusive diffractive processes at HERA within the dipole
  picture*, Phys. Rev. D **74** (2006) 074016, §2.
* *NIST Digital Library of Mathematical Functions*, 10.9.1, <https://dlmf.nist.gov/10.9.E1>.
-/

public section

open Filter Topology
open scoped Real

namespace EpsilonEridani.QFT.Scattering.Diffractive

/-- The impact-parameter kernel `K(Δ, b) = J₀(Δ b)` of the two-dimensional Fourier transform of an
azimuthally symmetric function, at transverse momentum transfer `Δ` and impact parameter `b`: the
real part of Mathlib's Bessel function `Complex.besselJ 0` at `Δ b`, equivalently the angular
average `(2π)⁻¹ ∫₀^{2π} cos (Δ b cos φ) dφ` (`impactParameterKernel_eq_integral`). -/
noncomputable def impactParameterKernel (Δ b : ℝ) : ℝ :=
  (Complex.besselJ 0 ((Δ * b : ℝ) : ℂ)).re

theorem impactParameterKernel_def (Δ b : ℝ) :
    impactParameterKernel Δ b = (Complex.besselJ 0 ((Δ * b : ℝ) : ℂ)).re := (rfl)

/-- The kernel is real: its cast to `ℂ` is the Bessel function `J₀(Δ b)`. -/
theorem ofReal_impactParameterKernel (Δ b : ℝ) :
    (impactParameterKernel Δ b : ℂ) = Complex.besselJ 0 ((Δ * b : ℝ) : ℂ) :=
  Complex.ofReal_besselJ_zero_left_ofReal_re _

/-- The kernel is the angular average of the plane wave:
`K(Δ, b) = (2π)⁻¹ ∫₀^{2π} cos (Δ b cos φ) dφ`. -/
theorem impactParameterKernel_eq_integral (Δ b : ℝ) :
    impactParameterKernel Δ b = (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, Real.cos (Δ * b * Real.cos φ) :=
  Complex.re_besselJ_zero_left_ofReal_eq_integral _

/-- The kernel is symmetric in the momentum transfer and the impact parameter. -/
theorem impactParameterKernel_comm (Δ b : ℝ) :
    impactParameterKernel Δ b = impactParameterKernel b Δ := by
  rw [impactParameterKernel_def, impactParameterKernel_def, mul_comm]

/-- The kernel is even in the momentum transfer, so it is a function of `t = -Δ²`. -/
@[simp]
theorem impactParameterKernel_neg_left (Δ b : ℝ) :
    impactParameterKernel (-Δ) b = impactParameterKernel Δ b := by
  simp only [impactParameterKernel_eq_integral, neg_mul, Real.cos_neg]

/-- The kernel is even in the impact parameter. -/
@[simp]
theorem impactParameterKernel_neg_right (Δ b : ℝ) :
    impactParameterKernel Δ (-b) = impactParameterKernel Δ b := by
  rw [impactParameterKernel_comm, impactParameterKernel_neg_left, impactParameterKernel_comm]

/-- At zero momentum transfer the kernel is `1`. -/
@[simp]
theorem impactParameterKernel_zero_left (b : ℝ) : impactParameterKernel 0 b = 1 := by
  simp [impactParameterKernel_def, Complex.besselJ_zero]

/-- At zero impact parameter the kernel is `1`. -/
@[simp]
theorem impactParameterKernel_zero_right (Δ : ℝ) : impactParameterKernel Δ 0 = 1 := by
  rw [impactParameterKernel_comm, impactParameterKernel_zero_left]

/-- `|K(Δ, b)| ≤ 1`. -/
theorem abs_impactParameterKernel_le_one (Δ b : ℝ) : |impactParameterKernel Δ b| ≤ 1 :=
  Complex.abs_re_besselJ_zero_left_ofReal_le_one _

/-- The kernel is jointly smooth in the momentum transfer and the impact parameter. -/
theorem contDiff_impactParameterKernel {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ => impactParameterKernel p.1 p.2 := by
  have h := Complex.contDiff_re_besselJ_int_ofReal 0 (k := n)
  rw [Int.cast_zero] at h
  exact h.comp (contDiff_fst.mul contDiff_snd)

/-- The kernel composed with smooth functions is smooth: `x ↦ K(f x, g x)` is `C^n` when `f` and
`g` are. With `fun_prop` this covers smoothness in `Δ`, in `b`, and jointly. -/
@[fun_prop]
theorem _root_.ContDiff.impactParameterKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => impactParameterKernel (f x) (g x) :=
  contDiff_impactParameterKernel.comp (hf.prodMk hg)

/-- The kernel composed with continuous functions is continuous: `x ↦ K(f x, g x)` is continuous
when `f` and `g` are. With `fun_prop` this covers continuity in `Δ`, in `b`, and jointly. -/
@[fun_prop]
theorem _root_.Continuous.impactParameterKernel {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => impactParameterKernel (f x) (g x) :=
  (contDiff_impactParameterKernel (n := 0)).continuous.comp (hf.prodMk hg)

/-- The lower half of the second-order expansion of the kernel:
`1 - (Δ b) ^ 2 / 4 ≤ K(Δ, b)`. -/
theorem one_sub_sq_div_four_le_impactParameterKernel (Δ b : ℝ) :
    1 - (Δ * b) ^ 2 / 4 ≤ impactParameterKernel Δ b :=
  Complex.one_sub_sq_div_four_le_re_besselJ_zero_left_ofReal _

/-- The upper half of the second-order expansion of the kernel:
`K(Δ, b) ≤ 1 - (Δ b) ^ 2 / 4 + (Δ b) ^ 4 / 64`. -/
theorem impactParameterKernel_le_one_sub_sq_div_four_add_pow_four_div (Δ b : ℝ) :
    impactParameterKernel Δ b ≤ 1 - (Δ * b) ^ 2 / 4 + (Δ * b) ^ 4 / 64 :=
  Complex.re_besselJ_zero_left_ofReal_le_one_sub_sq_div_four_add_pow_four_div _

/-- The second-order expansion of the kernel with an explicit quartic remainder:
`|K(Δ, b) - (1 - (Δ b) ^ 2 / 4)| ≤ (Δ b) ^ 4 / 64`, so
`K(Δ, b) = 1 - (Δ b) ^ 2 / 4 + O((Δ b) ^ 4)` uniformly on the whole plane. -/
theorem abs_impactParameterKernel_sub_le (Δ b : ℝ) :
    |impactParameterKernel Δ b - (1 - (Δ * b) ^ 2 / 4)| ≤ (Δ * b) ^ 4 / 64 :=
  Complex.abs_re_besselJ_zero_left_ofReal_sub_le _

/-- The kernel is at most its forward value: `K(Δ, b) ≤ 1`. -/
theorem impactParameterKernel_le_one (Δ b : ℝ) : impactParameterKernel Δ b ≤ 1 :=
  Complex.re_besselJ_zero_left_ofReal_le_one _

/-- The kernel departs from its forward value by at most the quadratic term:
`|K(Δ, b) - 1| ≤ (Δ b) ^ 2 / 4`. -/
theorem abs_impactParameterKernel_sub_one_le (Δ b : ℝ) :
    |impactParameterKernel Δ b - 1| ≤ (Δ * b) ^ 2 / 4 :=
  Complex.abs_re_besselJ_zero_left_ofReal_sub_one_le _

/-- The kernel's departure from its forward value, divided by `Δ²`, is bounded uniformly in `Δ`:
`|K(Δ, b) - 1| / Δ² ≤ b² / 4` (trivially at `Δ = 0`, where the left side is `0`). This is the
domination that lets the forward slope of the transform be taken under an integral over `b`. -/
theorem abs_impactParameterKernel_sub_one_div_sq_le (Δ b : ℝ) :
    |impactParameterKernel Δ b - 1| / Δ ^ 2 ≤ b ^ 2 / 4 := by
  refine div_le_of_le_mul₀ (sq_nonneg Δ) (by positivity) ?_
  calc |impactParameterKernel Δ b - 1| ≤ (Δ * b) ^ 2 / 4 := abs_impactParameterKernel_sub_one_le Δ b
    _ = b ^ 2 / 4 * Δ ^ 2 := by ring

/-- The forward curvature of the kernel: `(K(Δ, b) - 1) / Δ² → -b² / 4` as `Δ → 0` with `Δ ≠ 0`,
the curvature in the momentum transfer that fixes the forward slope of the transform. -/
theorem tendsto_impactParameterKernel_sub_one_div_sq (b : ℝ) :
    Tendsto (fun Δ => (impactParameterKernel Δ b - 1) / Δ ^ 2) (𝓝[≠] 0) (𝓝 (-(b ^ 2 / 4))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun Δ : ℝ => Δ ^ 2 * b ^ 4 / 64) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun Δ : ℝ => Δ ^ 2 * b ^ 4 / 64).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have heq : (impactParameterKernel Δ b - 1) / Δ ^ 2 - -(b ^ 2 / 4) =
      (impactParameterKernel Δ b - (1 - (Δ * b) ^ 2 / 4)) / Δ ^ 2 := by
    field_simp
    ring
  rw [norm_norm, heq]
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hΔ2]
  rw [div_le_iff₀ hΔ2]
  calc |impactParameterKernel Δ b - (1 - (Δ * b) ^ 2 / 4)| ≤ (Δ * b) ^ 4 / 64 :=
        abs_impactParameterKernel_sub_le Δ b
    _ = Δ ^ 2 * b ^ 4 / 64 * Δ ^ 2 := by ring

end EpsilonEridani.QFT.Scattering.Diffractive
