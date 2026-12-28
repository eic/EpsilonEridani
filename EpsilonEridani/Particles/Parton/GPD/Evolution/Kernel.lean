/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.PlusPrescription
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The leading-order non-singlet evolution kernel of generalised parton distributions

At leading order the scale dependence of a chiral-even non-singlet quark generalised parton
distribution `H(x, ξ, t, μ²)` at fixed skewness `ξ ≥ 0` and momentum transfer `t` is governed by

  `μ² ∂H(x, ξ) / ∂μ² = (α_s / (2π)) ∫ C_F [K_ξ(x, y)]₊ H(y, ξ) dy`,

in the variables symmetric between the two hadrons, with the same normalisation to `α_s / (2π)` as
the forward kernels of `EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder`. This file
defines the unsubtracted kernel `K_ξ(x, y)`, from momentum fraction `y` before to `x` after the
evolution step, and the transpose of its plus prescription.

For `x < y` the kernel has three regions,

* `K_ξ(x, y) = (x² + y² - 2ξ²) / ((y² - ξ²) (y - x))` for `ξ < x`,
* `K_ξ(x, y) = (x + ξ) / (y + ξ) (1 / (2ξ) + 1 / (y - x))` for `-ξ < x ≤ ξ`,
* `K_ξ(x, y) = 0` for `x ≤ -ξ`,

and for `y < x` it is `K_ξ(-x, -y)`. It is singular like `1 / |x - y|` on the diagonal, and
`[K_ξ(x, y)]₊ = K_ξ(x, y) - δ(x - y) ∫ K_ξ(z, y) dz`.

In the region `ξ < |y|` the kernel is one-sided: it only moves `y` towards smaller `|x|`. The
singular terms at `x < y` and at `y < x` of `[K_ξ]₊ ⊗ H` then cancel only as a principal value,
not in absolute value. Its transpose

  `(K_ξᵀ q)(y) = C_F ∫ K_ξ(x, y) (q(x) - q(y)) dx`,

in which the subtraction acts on the test function `q`, has no such defect: the difference
`q(x) - q(y)` removes the singularity of the kernel. It gives the evolution of the moments,
`μ² ∂/∂μ² ∫ q H dx = (α_s / (2π)) ∫ (K_ξᵀ q) H dy`, and is the operator defined here,
`nonSingletTranspose`. It annihilates constants, which is the conservation of the quark number.

At `ξ = 0` the kernel is the forward splitting kernel: `K_0(z y, y) = |y|⁻¹ (1 + z²) / (1 - z)` for
`0 < z < 1` and zero for every other `z`, and the transpose is the pairing with `P_qq`,
`(K_0ᵀ q)(y) = ⟨P_qq, z ↦ q(z y)⟩`. The monomials `xⁿ` are therefore eigenfunctions, with
eigenvalues the moments `∫₀¹ zⁿ P_qq(z) dz`. On `|x|, |y| ≤ ξ` the kernel is the
Efremov–Radyushkin–Brodsky–Lepage kernel of a meson distribution amplitude, which is
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.GpdKernel`.

## Main definitions

* `EpsilonEridani.Particles.Parton.GPD.nonSingletKernel`: the unsubtracted kernel `K_ξ(x, y)`.
* `EpsilonEridani.Particles.Parton.GPD.nonSingletTranspose`: the transpose of `C_F [K_ξ]₊`.

## Main statements

* `nonSingletKernel_neg_neg`: invariance under `(x, y) ↦ (-x, -y)` off the diagonal.
* `nonSingletKernel_eq_zero_of_max_lt_abs`: `K_ξ(x, y) = 0` for `|x| > max ξ |y|`, so evolution
  enlarges neither the support `[-1, 1]` nor the region `|x| ≤ ξ`.
* `measurable_uncurry_nonSingletKernel`, `measurable_nonSingletKernel_left`,
  `measurable_nonSingletKernel_right`: joint and separate measurability of the kernel.
* `abs_nonSingletKernel_mul_abs_sub_le`: `|K_ξ(x, y)| |x - y| ≤ 2`.
* `integrable_nonSingletKernel_mul_sub`: the integrand of the transposed operator is integrable for
  a Hölder continuous `q`.
* `nonSingletTranspose_add`, `nonSingletTranspose_sub`, `nonSingletTranspose_smul`,
  `nonSingletTranspose_neg`, `nonSingletTranspose_zero`: linearity of the transposed operator.
* `nonSingletKernel_zero_mul_left`, `nonSingletTranspose_zero_left`: the forward limit, for the
  kernel and for the operator.
* `nonSingletTranspose_zero_left_pow`: at `ξ = 0` the monomial `xⁿ` is an eigenfunction with
  eigenvalue `∫₀¹ zⁿ P_qq(z) dz`.

## References

* D. Müller, D. Robaschik, B. Geyer, F.-M. Dittes and J. Hořejši, *Wave functions, evolution
  equations and evolution kernels from light-ray operators of QCD*, Fortschr. Phys. **42** (1994)
  101, for the kernel interpolating between the two limits.
* A. V. Radyushkin, *Nonforward parton distributions*, Phys. Rev. D **56** (1997) 5524.
* A. V. Belitsky and A. V. Radyushkin, *Unraveling hadron structure with generalized parton
  distributions*, Phys. Rept. **418** (2005) 1, section 4.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GPD

open MeasureTheory Set QFT.QCD QFT.Factorization.Convolution QFT.Factorization.Evolution

variable {ξ x y : ℝ}

/-! ### The kernel -/

/-- The kernel `K_ξ(x, y)` on `x < y`, in its three regions `ξ < x`, `-ξ < x ≤ ξ` and `x ≤ -ξ`. -/
private def nonSingletKernelOfLT (ξ x y : ℝ) : ℝ :=
  if ξ < x then (x ^ 2 + y ^ 2 - 2 * ξ ^ 2) / ((y ^ 2 - ξ ^ 2) * (y - x))
  else if -ξ < x then (x + ξ) / (y + ξ) * (1 / (2 * ξ) + 1 / (y - x))
  else 0

/-- The **unsubtracted leading-order non-singlet evolution kernel** `K_ξ(x, y)` of a generalised
parton distribution at skewness `ξ ≥ 0`, as a function of the momentum fraction `x` after and `y`
before the evolution step, without its colour factor `C_F`. For `x < y` it is
`(x² + y² - 2ξ²) / ((y² - ξ²) (y - x))` if `ξ < x`, `(x + ξ) / (y + ξ) (1 / (2ξ) + 1 / (y - x))` if
`-ξ < x ≤ ξ`, and `0` if `x ≤ -ξ`; for `y ≤ x` it is given by the same formulas at `(-x, -y)`. It is
singular like `1 / |x - y|` on the diagonal and enters the evolution only through its plus
prescription. Its values on the diagonal itself, where `1 / (x - y)` is Lean's `1 / 0 = 0`, are
irrelevant to every integral. -/
def nonSingletKernel (ξ : ℝ) : Kernel := fun x y =>
  if x < y then nonSingletKernelOfLT ξ x y else nonSingletKernelOfLT ξ (-x) (-y)

/-- The kernel for `ξ < x < y`. -/
@[simp]
theorem nonSingletKernel_of_lt_of_lt (hx : ξ < x) (h : x < y) :
    nonSingletKernel ξ x y = (x ^ 2 + y ^ 2 - 2 * ξ ^ 2) / ((y ^ 2 - ξ ^ 2) * (y - x)) := by
  simp only [nonSingletKernel, nonSingletKernelOfLT, h, hx, ↓reduceIte]

/-- The kernel for `-ξ < x ≤ ξ` and `x < y`. -/
@[simp]
theorem nonSingletKernel_of_mem_Ioc_of_lt (hx : x ∈ Ioc (-ξ) ξ) (h : x < y) :
    nonSingletKernel ξ x y = (x + ξ) / (y + ξ) * (1 / (2 * ξ) + 1 / (y - x)) := by
  simp only [nonSingletKernel, nonSingletKernelOfLT, h, hx.1, hx.2.not_gt, ↓reduceIte]

/-- The kernel vanishes for `x ≤ -ξ` and `x < y`. -/
@[simp]
theorem nonSingletKernel_of_le_neg_of_lt (hξ : 0 ≤ ξ) (hx : x ≤ -ξ) (h : x < y) :
    nonSingletKernel ξ x y = 0 := by
  have hx' : ¬ ξ < x := by linarith
  simp only [nonSingletKernel, nonSingletKernelOfLT, h, hx', hx.not_gt, ↓reduceIte]

/-- The kernel for `y ≤ x < -ξ`. -/
@[simp]
theorem nonSingletKernel_of_lt_neg_of_ge (hx : x < -ξ) (h : y ≤ x) :
    nonSingletKernel ξ x y = (x ^ 2 + y ^ 2 - 2 * ξ ^ 2) / ((y ^ 2 - ξ ^ 2) * (x - y)) := by
  have hx' : ξ < -x := lt_neg_of_lt_neg hx
  simp only [nonSingletKernel, nonSingletKernelOfLT, h.not_gt, hx', ↓reduceIte, neg_sq,
    neg_sub_neg]

/-- The kernel for `-ξ ≤ x < ξ` and `y ≤ x`. -/
@[simp]
theorem nonSingletKernel_of_mem_Ico_of_ge (hx : x ∈ Ico (-ξ) ξ) (h : y ≤ x) :
    nonSingletKernel ξ x y = (ξ - x) / (ξ - y) * (1 / (2 * ξ) + 1 / (x - y)) := by
  have hx₁ : ¬ ξ < -x := (neg_le.1 hx.1).not_gt
  have hx₂ : -ξ < -x := neg_lt_neg hx.2
  simp only [nonSingletKernel, nonSingletKernelOfLT, h.not_gt, hx₁, hx₂, ↓reduceIte,
    neg_sub_neg, neg_add_eq_sub]

/-- The kernel vanishes for `ξ ≤ x` and `y ≤ x`. -/
@[simp]
theorem nonSingletKernel_of_le_of_ge (hξ : 0 ≤ ξ) (hx : ξ ≤ x) (h : y ≤ x) :
    nonSingletKernel ξ x y = 0 := by
  have hx₁ : ¬ ξ < -x := by linarith
  have hx₂ : ¬ -ξ < -x := by linarith
  simp only [nonSingletKernel, nonSingletKernelOfLT, h.not_gt, hx₁, hx₂, ↓reduceIte]

/-- Off the diagonal the kernel is invariant under `(x, y) ↦ (-x, -y)`. -/
@[simp]
theorem nonSingletKernel_neg_neg (h : x ≠ y) :
    nonSingletKernel ξ (-x) (-y) = nonSingletKernel ξ x y := by
  rcases h.lt_or_gt with h | h
  · simp only [nonSingletKernel, neg_lt_neg_iff, h, h.not_gt, ↓reduceIte, neg_neg]
  · simp only [nonSingletKernel, neg_lt_neg_iff, h, h.not_gt, ↓reduceIte]

/-- **Support of the kernel.** The kernel vanishes for `|x| > max ξ |y|`: an evolution step from `y`
reaches only `|x| ≤ max ξ |y|`. In particular a step from `|y| ≤ ξ` stays in `|x| ≤ ξ`. -/
theorem nonSingletKernel_eq_zero_of_max_lt_abs (hξ : 0 ≤ ξ) (h : max ξ |y| < |x|) :
    nonSingletKernel ξ x y = 0 := by
  obtain ⟨hx, hy⟩ := max_lt_iff.1 h
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx hy
    exact nonSingletKernel_of_le_of_ge hξ hx.le ((le_abs_self y).trans hy.le)
  · rw [abs_of_nonpos h0] at hx hy
    exact nonSingletKernel_of_le_neg_of_lt hξ (by linarith) (by linarith [neg_abs_le y])

/-- For `ξ, |y| ≤ a` the kernel vanishes for `x` outside `[-a, a]`. -/
theorem nonSingletKernel_eq_zero_of_notMem_Icc {a : ℝ} (hξ : 0 ≤ ξ) (hξa : ξ ≤ a) (hy : |y| ≤ a)
    (hx : x ∉ Icc (-a) a) : nonSingletKernel ξ x y = 0 :=
  nonSingletKernel_eq_zero_of_max_lt_abs hξ
    ((max_le hξa hy).trans_lt (not_le.1 fun h => hx (abs_le.1 h)))

/-- **The forward limit of the kernel.** At `ξ = 0`, for `y ≠ 0`,
`K_0(z y, y) = |y|⁻¹ (1 + z²) / (1 - z)` if `0 < z < 1`, and `K_0(z y, y) = 0` otherwise: the
unsubtracted splitting kernel `(1 + z²) / (1 - z)` of `P_qq`, as a function of `x = z y`. At `y = 0`
both sides are `0`. -/
theorem nonSingletKernel_zero_mul_left (y z : ℝ) :
    nonSingletKernel 0 (z * y) y =
      |y|⁻¹ * (Ioo (0 : ℝ) 1).indicator (fun z => (1 + z ^ 2) / (1 - z)) z := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mul_zero, nonSingletKernel_of_le_of_ge le_rfl le_rfl le_rfl, abs_zero, inv_zero, zero_mul]
  -- The reflection `(x, y) ↦ (-x, -y)` reduces the claim to `0 < y`, except at `z = 1`.
  wlog h : 0 < y generalizing y
  · have hy' : 0 < -y := neg_pos.2 (hy.lt_of_le (not_lt.1 h))
    rcases eq_or_ne z 1 with rfl | hz
    · rw [one_mul, nonSingletKernel_of_lt_neg_of_ge (by linarith) le_rfl]
      simp
    · rw [← abs_neg y, ← this (-y) (neg_ne_zero.2 hy) hy', mul_neg, nonSingletKernel_neg_neg]
      exact fun h' => hz (mul_eq_right₀ hy |>.1 h')
  rw [abs_of_pos h]
  by_cases hz : z ∈ Ioo (0 : ℝ) 1
  · have h1z : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    have hzy : y - z * y ≠ 0 := by
      rw [← one_sub_mul]
      exact mul_ne_zero h1z hy
    rw [indicator_of_mem hz, nonSingletKernel_of_lt_of_lt (mul_pos hz.1 h)
      (mul_lt_of_lt_one_left h hz.2)]
    field_simp
    ring
  · rw [indicator_of_notMem hz, mul_zero]
    rcases le_or_gt z 0 with hz0 | hz0
    · exact nonSingletKernel_of_le_neg_of_lt le_rfl
        (by simpa using mul_nonpos_of_nonpos_of_nonneg hz0 h.le)
        ((mul_nonpos_of_nonpos_of_nonneg hz0 h.le).trans_lt h)
    · have hz1 : 1 ≤ z := not_lt.1 fun hz1 => hz ⟨hz0, hz1⟩
      exact nonSingletKernel_of_le_of_ge le_rfl (mul_pos hz0 h).le (le_mul_of_one_le_left h.le hz1)

/-! ### Measurability -/

/-- The kernel `K_ξ` is jointly measurable. -/
@[fun_prop]
theorem measurable_uncurry_nonSingletKernel (ξ : ℝ) :
    Measurable (Function.uncurry (nonSingletKernel ξ)) := by
  have h : Measurable (Function.uncurry (nonSingletKernelOfLT ξ)) := by
    unfold Function.uncurry nonSingletKernelOfLT
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
      (Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
        measurable_const)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) h
    (h.comp (measurable_fst.neg.prodMk measurable_snd.neg))

/-- The kernel `K_ξ(x, ·)` is measurable for each `x`. -/
@[fun_prop]
theorem measurable_nonSingletKernel_left (ξ x : ℝ) : Measurable (nonSingletKernel ξ x) :=
  (measurable_uncurry_nonSingletKernel ξ).of_uncurry_left

/-- The kernel `K_ξ(·, y)` is measurable for each `y`. -/
@[fun_prop]
theorem measurable_nonSingletKernel_right (ξ y : ℝ) :
    Measurable fun x => nonSingletKernel ξ x y :=
  (measurable_uncurry_nonSingletKernel ξ).of_uncurry_right

/-! ### The singularity on the diagonal -/

/-- The singularity of the kernel on the diagonal is no worse than `2 / |x - y|`, for all momentum
fractions `x` and `y`. -/
theorem abs_nonSingletKernel_mul_abs_sub_le (hξ : 0 ≤ ξ) (x y : ℝ) :
    |nonSingletKernel ξ x y| * |x - y| ≤ 2 := by
  -- The reflection `(x, y) ↦ (-x, -y)` exchanges the regions `x < y` and `y < x`.
  wlog h : x < y generalizing x y
  · rcases (not_lt.1 h).eq_or_lt with rfl | h
    · simp
    · have h' := this (-x) (-y) (neg_lt_neg h)
      rwa [nonSingletKernel_neg_neg h.ne', neg_sub_neg, abs_sub_comm] at h'
  have hyx : 0 < y - x := sub_pos.2 h
  rw [abs_sub_comm, ← abs_mul]
  rcases le_or_gt x (-ξ) with hx | hx
  · simp [nonSingletKernel_of_le_neg_of_lt hξ hx h]
  rcases le_or_gt x ξ with hx' | hx'
  · -- For `-ξ < x ≤ ξ`, both `(x + ξ) / (y + ξ)` and `(x + ξ) / (2ξ)` are at most `1`.
    have hξ0 : 0 < ξ := by linarith
    have hyξ : 0 < y + ξ := by linarith
    have he : nonSingletKernel ξ x y * (y - x) =
        (x + ξ) / (2 * ξ) * ((y - x) / (y + ξ)) + (x + ξ) / (y + ξ) := by
      rw [nonSingletKernel_of_mem_Ioc_of_lt ⟨hx, hx'⟩ h]
      field_simp
    have h₁ : (x + ξ) / (2 * ξ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h₂ : (y - x) / (y + ξ) ≤ 1 := (div_le_one hyξ).2 (by linarith)
    have h₃ : (x + ξ) / (y + ξ) ≤ 1 := (div_le_one hyξ).2 (by linarith)
    have h₄ : 0 ≤ (x + ξ) / (2 * ξ) := div_nonneg (by linarith) (by linarith)
    have h₅ : 0 ≤ (y - x) / (y + ξ) := div_nonneg hyx.le hyξ.le
    have h₆ : 0 ≤ (x + ξ) / (y + ξ) := div_nonneg (by linarith) hyξ.le
    rw [he, abs_of_nonneg (by positivity)]
    linarith [(mul_le_of_le_one_left h₅ h₁).trans h₂]
  · -- For `ξ < x`, the numerator is at most `2 (y² - ξ²)`.
    have hx2 : ξ ^ 2 < x ^ 2 := by gcongr
    have hy2 : x ^ 2 < y ^ 2 := by gcongr; linarith
    have hd : 0 < y ^ 2 - ξ ^ 2 := by linarith
    have he : nonSingletKernel ξ x y * (y - x) =
        (x ^ 2 + y ^ 2 - 2 * ξ ^ 2) / (y ^ 2 - ξ ^ 2) := by
      rw [nonSingletKernel_of_lt_of_lt hx' h]
      field_simp
    rw [he, abs_of_nonneg (div_nonneg (by linarith) hd.le), div_le_iff₀ hd]
    linarith

/-- For a function `q` that is `(C, r)`-Hölder on `[-a, a]` with `0 < r`, and `ξ, |y| ≤ a`, the
integrand `x ↦ K_ξ(x, y) (q(x) - q(y))` of the transposed evolution operator is integrable: the
Hölder condition reduces the singularity `1 / |x - y|` to `|x - y| ^ (r - 1)`. -/
theorem integrable_nonSingletKernel_mul_sub {q : ℝ → ℝ} {C r : NNReal} {a : ℝ}
    (hq : HolderOnWith C r q (Icc (-a) a)) (hr : 0 < r) (hξ : 0 ≤ ξ) (hξa : ξ ≤ a)
    (hy : |y| ≤ a) :
    Integrable fun x => nonSingletKernel ξ x y * (q x - q y) := by
  -- The integrand vanishes outside `[-a, a]`.
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-a) a) ?_ fun x hx => by
    rw [nonSingletKernel_eq_zero_of_notMem_Icc hξ hξa hy hx, zero_mul]
  have hg : IntegrableOn (fun x : ℝ => |x - y| ^ ((r : ℝ) - 1)) (Icc (-a) a) := by
    simpa only [Real.norm_eq_abs, abs_sub_comm y] using
      TauCeti.integrableOn_norm_sub_rpow_of_isBounded (E := ℝ) (mu := volume)
        (by rw [Module.finrank_self, Nat.cast_one]; linarith [NNReal.coe_pos.2 hr])
        (Metric.isBounded_Icc (-a) a) y
  refine Integrable.mono' (hg.const_mul (2 * C))
    ((measurable_nonSingletKernel_right ξ y).aestronglyMeasurable.mul
      (((hq.continuousOn hr).aestronglyMeasurable measurableSet_Icc).sub
        aestronglyMeasurable_const)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rcases eq_or_ne x y with rfl | hxy
  · simpa using mul_nonneg (mul_nonneg zero_le_two C.coe_nonneg) (Real.rpow_nonneg le_rfl _)
  have hxy' : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  have hH : |q x - q y| ≤ C * |x - y| ^ (r : ℝ) := by
    simpa only [Real.dist_eq] using hq.dist_le hx (abs_le.1 hy)
  calc ‖nonSingletKernel ξ x y * (q x - q y)‖
      = |nonSingletKernel ξ x y| * |q x - q y| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ |nonSingletKernel ξ x y| * (C * |x - y| ^ (r : ℝ)) := by gcongr
    _ = |nonSingletKernel ξ x y| * |x - y| * (C * |x - y| ^ ((r : ℝ) - 1)) := by
        rw [Real.rpow_sub_one hxy'.ne']
        field_simp
    _ ≤ 2 * (C * |x - y| ^ ((r : ℝ) - 1)) := by
        gcongr
        exact abs_nonSingletKernel_mul_abs_sub_le hξ x y
    _ = 2 * C * |x - y| ^ ((r : ℝ) - 1) := by ring

/-! ### The transposed evolution operator -/

/-- The **transpose of the leading-order non-singlet evolution operator** `C_F [K_ξ]₊ ⊗` at
skewness `ξ`, acting on a function `q` of the momentum fraction,
`(K_ξᵀ q)(y) = C_F ∫ K_ξ(x, y) (q(x) - q(y)) dx`, normalised to `α_s / (2π)`: the moment of a
distribution with `q` evolves by its moment with `K_ξᵀ q`. For `|y| ≤ 1` and `0 ≤ ξ ≤ 1` the
integral only runs over `[-1, 1]` (`nonSingletTranspose_eq_setIntegral`). -/
def nonSingletTranspose (c : ColorFactors) (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  c.cF * plusTranspose volume (nonSingletKernel ξ) q y

variable (c : ColorFactors) {q r : ℝ → ℝ}

/-- The transposed operator is `C_F` times the transpose of the plus prescription of `K_ξ`. -/
theorem nonSingletTranspose_def (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ q y = c.cF * plusTranspose volume (nonSingletKernel ξ) q y :=
  (rfl)

/-- The transposed operator as an integral. -/
theorem nonSingletTranspose_eq_integral (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ q y = c.cF * ∫ x, nonSingletKernel ξ x y * (q x - q y) := by
  rw [nonSingletTranspose_def, plusTranspose_def]

/-- For `ξ, |y| ≤ a` the integral of the transposed operator only runs over `[-a, a]`. With `a = 1`
this is the physical range of the momentum fraction, and with `a = ξ` the region `|x| ≤ ξ`. -/
theorem nonSingletTranspose_eq_setIntegral {a : ℝ} (q : ℝ → ℝ) (hξ : 0 ≤ ξ) (hξa : ξ ≤ a)
    (hy : |y| ≤ a) :
    nonSingletTranspose c ξ q y =
      c.cF * ∫ x in Icc (-a) a, nonSingletKernel ξ x y * (q x - q y) := by
  rw [nonSingletTranspose_eq_integral,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  rw [nonSingletKernel_eq_zero_of_notMem_Icc hξ hξa hy hx, zero_mul]

/-- **Conservation of the quark number.** The transposed operator annihilates constants. -/
@[simp]
theorem nonSingletTranspose_const (ξ a y : ℝ) : nonSingletTranspose c ξ (fun _ => a) y = 0 := by
  rw [nonSingletTranspose_def, plusTranspose_const, mul_zero]

/-- The transposed operator maps the zero function to zero. -/
@[simp]
theorem nonSingletTranspose_zero (ξ y : ℝ) : nonSingletTranspose c ξ 0 y = 0 :=
  nonSingletTranspose_const c ξ 0 y

/-- Homogeneity of the transposed operator. -/
@[simp]
theorem nonSingletTranspose_smul (ξ a : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ (a • q) y = a * nonSingletTranspose c ξ q y := by
  rw [nonSingletTranspose_def, plusTranspose_smul, mul_left_comm, ← nonSingletTranspose_def]

/-- The transposed operator commutes with negation. -/
@[simp]
theorem nonSingletTranspose_neg (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ (-q) y = -nonSingletTranspose c ξ q y := by
  rw [nonSingletTranspose_def, plusTranspose_neg, mul_neg, ← nonSingletTranspose_def]

/-- Additivity of the transposed operator, when both integrands are integrable, as they are for
Hölder continuous functions (`integrable_nonSingletKernel_mul_sub`). -/
theorem nonSingletTranspose_add
    (hq : Integrable fun x => nonSingletKernel ξ x y * (q x - q y))
    (hr : Integrable fun x => nonSingletKernel ξ x y * (r x - r y)) :
    nonSingletTranspose c ξ (q + r) y =
      nonSingletTranspose c ξ q y + nonSingletTranspose c ξ r y := by
  simp only [nonSingletTranspose_def, plusTranspose_add hq hr, mul_add]

/-- Subtractivity of the transposed operator, when both integrands are integrable, as they are for
Hölder continuous functions (`integrable_nonSingletKernel_mul_sub`). -/
theorem nonSingletTranspose_sub
    (hq : Integrable fun x => nonSingletKernel ξ x y * (q x - q y))
    (hr : Integrable fun x => nonSingletKernel ξ x y * (r x - r y)) :
    nonSingletTranspose c ξ (q - r) y =
      nonSingletTranspose c ξ q y - nonSingletTranspose c ξ r y := by
  simp only [nonSingletTranspose_def, plusTranspose_sub hq hr, mul_sub]

/-- The transposed operator commutes with the reflection `x ↦ -x`, which exchanges quarks and
antiquarks. -/
theorem nonSingletTranspose_comp_neg (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ (fun x => q (-x)) y = nonSingletTranspose c ξ q (-y) := by
  rw [nonSingletTranspose_eq_integral, nonSingletTranspose_eq_integral,
    ← integral_neg_eq_self fun x => nonSingletKernel ξ x (-y) * (q x - q (-y))]
  congr 2 with x
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [nonSingletKernel_neg_neg h]

/-- **The forward limit of the evolution operator.** At `ξ = 0` the transposed operator is the
pairing of the leading-order splitting kernel `P_qq = C_F [(1 + z²) / (1 - z)]₊` with `z ↦ q(z y)`,
for every `q` for which that pairing converges. -/
theorem nonSingletTranspose_zero_left
    (hq : IntervalIntegrable (fun z => (1 - z)⁻¹ * (q (z * y) - q y)) volume 0 1) :
    nonSingletTranspose c 0 q y = (pqq c).pairing fun z => q (z * y) := by
  rw [pairing_pqq c (by simpa only [one_mul] using hq), plusFunctional_def,
    nonSingletTranspose_eq_integral]
  simp only [one_mul, smul_eq_mul]
  congr 1
  rcases eq_or_ne y 0 with rfl | hy
  · -- At `y = 0` both sides vanish.
    have h : ∀ x : ℝ, nonSingletKernel 0 x 0 = 0 := fun x => by
      rcases lt_or_ge x 0 with hx | hx
      · exact nonSingletKernel_of_le_neg_of_lt le_rfl (by simpa using hx.le) hx
      · exact nonSingletKernel_of_le_of_ge le_rfl hx hx
    simp [h]
  · -- Substitute `x = z y`.
    have h := Measure.integral_comp_mul_right
      (fun x => nonSingletKernel 0 x y * (q x - q y)) y
    rw [smul_eq_mul, abs_inv, eq_inv_mul_iff_mul_eq₀ (abs_ne_zero.2 hy)] at h
    rw [← h, ← integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1 with z
    rw [nonSingletKernel_zero_mul_left, mul_assoc, mul_inv_cancel_left₀ (abs_ne_zero.2 hy),
      indicator_mul_left]

/-- **The monomials are eigenfunctions of the forward operator**: at `ξ = 0`, `xⁿ` is mapped to
`γ_qq(n + 1) xⁿ`, where `γ_qq(n + 1) = ∫₀¹ zⁿ P_qq(z) dz` is the moment of the splitting kernel. -/
theorem nonSingletTranspose_zero_left_pow (n : ℕ) (y : ℝ) :
    nonSingletTranspose c 0 (· ^ n) y = (pqq c).moment (n + 1) * y ^ n := by
  have hn : IntervalIntegrable (fun z : ℝ => (1 - z)⁻¹ * ((z * y) ^ n - y ^ n)) volume 0 1 := by
    simpa only [one_mul] using intervalIntegrable_plusOneMinus_integrand_of_contDiffOn
      (φ := fun z => (z * y) ^ n) (n := 1) (by fun_prop) one_ne_zero
  rw [nonSingletTranspose_zero_left (q := fun x => x ^ n) c hn, KernelForm.moment_natCast_add_one,
    mul_comm, ← KernelForm.pairing_apply_smul]
  congr 1 with z
  rw [Pi.smul_apply, smul_eq_mul, mul_pow, mul_comm]

end GPD
end Parton
end Particles
end EpsilonEridani
