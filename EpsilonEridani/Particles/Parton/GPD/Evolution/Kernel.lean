/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder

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
`(K_0ᵀ q)(y) = ⟨P_qq, z ↦ q(z y)⟩`. Its eigenfunctions are therefore the monomials, with
eigenvalues the moments of `P_qq`. On `|x|, |y| ≤ ξ` the kernel is the
Efremov–Radyushkin–Brodsky–Lepage kernel of a meson distribution amplitude, which is
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.GpdKernel`.

## Main definitions

* `EpsilonEridani.Particles.Parton.GPD.nonSingletKernel`: the unsubtracted kernel `K_ξ(x, y)`.
* `EpsilonEridani.Particles.Parton.GPD.nonSingletTranspose`: the transpose of `C_F [K_ξ]₊`.

## Main statements

* `nonSingletKernel_neg_neg`: invariance under `(x, y) ↦ (-x, -y)` off the diagonal.
* `nonSingletKernel_eq_zero_of_max_lt_abs`: `K_ξ(x, y) = 0` for `|x| > max ξ |y|`, so evolution
  enlarges neither the support `[-1, 1]` nor the region `|x| ≤ ξ`.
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
theorem nonSingletKernel_of_lt_of_lt (hx : ξ < x) (h : x < y) :
    nonSingletKernel ξ x y = (x ^ 2 + y ^ 2 - 2 * ξ ^ 2) / ((y ^ 2 - ξ ^ 2) * (y - x)) := by
  simp only [nonSingletKernel, nonSingletKernelOfLT, h, hx, ↓reduceIte]

/-- The kernel for `-ξ < x ≤ ξ` and `x < y`. -/
theorem nonSingletKernel_of_mem_Ioc_of_lt (hx : x ∈ Ioc (-ξ) ξ) (h : x < y) :
    nonSingletKernel ξ x y = (x + ξ) / (y + ξ) * (1 / (2 * ξ) + 1 / (y - x)) := by
  simp only [nonSingletKernel, nonSingletKernelOfLT, h, hx.1, hx.2.not_gt, ↓reduceIte]

/-- The kernel vanishes for `x ≤ -ξ` and `x < y`. -/
theorem nonSingletKernel_of_le_neg_of_lt (hξ : 0 ≤ ξ) (hx : x ≤ -ξ) (h : x < y) :
    nonSingletKernel ξ x y = 0 := by
  have hx' : ¬ ξ < x := by linarith
  simp only [nonSingletKernel, nonSingletKernelOfLT, h, hx', hx.not_gt, ↓reduceIte]

/-- The kernel for `y ≤ x < -ξ`. -/
theorem nonSingletKernel_of_lt_neg_of_ge (hx : x < -ξ) (h : y ≤ x) :
    nonSingletKernel ξ x y = (x ^ 2 + y ^ 2 - 2 * ξ ^ 2) / ((y ^ 2 - ξ ^ 2) * (x - y)) := by
  have hx' : ξ < -x := lt_neg_of_lt_neg hx
  simp only [nonSingletKernel, nonSingletKernelOfLT, h.not_gt, hx', ↓reduceIte, neg_sq,
    neg_sub_neg]

/-- The kernel for `-ξ ≤ x < ξ` and `y ≤ x`. -/
theorem nonSingletKernel_of_mem_Ico_of_ge (hx : x ∈ Ico (-ξ) ξ) (h : y ≤ x) :
    nonSingletKernel ξ x y = (ξ - x) / (ξ - y) * (1 / (2 * ξ) + 1 / (x - y)) := by
  have hx₁ : ¬ ξ < -x := (neg_le.1 hx.1).not_gt
  have hx₂ : -ξ < -x := neg_lt_neg hx.2
  simp only [nonSingletKernel, nonSingletKernelOfLT, h.not_gt, hx₁, hx₂, ↓reduceIte,
    neg_sub_neg, neg_add_eq_sub]

/-- The kernel vanishes for `ξ ≤ x` and `y ≤ x`. -/
theorem nonSingletKernel_of_le_of_ge (hξ : 0 ≤ ξ) (hx : ξ ≤ x) (h : y ≤ x) :
    nonSingletKernel ξ x y = 0 := by
  have hx₁ : ¬ ξ < -x := by linarith
  have hx₂ : ¬ -ξ < -x := by linarith
  simp only [nonSingletKernel, nonSingletKernelOfLT, h.not_gt, hx₁, hx₂, ↓reduceIte]

/-- Off the diagonal the kernel is invariant under `(x, y) ↦ (-x, -y)`. -/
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

/-- **The forward limit of the kernel.** At `ξ = 0`, for `y ≠ 0`,
`K_0(z y, y) = |y|⁻¹ (1 + z²) / (1 - z)` if `0 < z < 1`, and `K_0(z y, y) = 0` otherwise: the
unsubtracted splitting kernel `(1 + z²) / (1 - z)` of `P_qq`, as a function of `x = z y`. -/
theorem nonSingletKernel_zero_mul_left (hy : y ≠ 0) (z : ℝ) :
    nonSingletKernel 0 (z * y) y =
      |y|⁻¹ * (Ioo (0 : ℝ) 1).indicator (fun z => (1 + z ^ 2) / (1 - z)) z := by
  -- The reflection `(x, y) ↦ (-x, -y)` reduces the claim to `0 < y`, except at `z = 1`.
  wlog h : 0 < y generalizing y
  · have hy' : 0 < -y := neg_pos.2 (hy.lt_of_le (not_lt.1 h))
    rcases eq_or_ne z 1 with rfl | hz
    · rw [one_mul, nonSingletKernel_of_lt_neg_of_ge (by linarith) le_rfl]
      simp
    · rw [← abs_neg y, ← this (neg_ne_zero.2 hy) hy', mul_neg, nonSingletKernel_neg_neg]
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

/-! ### The transposed evolution operator -/

/-- The **transpose of the leading-order non-singlet evolution operator** `C_F [K_ξ]₊ ⊗` at
skewness `ξ`, acting on a function `q` of the momentum fraction,
`(K_ξᵀ q)(y) = C_F ∫ K_ξ(x, y) (q(x) - q(y)) dx`, normalised to `α_s / (2π)`: the moment of a
distribution with `q` evolves by its moment with `K_ξᵀ q`. For `|y| ≤ 1` and `0 ≤ ξ ≤ 1` the
integral only runs over `[-1, 1]` (`nonSingletTranspose_eq_setIntegral`). -/
def nonSingletTranspose (c : ColorFactors) (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  c.cF * ∫ x, nonSingletKernel ξ x y * (q x - q y)

variable (c : ColorFactors) {q r : ℝ → ℝ}

/-- Unfolds `nonSingletTranspose`, whose body is not exposed. -/
theorem nonSingletTranspose_def (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ q y = c.cF * ∫ x, nonSingletKernel ξ x y * (q x - q y) :=
  (rfl)

/-- For `ξ, |y| ≤ a` the integral of the transposed operator only runs over `[-a, a]`. With `a = 1`
this is the physical range of the momentum fraction, and with `a = ξ` the region `|x| ≤ ξ`. -/
theorem nonSingletTranspose_eq_setIntegral {a : ℝ} (q : ℝ → ℝ) (hξ : 0 ≤ ξ) (hξa : ξ ≤ a)
    (hy : |y| ≤ a) :
    nonSingletTranspose c ξ q y =
      c.cF * ∫ x in Icc (-a) a, nonSingletKernel ξ x y * (q x - q y) := by
  rw [nonSingletTranspose_def, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  rw [nonSingletKernel_eq_zero_of_max_lt_abs hξ, zero_mul]
  exact (max_le hξa hy).trans_lt (not_le.1 fun h => hx (abs_le.1 h))

/-- **Conservation of the quark number.** The transposed operator annihilates constants. -/
@[simp]
theorem nonSingletTranspose_const (ξ a y : ℝ) : nonSingletTranspose c ξ (fun _ => a) y = 0 := by
  simp [nonSingletTranspose_def]

/-- Homogeneity of the transposed operator. -/
@[simp]
theorem nonSingletTranspose_smul (ξ a : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ (a • q) y = a * nonSingletTranspose c ξ q y := by
  simp only [nonSingletTranspose_def, Pi.smul_apply, smul_eq_mul, ← mul_sub,
    mul_left_comm _ a, integral_const_mul]

/-- The transposed operator commutes with negation. -/
@[simp]
theorem nonSingletTranspose_neg (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ (-q) y = -nonSingletTranspose c ξ q y := by
  rw [← neg_one_smul ℝ q, nonSingletTranspose_smul, neg_one_mul]

/-- Additivity of the transposed operator, when both integrands are integrable. -/
theorem nonSingletTranspose_add
    (hq : Integrable fun x => nonSingletKernel ξ x y * (q x - q y))
    (hr : Integrable fun x => nonSingletKernel ξ x y * (r x - r y)) :
    nonSingletTranspose c ξ (q + r) y =
      nonSingletTranspose c ξ q y + nonSingletTranspose c ξ r y := by
  simp only [nonSingletTranspose_def, ← mul_add, ← integral_add hq hr, Pi.add_apply,
    add_sub_add_comm]

/-- Subtractivity of the transposed operator, when both integrands are integrable. -/
theorem nonSingletTranspose_sub
    (hq : Integrable fun x => nonSingletKernel ξ x y * (q x - q y))
    (hr : Integrable fun x => nonSingletKernel ξ x y * (r x - r y)) :
    nonSingletTranspose c ξ (q - r) y =
      nonSingletTranspose c ξ q y - nonSingletTranspose c ξ r y := by
  simp only [nonSingletTranspose_def, ← mul_sub, ← integral_sub hq hr, Pi.sub_apply,
    sub_sub_sub_comm]

/-- The transposed operator commutes with the reflection `x ↦ -x`, which exchanges quarks and
antiquarks. -/
theorem nonSingletTranspose_comp_neg (ξ : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    nonSingletTranspose c ξ (fun x => q (-x)) y = nonSingletTranspose c ξ q (-y) := by
  rw [nonSingletTranspose_def, nonSingletTranspose_def,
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
    nonSingletTranspose_def]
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
    rw [nonSingletKernel_zero_mul_left hy, mul_assoc, mul_inv_cancel_left₀ (abs_ne_zero.2 hy),
      indicator_mul_left]

/-- **The monomials are the eigenfunctions of the forward operator**: at `ξ = 0`, `xⁿ` is mapped to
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
