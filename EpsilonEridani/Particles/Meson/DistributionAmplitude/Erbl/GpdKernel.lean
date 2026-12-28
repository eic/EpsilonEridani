/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Eigenfunction
public import EpsilonEridani.Particles.Parton.GPD.Evolution.Kernel

/-!
# The ERBL kernel is the evolution kernel of generalised parton distributions at `|x| ≤ ξ`

The leading-order non-singlet evolution kernel `K_ξ(x, y)` of a generalised parton distribution,
`EpsilonEridani.Particles.Parton.GPD.nonSingletKernel`, restricted to momentum fractions
`|x|, |y| ≤ ξ` and written in the light-cone fractions `u, v ∈ [0, 1]` with `x = (2u - 1) ξ` and
`y = (2v - 1) ξ`, is the Efremov–Radyushkin–Brodsky–Lepage kernel `V₀(u, v)` of a meson
distribution amplitude,

  `V₀(u, v) = 2ξ K_ξ((2u - 1) ξ, (2v - 1) ξ)`,

where `2ξ` is the Jacobian `dy / dv`. At `ξ = 1` the region is the whole range `[-1, 1]` of the
momentum fraction.

The plus prescriptions of the two kernels agree as well, because a step of the evolution that
starts in `|y| ≤ ξ` stays there (`nonSingletKernel_eq_zero_of_max_lt_abs`). So the two evolution
operators agree on the region, both in the form that acts on distributions and in the transposed
form that acts on test functions, and the negated ERBL anomalous dimensions `-γ_n` are eigenvalues
of the evolution of generalised parton distributions there. The eigenfunctions are
`(1 - (x / ξ)²) C_n^{(3/2)}(x / ξ)` for the distributions and `C_n^{(3/2)}(x / ξ)` for the test
functions. At `ξ = 0` the same numbers `-γ_n = γ_qq(n + 1)` are the eigenvalues on the monomials
`xⁿ` (`EpsilonEridani.Particles.Parton.GPD.nonSingletTranspose_zero_left_pow`).

The restriction concerns both arguments of the kernel. A distribution that does not vanish at
`ξ < |y|` also feeds the region `|x| < ξ`, through the values of `K_ξ(x, y)` at `ξ < |y|`. This
contribution is not part of the ERBL operator, which integrates over `v ∈ [0, 1]` only.

## Main statements

* `erblKernel_eq_two_mul_mul_nonSingletKernel`: the identification of the kernels.
* `erbl_comp_two_mul_sub_one_mul`: the identification of the evolution operators.
* `nonSingletTranspose_two_mul_sub_one_mul`: the identification of the transposed operators.
* `setIntegral_nonSingletKernel_one_sub_sq_mul_gegenbauerThreeHalves`,
  `nonSingletTranspose_gegenbauerThreeHalves`: the eigenfunctions of the two forms, with eigenvalue
  `-γ_n`.

## References

* D. Müller, D. Robaschik, B. Geyer, F.-M. Dittes and J. Hořejši, *Wave functions, evolution
  equations and evolution kernels from light-ray operators of QCD*, Fortschr. Phys. **42** (1994)
  101.
* A. V. Radyushkin, *Nonforward parton distributions*, Phys. Rev. D **56** (1997) 5524.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open MeasureTheory Set Polynomial QFT.QCD QFT.Factorization.Convolution Parton.GPD

variable {ξ u v x y : ℝ}

/-- **The ERBL kernel is the evolution kernel of generalised parton distributions at
`|x|, |y| ≤ ξ`.** For `ξ > 0` and `u ∈ [0, 1]`, `V₀(u, v) = 2ξ K_ξ((2u - 1) ξ, (2v - 1) ξ)`. The
region is `u, v ∈ [0, 1]`, the domain of the ERBL kernel; the identity of the two formulas also
holds for `v` outside it. -/
theorem erblKernel_eq_two_mul_mul_nonSingletKernel (hξ : 0 < ξ) (hu : u ∈ Icc (0 : ℝ) 1)
    (v : ℝ) :
    erblKernel u v = 2 * ξ * nonSingletKernel ξ ((2 * u - 1) * ξ) ((2 * v - 1) * ξ) := by
  have hξ' : ξ ≠ 0 := hξ.ne'
  rcases lt_or_ge u v with h | h
  · have hxy : (2 * u - 1) * ξ < (2 * v - 1) * ξ := by gcongr
    rw [erblKernel_of_lt h]
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [nonSingletKernel_of_le_neg_of_lt hξ.le (by linarith) hxy]
      simp
    · have hv0 : v ≠ 0 := (hu0.trans h).ne'
      have hvu : v - u ≠ 0 := (sub_pos.2 h).ne'
      rw [nonSingletKernel_of_mem_Ioc_of_lt ⟨by nlinarith, by nlinarith [hu.2]⟩ hxy,
        show (2 * u - 1) * ξ + ξ = 2 * ξ * u by ring, show (2 * v - 1) * ξ + ξ = 2 * ξ * v by ring,
        show (2 * v - 1) * ξ - (2 * u - 1) * ξ = 2 * ξ * (v - u) by ring]
      field_simp
  · have hxy : (2 * v - 1) * ξ ≤ (2 * u - 1) * ξ := by gcongr
    rw [erblKernel_of_ge h]
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [nonSingletKernel_of_le_of_ge hξ.le (by linarith) hxy]
      simp
    · have hv1 : 1 - v ≠ 0 := (sub_pos.2 (h.trans_lt hu1)).ne'
      rw [nonSingletKernel_of_mem_Ico_of_ge ⟨by nlinarith [hu.1], by nlinarith⟩ hxy,
        show ξ - (2 * u - 1) * ξ = 2 * ξ * (1 - u) by ring,
        show ξ - (2 * v - 1) * ξ = 2 * ξ * (1 - v) by ring,
        show (2 * u - 1) * ξ - (2 * v - 1) * ξ = 2 * ξ * (u - v) by ring]
      rcases h.eq_or_lt with rfl | h
      · -- On the diagonal `1 / (u - v)` is `0` on both sides.
        simp only [sub_self, mul_zero, div_zero, add_zero]
        field_simp
      · have huv : u - v ≠ 0 := (sub_pos.2 h).ne'
        field_simp

/-- **The ERBL operator is the evolution operator of generalised parton distributions on
`|x| ≤ ξ`.** For `x = (2u - 1) ξ` with `u ∈ [0, 1]`, the plus prescription of `C_F K_ξ`, applied at
`x` to the part of a function `H` on `[-ξ, ξ]`, is the ERBL operator applied at `u` to
`v ↦ H((2v - 1) ξ)`. -/
theorem erbl_comp_two_mul_sub_one_mul (c : ColorFactors) (hξ : 0 < ξ) (H : ℝ → ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    erbl c (fun v => H ((2 * v - 1) * ξ)) u =
      c.cF * ∫ y in Icc (-ξ) ξ, (nonSingletKernel ξ ((2 * u - 1) * ξ) y * H y -
        nonSingletKernel ξ y ((2 * u - 1) * ξ) * H ((2 * u - 1) * ξ)) := by
  rw [erbl_eq_integral, setIntegral_Icc_eq_smul_setIntegral_comp_add_mul (neg_le_self hξ.le),
    smul_eq_mul, ← integral_const_mul (ξ - -ξ)]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Icc fun v hv => ?_)
  have h : -ξ + v * (ξ - -ξ) = (2 * v - 1) * ξ := by ring
  simp only [h, erblKernel_eq_two_mul_mul_nonSingletKernel hξ hu,
    erblKernel_eq_two_mul_mul_nonSingletKernel hξ hv]
  ring

/-- **The transposed operators agree on `|y| ≤ ξ`.** For `y = (2v - 1) ξ` with `v ∈ [0, 1]`,
`(K_ξᵀ q)(y) = C_F ∫₀¹ V₀(w, v) (q((2w - 1) ξ) - q((2v - 1) ξ)) dw`. -/
theorem nonSingletTranspose_two_mul_sub_one_mul (c : ColorFactors) (hξ : 0 < ξ) (q : ℝ → ℝ)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    nonSingletTranspose c ξ q ((2 * v - 1) * ξ) =
      c.cF * plusTranspose (volume.restrict (Icc 0 1)) erblKernel
        (fun w => q ((2 * w - 1) * ξ)) v := by
  have hy : |(2 * v - 1) * ξ| ≤ ξ := abs_le.2 ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  rw [plusTranspose_def, nonSingletTranspose_eq_setIntegral c q hξ.le le_rfl hy,
    setIntegral_Icc_eq_smul_setIntegral_comp_add_mul (neg_le_self hξ.le), smul_eq_mul,
    ← integral_const_mul (ξ - -ξ)]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Icc fun w hw => ?_)
  have h : -ξ + w * (ξ - -ξ) = (2 * w - 1) * ξ := by ring
  simp only [h, erblKernel_eq_two_mul_mul_nonSingletKernel hξ hw]
  ring

/-! ### The spectrum -/

/-- **The negated ERBL anomalous dimensions are eigenvalues of the transposed evolution operator of
generalised parton distributions.** At `|y| ≤ ξ`, including the crossover points `y = ±ξ`, the
operator maps `C_n^{(3/2)}(x / ξ)` to `-γ_n C_n^{(3/2)}(y / ξ)`. -/
theorem nonSingletTranspose_gegenbauerThreeHalves (c : ColorFactors) (n : ℕ) (hξ : 0 < ξ)
    (hy : |y| ≤ ξ) :
    nonSingletTranspose c ξ (fun x => (gegenbauerThreeHalves ℝ n).eval (x / ξ)) y =
      -erblAnomalousDimension c n * (gegenbauerThreeHalves ℝ n).eval (y / ξ) := by
  obtain ⟨v, rfl⟩ : ∃ v, y = (2 * v - 1) * ξ := ⟨(y / ξ + 1) / 2, by field_simp; ring⟩
  have hv : v ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hy
    constructor <;> nlinarith
  have h := plusTranspose_erblKernel_eval
    ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) hv
  simp only [erblPolynomial_gegenbauerThreeHalves_comp, eval_mul, eval_C, eval_comp, eval_sub,
    eval_X, eval_one] at h
  rw [nonSingletTranspose_two_mul_sub_one_mul c hξ _ hv]
  simp only [mul_div_cancel_right₀ _ hξ.ne']
  rw [h, erblAnomalousDimension_eq]
  ring

/-- **The negated ERBL anomalous dimensions are eigenvalues of the evolution operator of generalised
parton distributions on `|x| ≤ ξ`.** The function `(1 - (x / ξ)²) C_n^{(3/2)}(x / ξ)` on `[-ξ, ξ]`
is an eigenfunction of the plus prescription of `C_F K_ξ`, with eigenvalue `-γ_n`. -/
theorem setIntegral_nonSingletKernel_one_sub_sq_mul_gegenbauerThreeHalves (c : ColorFactors)
    (n : ℕ) (hξ : 0 < ξ) (hx : x ∈ Icc (-ξ) ξ) :
    c.cF * ∫ y in Icc (-ξ) ξ,
        (nonSingletKernel ξ x y * ((1 - (y / ξ) ^ 2) * (gegenbauerThreeHalves ℝ n).eval (y / ξ)) -
          nonSingletKernel ξ y x *
            ((1 - (x / ξ) ^ 2) * (gegenbauerThreeHalves ℝ n).eval (x / ξ))) =
      -erblAnomalousDimension c n *
        ((1 - (x / ξ) ^ 2) * (gegenbauerThreeHalves ℝ n).eval (x / ξ)) := by
  obtain ⟨u, rfl⟩ : ∃ u, x = (2 * u - 1) * ξ := ⟨(x / ξ + 1) / 2, by field_simp; ring⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h₁, h₂⟩ := hx
    constructor <;> nlinarith
  rw [← erbl_comp_two_mul_sub_one_mul c hξ
    (fun y => (1 - (y / ξ) ^ 2) * (gegenbauerThreeHalves ℝ n).eval (y / ξ)) hu]
  -- In the light-cone fraction, `1 - (y / ξ)²` is `4 v (1 - v)`.
  have h : (fun v : ℝ => (1 - ((2 * v - 1) * ξ / ξ) ^ 2) *
      (gegenbauerThreeHalves ℝ n).eval ((2 * v - 1) * ξ / ξ)) =
      (4 : ℝ) • fun v => v * (1 - v) * (gegenbauerThreeHalves ℝ n).eval (2 * v - 1) := by
    funext v
    rw [mul_div_cancel_right₀ _ hξ.ne', Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, erbl_smul, erbl_mul_mul_one_sub_gegenbauerThreeHalves c n hu,
    mul_div_cancel_right₀ _ hξ.ne']
  ring

end Meson
end Particles
end EpsilonEridani
