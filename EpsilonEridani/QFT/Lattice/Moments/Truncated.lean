/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Mellin
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Bound
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Moments

/-!
# Explicit non-uniqueness of the truncated Mellin moment problem

A Euclidean calculation of local operator matrix elements returns finitely many Mellin moments
`∫₀¹ xⁿ f(x) dx = mellinDis f (n + 1)`, `n < N`, of a collinear density `f` on the unit interval.
All of the moments together determine an integrable `f` almost everywhere
(`EpsilonEridani.ae_eq_of_forall_setIntegral_Icc_pow_mul_eq`); finitely many do not
(`EpsilonEridani.exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero`).
This file makes the second statement quantitative and explicit.

The shifted Legendre polynomial `Pₙ (2x - 1)` is orthogonal on the unit interval to every
polynomial of degree less than `N`, so its Mellin transform vanishes at the indices
`1, …, N` (`mellinDis_legendre_two_mul_sub_one_of_lt`). Adding `ε P_N (2x - 1)` to any density
therefore leaves those moments unchanged
(`mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`). Since `|P_N| ≤ 1` on `[-1, 1]` and
`P_N (1) = 1`, the perturbed density is at supremum distance exactly `ε` from the original on the
unit interval, the distance being attained at `x = 1`. For `0 < ε` the perturbation is a nonzero
polynomial, so the perturbed density is not almost everywhere equal to the original
(`exists_not_ae_eq_mellinDis_eq_and_abs_sub_le`): the pair witnesses a genuine failure of
uniqueness, not a difference on a null set.

Two consequences are worth stating in words. The separation `ε` is arbitrary, so the first `N`
moments do not bound the value of a density at `x = 1`, however many moments are taken.
Positivity does not restore uniqueness either: if `f ≥ ε` on `[0, 1]`, then the perturbed density
is nonnegative there as well, so a positive density is not determined by finitely many moments
among positive densities.

## Main statements

* `mellinDis_legendre_two_mul_sub_one_of_lt`: the Mellin moments `mellinDis (P_N (2x - 1)) (n + 1)`
  vanish for `n < N`;
* `mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`: adding `c P_N (2x - 1)` does not change the
  Mellin moments of order below `N`;
* `exists_not_ae_eq_mellinDis_eq_and_abs_sub_le`: for every `N`, every density and every `ε ≥ 0`
  there is a density with the same first `N` moments at supremum distance exactly `ε` on the unit
  interval, and not almost everywhere equal to the original when `0 < ε`.

## References

* J. A. Shohat and J. D. Tamarkin, *The Problem of Moments*, American Mathematical Society (1943).
* W. Detmold, W. Melnitchouk and A. W. Thomas, *Parton distributions from lattice QCD*,
  Eur. Phys. J. direct 3 (2001) 13.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Lattice
namespace Moments

open Set MeasureTheory EpsilonEridani.Polynomial EpsilonEridani.QFT.Factorization.Convolution

/-- **The shifted Legendre polynomial has vanishing Mellin moments below its degree**:
`mellinDis (P_N (2x - 1)) (n + 1) = ∫₀¹ xⁿ P_N (2x - 1) dx = 0` for `n < N`. -/
theorem mellinDis_legendre_two_mul_sub_one_of_lt {n N : ℕ} (h : n < N) :
    mellinDis (fun x => (legendre N).eval (2 * x - 1)) ((n : ℂ) + 1) = 0 := by
  rw [mellinDis_natCast_add_one_eq_ofReal, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow_mul_legendre_two_mul_sub_one_of_lt h, Complex.ofReal_zero]

/-- **Adding a shifted Legendre polynomial preserves the low moments.** For every density `f`,
every `c` and every `n < N`, the density `f + c P_N (2x - 1)` has the same Mellin moment
`mellinDis · (n + 1)` as `f`. No convergence hypothesis is needed: the perturbation is continuous on
the unit interval, so the transform of `f + c P_N (2x - 1)` converges exactly when that of `f`
does, and when neither converges both sides are `0`. -/
theorem mellinDis_add_mul_legendre_two_mul_sub_one_of_lt (f : ℝ → ℝ) {n N : ℕ} (h : n < N)
    (c : ℝ) :
    mellinDis (fun x => f x + c * (legendre N).eval (2 * x - 1)) ((n : ℂ) + 1) =
      mellinDis f ((n : ℂ) + 1) := by
  have hP : MellinDisConvergent (fun x => c * (legendre N).eval (2 * x - 1)) ((n : ℂ) + 1) :=
    mellinDisConvergent_natCast_add_one_of_continuousOn (by fun_prop) n
  by_cases hf : MellinDisConvergent f ((n : ℂ) + 1)
  · rw [mellinDis_add _ _ _ hf hP,
      mellinDis_const_mul c (fun x => (legendre N).eval (2 * x - 1)),
      mellinDis_legendre_two_mul_sub_one_of_lt h, mul_zero, add_zero]
  · -- the transform of `f` diverges, hence so does that of `f + c P_N (2x - 1)`
    have hg : ¬ MellinDisConvergent (fun x => f x + c * (legendre N).eval (2 * x - 1))
        ((n : ℂ) + 1) := fun hg => hf <| (hg.sub hP).congr_fun
          (fun x _ => by simp only [Pi.sub_apply]; push_cast; ring) measurableSet_Ioc
    rw [mellinDisConvergent_def] at hf hg
    rw [mellinDis_def, mellinDis_def, MeasureTheory.integral_undef hf,
      MeasureTheory.integral_undef hg]

/-- **The truncated Mellin moment problem is not uniquely solvable, explicitly.** For every `N`,
every `f : ℝ → ℝ` and every `ε ≥ 0`, there is a `g` with the same Mellin moments
`mellinDis · (n + 1)`, `n < N`, whose supremum distance from `f` on the unit interval is exactly
`ε`: `|g - f| ≤ ε` on `[0, 1]`, with equality at `x = 1`. When `0 < ε`, `g` is not almost
everywhere equal to `f` on the unit interval, so the two are genuinely distinct densities with
the same truncated moments, not a pair differing only on a null set. The function `g` is
`f + ε P_N (2x - 1)`. In particular, if `f ≥ ε` on `[0, 1]` then `g ≥ 0` there, so positivity does
not single out `f` either. -/
theorem exists_not_ae_eq_mellinDis_eq_and_abs_sub_le (N : ℕ) (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ g : ℝ → ℝ, (∀ n < N, mellinDis g ((n : ℂ) + 1) = mellinDis f ((n : ℂ) + 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| ≤ ε) ∧ |g 1 - f 1| = ε ∧
      (0 < ε → ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f) := by
  refine ⟨fun x => f x + ε * (legendre N).eval (2 * x - 1),
    fun n hn => mellinDis_add_mul_legendre_two_mul_sub_one_of_lt f hn ε, fun x hx => ?_, ?_, ?_⟩
  · have hx' : 2 * x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
    exact mul_le_of_le_one_right hε (abs_eval_legendre_le_one N hx')
  · norm_num [abs_of_nonneg hε]
  · -- the witness differs from `f` by the polynomial `ε P_N (2x - 1)`, nonzero for `0 < ε` and
    -- so not almost everywhere zero: no perturbation supported on a null set can satisfy this
    intro hεpos hae
    have hz : (fun x => ε * (legendre N).eval (2 * x - 1))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
      refine hae.mono fun x hx => ?_
      simp only [Pi.zero_apply] at hx ⊢
      linarith
    have hpne : (Polynomial.C ε * legendre N).comp (2 * Polynomial.X - 1) ≠ 0 := by
      intro h0
      have h1 : ((Polynomial.C ε * legendre N).comp (2 * Polynomial.X - 1)).eval 1 = ε := by
        simp
        norm_num
      rw [h0] at h1
      simp at h1
      exact hεpos.ne' h1.symm
    refine not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero (a := 0) (b := 1) zero_lt_one
      hpne ?_
    have heval : (fun x => ((Polynomial.C ε * legendre N).comp (2 * Polynomial.X - 1)).eval x) =
        fun x => ε * (legendre N).eval (2 * x - 1) := by funext x; simp
    rw [heval]
    exact hz

end Moments
end Lattice
end QFT
end EpsilonEridani
