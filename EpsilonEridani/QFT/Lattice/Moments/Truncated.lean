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

The shifted Legendre polynomial `P_N (2x - 1)` is orthogonal on the unit interval to every
polynomial of degree less than `N`, so its Mellin transform vanishes at the indices
`1, …, N` (`mellinDis_legendre_two_mul_sub_one_of_lt`). Adding `c P_N (2x - 1)` to any density
therefore leaves those moments unchanged
(`mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`). Since `|P_N| ≤ 1` on `[-1, 1]` and
`P_N (1) = 1`, the perturbed density is at supremum distance exactly `|c|` from the original on
the unit interval, the distance being attained at `x = 1`
(`abs_mul_legendre_two_mul_sub_one_le`). The difference is the continuous function
`c P_N (2x - 1)`, so this is also the essential supremum distance, and for `c ≠ 0` the perturbed
density is not almost everywhere equal to the original
(`not_mul_legendre_two_mul_sub_one_ae_eq_zero`): the pair witnesses a genuine failure of
uniqueness, not a difference on a null set (`exists_not_ae_eq_mellinDis_eq_and_abs_sub_le`).

Two consequences are worth stating in words. The separation is arbitrary, so the first `N`
moments do not bound the supremum distance between densities differing by a continuous function,
nor therefore the value at `x = 1` among continuous densities, however many moments are taken.
Positivity does not restore uniqueness either: if `f ≥ ε > 0` on `[0, 1]`, then `f + ε P_N (2x - 1)`
is nonnegative there, so a density bounded below on `[0, 1]` by a positive constant is not
determined by finitely many moments among nonnegative densities.

## Main statements

* `mellinDis_legendre_two_mul_sub_one_of_lt`: the Mellin moments `mellinDis (P_N (2x - 1)) (n + 1)`
  vanish for `n < N`;
* `mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`: adding `c P_N (2x - 1)` does not change the
  Mellin moments of order below `N`;
* `abs_mul_legendre_two_mul_sub_one_le`, `not_mul_legendre_two_mul_sub_one_ae_eq_zero`: the
  perturbation `c P_N (2x - 1)` is bounded by `|c|` on the unit interval, and is not almost
  everywhere zero for `c ≠ 0`;
* `exists_not_ae_eq_mellinDis_eq_and_abs_sub_le`: for every `N`, every density and every `ε ≥ 0`
  there is a density with the same first `N` moments, differing from the original by a function
  continuous on the unit interval with supremum exactly `ε` there, and not almost everywhere equal
  to the original when `0 < ε`.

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
  refine mellinDis_add_of_mellinDis_eq_zero
    (mellinDisConvergent_natCast_add_one_of_integrableOn
      ((by fun_prop : Continuous fun x => c * (legendre N).eval (2 * x - 1)).integrableOn_Ioc) n) ?_
  rw [mellinDis_const_mul c (fun x => (legendre N).eval (2 * x - 1)),
    mellinDis_legendre_two_mul_sub_one_of_lt h, mul_zero]

/-- **The perturbation is bounded by its coefficient**: `|c P_N (2x - 1)| ≤ |c|` on the unit
interval, since `|P_N| ≤ 1` on `[-1, 1]`. The bound is attained at `x = 1`, where `P_N (1) = 1`
(`legendre_eval_one`). -/
theorem abs_mul_legendre_two_mul_sub_one_le (N : ℕ) (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |c * (legendre N).eval (2 * x - 1)| ≤ |c| := by
  have hx' : 2 * x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg c) (abs_eval_legendre_le_one N hx')

/-- **The perturbation is not a null-set artefact**: for `c ≠ 0`, `c P_N (2x - 1)` is not almost
everywhere zero on any nondegenerate interval `[a, b]`, being a nonzero polynomial in `x`. -/
theorem not_mul_legendre_two_mul_sub_one_ae_eq_zero (N : ℕ) {a b c : ℝ} (hab : a < b)
    (hc : c ≠ 0) :
    ¬ (fun x => c * (legendre N).eval (2 * x - 1)) =ᵐ[volume.restrict (Icc a b)] 0 := by
  -- the function is the polynomial `p = (c P_N) ∘ (2X - 1)`, which is nonzero since `p(1) = c`
  obtain ⟨p, hp⟩ : ∃ p : _root_.Polynomial ℝ,
      p = (_root_.Polynomial.C c * legendre N).comp (2 * _root_.Polynomial.X - 1) := ⟨_, rfl⟩
  have heval : ∀ x, p.eval x = c * (legendre N).eval (2 * x - 1) := fun x => by simp [hp]
  have h1 : p.eval 1 = c := by norm_num [heval]
  have hpne : p ≠ 0 := fun h0 => hc (by rw [← h1, h0, _root_.Polynomial.eval_zero])
  have h := not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero hab hpne
  rwa [funext heval] at h

/-- **The truncated Mellin moment problem is not uniquely solvable, explicitly.** For every `N`,
every `f : ℝ → ℝ` and every `ε ≥ 0`, there is a `g` with the same Mellin moments
`mellinDis · (n + 1)`, `n < N`, such that `g - f` is continuous on the unit interval with
supremum exactly `ε` there: `|g - f| ≤ ε` on `[0, 1]`, with equality at `x = 1`. Because `g - f`
is continuous, this is also its essential supremum on `[0, 1]`, so the separation is not an
artefact of a single point; and when `0 < ε`, `g` is not almost everywhere equal to `f` on the
unit interval. The function `g` is `f + ε P_N (2x - 1)`
(`mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`, `abs_mul_legendre_two_mul_sub_one_le`,
`not_mul_legendre_two_mul_sub_one_ae_eq_zero`). In particular, if `f ≥ ε` on `[0, 1]` then
`g ≥ 0` there, so positivity does not single out `f` either. -/
theorem exists_not_ae_eq_mellinDis_eq_and_abs_sub_le (N : ℕ) (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ g : ℝ → ℝ, (∀ n < N, mellinDis g ((n : ℂ) + 1) = mellinDis f ((n : ℂ) + 1)) ∧
      ContinuousOn (fun x => g x - f x) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| ≤ ε) ∧ |g 1 - f 1| = ε ∧
      (0 < ε → ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f) := by
  refine ⟨fun x => f x + ε * (legendre N).eval (2 * x - 1),
    fun n hn => mellinDis_add_mul_legendre_two_mul_sub_one_of_lt f hn ε, ?_, fun x hx => ?_, ?_,
    fun hεpos hae => not_mul_legendre_two_mul_sub_one_ae_eq_zero N zero_lt_one hεpos.ne' ?_⟩
  · simp only [add_sub_cancel_left]
    fun_prop
  · simpa only [add_sub_cancel_left, abs_of_nonneg hε] using
      abs_mul_legendre_two_mul_sub_one_le N ε hx
  · norm_num [abs_of_nonneg hε]
  · exact hae.mono fun x hx => by simp only [Pi.zero_apply] at hx ⊢; linarith

end Moments
end Lattice
end QFT
end EpsilonEridani
