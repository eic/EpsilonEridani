/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Mellin
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Bound
import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Moments
import EpsilonEridani.QFT.Factorization.Convolution.Strip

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
(`abs_eval_legendre_two_mul_sub_one_le_one`). The difference is the continuous function
`c P_N (2x - 1)`, so this is also the essential supremum distance, and for `c ≠ 0` the perturbed
density is not almost everywhere equal to the original
(`not_eval_legendre_two_mul_sub_one_ae_eq_zero`): the pair witnesses a genuine failure of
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
* `exists_not_ae_eq_mellinDis_eq_and_abs_sub_le`: for every `N`, every density and every `ε > 0`
  there is a density with the same first `N` moments, differing from the original by a function
  continuous on the unit interval with supremum exactly `ε` there, and not almost everywhere equal
  to the original.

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
  rw [mellinDis_natCast_add_one_eq_ofReal, ← Complex.ofReal_zero]
  congr 1
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, (-1) ^ N *
        (x ^ n * ((Polynomial.shiftedLegendre N).map (Int.castRingHom ℝ)).eval x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [legendre_eval_two_mul_sub_one_eq_neg_one_pow_mul_shiftedLegendre,
          mul_left_comm (x ^ n) ((-1 : ℝ) ^ N)]
    _ = 0 := by rw [integral_const_mul, setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt h, mul_zero]

/-- **Adding a shifted Legendre polynomial preserves the low moments.** For every density `f`,
every `c` and every `n < N`, the density `f + c P_N (2x - 1)` has the same Mellin moment
`mellinDis · (n + 1)` as `f`. No convergence hypothesis is needed: the perturbation is continuous on
the unit interval, so the transform of `f + c P_N (2x - 1)` converges exactly when that of `f`
does, and when neither converges both sides are `0`. -/
theorem mellinDis_add_mul_legendre_two_mul_sub_one_of_lt (f : ℝ → ℝ) {n N : ℕ} (h : n < N)
    (c : ℝ) :
    mellinDis (fun x => f x + c * (legendre N).eval (2 * x - 1)) ((n : ℂ) + 1) =
      mellinDis f ((n : ℂ) + 1) := by
  have hc : MeasureTheory.IntegrableOn (fun x => c * (legendre N).eval (2 * x - 1)) (Ioc 0 1) :=
    (by fun_prop : Continuous fun x => c * (legendre N).eval (2 * x - 1)).integrableOn_Ioc
  refine mellinDis_add_of_mellinDis_eq_zero
    (((mellinDisConvergent_iff_integrableOn_rpow_mul (N := 1)).2 (by simpa using hc)).of_re_le_re
      (by simp)) ?_
  rw [mellinDis_const_mul c (fun x => (legendre N).eval (2 * x - 1)),
    mellinDis_legendre_two_mul_sub_one_of_lt h, mul_zero]

/-- **The truncated Mellin moment problem is not uniquely solvable, explicitly.** For every `N`,
every `f : ℝ → ℝ` and every `ε > 0`, there is a `g` with the same Mellin moments
`mellinDis · (n + 1)`, `n < N`, such that `g - f` is continuous on the unit interval with
supremum exactly `ε` there: `|g - f| ≤ ε` on `[0, 1]`, with equality at `x = 1`. Because `g - f`
is continuous, this is also its essential supremum on `[0, 1]`, so the separation is not an
artefact of a single point; in particular `g` is not almost everywhere equal to `f` on the
unit interval. The function `g` is `f + ε P_N (2x - 1)`
(`mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`, `abs_eval_legendre_two_mul_sub_one_le_one`,
`not_eval_legendre_two_mul_sub_one_ae_eq_zero`). In particular, if `f ≥ ε` on `[0, 1]` then
`g ≥ 0` there, so positivity does not single out `f` either. -/
theorem exists_not_ae_eq_mellinDis_eq_and_abs_sub_le (N : ℕ) (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ n < N, mellinDis g ((n : ℂ) + 1) = mellinDis f ((n : ℂ) + 1)) ∧
      ContinuousOn (fun x => g x - f x) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| ≤ ε) ∧ |g 1 - f 1| = ε ∧
      ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f := by
  refine ⟨fun x => f x + ε * (legendre N).eval (2 * x - 1),
    fun n hn => mellinDis_add_mul_legendre_two_mul_sub_one_of_lt f hn ε, ?_, fun x hx => ?_, ?_,
    fun hae => not_eval_legendre_two_mul_sub_one_ae_eq_zero N zero_lt_one <|
      hae.mono fun x hx => ?_⟩
  · simp only [add_sub_cancel_left]
    fun_prop
  · simpa only [add_sub_cancel_left, abs_mul, abs_of_pos hε] using
      mul_le_of_le_one_right hε.le (abs_eval_legendre_two_mul_sub_one_le_one N hx)
  · norm_num [abs_of_pos hε]
  · -- `f + ε P_N (2x - 1) = f` at `x` forces `P_N (2x - 1) = 0` there, since `ε ≠ 0`
    have hx' : f x + ε * (legendre N).eval (2 * x - 1) = f x := hx
    exact (mul_eq_zero.1 (by linarith : ε * (legendre N).eval (2 * x - 1) = 0)).resolve_left
      hε.ne'

end Moments
end Lattice
end QFT
end EpsilonEridani
