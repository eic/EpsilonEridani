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
(`abs_add_mul_legendre_two_mul_sub_one_sub_le`, `add_mul_legendre_two_mul_sub_one_one`). The
difference is the continuous function `c P_N (2x - 1)`, so this is also the essential supremum
distance, and for `c ≠ 0` the perturbed density is not almost everywhere equal to the original
(`not_add_mul_legendre_two_mul_sub_one_ae_eq`): the pair witnesses a genuine failure of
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
* `abs_add_mul_legendre_two_mul_sub_one_sub_le`, `add_mul_legendre_two_mul_sub_one_one`,
  `not_add_mul_legendre_two_mul_sub_one_ae_eq`: the perturbation `c P_N (2x - 1)` has supremum
  `|c|` on the unit interval, attained at `x = 1`, and is not almost everywhere zero for `c ≠ 0`;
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
  have hP : MellinDisConvergent (fun x => c * (legendre N).eval (2 * x - 1)) ((n : ℂ) + 1) :=
    mellinDisConvergent_natCast_add_one_of_integrableOn
      ((by fun_prop : Continuous fun x => c * (legendre N).eval (2 * x - 1)).integrableOn_Ioc) n
  by_cases hf : MellinDisConvergent f ((n : ℂ) + 1)
  · rw [mellinDis_add _ _ _ hf hP,
      mellinDis_const_mul c (fun x => (legendre N).eval (2 * x - 1)),
      mellinDis_legendre_two_mul_sub_one_of_lt h, mul_zero, add_zero]
  · -- the transform of `f` diverges, hence so does that of `f + c P_N (2x - 1)`
    have hg : ¬ MellinDisConvergent (fun x => f x + c * (legendre N).eval (2 * x - 1))
        ((n : ℂ) + 1) := by
      intro hg
      rw [mellinDisConvergent_def] at hf hg hP
      exact hf <| IntegrableOn.congr_fun (IntegrableOn.sub hg hP)
        (fun x _ => by simp only [Pi.sub_apply]; push_cast; ring) measurableSet_Ioc
    rw [mellinDisConvergent_def] at hf hg
    rw [mellinDis_def, mellinDis_def, MeasureTheory.integral_undef hf,
      MeasureTheory.integral_undef hg]

/-- **The perturbation is bounded by its coefficient**: on the unit interval,
`|(f + c P_N (2x - 1)) - f| = |c P_N (2x - 1)| ≤ |c|`, since `|P_N| ≤ 1` on `[-1, 1]`. -/
theorem abs_add_mul_legendre_two_mul_sub_one_sub_le (f : ℝ → ℝ) (N : ℕ) (c : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |f x + c * (legendre N).eval (2 * x - 1) - f x| ≤ |c| := by
  have hx' : 2 * x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg c) (abs_eval_legendre_le_one N hx')

/-- **The perturbation attains its bound at `x = 1`**: `P_N (1) = 1`, so `f + c P_N (2x - 1)`
takes the value `f 1 + c` there. -/
theorem add_mul_legendre_two_mul_sub_one_one (f : ℝ → ℝ) (N : ℕ) (c : ℝ) :
    f 1 + c * (legendre N).eval (2 * 1 - 1) = f 1 + c := by
  rw [show (2 * 1 - 1 : ℝ) = 1 by norm_num, legendre_eval_one, mul_one]

/-- **The perturbation is not a null-set artefact**: for `c ≠ 0`, `f + c P_N (2x - 1)` is not
almost everywhere equal to `f` on the unit interval, since `c P_N (2x - 1)` is a nonzero
polynomial in `x`. -/
theorem not_add_mul_legendre_two_mul_sub_one_ae_eq (f : ℝ → ℝ) (N : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ¬ (fun x => f x + c * (legendre N).eval (2 * x - 1)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f := by
  intro hae
  -- the difference is the polynomial `p = (c P_N) ∘ (2X - 1)`, which is nonzero since `p(1) = c`
  obtain ⟨p, hp⟩ : ∃ p : _root_.Polynomial ℝ,
      p = (_root_.Polynomial.C c * legendre N).comp (2 * _root_.Polynomial.X - 1) := ⟨_, rfl⟩
  have heval : ∀ x, p.eval x = c * (legendre N).eval (2 * x - 1) := fun x => by simp [hp]
  have h1 : p.eval 1 = c := by
    rw [heval, show (2 * 1 - 1 : ℝ) = 1 by norm_num, legendre_eval_one, mul_one]
  have hpne : p ≠ 0 := fun h0 => hc (by rw [← h1, h0, _root_.Polynomial.eval_zero])
  refine not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero zero_lt_one hpne ?_
  rw [funext heval]
  exact hae.mono fun x hx => by simp only [Pi.zero_apply] at hx ⊢; linarith

/-- **The truncated Mellin moment problem is not uniquely solvable, explicitly.** For every `N`,
every `f : ℝ → ℝ` and every `ε ≥ 0`, there is a `g` with the same Mellin moments
`mellinDis · (n + 1)`, `n < N`, such that `g - f` is continuous on the unit interval with
supremum exactly `ε` there: `|g - f| ≤ ε` on `[0, 1]`, with equality at `x = 1`. Because `g - f`
is continuous, this is also its essential supremum on `[0, 1]`, so the separation is not an
artefact of a single point; and when `0 < ε`, `g` is not almost everywhere equal to `f` on the
unit interval. The function `g` is `f + ε P_N (2x - 1)`
(`mellinDis_add_mul_legendre_two_mul_sub_one_of_lt`,
`abs_add_mul_legendre_two_mul_sub_one_sub_le`, `add_mul_legendre_two_mul_sub_one_one`,
`not_add_mul_legendre_two_mul_sub_one_ae_eq`). In particular, if `f ≥ ε` on `[0, 1]` then `g ≥ 0`
there, so positivity does not single out `f` either. -/
theorem exists_not_ae_eq_mellinDis_eq_and_abs_sub_le (N : ℕ) (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ g : ℝ → ℝ, (∀ n < N, mellinDis g ((n : ℂ) + 1) = mellinDis f ((n : ℂ) + 1)) ∧
      ContinuousOn (fun x => g x - f x) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| ≤ ε) ∧ |g 1 - f 1| = ε ∧
      (0 < ε → ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f) := by
  refine ⟨fun x => f x + ε * (legendre N).eval (2 * x - 1),
    fun n hn => mellinDis_add_mul_legendre_two_mul_sub_one_of_lt f hn ε, ?_,
    fun x hx => (abs_add_mul_legendre_two_mul_sub_one_sub_le f N ε hx).trans_eq (abs_of_nonneg hε),
    ?_,
    fun hεpos => not_add_mul_legendre_two_mul_sub_one_ae_eq f N hεpos.ne'⟩
  · simp only [add_sub_cancel_left]
    fun_prop
  · beta_reduce
    rw [add_mul_legendre_two_mul_sub_one_one, add_sub_cancel_left, abs_of_nonneg hε]

end Moments
end Lattice
end QFT
end EpsilonEridani
