/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Extensions for the Gamma and digamma functions

Mathlib's Gamma theory proves that the reciprocal `1/Γ` of the Gamma function is entire, that
the digamma function `ψ = Γ'/Γ` (`Complex.digamma`) is meromorphic, and that `Γ` itself is
complex-differentiable away from the non-positive integers (`Complex.differentiableAt_Gamma`),
but it does not provide `AnalyticAt` statements for `Γ` or `ψ`. Both functions have simple
poles exactly at the non-positive integers `0, -1, -2, …` and are analytic everywhere else.
This file supplies those analyticity statements, together with the discreteness of the
negative integers in `ℂ` that the pole structure rests on:

* `EpsilonEridani.analyticAt_Gamma`: `Γ` is analytic away from the non-positive integers;
* `EpsilonEridani.analyticAt_digamma`: `ψ` is analytic away from the non-positive integers;
* `EpsilonEridani.hasDerivAt_Gamma`: away from the non-positive integers the derivative of `Γ`
  is `Γ' = ψ Γ`;
* `EpsilonEridani.hasDerivAt_log_Gamma_comp`: the chain rule for `log Γ(f(x))` at real argument;
* `EpsilonEridani.eventually_forall_ne_neg_nat_succ`: near a negative integer `-(m + 1)`, every
  other point avoids all negative integers, the punctured neighbourhood on which `Γ` and `ψ`
  are analytic there;
* `EpsilonEridani.eventually_forall_ne_neg_natCast`: near any point other than `0, -1, -2, …`,
  every point avoids them, the neighbourhood on which identities for `ψ` such as its recurrence
  can be differentiated;
* `EpsilonEridani.add_one_ne_neg_natCast`: away from the negative integers, `s + 1` avoids the
  poles `0, -1, -2, …`, the shift through which continuations `s ↦ f(s + 1)` inherit regularity;
* `EpsilonEridani.zero_ne_neg_natCast_add_one`: `0` is not a negative integer, so continuations
  `s ↦ f(s + 1)` are regular at `0`.

The analyticity statements are the facts that the meromorphic continuation of the first
harmonic sum (`EpsilonEridani.Mathematics.HarmonicSum.Continuation`) inherits its regularity
and pole structure from.
-/

@[expose] public section

open Complex Filter Topology

namespace EpsilonEridani

/-- `Γ` is analytic away from its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem analyticAt_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : AnalyticAt ℂ Gamma s := by
  -- `Γ` is the reciprocal of the entire function `1/Γ`, which does not vanish at `s`.
  have h := (differentiable_one_div_Gamma.analyticAt s).inv (inv_ne_zero (Gamma_ne_zero hs))
  simpa only [Pi.inv_def, inv_inv] using h

/-- The digamma function `ψ = Γ'/Γ` is analytic away from its poles `0, -1, -2, …`. -/
@[fun_prop]
theorem analyticAt_digamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : AnalyticAt ℂ digamma s := by
  have hΓ := analyticAt_Gamma hs
  rw [digamma_def, logDeriv]
  exact hΓ.deriv.div hΓ (Gamma_ne_zero hs)

/-- Away from its poles `0, -1, -2, …`, the derivative of `Γ` is `Γ' = ψ Γ`. -/
theorem hasDerivAt_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    HasDerivAt Gamma (digamma s * Gamma s) s := by
  rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Gamma_ne_zero hs)]
  exact (differentiableAt_Gamma s hs).hasDerivAt

/-- The chain rule for `log Γ` on the real line: if `f` has derivative `f'` at `x` and `f x` is not
a pole `0, -1, -2, …`, then `log Γ(f)` has derivative `f' ψ(f x)` at `x`. -/
theorem hasDerivAt_log_Gamma_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : ∀ m : ℕ, f x ≠ -(m : ℝ)) :
    HasDerivAt (fun y ↦ Real.log (Real.Gamma (f y))) (f' * Real.digamma (f x)) x :=
  ((Real.hasDerivAt_log_Gamma hx).comp x hf).congr_deriv (mul_comm _ _)

/-- Near a negative integer `-(m + 1)`, every other point avoids the negative integers. -/
theorem eventually_forall_ne_neg_nat_succ (m : ℕ) :
    ∀ᶠ s in 𝓝[≠] (-(m + 1 : ℂ)), ∀ j : ℕ, s ≠ -(j + 1 : ℂ) := by
  -- the integers other than `-(m + 1)` form a closed subset of `ℂ`
  have hc := isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete {n : ℤ | n ≠ -(m + 1)})
  have hm : -(m + 1 : ℂ) ∈ (((↑) : ℤ → ℂ) '' {n : ℤ | n ≠ -(m + 1)})ᶜ := by
    rintro ⟨n, hn, hn'⟩
    exact hn (by exact_mod_cast hn')
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.isOpen_compl.mem_nhds hm)]
    with s hne hs j hj
  subst hj
  refine hs ⟨-(j + 1), fun h => hne ?_, by push_cast; rfl⟩
  simp [show j = m by omega]

/-- Near a point `s` other than `0, -1, -2, …`, every point avoids `0, -1, -2, …`: the
non-positive integers form a closed subset of `ℂ`. -/
theorem eventually_forall_ne_neg_natCast {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    ∀ᶠ z in 𝓝 s, ∀ m : ℕ, z ≠ -(m : ℂ) := by
  have hc := isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete {n : ℤ | n ≤ 0})
  have hm : s ∈ (((↑) : ℤ → ℂ) '' {n : ℤ | n ≤ 0})ᶜ := by
    rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
    exact hs k (by rw [Int.cast_neg, Int.cast_natCast])
  filter_upwards [hc.isOpen_compl.mem_nhds hm] with z hz m hzm
  exact hz ⟨-m, by simp, by push_cast; exact hzm.symm⟩

/-- Away from the negative integers, `s + 1` avoids the non-positive integers `0, -1, -2, …`, the
poles of `Γ` and `ψ`. -/
theorem add_one_ne_neg_natCast {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m + 1)) (m : ℕ) :
    s + 1 ≠ -(m : ℂ) := fun h => hs m (by rw [eq_sub_of_add_eq h]; ring)

/-- `0` is not a negative integer: `0 ≠ -(j + 1)` in `ℂ`. -/
theorem zero_ne_neg_natCast_add_one (j : ℕ) : (0 : ℂ) ≠ -(j + 1) :=
  (neg_ne_zero.2 (Nat.cast_add_one_ne_zero j)).symm

end EpsilonEridani
