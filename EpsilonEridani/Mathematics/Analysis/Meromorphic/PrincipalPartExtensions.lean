/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Meromorphic.Germ
public import TauCeti.Analysis.Meromorphic.PrincipalPart

/-!
# The principal part of a function at a point where it is meromorphic

Tau Ceti's `TauCeti.meromorphicGerms.principalPart` is the principal part of a meromorphic germ at
`a`, a polynomial in `(z - a)⁻¹` without constant term. This file states its relation to functions,
through the germ `EpsilonEridani.meromorphicGermOf f a` of a function `f`.

## Main statements

* `EpsilonEridani.meromorphicGermOf_eval_inv_sub`: the germ of a polynomial in `(z - a)⁻¹` is Tau
  Ceti's `TauCeti.meromorphicGerms.evalInvSub`; `EpsilonEridani.meromorphicGermOf_eval_inv` is the
  case `a = 0`.
* `MeromorphicAt.exists_analyticAt_sub_eval_principalPart_inv_sub`: a function meromorphic at `a`
  minus its principal part agrees near `a`, off `a`, with a function analytic at `a`.
-/

public section

open EpsilonEridani Filter Polynomial TauCeti Topology
open TauCeti.meromorphicGerms (principalPart)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {a : 𝕜}

/-- The germ at `a` of a polynomial in `(z - a)⁻¹`, such as the principal part of a function, is the
germ `TauCeti.meromorphicGerms.evalInvSub` of the polynomial. -/
@[simp]
theorem EpsilonEridani.meromorphicGermOf_eval_inv_sub (P : 𝕜[X]) :
    meromorphicGermOf (fun z ↦ P.eval (z - a)⁻¹) a = meromorphicGerms.evalInvSub a P :=
  (meromorphicGermOf_eq_iff (meromorphicAt_eval_inv_sub P a)).2 (coe_evalInvSub P)

/-- The germ at `0` of a polynomial in `z⁻¹`: the case `a = 0` of `meromorphicGermOf_eval_inv_sub`,
in the form to which `simp` reduces `z - 0`. -/
@[simp]
theorem EpsilonEridani.meromorphicGermOf_eval_inv (P : 𝕜[X]) :
    meromorphicGermOf (fun z ↦ P.eval z⁻¹) 0 = meromorphicGerms.evalInvSub 0 P := by
  simpa only [sub_zero] using meromorphicGermOf_eval_inv_sub (a := 0) P

/-- **Subtraction of the principal part.** If `f` is meromorphic at `a`, then `f` minus its
principal part, a polynomial in `(z - a)⁻¹`, agrees on a punctured neighbourhood of `a` with a
function analytic at `a`. This is Tau Ceti's
`TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart` for a function instead
of a germ: `f` and its principal part have the same principal part. -/
theorem MeromorphicAt.exists_analyticAt_sub_eval_principalPart_inv_sub (hf : MeromorphicAt f a) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      (fun z ↦ f z - (principalPart (meromorphicGermOf f a)).eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] g := by
  have hP := meromorphicAt_eval_inv_sub (principalPart (meromorphicGermOf f a)) a
  refine (meromorphicGerms.principalPart_mk_eq_principalPart_mk_iff hf hP).1 ?_
  rw [← meromorphicGermOf_eq_mk hf, ← meromorphicGermOf_eq_mk hP, meromorphicGermOf_eval_inv_sub,
    meromorphicGerms.principalPart_evalInvSub_of_coeff_zero
      (meromorphicGerms.coeff_zero_principalPart _)]
