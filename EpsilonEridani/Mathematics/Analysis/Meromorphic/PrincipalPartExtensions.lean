/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Meromorphic.Germ
public import TauCeti.Analysis.Meromorphic.PrincipalPart

/-!
# The germ of a polynomial in `(z - a)⁻¹`

Tau Ceti's `TauCeti.meromorphicGerms.evalInvSub a P` is the meromorphic germ at `a` represented
by the function `z ↦ P.eval (z - a)⁻¹`. This file identifies it with the germ
`EpsilonEridani.meromorphicGermOf f a` of a function: the germ at `a` of a polynomial in
`(z - a)⁻¹` is `evalInvSub a P`. This applies in particular to the principal part
`TauCeti.meromorphicGerms.principalPart φ` of a meromorphic germ `φ`.

For the analytic remainder of a function minus its principal part, use Tau Ceti's
`TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart` on the germ
`EpsilonEridani.meromorphicGermOf f a`.

## Main statements

* `EpsilonEridani.meromorphicGermOf_eval_inv_sub`: the germ of a polynomial in `(z - a)⁻¹` is Tau
  Ceti's `TauCeti.meromorphicGerms.evalInvSub`; `EpsilonEridani.meromorphicGermOf_eval_inv` is the
  case `a = 0`.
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
