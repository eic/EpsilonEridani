/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Meromorphic.PrincipalPart

/-!
# The germ of a function at a point where it is meromorphic

Tau Ceti's `TauCeti.meromorphicGerms.mk f hf` is the germ at `a` of a function `f`, given a proof
`hf` that `f` is meromorphic at `a`. For a family of functions `F p`, meromorphic at `a` for the
parameters `p` in a set `U`, this does not define a function of `p`. `meromorphicGermOf f a` is the
same germ when `f` is meromorphic at `a`, and `0` otherwise, so that `p ↦ meromorphicGermOf (F p) a`
is a family of germs defined for all `p`.

## Main definitions

* `EpsilonEridani.meromorphicGermOf`: the germ of `f` at `a` if `f` is meromorphic at `a`, and `0`
  otherwise.

## Main statements

* `EpsilonEridani.coe_meromorphicGermOf`: if `f` is meromorphic at `a`, then `f` represents
  `meromorphicGermOf f a`.
* `EpsilonEridani.meromorphicGermOf_eq_iff`: if `f` is meromorphic at `a`, then
  `meromorphicGermOf f a` is the only germ that `f` represents.
* `MeromorphicAt.exists_analyticAt_sub_eval_principalPart_inv_sub`: a function meromorphic at `a`
  minus its principal part agrees near `a`, off `a`, with a function analytic at `a`.
-/

public section

open Filter Polynomial TauCeti Topology
open TauCeti.meromorphicGerms (principalPart)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {a : 𝕜}

namespace EpsilonEridani

open Classical in
/-- The germ of `f` at `a` if `f` is meromorphic at `a`, and `0` otherwise. -/
noncomputable def meromorphicGermOf (f : 𝕜 → 𝕜) (a : 𝕜) : meromorphicGerms 𝕜 a :=
  if hf : MeromorphicAt f a then meromorphicGerms.mk f hf else 0

/-- For `f` meromorphic at `a`, `meromorphicGermOf f a` is Tau Ceti's germ of `f`. -/
theorem meromorphicGermOf_eq_mk (hf : MeromorphicAt f a) :
    meromorphicGermOf f a = meromorphicGerms.mk f hf :=
  dite_eq_left hf

/-- If `f` is not meromorphic at `a`, then `meromorphicGermOf f a` is `0`. -/
@[simp]
theorem meromorphicGermOf_of_not_meromorphicAt (hf : ¬MeromorphicAt f a) :
    meromorphicGermOf f a = 0 :=
  dite_eq_right hf

/-- A function meromorphic at `a` represents its germ. -/
@[simp]
theorem coe_meromorphicGermOf (hf : MeromorphicAt f a) :
    (meromorphicGermOf f a : Germ (𝓝[≠] a) 𝕜) = f := by
  rw [meromorphicGermOf_eq_mk hf, meromorphicGerms.coe_mk]

/-- For `f` meromorphic at `a`, a germ is `meromorphicGermOf f a` if and only if `f` represents
it. -/
theorem meromorphicGermOf_eq_iff (hf : MeromorphicAt f a) {φ : meromorphicGerms 𝕜 a} :
    meromorphicGermOf f a = φ ↔ (φ : Germ (𝓝[≠] a) 𝕜) = f := by
  rw [← SetLike.coe_eq_coe, coe_meromorphicGermOf hf, eq_comm]

end EpsilonEridani

open EpsilonEridani

/-- **Subtraction of the principal part.** If `f` is meromorphic at `a`, then `f` minus its
principal part, a polynomial in `(z - a)⁻¹`, agrees on a punctured neighbourhood of `a` with a
function analytic at `a`. This is Tau Ceti's
`TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart` for a function instead
of a germ. -/
theorem MeromorphicAt.exists_analyticAt_sub_eval_principalPart_inv_sub (hf : MeromorphicAt f a) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      (fun z ↦ f z - (principalPart (meromorphicGermOf f a)).eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] g := by
  obtain ⟨g, hg, hfg⟩ :=
    meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart (meromorphicGermOf f a)
  rw [AddSubgroupClass.coe_sub, coe_meromorphicGermOf hf, coe_evalInvSub, ← Germ.coe_sub,
    Germ.coe_eq] at hfg
  exact ⟨g, hg, hfg⟩
