/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Ring.Parity

/-!
# Negation in all slots of a multilinear map

An odd-arity multilinear map vanishes if it is invariant under simultaneous negation
and doubling is injective on the target.
-/

public section

namespace EpsilonEridani.MultilinearMap

/-- An odd-arity multilinear map invariant under simultaneous negation is zero
if doubling is injective in its target. -/
theorem eq_zero_of_forall_map_neg_eq {ι R N : Type*} {M : ι → Type*}
    [Fintype ι] [CommRing R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [AddCommGroup N] [Module R N] (T : (∀ i, M i) →ₘₗ[R] N)
    (hι : Odd (Fintype.card ι)) (hN : Function.Injective fun x : N => (2 : ℕ) • x)
    (h : ∀ v, T (fun i => -v i) = T v) : T = 0 := by
  ext v
  have hn := T.map_smul_univ (fun _ => (-1 : R)) v
  simp only [neg_smul, one_smul, Finset.prod_const, Finset.card_univ, RingHom.id_apply,
    hι.neg_one_pow, h] at hn
  have hdouble : (2 : ℕ) • T v = (2 : ℕ) • (0 : N) := by
    simpa only [two_nsmul, nsmul_zero, ← neg_eq_iff_add_eq_zero] using hn.symm
  simpa only [zero_apply] using hN hdouble

end EpsilonEridani.MultilinearMap
