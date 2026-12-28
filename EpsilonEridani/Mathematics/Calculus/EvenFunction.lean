/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Derivatives of even functions

The derivative of an even function is odd (`Function.Even.odd_deriv`). In particular it
vanishes at the origin, by Mathlib's `Function.Odd.map_zero`. This is used in the construction of
the spherical Bessel functions
(`EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Basic`): the iterates of
`f ↦ -dslope (deriv f) 0` applied to `Real.sinc` are even, so their derivatives vanish at the
origin, which is what identifies that operator with the Rayleigh operator `-(1 / x) d/dx` away from
the origin.

For a function that is even only near the origin, all derivatives of odd order vanish there
(`EpsilonEridani.iteratedDeriv_eq_zero_of_eventually_even_of_odd`).
-/

@[expose] public section

open Topology

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of an even function is odd. -/
theorem Function.Even.odd_deriv {f : 𝕜 → F} (hf : Function.Even f) : Function.Odd (deriv f) := by
  intro x
  have h : (fun y => f (-y)) = f := funext hf
  rw [← h, deriv_comp_neg, neg_neg, h]

namespace EpsilonEridani

/-- The derivatives of odd order at the origin of a function that is even near the origin vanish. No
differentiability is needed. -/
theorem iteratedDeriv_eq_zero_of_eventually_even_of_odd [CharZero 𝕜] {f : 𝕜 → F}
    (hf : ∀ᶠ x in 𝓝 0, f (-x) = f x) {n : ℕ} (hn : Odd n) : iteratedDeriv n f 0 = 0 := by
  have hd := Filter.EventuallyEq.iteratedDeriv_eq n hf
  rw [iteratedDeriv_comp_neg, neg_zero, hn.neg_one_pow, neg_one_smul, neg_eq_iff_add_eq_zero,
    ← two_smul 𝕜] at hd
  exact (smul_eq_zero.mp hd).resolve_left two_ne_zero

end EpsilonEridani
