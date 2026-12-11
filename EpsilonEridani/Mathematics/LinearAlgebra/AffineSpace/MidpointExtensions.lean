/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Midpoint extensions

Extensions to `Mathlib.LinearAlgebra.AffineSpace.Midpoint`: in a field in which `2` is invertible,
the midpoint of two scalars is their average, `midpoint R a b = (a + b) / 2`
(`midpoint_eq_add_div_two`). Combined with `pi_midpoint_apply`, it evaluates the midpoint of two
real-valued functions pointwise, as for the isoscalar average of the free proton and neutron
densities (`EpsilonEridani.Particles.Parton.PDF.isoscalarAverage_eq_div`).
-/

public section

/-- In a field in which `2` is invertible, the midpoint of two scalars is their average. -/
theorem midpoint_eq_add_div_two {R : Type*} [Field R] [Invertible (2 : R)] (a b : R) :
    midpoint R a b = (a + b) / 2 := by
  rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, div_eq_inv_mul]
