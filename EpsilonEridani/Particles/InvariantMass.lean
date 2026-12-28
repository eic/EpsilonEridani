/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Epsilon Eridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Basic.Real.Basic

/-!
# Invariant mass of a final state

The invariant mass squared applies a bilinear form to the sum of a multiset of momenta.
This observable describes both the invariant mass of particle configurations and the
invariant-mass quantities used in jet-observable safety results.
-/

public section

namespace EpsilonEridani.Particles

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- The invariant mass squared of a final state with respect to a bilinear form `g` (the
Minkowski metric, say): `g P P` for the total momentum `P = s.sum`. -/
def invariantMassSq (g : LinearMap.BilinForm ℝ V) : Multiset V → ℝ :=
  fun s => g s.sum s.sum

theorem invariantMassSq_def (g : LinearMap.BilinForm ℝ V) (s : Multiset V) :
    invariantMassSq g s = g s.sum s.sum :=
  (rfl)

@[simp]
theorem invariantMassSq_zero (g : LinearMap.BilinForm ℝ V) : invariantMassSq g 0 = 0 := by
  simp [invariantMassSq_def]

/-- The invariant mass squared of the union of two final states is not additive: it picks up the
two cross terms `g P Q` and `g Q P` of their total momenta `P` and `Q`. -/
theorem invariantMassSq_add (g : LinearMap.BilinForm ℝ V) (s t : Multiset V) :
    invariantMassSq g (s + t) =
      invariantMassSq g s + g s.sum t.sum + g t.sum s.sum + invariantMassSq g t := by
  simp only [invariantMassSq_def, Multiset.sum_add, map_add, LinearMap.add_apply]
  ac_rfl

end EpsilonEridani.Particles
