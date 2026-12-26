/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Fixed vectors of a conjugate-linear map

If a conjugate-linear map `f` of a complex vector space fixes a non-zero vector and a complex
multiple of it, the factor is real (`LinearMap.exists_eq_ofReal_smul_of_apply_eq`). With `f` the
action of an antiunitary symmetry, such as time reversal, this makes the coefficients of an
invariant amplitude real.
-/

public section

namespace LinearMap

/-- A complex multiple of a non-zero vector `z` is a real multiple when a conjugate-linear map fixes
both vectors. -/
theorem exists_eq_ofReal_smul_of_apply_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ⋆[ℂ] V) {y z : V} (hz0 : z ≠ 0) (hz : f z = z) (hy : f y = y)
    (h : ∃ c : ℂ, y = c • z) : ∃ r : ℝ, y = (r : ℂ) • z := by
  obtain ⟨c, rfl⟩ := h
  rw [map_smulₛₗ, hz] at hy
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp (smul_left_injective ℂ hz0 hy)
  exact ⟨r, rfl⟩

end LinearMap
