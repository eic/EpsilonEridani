/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Affine map extensions

Extensions to `Mathlib.LinearAlgebra.AffineSpace.AffineMap`: an affine map out of a product
`k × E` of the scalars with a module splits into its value at `0`, the scalar first coordinate
times its slope along `(1, 0)`, and its linear part on the second factor
(`AffineMap.apply_prodMk_eq_apply_zero_add_smul_add`). It reads an affine function of a spin
vector `(S_L, S_T)` as its unpolarized value plus its longitudinal and transverse parts, as in
`EpsilonEridani.Particles.Parton.TMD.spinHalf_vector_covariant_iff`.
-/

public section

namespace AffineMap

variable {k E Y : Type*} [Ring k] [AddCommGroup E] [Module k E] [AddCommGroup Y] [Module k Y]

/-- An affine map on `k × E` is its value at `0`, plus `a` times its slope along `(1, 0)`, plus
its linear part on the second factor. -/
theorem apply_prodMk_eq_apply_zero_add_smul_add (f : k × E →ᵃ[k] Y) (a : k) (b : E) :
    f (a, b) = f 0 + a • f.linear (1, 0) + f.linear (0, b) := by
  have hab : ((a, b) : k × E) = a • (1, 0) + (0, b) := by simp
  rw [congrFun f.decomp, hab, Pi.add_apply, map_add, map_smul]
  abel

end AffineMap

namespace Module.Dual

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The endpoint reached by moving from `x` along `n` to cutoff coordinate `Λ`
of the linear form `f`, provided `f n ≠ 0`. If `f n = 0`, the endpoint is `x`. -/
def cutoffEndpoint (f : Module.Dual k V) (n : V) (Λ : k) (x : V) : V :=
  x + ((Λ - f x) / f n) • n

theorem cutoffEndpoint_def (f : Module.Dual k V) (n : V) (Λ : k) (x : V) :
    cutoffEndpoint f n Λ x = x + ((Λ - f x) / f n) • n := (rfl)

/-- If the direction lies in the cutoff plane, the endpoint stays at the original point. -/
@[simp]
theorem cutoffEndpoint_of_apply_eq_zero (f : Module.Dual k V) (n : V) (Λ : k) (x : V)
    (hn : f n = 0) : f.cutoffEndpoint n Λ x = x := by
  simp [cutoffEndpoint_def, hn]

/-- A point already on the cutoff plane stays fixed. -/
@[simp]
theorem cutoffEndpoint_apply (f : Module.Dual k V) (n x : V) :
    f.cutoffEndpoint n (f x) x = x := by
  simp [cutoffEndpoint_def]

/-- The far endpoint along a direction transverse to the level set has coordinate `Λ`. -/
@[simp]
theorem apply_cutoffEndpoint {f : Module.Dual k V} {n : V} (hn : f n ≠ 0) (Λ : k) (x : V) :
    f (cutoffEndpoint f n Λ x) = Λ := by
  simp [cutoffEndpoint_def, div_mul_cancel₀ _ hn]

/-- The far endpoint is the unique point on the line through `x` along `n` with coordinate `Λ`. -/
theorem eq_cutoffEndpoint_iff {f : Module.Dual k V} {n : V} (hn : f n ≠ 0) (Λ : k) (x y : V) :
    y = cutoffEndpoint f n Λ x ↔ f y = Λ ∧ y - x ∈ k ∙ n := by
  constructor
  · rintro rfl
    exact ⟨apply_cutoffEndpoint hn _ _, Submodule.mem_span_singleton.mpr
      ⟨(Λ - f x) / f n, by simp [cutoffEndpoint_def]⟩⟩
  · rintro ⟨hy, h⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have ht' : t * f n = Λ - f x := by
      simpa [hy] using congrArg f ht
    rw [cutoffEndpoint_def, ← (eq_div_iff hn).mpr ht', ht, add_sub_cancel]

end Module.Dual
