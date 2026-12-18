/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Endomorphisms that are multiples of commutators are traceless

This file extends `Mathlib.LinearAlgebra.Trace`. The trace of a commutator vanishes
(`LinearMap.trace_lie`), so an endomorphism `c` with `⁅a, b⁆ = r • c` for a nonzero scalar `r`
over a ring without zero divisors is traceless. The same holds for `c ⊗ d` on a tensor product
`M ⊗ N`, for an arbitrary endomorphism `d` of `N`, since `r • (c ⊗ d) = ⁅a ⊗ 1, b ⊗ d⁆` is again a
commutator. Neither statement needs a finiteness hypothesis on `M` or `N`; for modules that are
not finite free `LinearMap.trace` is zero by convention.

## Main results

* `LinearMap.trace_eq_zero_of_lie_eq_smul`: if `⁅a, b⁆ = r • c` with `r ≠ 0`, then `tr c = 0`.
* `LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul`: if `⁅a, b⁆ = r • c` with `r ≠ 0`, then
  `tr (c ⊗ d) = 0` on `M ⊗ N` for every endomorphism `d` of `N`.
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [NoZeroDivisors R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An endomorphism that is a nonzero multiple of a commutator is traceless: if
`⁅a, b⁆ = r • c` with `r ≠ 0` over a ring without zero divisors, then `tr c = 0`. -/
theorem trace_eq_zero_of_lie_eq_smul {a b c : Module.End R M} {r : R} (hr : r ≠ 0)
    (h : ⁅a, b⁆ = r • c) : trace R M c = 0 := by
  have h' := trace_lie a b
  rw [h, map_smul, smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left hr

/-- If `⁅a, b⁆ = r • c` with `r ≠ 0` over a ring without zero divisors, then `c ⊗ d` is
traceless on `M ⊗ N` for every endomorphism `d` of `N`: `r • (c ⊗ d) = ⁅a ⊗ 1, b ⊗ d⁆` is a
commutator. No finiteness hypothesis on `M` or `N` is needed. -/
theorem trace_tensorProduct_eq_zero_of_lie_eq_smul {a b c : Module.End R M} {d : Module.End R N}
    {r : R} (hr : r ≠ 0) (h : ⁅a, b⁆ = r • c) :
    trace R (M ⊗[R] N) (TensorProduct.map c d) = 0 := by
  have hlie : r • TensorProduct.map c d = ⁅a.rTensor N, TensorProduct.map b d⁆ := by
    rw [← TensorProduct.map_smul_left, ← h]
    refine TensorProduct.ext' fun x y => ?_
    simp [Ring.lie_def, rTensor_tmul, TensorProduct.sub_tmul]
  exact trace_eq_zero_of_lie_eq_smul hr hlie.symm

end LinearMap
