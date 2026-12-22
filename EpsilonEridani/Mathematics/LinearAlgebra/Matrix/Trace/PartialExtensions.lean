/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Partial traces of finite sums

This file extends `TauCeti.LinearAlgebra.Matrix.Trace.Partial`: the partial trace
`Matrix.partialTraceRight` over the second factor commutes with finite sums
(`Matrix.partialTraceRight_sum`), as it does with `0` and `+`.
-/

public section

namespace Matrix

variable {ι R m n : Type*} [Fintype n] [AddCommMonoid R]

/-- The partial trace over the second factor commutes with finite sums. -/
@[simp]
theorem partialTraceRight_sum (s : Finset ι) (f : ι → Matrix (m × n) (m × n) R) :
    partialTraceRight (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceRight (f i) :=
  map_sum
    ({ toFun := partialTraceRight
       map_zero' := partialTraceRight_zero
       map_add' := partialTraceRight_add } : Matrix (m × n) (m × n) R →+ Matrix m m R) f s

end Matrix
