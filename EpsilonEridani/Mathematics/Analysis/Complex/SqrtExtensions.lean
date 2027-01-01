/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Extensions of the principal square root on `ℂ`

Off the negative real axis the principal square root commutes with complex conjugation, and on the
slit plane it is analytic.

## Main results

* `Complex.sqrt_conj`: `√(z*) = (√z)*` unless `z` is a negative real number.
* `Complex.analyticAt_sqrt`: the principal square root is analytic on the slit plane.
-/

public section

open ComplexConjugate

namespace Complex

/-- The principal square root commutes with complex conjugation off the negative real axis. -/
theorem sqrt_conj {z : ℂ} (hz : z.arg ≠ Real.pi) : sqrt (conj z) = conj (sqrt z) := by
  rw [sqrt, sqrt, conj_cpow _ _ hz, map_inv₀, map_ofNat]

/-- The principal square root is analytic on the slit plane. -/
theorem analyticAt_sqrt {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ sqrt z :=
  differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane z hz

end Complex
