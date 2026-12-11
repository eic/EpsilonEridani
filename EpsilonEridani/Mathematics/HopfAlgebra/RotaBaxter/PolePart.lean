/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HopfAlgebra.RotaBaxter.Basic
public import EpsilonEridani.Mathematics.RingTheory.LaurentSeries.PolePart

/-!
# The pole part of a Laurent series is a Rota–Baxter operator

The pole part `LaurentSeries.polePart R` of formal Laurent series, the subtraction of minimal
subtraction, is an idempotent linear map whose range (the series with no term of non-negative
degree) and kernel (the power series) are both closed under multiplication. By
`EpsilonEridani.isRotaBaxter_neg_one_iff_of_isIdempotentElem` it is therefore a Rota–Baxter
operator of weight `-1`. Together with `LaurentSeries.polePart_one` this gives the hypotheses on
the subtraction operator in the algebraic Birkhoff decomposition of a character of a connected
graded Hopf algebra with values in Laurent series.

## Main statements

* `LaurentSeries.isRotaBaxter_polePart`: the pole part is a Rota–Baxter operator of weight `-1`.

## References

* K. Ebrahimi-Fard, L. Guo and D. Kreimer, "Spitzer's identity and the algebraic Birkhoff
  decomposition in pQFT", *J. Phys. A* **37** (2004) 11037. The pole part as a Rota–Baxter
  operator of weight `-1`.
-/

public section

open LinearMap EpsilonEridani

namespace LaurentSeries

variable {R : Type*} [Ring R]

/-- The pole part of Laurent series is a Rota–Baxter operator of weight `-1`: an idempotent linear
map whose range, the series with no term of non-negative degree, and whose kernel, the power
series, are both closed under multiplication. -/
theorem isRotaBaxter_polePart : IsRotaBaxter (-1 : R) (polePart R) := by
  refine (isRotaBaxter_neg_one_iff_of_isIdempotentElem isIdempotentElem_polePart).mpr
    ⟨fun _ hx _ hy => mul_mem_range_polePart hx hy, fun _ hx _ hy => ?_⟩
  obtain ⟨F, rfl⟩ := polePart_eq_zero_iff.mp (mem_ker.mp hx)
  obtain ⟨G, rfl⟩ := polePart_eq_zero_iff.mp (mem_ker.mp hy)
  exact mem_ker.mpr (polePart_eq_zero_iff.mpr ⟨F * G, PowerSeries.coe_mul F G⟩)

end LaurentSeries
