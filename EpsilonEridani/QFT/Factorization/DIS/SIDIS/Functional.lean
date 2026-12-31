/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.BivariateFunctional
public import EpsilonEridani.QFT.Factorization.DIS.SIDIS.Coefficient

/-!
# Semi-inclusive coefficient functions as functionals

`SIDIS.CoefficientFunction` records a semi-inclusive coefficient function by its components
`c δ(1 - y) δ(1 - w) + δ(1 - y) a (w) + b (y) δ(1 - w) + R (y, w)`. This file gives the coefficient
functional of two momentum fractions it stands for, `SIDIS.CoefficientFunction.toFunctional`, and
proves that the double convolution `SIDIS.CoefficientFunction.doubleConv` is the convolution
`BivariateCoefficientFunctional.doubleConvolve` with that functional
(`SIDIS.CoefficientFunction.doubleConvolve_toFunctional`). Coefficient functions with plus
distributions, which `SIDIS.CoefficientFunction` leaves out, are further coefficient functionals of
the same type. Transposition of coefficient functions corresponds to transposition of functionals
(`SIDIS.CoefficientFunction.toFunctional_transpose_apply`).

## References

* G. Altarelli, R. K. Ellis, G. Martinelli and S.-Y. Pi, *Processes involving fragmentation
  functions beyond the leading order in QCD*, Nucl. Phys. B 160 (1979) 301.
-/

public section

noncomputable section

open MeasureTheory Set
open EpsilonEridani.QFT.Factorization.Convolution

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace DIS
namespace SIDIS
namespace CoefficientFunction

open BivariateCoefficientFunctional

/-- The coefficient functional
`c δ(1 - y) δ(1 - w) + δ(1 - y) a (w) + b (y) δ(1 - w) + R (y, w)` of a semi-inclusive coefficient
function. -/
def toFunctional (C : CoefficientFunction) : BivariateCoefficientFunctional :=
  prod (.deltaAtOne C.deltaDelta) (.deltaAtOne 1) +
    prod (.deltaAtOne 1) (.ofRegular C.deltaRegular) +
    prod (.ofRegular C.regularDelta) (.deltaAtOne 1) +
    BivariateCoefficientFunctional.ofRegular C.regular

/-- Defining equation of `toFunctional`. -/
theorem toFunctional_def (C : CoefficientFunction) :
    C.toFunctional =
      prod (.deltaAtOne C.deltaDelta) (.deltaAtOne 1) +
        prod (.deltaAtOne 1) (.ofRegular C.deltaRegular) +
        prod (.ofRegular C.regularDelta) (.deltaAtOne 1) +
        BivariateCoefficientFunctional.ofRegular C.regular :=
  (rfl)

/-- The functional of the coefficient function `c δ(1 - y) δ(1 - w)`. -/
@[simp]
theorem toFunctional_ofDeltaDelta (c : ℝ) :
    (ofDeltaDelta c).toFunctional = prod (.deltaAtOne c) (.deltaAtOne 1) := by
  funext φ
  simp [toFunctional_def]

/-- The functional of the coefficient function `δ(1 - y) a (w)`. -/
@[simp]
theorem toFunctional_ofDeltaRegular (a : ℝ → ℝ) :
    (ofDeltaRegular a).toFunctional = prod (.deltaAtOne 1) (.ofRegular a) := by
  funext φ
  simp [toFunctional_def]

/-- The functional of the coefficient function `b (y) δ(1 - w)`. -/
@[simp]
theorem toFunctional_ofRegularDelta (b : ℝ → ℝ) :
    (ofRegularDelta b).toFunctional = prod (.ofRegular b) (.deltaAtOne 1) := by
  funext φ
  simp [toFunctional_def]

/-- The functional of the coefficient function `R (y, w)`. -/
@[simp]
theorem toFunctional_ofRegular (R : ℝ → ℝ → ℝ) :
    (ofRegular R).toFunctional = BivariateCoefficientFunctional.ofRegular R := by
  funext φ
  simp [toFunctional_def]

/-- The functional of the zero coefficient function. -/
@[simp]
theorem toFunctional_zero : (0 : CoefficientFunction).toFunctional = 0 := by
  funext φ
  simp [toFunctional_def]

/-- **Transposition.** The functional of the transposed coefficient function is the transpose of
the functional, on a test function `φ` with `R (w, y) φ (y, w)` integrable on the unit square, for
`R` the regular part. Only the regular part needs a hypothesis. -/
theorem toFunctional_transpose_apply (C : CoefficientFunction) {φ : ℝ → ℝ → ℝ}
    (h : IntegrableOn (fun p : ℝ × ℝ => C.regular p.2 p.1 * φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    C.transpose.toFunctional φ = BivariateCoefficientFunctional.transpose C.toFunctional φ := by
  have hK := CoefficientFunctional.ofRegular_apply_smul
  have hδ : BivariateCoefficientFunctional.transpose
      (prod (.deltaAtOne C.deltaDelta) (.deltaAtOne 1)) φ =
        prod (.deltaAtOne C.deltaDelta) (.deltaAtOne 1) φ := by simp
  simp only [toFunctional_def, transpose_add, transpose_prod_deltaAtOne_left (hK _),
    transpose_prod_deltaAtOne_right (hK _), Pi.add_apply, hδ, transpose_ofRegular_apply h,
    transpose_deltaDelta, transpose_deltaRegular, transpose_regularDelta, transpose_regular]
  ring

/-- **The double convolution as a functional.** On `(0,1]²`, the double convolution of a
semi-inclusive coefficient function with a density and a fragmentation function is the
convolution with its coefficient functional. -/
theorem doubleConvolve_toFunctional (C : CoefficientFunction) (f D : ℝ → ℝ) {x z : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    doubleConvolve C.toFunctional f D x z = C.doubleConv f D x z := by
  rw [doubleConv_eq_add, toFunctional_def]
  simp [hx.1, hx.2, hz.1, hz.2, mul_assoc]

end CoefficientFunction
end SIDIS
end DIS
end Factorization
end QFT
end EpsilonEridani
