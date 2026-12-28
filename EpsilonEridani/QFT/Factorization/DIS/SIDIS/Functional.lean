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
the same type.

## References

* G. Altarelli, R. K. Ellis, G. Martinelli and S.-Y. Pi, *Processes involving fragmentation
  functions beyond the leading order in QCD*, Nucl. Phys. B 160 (1979) 301.
-/

public section

noncomputable section

open Set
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
  simp [toFunctional_def, BivariateCoefficientFunctional.ofRegular_apply]

/-- The functional of the coefficient function `δ(1 - y) a (w)`. -/
@[simp]
theorem toFunctional_ofDeltaRegular (a : ℝ → ℝ) :
    (ofDeltaRegular a).toFunctional = prod (.deltaAtOne 1) (.ofRegular a) := by
  funext φ
  simp [toFunctional_def, BivariateCoefficientFunctional.ofRegular_apply]

/-- The functional of the coefficient function `b (y) δ(1 - w)`. -/
@[simp]
theorem toFunctional_ofRegularDelta (b : ℝ → ℝ) :
    (ofRegularDelta b).toFunctional = prod (.ofRegular b) (.deltaAtOne 1) := by
  funext φ
  simp [toFunctional_def, BivariateCoefficientFunctional.ofRegular_apply]

/-- The functional of the coefficient function `R (y, w)`. -/
@[simp]
theorem toFunctional_ofRegular (R : ℝ → ℝ → ℝ) :
    (ofRegular R).toFunctional = BivariateCoefficientFunctional.ofRegular R := by
  funext φ
  simp [toFunctional_def, BivariateCoefficientFunctional.ofRegular_apply]

/-- The functional of the zero coefficient function. -/
@[simp]
theorem toFunctional_zero : (0 : CoefficientFunction).toFunctional = 0 := by
  funext φ
  simp [toFunctional_def, BivariateCoefficientFunctional.ofRegular_apply]

/-- **The double convolution as a functional.** On `(0,1]²`, the double convolution of a
semi-inclusive coefficient function with a density and a fragmentation function is the
convolution with its coefficient functional. -/
theorem doubleConvolve_toFunctional (C : CoefficientFunction) (f D : ℝ → ℝ) {x z : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    doubleConvolve C.toFunctional f D x z = C.doubleConv f D x z := by
  have hδ := CoefficientFunctional.deltaAtOne_apply_smul 1
  rw [toFunctional_def, doubleConvolve_add, doubleConvolve_add, doubleConvolve_add,
    doubleConvolve_prod_deltaAtOne _ _ _ _ hx.2 hz.2,
    doubleConvolve_prod hδ (CoefficientFunctional.ofRegular_apply_smul _),
    doubleConvolve_prod (CoefficientFunctional.ofRegular_apply_smul _) hδ,
    doubleConvolve_ofRegular_eq_doubleMellinConv _ _ _ hx.1 hz.1,
    CoefficientFunctional.convolve_deltaAtOne _ _ hx.2,
    CoefficientFunctional.convolve_deltaAtOne _ _ hz.2,
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hx.1,
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hz.1,
    doubleConv_apply_of_mem _ _ _ hx hz]
  ring

end CoefficientFunction
end SIDIS
end DIS
end Factorization
end QFT
end EpsilonEridani
