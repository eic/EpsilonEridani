/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Measurability of a polynomial in some of its variables

If only some of the variables of a multivariate polynomial are free and the others have fixed
values, then evaluation is measurable in the free variables. The point of evaluation is written
with `Function.extend`, as for a polynomial in variables indexed by a type of which only a subset
carries coordinates.
-/

public section

namespace MvPolynomial

/-- Evaluating a multivariate polynomial at the extension of `x` along `f` by fixed values `e` is
measurable in `x`. -/
@[fun_prop]
theorem measurable_eval_extend {R ι κ : Type*} [CommSemiring R] [MeasurableSpace R]
    [MeasurableAdd₂ R] [MeasurableMul₂ R] (P : MvPolynomial κ R) (f : ι → κ) (e : κ → R) :
    Measurable fun x : ι → R => eval (Function.extend f x e) P :=
  (measurable_eval P).comp (TauCeti.MeasureTheory.measurable_extend f e)

end MvPolynomial
