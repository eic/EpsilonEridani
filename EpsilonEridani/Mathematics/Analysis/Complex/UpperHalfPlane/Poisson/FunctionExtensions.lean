/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function

/-!
# Poisson integrals over a set

TauCeti's Poisson integral runs over the whole real line, for a function integrable for the
Poisson measure. Integrals arising in applications often run over a set `s` only, with an
integrand that is integrable on `s` but has no meaning outside it. Extending by zero off `s`
shows that such an integral converges:

* `TauCeti.integrableOn_upperHalfPlanePoissonKernel_smul`: for `f` integrable on a measurable set
  `s`, the Poisson integrand `P(z, x) f(x)` is integrable on `s`, for every pole `z`.

Fatou's theorem for these set integrals is in
`EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.BasicExtensions`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **The Poisson integral over a set converges**: for `f` integrable on a measurable set `s`,
`x ↦ P(z, x) f(x)` is integrable on `s` for every pole `z`. -/
theorem integrableOn_upperHalfPlanePoissonKernel_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s)
    (z : ℂ) : IntegrableOn (fun x => upperHalfPlanePoissonKernel z x • f x) s :=
  (integrable_upperHalfPlanePoissonKernel_smul
    (integrable_upperHalfPlanePoissonMeasure_of_integrable (hf.integrable_indicator hs))
    z).integrableOn.congr_fun (fun x hx => by simp only [indicator_of_mem hx]) hs

end TauCeti
