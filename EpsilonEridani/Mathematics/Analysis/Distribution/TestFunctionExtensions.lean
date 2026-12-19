/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EpsilonEridani.Mathematics.HalfLine

/-!
# Pairing test functions with locally integrable functions on an interval

A function locally integrable on a half-open interval `(a, b]` need not be integrable near `a`,
but a test function supported in `(a, ∞)` vanishes near `a`. This file extends the bundled test
functions `𝓓^{n}((a, ∞), ℝ)` of `Mathlib.Analysis.Distribution.TestFunction` with the fact that
the product is then integrable on `[a, b]`, which is what lets such a function be paired with
test functions by an interval integral.

## Main results

- `MeasureTheory.LocallyIntegrableOn.intervalIntegrable_testFunction_smul`: a function locally
  integrable on `(a, b]` is integrable on `[a, b]` against every test function on `(a, ∞)`, even
  though it may fail to be integrable near `a`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}

/-- A function locally integrable on `(a, b]` is integrable on `[a, b]` against every test function
on `(a, ∞)`: the test function vanishes near `a`, where the function may fail to be integrable. -/
theorem LocallyIntegrableOn.intervalIntegrable_testFunction_smul [NormedSpace ℝ E] {a b : ℝ}
    {n : ℕ∞} (hg : LocallyIntegrableOn g (Ioc a b))
    (ψ : 𝓓^{n}((⟨Ioi a, isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    IntervalIntegrable (fun z => ψ z • g z) volume a b := by
  rw [intervalIntegrable_iff]
  refine (ψ.integrable_smul hg.indicator_Ioc_Ioi).integrableOn.congr_fun (fun z hz => ?_)
    measurableSet_uIoc
  by_cases hab : z ∈ Ioc a b
  · simp [indicator_of_mem hab]
  -- Off `(a, b]`, the point `z` of `Ι a b` lies at or below `a`, outside the support of `ψ`.
  have hza : z ∉ Ioi a := fun h => by
    rcases mem_uIoc.1 hz with hz | hz
    · exact hab (mem_Ioc.2 hz)
    · exact (mem_Ioi.1 h).not_ge hz.2
  simp [indicator_of_notMem hab, ψ.zero_on_compl hza]

end MeasureTheory
