/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth imaginary displacements

A smoothly varying imaginary displacement of real coordinates defines a smooth map into
complex coordinate space. This applies to homotopies whose displacement time varies with
the input as well as to a displacement at fixed time.
-/

public section

namespace EpsilonEridani

/-- An imaginary displacement of real coordinates is as smooth as the original
coordinates, displacement direction and scalar time. -/
theorem contDiffAt_imaginary_displacement {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
    {p w : X → ι → ℝ} {y : X}
    (τ : X → ℝ) (hp : ContDiffAt ℝ k p y) (hw : ContDiffAt ℝ k w y) (hτ : ContDiffAt ℝ k τ y) :
    ContDiffAt ℝ k (fun z i ↦ (p z i : ℂ) + (τ z : ℂ) * (Complex.I * (w z i : ℂ))) y := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hcast : ContDiff ℝ k (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hcast.contDiffAt.comp y (contDiffAt_pi.mp hp i)).add ((hcast.contDiffAt.comp y hτ).mul
    (contDiffAt_const.mul (hcast.contDiffAt.comp y (contDiffAt_pi.mp hw i))))

end EpsilonEridani
