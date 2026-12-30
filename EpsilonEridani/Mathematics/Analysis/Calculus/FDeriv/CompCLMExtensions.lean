/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Derivative of an operator-valued map linear over a larger field, applied to a map

Mathlib's `HasFDerivAt.clm_apply` differentiates `z ↦ A z (g z)` for an operator-valued map `A`
whose operators are linear over the field `𝕜` of differentiation. This file records the variant
for operators linear over a larger field `𝕜'` (for instance complex-linear operators depending on
a real variable), obtained by restricting the operators to `𝕜`-linear ones.

## Main statements

* `HasFDerivAt.clm_apply_restrictScalars`: the Leibniz rule `D (A g) = A (D g) + (D A) g`.
* `DifferentiableAt.clm_apply_restrictScalars`: `z ↦ A z (g z)` is differentiable wherever `A` and
  `g` are.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of an operator-valued map `A`, linear over a larger field `𝕜'`, applied to a
map `g`: `D (A g) = A (D g) + (D A) g`, the operators being restricted to `𝕜`-linear ones. -/
theorem HasFDerivAt.clm_apply_restrictScalars {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G]
    {A : E → F →L[𝕜'] G} {A' : E →L[𝕜] F →L[𝕜'] G} {g : E → F} {g' : E →L[𝕜] F} {y : E}
    (hA : HasFDerivAt A A' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun z ↦ A z (g z))
      (((A y).restrictScalars 𝕜).comp g' +
        ((ContinuousLinearMap.restrictScalarsL 𝕜' F G 𝕜 𝕜).comp A').flip (g y)) y :=
  ((ContinuousLinearMap.restrictScalarsL 𝕜' F G 𝕜 𝕜).hasFDerivAt.comp y hA).clm_apply hg

/-- An operator-valued map `A`, linear over a larger field `𝕜'`, applied to a map `g` is
differentiable over `𝕜` at every point at which `A` and `g` are. -/
@[fun_prop]
theorem DifferentiableAt.clm_apply_restrictScalars {𝕜' : Type*}
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G]
    [IsScalarTower 𝕜 𝕜' G] {A : E → F →L[𝕜'] G} {g : E → F} {y : E}
    (hA : DifferentiableAt 𝕜 A y) (hg : DifferentiableAt 𝕜 g y) :
    DifferentiableAt 𝕜 (fun z ↦ A z (g z)) y :=
  (hA.hasFDerivAt.clm_apply_restrictScalars hg.hasFDerivAt).differentiableAt
