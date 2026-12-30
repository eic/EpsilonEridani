/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams.BasicExtensions
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions

/-!
# Scaling of a massless denominator with an explicit regulator

The exponent of `k² + i ε` is the denominator contribution of a massless line
to the power counting of a momentum region. For a momentum family satisfying
`HasScalingLE` in a light-cone basis for a reflexive bilinear form (`B.IsRefl`),
the virtuality `k²` is `O(Q² * lam ^ s.virtExp)`. For `r ≤ s.virtExp`, the
denominator is `O(Q² * lam ^ r)` exactly when the regulator is. A regulator of
order `Θ(Q² * lam ^ r)` supplies the lower bound even when the real terms cancel.
In particular, for `Q ≠ 0` and `0 ≤ s.virtExp`, a fixed nonzero regulator gives
denominator order `Θ(lam ^ 0)`.

When the virtuality is `Θ(Q² * lam ^ s.virtExp)`, the denominator retains that
order exactly when `ε = O(Q² * lam ^ s.virtExp)`. If the regulator has order
`Θ(Q² * lam ^ r)`, `FeynmanDiagrams.isTheta_regularizedDenominator_rpow` gives
order `Θ(Q² * lam ^ min s.virtExp r)`. Interpreting any of these `Θ` comparisons
as exact powers of `lam` requires `Q ≠ 0`.
`HasScaling.isTheta_bilinForm_self` gives the virtuality comparison when
`HasScaling` and `B.IsRefl` hold and the longitudinal and transverse powers
differ. For tied powers,
`EpsilonEridani.LinearMap.BilinForm.LightConeBasis.isTheta_bilinForm_self_of_tendsto`
in `LightConeBasis/Asymptotics.lean` gives it under `B.IsRefl` when the two terms divided by
`Q² * lam ^ s.virtExp` have limits with nonzero sum.

For the light-cone power counting see J. C. Collins, *Foundations of Perturbative QCD*
(Cambridge University Press, 2011), §§5.5 and 5.8.
-/

public section

open Asymptotics Filter Topology LinearMap.BilinForm
open EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams
  (regularizedDenominator isTheta_regularizedDenominator_prod
    isTheta_regularizedDenominator_iff_of_isTheta_im)

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {L : LightConeBasis B} {s : Scaling} {Q : ℝ} {k : ℝ → V} {ε : ℝ → ℝ}

/-- If the momentum family satisfies `HasScalingLE L s Q k`, the form is reflexive (`B.IsRefl`),
and `r ≤ s.virtExp`, the massless denominator is `O(Q² * lam ^ r)` exactly when the regulator is. -/
theorem HasScalingLE.isBigO_regularizedDenominator_iff (h : HasScalingLE L s Q k)
    (hB : B.IsRefl) {r : ℝ} (hr : r ≤ s.virtExp) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =O[𝓝[>] 0]
        (fun lam ↦ Q ^ 2 * lam ^ r) ↔
      ε =O[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r := by
  have hpair := isTheta_regularizedDenominator_prod (𝓝[>] 0) (fun lam ↦ B (k lam) (k lam)) ε
  rw [hpair.isBigO_congr_left, isBigO_prod_left]
  exact and_iff_right ((h.isBigO_bilinForm_self hB).trans
    (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

/-- If the momentum family satisfies `HasScalingLE L s Q k`, the form is reflexive (`B.IsRefl`),
and `r ≤ s.virtExp`, a regulator of order `Θ(Q² * lam ^ r)` makes the massless denominator
`Θ(Q² * lam ^ r)`, even when the real terms cancel. -/
theorem HasScalingLE.isTheta_regularizedDenominator_of_le (h : HasScalingLE L s Q k)
    (hB : B.IsRefl) {r : ℝ} (hr : r ≤ s.virtExp)
    (hε : ε =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ Q ^ 2 * lam ^ r :=
  (isTheta_regularizedDenominator_iff_of_isTheta_im hε).mpr
    ((h.isBigO_bilinForm_self hB).trans
      (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

end EpsilonEridani.QFT.PerturbationTheory.Infrared
