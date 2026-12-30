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
`Θ(Q² * lam ^ r)`, the denominator has order `Θ(Q² * lam ^ min s.virtExp r)`.
`HasScaling.isTheta_bilinForm_self` gives the virtuality comparison when the
longitudinal and transverse powers differ. For tied powers,
`isTheta_bilinForm_self_of_tendsto` gives it when the normalized terms have
limits with nonzero sum.

For the light-cone power counting see J. C. Collins, *Foundations of Perturbative QCD*
(Cambridge University Press, 2011), §§5.5 and 5.8.
-/

public section

open Asymptotics Filter Topology LinearMap.BilinForm
open EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams
  (regularizedDenominator isTheta_regularizedDenominator_prod isTheta_regularizedDenominator_iff)

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {L : LightConeBasis B} {s : Scaling} {Q : ℝ} {k : ℝ → V} {ε : ℝ → ℝ}

/-- For a reflexive bilinear form (`B.IsRefl`) and `r ≤ s.virtExp`, the massless denominator
is `O(Q² * lam ^ r)` exactly when the regulator is. -/
theorem HasScalingLE.isBigO_regularizedDenominator_iff (h : HasScalingLE L s Q k)
    (hB : B.IsRefl) {r : ℝ} (hr : r ≤ s.virtExp) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =O[𝓝[>] 0]
        (fun lam ↦ Q ^ 2 * lam ^ r) ↔
      ε =O[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r := by
  have hpair := isTheta_regularizedDenominator_prod (𝓝[>] 0) (fun lam ↦ B (k lam) (k lam)) ε
  rw [hpair.isBigO_congr_left, isBigO_prod_left]
  exact and_iff_right ((h.isBigO_bilinForm_self hB).trans
    (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

/-- For a reflexive bilinear form (`B.IsRefl`) and `r ≤ s.virtExp`, a regulator that is
`Θ(Q² * lam ^ r)` makes the massless denominator `Θ(Q² * lam ^ r)`, even when the real terms
cancel. -/
theorem HasScalingLE.isTheta_regularizedDenominator_of_le (h : HasScalingLE L s Q k)
    (hB : B.IsRefl) {r : ℝ} (hr : r ≤ s.virtExp)
    (hε : ε =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ Q ^ 2 * lam ^ r := by
  have hpair := isTheta_regularizedDenominator_prod (𝓝[>] 0) (fun lam ↦ B (k lam) (k lam)) ε
  exact ⟨(h.isBigO_regularizedDenominator_iff hB hr).mpr hε.isBigO,
    hε.symm.isBigO.trans (isBigO_snd_prod.trans hpair.symm.isBigO)⟩

/-- If the real input and regulator have orders `Θ(Q² * lam ^ a)` and `Θ(Q² * lam ^ r)`,
the denominator has order `Θ(Q² * lam ^ min a r)`. -/
theorem isTheta_regularizedDenominator_rpow {x : ℝ → ℝ} {a r : ℝ}
    (hx : x =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ a)
    (hε : ε =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r) :
    (fun lam ↦ regularizedDenominator (x lam) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ Q ^ 2 * lam ^ min a r := by
  rcases le_total r a with hr | hr
  · rw [min_eq_right hr]
    have hpair := isTheta_regularizedDenominator_prod (𝓝[>] 0) x ε
    have hx' := hx.isBigO.trans (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr)
    exact ⟨hpair.isBigO.trans (hx'.prod_left hε.isBigO),
      hε.symm.isBigO.trans (isBigO_snd_prod.trans hpair.symm.isBigO)⟩
  · rw [min_eq_left hr]
    exact (isTheta_regularizedDenominator_iff hx).mpr
      (hε.isBigO.trans (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

end EpsilonEridani.QFT.PerturbationTheory.Infrared
