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

For a momentum family satisfying `HasScalingLE` in a light-cone basis for a
reflexive bilinear form (`B.IsRefl`), the real part of `k² + i ε` is
`O(Q² * lam ^ s.virtExp)`. For `r ≤ s.virtExp`, the denominator is
`O(Q² * lam ^ r)` exactly when the regulator is. If the regulator is
`Θ(Q² * lam ^ r)`, it supplies the lower bound even when the real terms cancel.
If the virtuality is `Θ(Q² * lam ^ s.virtExp)` and the regulator is
`Θ(Q² * lam ^ r)`, the denominator is `Θ(Q² * lam ^ min s.virtExp r)`.
These comparisons determine exact exponents when `Q ≠ 0`.
For tied virtuality powers, `isTheta_bilinForm_self_of_tendsto` supplies the
virtuality comparison when the normalized terms have limits with nonzero sum.

For the light-cone power counting see J. C. Collins, *Foundations of Perturbative QCD*
(Cambridge University Press, 2011), §§5.5 and 5.8.
-/

public section

open Asymptotics Filter Topology LinearMap.BilinForm
open EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams
  (regularizedDenominator isTheta_regularizedDenominator_prod)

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

/-- For a reflexive bilinear form (`B.IsRefl`) and a matching virtuality lower bound, the
denominator is `Θ(Q² * lam ^ s.virtExp)` exactly when the regulator is
`O(Q² * lam ^ s.virtExp)`. -/
theorem HasScalingLE.isTheta_regularizedDenominator_iff (h : HasScalingLE L s Q k)
    (hB : B.IsRefl)
    (hvirt : (fun lam ↦ Q ^ 2 * lam ^ s.virtExp) =O[𝓝[>] 0] fun lam ↦ B (k lam) (k lam)) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
        (fun lam ↦ Q ^ 2 * lam ^ s.virtExp) ↔
      ε =O[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ s.virtExp := by
  have hupper := h.isBigO_regularizedDenominator_iff (ε := ε) hB (le_refl s.virtExp)
  have hpair := isTheta_regularizedDenominator_prod (𝓝[>] 0) (fun lam ↦ B (k lam) (k lam)) ε
  exact ⟨fun hD ↦ hupper.mp hD.isBigO,
    fun hε ↦ ⟨hupper.mpr hε, hvirt.trans (isBigO_fst_prod.trans hpair.symm.isBigO)⟩⟩

/-- For a reflexive bilinear form (`B.IsRefl`), a matching virtuality lower bound and a
regulator that is `Θ(Q² * lam ^ r)` give a denominator that is
`Θ(Q² * lam ^ min s.virtExp r)`. -/
theorem HasScalingLE.isTheta_regularizedDenominator (h : HasScalingLE L s Q k)
    (hB : B.IsRefl)
    (hvirt : (fun lam ↦ Q ^ 2 * lam ^ s.virtExp) =O[𝓝[>] 0] fun lam ↦ B (k lam) (k lam))
    {r : ℝ} (hε : ε =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ Q ^ 2 * lam ^ min s.virtExp r := by
  rcases le_total r s.virtExp with hr | hr
  · rw [min_eq_right hr]
    exact h.isTheta_regularizedDenominator_of_le hB hr hε
  · rw [min_eq_left hr]
    exact (h.isTheta_regularizedDenominator_iff hB hvirt).mpr
      (hε.isBigO.trans (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

end EpsilonEridani.QFT.PerturbationTheory.Infrared
