/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams.BasicExtensions
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-!
# Scaling of a massless denominator with an explicit regulator

For a momentum family in a light-cone region, the real part of the denominator
`k² + i ε` is bounded by the virtuality power. The complex denominator obeys
that same bound exactly when the regulator does. If the virtuality attains its
predicted order and the regulator also has a definite power, the denominator
has the smaller of the two exponents. The imaginary part can also supply the
lower bound on its own, including when the terms of the virtuality cancel.
For tied exponents, `isTheta_bilinForm_self_of_tendsto` supplies the virtuality
lower bound when the normalized terms have limits with nonzero sum.

For the light-cone power counting see J. C. Collins, *Foundations of Perturbative QCD*
(Cambridge University Press, 2011), §§5.5 and 5.8.
-/

public section

open Asymptotics Filter Topology LinearMap.BilinForm
open EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams (regularizedDenominator)

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {L : LightConeBasis B} {s : Scaling} {Q : ℝ} {k : ℝ → V} {ε : ℝ → ℝ}

/-- For any exponent `r` up to the virtuality exponent, the massless denominator is
bounded by `Q² lam ^ r` exactly when the regulator is. -/
theorem HasScalingLE.isBigO_regularizedDenominator_iff (h : HasScalingLE L s Q k)
    (hB : B.IsRefl) {r : ℝ} (hr : r ≤ s.virtExp) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =O[𝓝[>] 0]
        (fun lam ↦ Q ^ 2 * lam ^ r) ↔
      ε =O[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r := by
  let e := Complex.equivRealProdCLM.symm
  have he : ∀ lam, e (B (k lam) (k lam), ε lam) =
      regularizedDenominator (B (k lam) (k lam)) (ε lam) := by
    intro lam
    simp [e, Complex.equivRealProdCLM_symm_apply, regularizedDenominator, mul_comm]
  have hpair : (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ (B (k lam) (k lam), ε lam) :=
    ⟨(e.isBigO_comp _ _).congr_left he, (e.isBigO_comp_rev _ _).congr_right he⟩
  rw [hpair.isBigO_congr_left, isBigO_prod_left]
  exact and_iff_right ((h.isBigO_bilinForm_self hB).trans
    (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

/-- A regulator of power `r ≤ s.virtExp` determines the exact order of the massless denominator,
even if the virtuality itself fails to attain its bound. -/
theorem HasScalingLE.isTheta_regularizedDenominator_of_le (h : HasScalingLE L s Q k)
    (hB : B.IsRefl) {r : ℝ} (hr : r ≤ s.virtExp)
    (hε : ε =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ Q ^ 2 * lam ^ r := by
  refine ⟨(h.isBigO_regularizedDenominator_iff hB hr).mpr hε.isBigO, hε.symm.isBigO.trans ?_⟩
  exact isBigO_of_le _ fun lam ↦ by
    simpa [regularizedDenominator, Real.norm_eq_abs] using
      Complex.abs_im_le_norm (regularizedDenominator (B (k lam) (k lam)) (ε lam))

/-- Given a matching virtuality lower bound, the denominator attains the virtuality power
exactly when the regulator is bounded by that power. -/
theorem HasScalingLE.isTheta_regularizedDenominator_iff (h : HasScalingLE L s Q k)
    (hB : B.IsRefl)
    (hvirt : (fun lam ↦ Q ^ 2 * lam ^ s.virtExp) =O[𝓝[>] 0] fun lam ↦ B (k lam) (k lam)) :
    (fun lam ↦ regularizedDenominator (B (k lam) (k lam)) (ε lam)) =Θ[𝓝[>] 0]
        (fun lam ↦ Q ^ 2 * lam ^ s.virtExp) ↔
      ε =O[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ s.virtExp := by
  have hupper := h.isBigO_regularizedDenominator_iff (ε := ε) hB (le_refl s.virtExp)
  refine ⟨fun hD ↦ hupper.mp hD.isBigO, fun hε ↦ ⟨hupper.mpr hε, ?_⟩⟩
  refine hvirt.trans (isBigO_of_le _ fun lam ↦ ?_)
  simpa [regularizedDenominator, Real.norm_eq_abs] using
    Complex.abs_re_le_norm (regularizedDenominator (B (k lam) (k lam)) (ε lam))

/-- Given a matching virtuality lower bound, the exact exponent of the massless denominator
is the minimum of the virtuality exponent and the regulator exponent. -/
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
