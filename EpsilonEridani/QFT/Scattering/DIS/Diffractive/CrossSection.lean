/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.ChangeOfVariables
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.CrossSection
/-!

# The four-fold diffractive cross section and the reduced cross section `σ_r^{D(4)}`

A diffractive deep-inelastic event has, besides the inclusive variables `x`, `Q²`, `y`, the
momentum fraction `ξ` lost by the target and the momentum transfer `t`. The hadronic tensor of
the final state restricted to such events (an identified target-side system at `(ξ, t)`, with
whatever dissociation bound the measurement imposes) has the same transverse-longitudinal
decomposition as the inclusive one, with structure functions `F₁^{D(4)}`, `F₂^{D(4)}`, `F₃^{D(4)}`
depending on `(β, Q², ξ, t)` and longitudinal structure function
`F_L^{D(4)} = F₂^{D(4)} - 2 x F₁^{D(4)}` at `x = ξ β` (`Tensors.Longitudinal.FL`). The cross
section differential in `x`, `Q²`, `ξ`, `t` is therefore the inclusive cross section
`Inclusive.dSigmaDxDQ2` with those structure functions, and the cross section differential in
`β`, `Q²`, `ξ`, `t` follows from it by the Jacobian `∂x/∂β = ξ` of `x = ξ β` at fixed `ξ`. The
dissociation bound is data of the structure functions supplied, not of the formulas here: the
measure-level dependence on it is `DissociationBound`.

## Main definitions

* `dSigmaD4 K M s ξ β Q² y F₁ F₂ F₃`: the four-fold cross section `d⁴σ/dβ dQ² dξ dt`, defined as
  `ξ` times the inclusive cross section at `x = ξ β`, with flux factor `K`, target mass `M` and
  parity-odd sign `s` as in `Inclusive.dSigmaDxDQ2`.
* `reducedCrossSectionD4 y F₂ F_L`: the diffractive reduced cross section
  `σ_r^{D(4)} = F₂^{D(4)} - (y² / Y₊) F_L^{D(4)}`, with `Y₊ = 1 + (1 - y)²`.

## Main results

* `integral_image_betaCoord_dSigmaD4`: integrating `dSigmaD4` in `(β, Q², ξ, t)` over the image
  under `betaCoord` of a measurable set `s` with `ξ > 0` is integrating the inclusive form of the
  cross section in `(x, Q², ξ, t)` over `s`, so `dSigmaD4` is the density of the same cross
  section in the variables `(β, Q², ξ, t)`.
* `dSigmaD4_eq_mul_reducedCrossSection`: `d⁴σ/dβ dQ² dξ dt = (K / (β Q²)) Y₊ σ_r` with `σ_r` the
  inclusive reduced cross section at `x = ξ β`, exactly in the target mass; at `M = 0` and
  without a parity-odd term this is `(K / (β Q²)) Y₊ σ_r^{D(4)}`
  (`dSigmaD4_eq_mul_reducedCrossSectionD4`), the reduced cross section being
  `σ_r^{D(4)}` (`reducedCrossSection_eq_reducedCrossSectionD4`).
* `dSigmaD4_eq_mul_yFactor_mul_reducedCrossSectionD4`: the two common forms of the prefactor
  agree; for photon exchange, `K = 2π α² / Q²`, it is `(4π α² / (β Q⁴)) (1 - y + y²/2)`.
* `reducedCrossSectionD4_eq_F2_iff`: `σ_r^{D(4)} = F₂^{D(4)}` exactly when `y = 0` or
  `F_L^{D(4)} = 0`; the difference is `(y² / Y₊) F_L^{D(4)}` (`F2_sub_reducedCrossSectionD4`),
  bounded by `(y² / Y₊) r |F₂^{D(4)}|` when `|F_L^{D(4)}| ≤ r |F₂^{D(4)}|`
  (`abs_F2_sub_reducedCrossSectionD4_le`), and equal to `F_L^{D(4)} / 5` at `y = 1/2`
  (`reducedCrossSectionD4_one_half`).
* `reducedCrossSectionD4_mem_Icc`: if `0 ≤ F_L^{D(4)} ≤ F₂^{D(4)}`, then `σ_r^{D(4)}` lies
  between `(2 (1 - y) / Y₊) F₂^{D(4)}` and `F₂^{D(4)}`.

## References

* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2, for `σ_r^{D(4)}`, `F₂^{D(4)}`,
  `F_L^{D(4)}` and the prefactor `4π α² / (β Q⁴) (1 - y + y²/2)`.
* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive

open MeasureTheory Set
open Inclusive (Yplus Yplus_pos Yplus_ne_zero dSigmaDxDQ2 reducedCrossSection)
open Tensors.Longitudinal (FL)
open _root_.EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics
  (betaCoord betaCoord_apply betaCoord_source integral_image_betaCoord)

/-! ## The four-fold cross section -/

/-- **The four-fold diffractive cross section** `d⁴σ/dβ dQ² dξ dt` at `(β, Q², ξ, t)` and
inelasticity `y`, for diffractive structure functions `F₁`, `F₂`, `F₃` (the values of
`F₁^{D(4)}`, `F₂^{D(4)}`, `F₃^{D(4)}` there). It is `ξ` times the inclusive cross section
`Inclusive.dSigmaDxDQ2` at `x = ξ β`, which is `d⁴σ/dx dQ² dξ dt`; the factor `ξ` is the
Jacobian `∂x/∂β` (`integral_image_betaCoord_dSigmaD4`). The flux factor `K`, the target mass `M`
and the parity-odd sign `s` are those of `Inclusive.dSigmaDxDQ2`. -/
def dSigmaD4 (K M s xi beta Q2 y F1 F2 F3 : ℝ) : ℝ :=
  xi * dSigmaDxDQ2 K M s (xi * beta) Q2 y F1 F2 F3

lemma dSigmaD4_def (K M s xi beta Q2 y F1 F2 F3 : ℝ) :
    dSigmaD4 K M s xi beta Q2 y F1 F2 F3 =
      xi * dSigmaDxDQ2 K M s (xi * beta) Q2 y F1 F2 F3 := (rfl)

section Integral

variable (μ : Measure (ℝ × ℝ × ℝ × ℝ)) [μ.IsAddHaarMeasure]

/-- **`dSigmaD4` is the cross section in the variables `(β, Q², ξ, t)`.** Let the flux factor
`K`, the inelasticity `y` and the structure functions `F₁`, `F₂`, `F₃` be functions of
`w = (β, Q², ξ, t)`. Over a measurable set `s` of `v = (x, Q², ξ, t)` with `ξ > 0`, the integral
of `dSigmaD4` over the image `betaCoord '' s` equals the integral over `s` of the inclusive form
`d⁴σ/dx dQ² dξ dt = Inclusive.dSigmaDxDQ2`, with every function evaluated at
`betaCoord v = (x / ξ, Q², ξ, t)`. -/
theorem integral_image_betaCoord_dSigmaD4 {s : Set (ℝ × ℝ × ℝ × ℝ)} (hs : MeasurableSet s)
    (hs' : s ⊆ {v | 0 < v.2.2.1}) (M sgn : ℝ) (K y F1 F2 F3 : ℝ × ℝ × ℝ × ℝ → ℝ) :
    ∫ w in betaCoord '' s,
        dSigmaD4 (K w) M sgn w.2.2.1 w.1 w.2.1 (y w) (F1 w) (F2 w) (F3 w) ∂μ =
      ∫ v in s, dSigmaDxDQ2 (K (betaCoord v)) M sgn v.1 v.2.1 (y (betaCoord v))
        (F1 (betaCoord v)) (F2 (betaCoord v)) (F3 (betaCoord v)) ∂μ := by
  rw [integral_image_betaCoord μ hs fun v hv => by rw [betaCoord_source]; exact (hs' hv).ne']
  refine setIntegral_congr_fun hs fun v hv => ?_
  have hξ : 0 < v.2.2.1 := hs' hv
  simp only [betaCoord_apply, dSigmaD4_def, smul_eq_mul, abs_of_pos hξ,
    mul_div_cancel₀ _ hξ.ne', inv_mul_cancel_left₀ hξ.ne']

end Integral

/-! ## The reduced cross section -/

/-- **The diffractive reduced cross section** `σ_r^{D(4)} = F₂^{D(4)} - (y² / Y₊) F_L^{D(4)}` at
inelasticity `y`, from the values `F₂` of `F₂^{D(4)}` and `F_L` of `F_L^{D(4)}`, with
`Y₊ = 1 + (1 - y)²`. It is the inclusive reduced cross section at zero target mass and without a
parity-odd term (`reducedCrossSection_eq_reducedCrossSectionD4`). -/
def reducedCrossSectionD4 (y F2 FL : ℝ) : ℝ :=
  F2 - y ^ 2 / Yplus y * FL

lemma reducedCrossSectionD4_def (y F2 FL : ℝ) :
    reducedCrossSectionD4 y F2 FL = F2 - y ^ 2 / Yplus y * FL := (rfl)

/-- At zero target mass and without a parity-odd term, the inclusive reduced cross section is
`σ_r^{D(4)}` with `F_L = F₂ - 2 x F₁`. -/
theorem reducedCrossSection_eq_reducedCrossSectionD4 (s x Q2 y F1 F2 : ℝ) :
    reducedCrossSection 0 s x Q2 y F1 F2 0 = reducedCrossSectionD4 y F2 (FL x F1 F2) := by
  rw [Inclusive.reducedCrossSection_eq_FL, reducedCrossSectionD4_def]
  ring

/-- **The four-fold cross section in terms of the inclusive reduced cross section**, exactly in
the target mass: `d⁴σ/dβ dQ² dξ dt = (K / (β Q²)) Y₊ σ_r` with `σ_r` taken at `x = ξ β`. -/
theorem dSigmaD4_eq_mul_reducedCrossSection (K M s xi beta Q2 y F1 F2 F3 : ℝ) (hxi : xi ≠ 0) :
    dSigmaD4 K M s xi beta Q2 y F1 F2 F3 =
      K / (beta * Q2) * Yplus y * reducedCrossSection M s (xi * beta) Q2 y F1 F2 F3 := by
  rw [dSigmaD4_def, Inclusive.dSigmaDxDQ2_eq_mul_reducedCrossSection,
    ← mul_div_mul_left K (beta * Q2) hxi]
  ring

/-- **The four-fold cross section in terms of `σ_r^{D(4)}`.** At zero target mass and without a
parity-odd term, `d⁴σ/dβ dQ² dξ dt = (K / (β Q²)) Y₊ σ_r^{D(4)}` with
`F_L^{D(4)} = F₂^{D(4)} - 2 ξ β F₁^{D(4)}`. -/
theorem dSigmaD4_eq_mul_reducedCrossSectionD4 (K s xi beta Q2 y F1 F2 : ℝ) (hxi : xi ≠ 0) :
    dSigmaD4 K 0 s xi beta Q2 y F1 F2 0 =
      K / (beta * Q2) * Yplus y * reducedCrossSectionD4 y F2 (FL (xi * beta) F1 F2) := by
  rw [dSigmaD4_eq_mul_reducedCrossSection K 0 s xi beta Q2 y F1 F2 0 hxi,
    reducedCrossSection_eq_reducedCrossSectionD4]

/-- **The two forms of the prefactor agree.** For photon exchange, `K = 2π α² / Q²`, the
prefactor `(K / (β Q²)) Y₊` of `dSigmaD4_eq_mul_reducedCrossSectionD4` is
`(4π α² / (β Q⁴)) (1 - y + y²/2)`. -/
theorem dSigmaD4_eq_mul_yFactor_mul_reducedCrossSectionD4 (α s xi beta Q2 y F1 F2 : ℝ)
    (hxi : xi ≠ 0) :
    dSigmaD4 (2 * Real.pi * α ^ 2 / Q2) 0 s xi beta Q2 y F1 F2 0 =
      4 * Real.pi * α ^ 2 / (beta * Q2 ^ 2) * yFactor y *
        reducedCrossSectionD4 y F2 (FL (xi * beta) F1 F2) := by
  rw [dSigmaD4_eq_mul_reducedCrossSectionD4 _ s xi beta Q2 y F1 F2 hxi,
    Inclusive.Yplus_eq_two_mul_yFactor]
  by_cases hQ2 : Q2 = 0
  · simp [hQ2]
  by_cases hβ : beta = 0
  · simp [hβ]
  field_simp
  ring

/-! ## `σ_r^{D(4)}` against `F₂^{D(4)}` -/

/-- The difference of `F₂^{D(4)}` and `σ_r^{D(4)}` is the longitudinal term
`(y² / Y₊) F_L^{D(4)}`. -/
theorem F2_sub_reducedCrossSectionD4 (y F2 FL : ℝ) :
    F2 - reducedCrossSectionD4 y F2 FL = y ^ 2 / Yplus y * FL := by
  rw [reducedCrossSectionD4_def]
  ring

/-- **`σ_r^{D(4)} = F₂^{D(4)}` exactly when `y = 0` or `F_L^{D(4)} = 0`.** So for
`F_L^{D(4)} ≠ 0`, the reduced cross section is `F₂^{D(4)}` only at `y = 0`. -/
theorem reducedCrossSectionD4_eq_F2_iff {y F2 FL : ℝ} :
    reducedCrossSectionD4 y F2 FL = F2 ↔ y = 0 ∨ FL = 0 := by
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, F2_sub_reducedCrossSectionD4]
  simp [Yplus_ne_zero]

/-- At vanishing inelasticity `σ_r^{D(4)}` is `F₂^{D(4)}`. -/
@[simp] theorem reducedCrossSectionD4_zero_inelasticity (F2 FL : ℝ) :
    reducedCrossSectionD4 0 F2 FL = F2 :=
  reducedCrossSectionD4_eq_F2_iff.2 (Or.inl rfl)

/-- At `y = 1/2`, `Y₊ = 5/4` and the longitudinal weight is `y² / Y₊ = 1/5`:
`σ_r^{D(4)} = F₂^{D(4)} - F_L^{D(4)} / 5`. -/
theorem reducedCrossSectionD4_one_half (F2 FL : ℝ) :
    reducedCrossSectionD4 (1 / 2) F2 FL = F2 - FL / 5 := by
  rw [reducedCrossSectionD4_def, Inclusive.Yplus_def]
  ring

/-- **The difference of `σ_r^{D(4)}` and `F₂^{D(4)}` in terms of `F_L / F₂`.** If
`|F_L^{D(4)}| ≤ r |F₂^{D(4)}|`, a bound `r` on the ratio `|F_L^{D(4)} / F₂^{D(4)}|`, then
`|F₂^{D(4)} - σ_r^{D(4)}| ≤ (y² / Y₊) r |F₂^{D(4)}|`. -/
theorem abs_F2_sub_reducedCrossSectionD4_le {y F2 FL r : ℝ} (h : |FL| ≤ r * |F2|) :
    |F2 - reducedCrossSectionD4 y F2 FL| ≤ y ^ 2 / Yplus y * r * |F2| := by
  have hw : 0 ≤ y ^ 2 / Yplus y := div_nonneg (sq_nonneg y) (Yplus_pos y).le
  rw [F2_sub_reducedCrossSectionD4, abs_mul, abs_of_nonneg hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hw

/-- **`σ_r^{D(4)}` between `(2 (1 - y) / Y₊) F₂^{D(4)}` and `F₂^{D(4)}`.** If
`0 ≤ F_L^{D(4)} ≤ F₂^{D(4)}`, the reduced cross section is at most `F₂^{D(4)}` and at least
`(1 - y² / Y₊) F₂^{D(4)} = (2 (1 - y) / Y₊) F₂^{D(4)}`, which is non-negative for `y ≤ 1`. -/
theorem reducedCrossSectionD4_mem_Icc {y F2 FL : ℝ} (h0 : 0 ≤ FL) (h1 : FL ≤ F2) :
    reducedCrossSectionD4 y F2 FL ∈ Icc (2 * (1 - y) / Yplus y * F2) F2 := by
  have hw : 0 ≤ y ^ 2 / Yplus y := div_nonneg (sq_nonneg y) (Yplus_pos y).le
  have hc : 2 * (1 - y) / Yplus y = 1 - y ^ 2 / Yplus y := by
    rw [← Inclusive.Yplus_sub_sq, sub_div, div_self (Yplus_ne_zero y)]
  rw [hc, reducedCrossSectionD4_def]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hw]
  · nlinarith [mul_nonneg hw h0]

end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
