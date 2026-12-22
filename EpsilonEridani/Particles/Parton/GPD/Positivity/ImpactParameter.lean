/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.ImpactParameter
public import EpsilonEridani.Particles.Parton.GPD.Positivity.Basic
public import EpsilonEridani.Particles.Parton.PDF.Model
import TauCeti.Analysis.PositiveDefinite.Kernel.Bounds

/-!
# Positivity bounds and positive definiteness in the transverse momentum transfer

The positivity bound of `EpsilonEridani.Particles.Parton.GPD.Positivity.Basic` is carried as
positive semidefiniteness of a `2 × 2` matrix. At zero skewness it composes with the
positive-definiteness hypothesis behind the impact-parameter density of
`EpsilonEridani.Particles.Parton.GPD.ImpactParameter`: positive definiteness of the zero-skewness
profile implies the bound, and a model shows that the converse fails.

## Main results

* `posSemidef_nonFlipPositivityMatrix_zero_skewness_of_posSemidef_zeroSkewnessProfile`: if the
  zero-skewness profile `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` is positive definite on the transverse plane, the
  hypothesis under which the impact-parameter transform is a non-negative density
  (`impactParameterTransform_nonneg`), and `H(x, 0, 0)` is the forward density, then the
  zero-skewness matrix is positive semidefinite for every `t ≤ 0`.
* `gaussianDifferenceModel`: the converse fails. The model with `t`-profile `2 e^{4t} - e^t`, with
  the flat forward density `PDF.modelPdf Flavor 0 0`, has a positive semidefinite positivity matrix
  for `0 ≤ ξ < x ≤ 1` and `t ≤ 0` (`posSemidef_nonFlipPositivityMatrix_gaussianDifferenceModel`),
  so it satisfies the two-by-two positivity-matrix bound there, but its impact-parameter transform
  is negative at the origin (`impactParameterTransform_gaussianDifferenceModel_zero`). So its
  profile is not positive definite
  (`not_posSemidef_zeroSkewnessProfile_gaussianDifferenceModel`), and positive definiteness in `Δ⊥`
  is strictly stronger than that bound.

## References

* M. Burkardt, *Impact parameter space interpretation for generalized parton distributions*,
  Int. J. Mod. Phys. A **18** (2003) 173 (arXiv:hep-ph/0207047).
* P. V. Pobylitsa, *Disentangling positivity constraints for generalized parton distributions*,
  Phys. Rev. D **65** (2002) 114015 (arXiv:hep-ph/0201030).
-/

public section

noncomputable section

open MeasureTheory
open scoped Real FourierTransform ComplexOrder

namespace EpsilonEridani.Particles.Parton.GPD

open GTMD (Transverse)

variable {Flavor : Type}

/-! ### Relation to positive definiteness of the zero-skewness profile -/

/-- If the zero-skewness profile `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` is positive definite on the transverse
plane and `H(x, 0, 0)` is the forward density, then the positivity matrix at zero skewness is
positive semidefinite for every `t ≤ 0`. Positive definiteness is the hypothesis of
`impactParameterTransform_nonneg`, so it implies the zero-skewness bound. -/
theorem posSemidef_nonFlipPositivityMatrix_zero_skewness_of_posSemidef_zeroSkewnessProfile
    {M : Model Flavor} {f : PDF.Pdf Flavor} {Q2 : ℝ} {i : Flavor} {x t : ℝ}
    (hfwd : M.H i x 0 0 = f i x Q2)
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile M.H i x (a - b))
    (ht : t ≤ 0) :
    (nonFlipPositivityMatrix M f Q2 i x 0 t).PosSemidef := by
  -- A transverse transfer `Δ` with `-‖Δ‖² = t`.
  set Δ : Transverse := EuclideanSpace.single (0 : Fin 2) √(-t)
  have hΔ : -‖Δ‖ ^ 2 = t := by
    simp [Δ, PiLp.norm_single, Real.sq_sqrt (neg_nonneg.2 ht)]
  have hle : |M.H i x 0 t| ≤ M.H i x 0 0 := by
    simpa [hΔ] using hpd.norm_apply_le_map_zero_re Δ
  have h0 : 0 ≤ M.H i x 0 0 := (abs_nonneg _).trans hle
  rw [posSemidef_nonFlipPositivityMatrix_iff]
  simp only [momentumFractionIn_zero_right, momentumFractionOut_zero_right,
    helicityNonFlip_zero_skewness, ← hfwd]
  exact ⟨h0, h0, by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2⟩

/-! ### Bounds without positive definiteness -/

/-- A model which, with the flat forward density `PDF.modelPdf Flavor 0 0`, has a positivity matrix
that is positive semidefinite for `0 ≤ ξ < x ≤ 1` and `t ≤ 0` — so it satisfies the two-by-two
positivity-matrix bound of `EpsilonEridani.Particles.Parton.GPD.Positivity.Basic` there — but whose
impact-parameter transform is negative at the origin. At `ξ = 0`, `0 ≤ x ≤ 1` and `t > 0` the
matrix is not positive semidefinite, since then `2 e^{4t} - e^t > 1`. On `0 ≤ x ≤ 1` and
`|ξ| ≤ 1` its distribution `H` is the `t`-profile `2 e^{4t} - e^t`, independent of `x` and `ξ`,
and it vanishes elsewhere; its `E` vanishes. -/
def gaussianDifferenceModel (Flavor : Type) : Model Flavor where
  H _ x ξ t := if 0 ≤ x ∧ x ≤ 1 ∧ |ξ| ≤ 1 then 2 * Real.exp (4 * t) - Real.exp t else 0
  E _ _ _ _ := 0

@[simp]
lemma gaussianDifferenceModel_H (i : Flavor) (x ξ t : ℝ) :
    (gaussianDifferenceModel Flavor).H i x ξ t =
      if 0 ≤ x ∧ x ≤ 1 ∧ |ξ| ≤ 1 then 2 * Real.exp (4 * t) - Real.exp t else 0 := (rfl)

@[simp]
lemma gaussianDifferenceModel_E (i : Flavor) (x ξ t : ℝ) :
    (gaussianDifferenceModel Flavor).E i x ξ t = 0 := (rfl)

/-- The model satisfies the support conditions of a GPD model. -/
theorem assumptions_gaussianDifferenceModel : Assumptions (gaussianDifferenceModel Flavor) where
  supportH i x ξ t hx := by
    have : ¬ (0 ≤ x ∧ x ≤ 1 ∧ |ξ| ≤ 1) := by
      rintro ⟨h0, h1, -⟩
      rcases hx with hx | hx <;> linarith
    simp [gaussianDifferenceModel_H, this]
  supportE _ _ _ _ _ := rfl
  skewnessBound i x ξ t hξ := by
    refine ⟨?_, rfl⟩
    have : ¬ (0 ≤ x ∧ x ≤ 1 ∧ |ξ| ≤ 1) := fun h => by linarith [h.2.2]
    simp [gaussianDifferenceModel_H, this]

/-- The forward limit of the model is the flat density `PDF.modelPdf Flavor 0 0`. -/
theorem forwardLimitToPdfAtScale_gaussianDifferenceModel (Q2 : ℝ) :
    ForwardLimitToPdfAtScale (gaussianDifferenceModel Flavor) (PDF.modelPdf Flavor 0 0) Q2 := by
  intro i x
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · rw [PDF.modelPdf_zero_zero_apply_of_mem_Icc _ ⟨hx.1, hx.2⟩, gaussianDifferenceModel_H]
    norm_num [hx]
  · rw [PDF.modelPdf_eq_zero_of_notMem _ (fun h => hx ⟨h.1, h.2⟩), gaussianDifferenceModel_H]
    simp [hx]

/-- For `t ≤ 0` the profile `2 e^{4t} - e^t` lies in `[-1, 1]`. -/
private lemma sq_two_mul_exp_sub_exp_le_one {t : ℝ} (ht : t ≤ 0) :
    (2 * Real.exp (4 * t) - Real.exp t) ^ 2 ≤ 1 := by
  have h4 : Real.exp (4 * t) = Real.exp t ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hpos := Real.exp_pos t
  have hle : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
  rw [h4]
  have h1 : Real.exp t ^ 4 ≤ Real.exp t := by
    calc Real.exp t ^ 4 ≤ Real.exp t ^ 1 :=
          pow_le_pow_of_le_one hpos.le hle (by norm_num)
      _ = Real.exp t := pow_one _
  nlinarith [pow_nonneg hpos.le 4]

/-- **The model satisfies the positivity-matrix bound.** With the flat forward density
`PDF.modelPdf Flavor 0 0`, its positivity matrix is positive semidefinite for `0 ≤ ξ < x ≤ 1` and
`t ≤ 0`. -/
theorem posSemidef_nonFlipPositivityMatrix_gaussianDifferenceModel {Q2 : ℝ} {i : Flavor} {x ξ t : ℝ}
    (hξ : 0 ≤ ξ) (hξx : ξ < x) (hx : x ≤ 1) (ht : t ≤ 0) :
    Matrix.PosSemidef
      (nonFlipPositivityMatrix (gaussianDifferenceModel Flavor) (PDF.modelPdf Flavor 0 0) Q2 i x ξ
        t) := by
  have hξ1 : ξ < 1 := hξx.trans_le hx
  have hin : 0 ≤ momentumFractionIn x ξ ∧ momentumFractionIn x ξ ≤ 1 :=
    ⟨(momentumFractionIn_pos (by linarith) (by linarith)).le,
      momentumFractionIn_le_one (by linarith) hx⟩
  have hout : 0 ≤ momentumFractionOut x ξ ∧ momentumFractionOut x ξ ≤ 1 :=
    ⟨(momentumFractionOut_pos hξ1 hξx).le, momentumFractionOut_le_one hξ1 hx⟩
  have hH : (gaussianDifferenceModel Flavor).H i x ξ t = 2 * Real.exp (4 * t) - Real.exp t := by
    have hc : 0 ≤ x ∧ x ≤ 1 ∧ |ξ| ≤ 1 :=
      ⟨by linarith, hx, abs_le.2 ⟨by linarith, by linarith⟩⟩
    simp [gaussianDifferenceModel_H, hc]
  have h1in : PDF.modelPdf Flavor 0 0 i (momentumFractionIn x ξ) Q2 = 1 :=
    PDF.modelPdf_zero_zero_apply_of_mem_Icc _ hin _ _
  have h1out : PDF.modelPdf Flavor 0 0 i (momentumFractionOut x ξ) Q2 = 1 :=
    PDF.modelPdf_zero_zero_apply_of_mem_Icc _ hout _ _
  have hpos : 0 ≤ 1 - ξ ^ 2 := by nlinarith
  rw [posSemidef_nonFlipPositivityMatrix_iff]
  simp only [h1in, h1out, helicityNonFlip_def, hH, gaussianDifferenceModel_E, mul_zero, sub_zero,
    mul_pow, Real.sq_sqrt hpos, mul_one]
  refine ⟨zero_le_one, zero_le_one, ?_⟩
  have := sq_two_mul_exp_sub_exp_le_one ht
  nlinarith [sq_nonneg ξ, sq_nonneg (2 * Real.exp (4 * t) - Real.exp t)]

/-- The first component `2 e^{4t}` of the model's profile, in the exponential form
`q e^{B t}` of `impactParameterTransform_eq_of_exp`. -/
private lemma two_mul_exp_four_mul_eq_of_exp (i : Flavor) (x : ℝ) :
    ∀ t ≤ 0, (fun _ _ _ t => 2 * Real.exp (4 * t) : Gpd Flavor) i x 0 t =
      2 * Real.exp (4 * t) :=
  fun _ _ => rfl

/-- The second component `e^t` of the model's profile, in the exponential form `1 · e^{1 · t}` of
`impactParameterTransform_eq_of_exp`. -/
private lemma exp_eq_of_exp (i : Flavor) (x : ℝ) :
    ∀ t ≤ 0, (fun _ _ _ t => Real.exp t : Gpd Flavor) i x 0 t = 1 * Real.exp (1 * t) :=
  fun t _ => by simp

/-- For `0 ≤ x ≤ 1` the zero-skewness profile of the model is that of the difference of the
exponential distributions `2 e^{4t}` and `e^t`. -/
lemma zeroSkewnessProfile_gaussianDifferenceModel {i : Flavor} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    zeroSkewnessProfile (gaussianDifferenceModel Flavor).H i x =
      zeroSkewnessProfile ((fun _ _ _ t => 2 * Real.exp (4 * t) : Gpd Flavor) -
        fun _ _ _ t => Real.exp t) i x := by
  funext Δ
  simp [gaussianDifferenceModel_H, hx0, hx1]

/-- **The transform of the model.** For `0 ≤ x ≤ 1` the impact-parameter transform of the model is
the difference of Gaussians `(π / 2) exp(-π² ‖b‖² / 4) - π exp(-π² ‖b‖²)`. -/
theorem impactParameterTransform_gaussianDifferenceModel {i : Flavor} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (b : Transverse) :
    impactParameterTransform (gaussianDifferenceModel Flavor).H i x b =
      π / 2 * Real.exp (-(π ^ 2 * ‖b‖ ^ 2 / 4)) - π * Real.exp (-(π ^ 2 * ‖b‖ ^ 2)) := by
  have hH₁ := two_mul_exp_four_mul_eq_of_exp (Flavor := Flavor) i x
  have hH₂ := exp_eq_of_exp (Flavor := Flavor) i x
  rw [impactParameterTransform_congr_of_zeroSkewnessProfile_eq
      (zeroSkewnessProfile_gaussianDifferenceModel hx0 hx1),
    impactParameterTransform_sub (integrable_zeroSkewnessProfile_of_exp (by norm_num) hH₁)
      (integrable_zeroSkewnessProfile_of_exp (by norm_num) hH₂) b,
    impactParameterTransform_eq_of_exp (by norm_num) hH₁ b,
    impactParameterTransform_eq_of_exp (by norm_num) hH₂ b]
  simp only [one_mul, div_one]
  ring

/-- **The transform of the model is negative at the origin**: it equals `-π / 2` there. -/
theorem impactParameterTransform_gaussianDifferenceModel_zero {i : Flavor} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    impactParameterTransform (gaussianDifferenceModel Flavor).H i x 0 = -(π / 2) := by
  rw [impactParameterTransform_gaussianDifferenceModel hx0 hx1]
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  ring

/-- **Positive definiteness is strictly stronger than the positivity-matrix bound.** For
`0 ≤ x ≤ 1` the zero-skewness profile of `gaussianDifferenceModel` is not positive definite,
although with the flat forward density its positivity matrix is positive semidefinite for
`0 ≤ ξ < x ≤ 1` and `t ≤ 0` (`posSemidef_nonFlipPositivityMatrix_gaussianDifferenceModel`). -/
theorem not_posSemidef_zeroSkewnessProfile_gaussianDifferenceModel {i : Flavor} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ¬ Matrix.PosSemidef fun a b : Transverse =>
      zeroSkewnessProfile (gaussianDifferenceModel Flavor).H i x (a - b) := by
  intro hpd
  have hcont : Continuous (zeroSkewnessProfile (gaussianDifferenceModel Flavor).H i x) := by
    rw [zeroSkewnessProfile_gaussianDifferenceModel hx0 hx1, zeroSkewnessProfile_sub]
    exact (continuous_zeroSkewnessProfile_of_exp (two_mul_exp_four_mul_eq_of_exp i x)).sub
      (continuous_zeroSkewnessProfile_of_exp (exp_eq_of_exp i x))
  have h := impactParameterTransform_nonneg hpd hcont 0
  rw [impactParameterTransform_gaussianDifferenceModel_zero hx0 hx1] at h
  linarith [Real.pi_pos]

end EpsilonEridani.Particles.Parton.GPD
