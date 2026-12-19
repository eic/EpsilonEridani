/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.ImpactParameter
public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic
public import EpsilonEridani.Particles.Parton.PDF.Model
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Positivity bounds on generalized parton distributions

In the quark region `0 ≤ ξ < x ≤ 1` a generalized parton distribution is an overlap of the
light-cone wave functions of the incoming and the outgoing hadron. The struck quark carries the
light-cone momentum fraction `x_in = (x + ξ) / (1 + ξ)` of the incoming hadron, whose plus momentum
is `(1 + ξ) P⁺`, and the returning quark the fraction `x_out = (x - ξ) / (1 - ξ)` of the outgoing
hadron, whose plus momentum is `(1 - ξ) P⁺` (`GPD.momentumFractionIn` and `GPD.momentumFractionOut`,
defined in `EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic`). The helicity non-flip overlap is
the combination

  `√(1 - ξ²) H(x, ξ, t) - ξ² / √(1 - ξ²) E(x, ξ, t)`,

and the two diagonal overlaps are the forward quark densities `q(x_in)` and `q(x_out)`. These three
numbers form the Gram matrix of two wave functions,

  `positivityMatrix = !![q(x_in), √(1 - ξ²) H - ξ² / √(1 - ξ²) E;
                          √(1 - ξ²) H - ξ² / √(1 - ξ²) E, q(x_out)]`,

and a Gram matrix is positive semidefinite. That overlap representation is the physical origin of
the bound; it is not formalised here. Positive semidefiniteness of `positivityMatrix` is the
hypothesis of every bound below, and the bounds are its principal minors. The hypothesis concerns a
physically defined, non-negative quark density: like the forward bounds of
`EpsilonEridani.Particles.Parton.PDF.Positivity`, it is not preserved verbatim by a
minimal-subtraction redefinition of the densities
(`EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`).
No bound is claimed in the region `|x| < ξ`, where the distribution is an amplitude for emitting a
quark–antiquark pair and has no density interpretation.

## Main definitions

* `GPD.helicityNonFlip`: the combination `√(1 - ξ²) H - ξ² / √(1 - ξ²) E`.
* `GPD.positivityMatrix`: the `2 × 2` matrix above, for a model, a forward density and a scale.
* `GPD.positivityBound`: the geometric mean `√(q(x_in) q(x_out) / (1 - ξ²))`.

## Main results

* `posSemidef_positivityMatrix_iff`: the matrix is positive semidefinite exactly when both forward
  densities are non-negative and the square of the non-flip combination is at most their product.
* `abs_sub_le_positivityBound`: the bound `|H - ξ² / (1 - ξ²) E| ≤ √(q(x_in) q(x_out) / (1 - ξ²))`.
* `abs_H_zero_skewness_le_of_posSemidef_positivityMatrix`: at zero skewness, `|H(x, 0, t)| ≤ q(x)`.
* `tendsto_positivityBound_atTop`: at nonnegative skewness the bound degenerates as
  `x → ξ⁺`. There `x_out → 0⁺`, and if the forward density diverges at small momentum fraction the
  bound tends to `+∞`, so it carries no information near the boundary of the region.
* `posSemidef_positivityMatrix_zero_skewness_of_posSemidef`: if the zero-skewness profile
  `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` is positive definite on the transverse plane, the hypothesis under which
  the impact-parameter transform is a non-negative density (`impactParameterTransform_nonneg`), and
  `H(x, 0, 0)` is the forward density, then the zero-skewness matrix is positive semidefinite.
* `gaussianDifferenceModel`: the converse fails. The model with `t`-profile `2 e^{4t} - e^t` and
  flat forward density has a positive semidefinite positivity matrix throughout the quark region
  (`posSemidef_positivityMatrix_gaussianDifferenceModel`), so it satisfies the two-by-two
  positivity-matrix bound proved in this module, but its impact-parameter transform is
  negative at the origin (`impactParameterTransform_gaussianDifferenceModel_zero`). So its profile
  is not positive definite (`not_posSemidef_zeroSkewnessProfile_gaussianDifferenceModel`), and
  positive definiteness in `Δ⊥` is strictly stronger than that bound.

## References

* B. Pire, J. Soffer and O. Teryaev, *Positivity constraints for off-forward parton
  distributions*, Eur. Phys. J. C **8** (1999) 103 (arXiv:hep-ph/9804284).
* M. Diehl, T. Feldmann, R. Jakob and P. Kroll, *The overlap representation of skewed quark and
  gluon distributions*, Nucl. Phys. B **596** (2001) 33 (arXiv:hep-ph/0009255).
* P. V. Pobylitsa, *Disentangling positivity constraints for generalized parton distributions*,
  Phys. Rev. D **65** (2002) 114015 (arXiv:hep-ph/0201030).
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41
  (arXiv:hep-ph/0307382), the discussion of positivity constraints, for the bound in the form with
  `E`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology Real FourierTransform ComplexOrder

namespace EpsilonEridani.Particles.Parton.GPD

open GTMD (Transverse)

variable {Flavor : Type}

/-! ### The positivity matrix -/

/-- The helicity non-flip combination `√(1 - ξ²) H(x, ξ, t) - ξ² / √(1 - ξ²) E(x, ξ, t)` of
flavour `i`: the overlap of the incoming and outgoing light-cone wave functions in the quark
region. -/
def helicityNonFlip (M : Model Flavor) (i : Flavor) (x ξ t : ℝ) : ℝ :=
  √(1 - ξ ^ 2) * M.H i x ξ t - ξ ^ 2 / √(1 - ξ ^ 2) * M.E i x ξ t

lemma helicityNonFlip_def (M : Model Flavor) (i : Flavor) (x ξ t : ℝ) :
    helicityNonFlip M i x ξ t =
      √(1 - ξ ^ 2) * M.H i x ξ t - ξ ^ 2 / √(1 - ξ ^ 2) * M.E i x ξ t := (rfl)

/-- At zero skewness the non-flip combination is `H`: `E` drops out. -/
@[simp]
lemma helicityNonFlip_zero_skewness (M : Model Flavor) (i : Flavor) (x t : ℝ) :
    helicityNonFlip M i x 0 t = M.H i x 0 t := by
  simp [helicityNonFlip_def]

/-- For `|ξ| < 1` the non-flip combination is `√(1 - ξ²) (H - ξ² / (1 - ξ²) E)`. -/
lemma helicityNonFlip_eq_sqrt_mul (M : Model Flavor) (i : Flavor) {x ξ : ℝ} (t : ℝ)
    (hξ : |ξ| < 1) :
    helicityNonFlip M i x ξ t =
      √(1 - ξ ^ 2) * (M.H i x ξ t - ξ ^ 2 / (1 - ξ ^ 2) * M.E i x ξ t) := by
  have hpos : 0 < 1 - ξ ^ 2 := sub_pos.2 (sq_lt_one_iff_abs_lt_one ξ |>.2 hξ)
  have hs : 0 < √(1 - ξ ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(1 - ξ ^ 2) ^ 2 = 1 - ξ ^ 2 := Real.sq_sqrt hpos.le
  rw [helicityNonFlip_def]
  field_simp
  rw [hsq]

/-- The positivity matrix of flavour `i` at `(x, ξ, t)` for a model `M` and a forward density `f`
at scale `Q2`: the forward densities at the incoming and outgoing momentum fractions on the
diagonal and the helicity non-flip combination off the diagonal. In the quark region
`0 ≤ ξ < x ≤ 1` it is the Gram matrix of the incoming and outgoing light-cone wave functions. -/
def positivityMatrix (M : Model Flavor) (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor)
    (x ξ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f i (momentumFractionIn x ξ) Q2, helicityNonFlip M i x ξ t;
    helicityNonFlip M i x ξ t, f i (momentumFractionOut x ξ) Q2]

lemma positivityMatrix_def (M : Model Flavor) (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor)
    (x ξ t : ℝ) :
    positivityMatrix M f Q2 i x ξ t =
      !![f i (momentumFractionIn x ξ) Q2, helicityNonFlip M i x ξ t;
        helicityNonFlip M i x ξ t, f i (momentumFractionOut x ξ) Q2] := (rfl)

/-- The positivity matrix is positive semidefinite exactly when both forward densities are
non-negative and the square of the non-flip combination is at most their product: its principal
minors. -/
theorem posSemidef_positivityMatrix_iff {M : Model Flavor} {f : PDF.Pdf Flavor} {Q2 : ℝ}
    {i : Flavor} {x ξ t : ℝ} :
    (positivityMatrix M f Q2 i x ξ t).PosSemidef ↔
      0 ≤ f i (momentumFractionIn x ξ) Q2 ∧ 0 ≤ f i (momentumFractionOut x ξ) Q2 ∧
        helicityNonFlip M i x ξ t ^ 2 ≤
          f i (momentumFractionIn x ξ) Q2 * f i (momentumFractionOut x ξ) Q2 := by
  simpa [positivityMatrix_def] using Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ)
    (f i (momentumFractionIn x ξ) Q2) (helicityNonFlip M i x ξ t)
    (f i (momentumFractionOut x ξ) Q2)

/-! ### The bound and its degeneration -/

/-- The positivity bound `√(q(x_in) q(x_out) / (1 - ξ²))` of flavour `i` at `(x, ξ)`: the
geometric mean of the forward density `f` at scale `Q2` at the incoming and outgoing momentum
fractions, divided by `√(1 - ξ²)`. -/
def positivityBound (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor) (x ξ : ℝ) : ℝ :=
  √(f i (momentumFractionIn x ξ) Q2 * f i (momentumFractionOut x ξ) Q2 / (1 - ξ ^ 2))

lemma positivityBound_def (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor) (x ξ : ℝ) :
    positivityBound f Q2 i x ξ =
      √(f i (momentumFractionIn x ξ) Q2 * f i (momentumFractionOut x ξ) Q2 / (1 - ξ ^ 2)) :=
  (rfl)

/-- **The positivity bound.** If the positivity matrix is positive semidefinite then
`|H - ξ² / (1 - ξ²) E| ≤ √(q(x_in) q(x_out) / (1 - ξ²))`. -/
theorem abs_sub_le_positivityBound {M : Model Flavor} {f : PDF.Pdf Flavor} {Q2 : ℝ}
    {i : Flavor} {x ξ t : ℝ} (hP : (positivityMatrix M f Q2 i x ξ t).PosSemidef)
    (hξ : |ξ| < 1) :
    |M.H i x ξ t - ξ ^ 2 / (1 - ξ ^ 2) * M.E i x ξ t| ≤ positivityBound f Q2 i x ξ := by
  obtain ⟨-, -, hle⟩ := posSemidef_positivityMatrix_iff.1 hP
  have hpos : 0 < 1 - ξ ^ 2 := sub_pos.2 (sq_lt_one_iff_abs_lt_one ξ |>.2 hξ)
  rw [helicityNonFlip_eq_sqrt_mul M i t hξ, mul_pow, Real.sq_sqrt hpos.le] at hle
  rw [positivityBound_def]
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ hpos]
  linarith

/-- **The zero-skewness bound.** If the positivity matrix at zero skewness is positive
semidefinite then `|H(x, 0, t)| ≤ q(x)`. -/
theorem abs_H_zero_skewness_le_of_posSemidef_positivityMatrix {M : Model Flavor}
    {f : PDF.Pdf Flavor} {Q2 : ℝ} {i : Flavor} {x t : ℝ}
    (hP : (positivityMatrix M f Q2 i x 0 t).PosSemidef) :
    |M.H i x 0 t| ≤ f i x Q2 := by
  have h := abs_sub_le_positivityBound hP (by norm_num)
  have hf : 0 ≤ f i x Q2 := by simpa using (posSemidef_positivityMatrix_iff.1 hP).1
  simpa [positivityBound_def, Real.sqrt_mul_self hf] using h

/-- **The bound degenerates at the boundary of the quark region.** At nonnegative skewness, as
`x` decreases to `ξ` from within the quark region, the outgoing momentum fraction tends to `0`.
If the forward density diverges there and stays bounded below at the incoming momentum fraction,
the positivity bound tends to `+∞`. -/
theorem tendsto_positivityBound_atTop {f : PDF.Pdf Flavor} {Q2 : ℝ} {i : Flavor} {ξ c : ℝ}
    (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) (hc : 0 < c) (hf : Tendsto (fun y => f i y Q2) (𝓝[>] 0) atTop)
    (hin : ∀ᶠ x in 𝓝[>] ξ, c ≤ f i (momentumFractionIn x ξ) Q2) :
    Tendsto (fun x => positivityBound f Q2 i x ξ) (𝓝[>] ξ) atTop := by
  have hpos : 0 < 1 - ξ ^ 2 := by nlinarith
  have hout : Tendsto (fun x => f i (momentumFractionOut x ξ) Q2) (𝓝[>] ξ) atTop :=
    hf.comp (tendsto_momentumFractionOut_nhdsGT hξ1)
  have hlow : Tendsto (fun x => c / (1 - ξ ^ 2) * f i (momentumFractionOut x ξ) Q2) (𝓝[>] ξ)
      atTop := hout.const_mul_atTop (div_pos hc hpos)
  have hprod : Tendsto (fun x => f i (momentumFractionIn x ξ) Q2 *
      f i (momentumFractionOut x ξ) Q2 / (1 - ξ ^ 2)) (𝓝[>] ξ) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hin, hout.eventually_ge_atTop 0] with x hx hx0
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    exact mul_le_mul_of_nonneg_right hx hx0
  exact Real.tendsto_sqrt_atTop.comp hprod

/-! ### Relation to positive definiteness of the zero-skewness profile -/

/-- If the zero-skewness profile `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` is positive definite on the transverse
plane and `H(x, 0, 0)` is the forward density, then the positivity matrix at zero skewness is
positive semidefinite for every `t ≤ 0`. Positive definiteness is the hypothesis of
`impactParameterTransform_nonneg`, so it implies the zero-skewness bound. -/
theorem posSemidef_positivityMatrix_zero_skewness_of_posSemidef {M : Model Flavor}
    {f : PDF.Pdf Flavor} {Q2 : ℝ} {i : Flavor} {x t : ℝ} (hfwd : ForwardLimitToPdfAtScale M f Q2)
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile M.H i x (a - b))
    (ht : t ≤ 0) :
    (positivityMatrix M f Q2 i x 0 t).PosSemidef := by
  -- A transverse transfer `Δ` with `-‖Δ‖² = t`.
  set Δ : Transverse := EuclideanSpace.single (0 : Fin 2) √(-t)
  have hΔ : -‖Δ‖ ^ 2 = t := by
    simp [Δ, PiLp.norm_single, Real.sq_sqrt (neg_nonneg.2 ht)]
  have hle := (TauCeti.IsPositiveDefiniteSub.of_posSemidef hpd).norm_apply_le_map_zero_re Δ
  norm_num [hΔ] at hle
  have h0 : 0 ≤ M.H i x 0 0 := (abs_nonneg _).trans hle
  rw [posSemidef_positivityMatrix_iff]
  simp only [momentumFractionIn_zero_right, momentumFractionOut_zero_right,
    helicityNonFlip_zero_skewness, ← hfwd i x]
  exact ⟨h0, h0, by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2⟩

/-! ### Bounds without positive definiteness -/

/-- A model whose positivity matrix is positive semidefinite throughout the quark region — so it
satisfies the two-by-two positivity-matrix bound proved in this module — but whose
impact-parameter transform is negative at the origin. On `0 ≤ x ≤ 1` and `|ξ| ≤ 1` its
distribution `H` is the `t`-profile `2 e^{4t} - e^t`, independent of `x` and `ξ`, and it vanishes
elsewhere; its `E` vanishes. -/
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
  · rw [PDF.modelPdf_apply_of_mem_Icc _ _ _ ⟨hx.1, hx.2⟩, gaussianDifferenceModel_H]
    norm_num [hx]
  · rw [PDF.modelPdf_eq_zero_of_notMem _ (fun h => hx ⟨h.1, h.2⟩), gaussianDifferenceModel_H]
    simp [hx]

/-- For `t ≤ 0` the profile `2 e^{4t} - e^t` lies in `[-1, 1]`. -/
private lemma sq_two_mul_exp_sub_exp_le_one {t : ℝ} (ht : t ≤ 0) :
    (2 * Real.exp (4 * t) - Real.exp t) ^ 2 ≤ 1 := by
  have h4 : Real.exp (4 * t) = Real.exp t ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpos := Real.exp_pos t
  have hle : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
  rw [h4]
  have h1 : Real.exp t ^ 4 ≤ Real.exp t := by
    calc Real.exp t ^ 4 ≤ Real.exp t ^ 1 :=
          pow_le_pow_of_le_one hpos.le hle (by norm_num)
      _ = Real.exp t := pow_one _
  nlinarith [pow_nonneg hpos.le 4]

/-- **The model satisfies the positivity-matrix bound.** Its positivity matrix is positive
semidefinite throughout the quark region `0 ≤ ξ < x ≤ 1`, `t ≤ 0`. -/
theorem posSemidef_positivityMatrix_gaussianDifferenceModel {Q2 : ℝ} {i : Flavor} {x ξ t : ℝ}
    (hξ : 0 ≤ ξ) (hξx : ξ < x) (hx : x ≤ 1) (ht : t ≤ 0) :
    Matrix.PosSemidef
      (positivityMatrix (gaussianDifferenceModel Flavor) (PDF.modelPdf Flavor 0 0) Q2 i x ξ t) := by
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
  have h1in : PDF.modelPdf Flavor 0 0 i (momentumFractionIn x ξ) Q2 = 1 := by
    rw [PDF.modelPdf_apply_of_mem_Icc _ _ _ ⟨hin.1, hin.2⟩]
    norm_num
  have h1out : PDF.modelPdf Flavor 0 0 i (momentumFractionOut x ξ) Q2 = 1 := by
    rw [PDF.modelPdf_apply_of_mem_Icc _ _ _ ⟨hout.1, hout.2⟩]
    norm_num
  have hpos : 0 ≤ 1 - ξ ^ 2 := by nlinarith
  rw [posSemidef_positivityMatrix_iff]
  simp only [h1in, h1out, helicityNonFlip_def, hH, gaussianDifferenceModel_E, mul_zero, sub_zero,
    mul_pow, Real.sq_sqrt hpos, mul_one]
  refine ⟨zero_le_one, zero_le_one, ?_⟩
  have := sq_two_mul_exp_sub_exp_le_one ht
  nlinarith [sq_nonneg ξ, sq_nonneg (2 * Real.exp (4 * t) - Real.exp t)]

/-- **The transform of the model.** For `0 ≤ x ≤ 1` the impact-parameter transform of the model is
the difference of Gaussians `(π / 2) exp(-π² ‖b‖² / 4) - π exp(-π² ‖b‖²)`. -/
theorem impactParameterTransform_gaussianDifferenceModel {i : Flavor} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (b : Transverse) :
    impactParameterTransform (gaussianDifferenceModel Flavor).H i x b =
      π / 2 * Real.exp (-(π ^ 2 * ‖b‖ ^ 2 / 4)) - π * Real.exp (-(π ^ 2 * ‖b‖ ^ 2)) := by
  -- The model's profile is the difference of the profiles of `2 e^{4t}` and `e^t`.
  let H₁ : Gpd Flavor := fun _ _ _ t => 2 * Real.exp (4 * t)
  let H₂ : Gpd Flavor := fun _ _ _ t => 1 * Real.exp (1 * t)
  have hH₁ : ∀ t ≤ 0, H₁ i x 0 t = 2 * Real.exp (4 * t) := fun _ _ => rfl
  have hH₂ : ∀ t ≤ 0, H₂ i x 0 t = 1 * Real.exp (1 * t) := fun _ _ => rfl
  have hprof : zeroSkewnessProfile (gaussianDifferenceModel Flavor).H i x =
      zeroSkewnessProfile H₁ i x - zeroSkewnessProfile H₂ i x := by
    funext Δ
    simp [gaussianDifferenceModel_H, hx0, hx1, H₁, H₂]
  rw [impactParameterTransform_sub hprof
      (integrable_zeroSkewnessProfile_of_exp (by norm_num) hH₁)
      (integrable_zeroSkewnessProfile_of_exp (by norm_num) hH₂) b,
    impactParameterTransform_eq_of_exp (by norm_num) hH₁ b,
    impactParameterTransform_eq_of_exp (by norm_num) hH₂ b]
  ring_nf

/-- **The transform of the model is negative at the origin**: it equals `-π / 2` there. -/
theorem impactParameterTransform_gaussianDifferenceModel_zero {i : Flavor} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    impactParameterTransform (gaussianDifferenceModel Flavor).H i x 0 = -(π / 2) := by
  rw [impactParameterTransform_gaussianDifferenceModel hx0 hx1]
  simp
  ring

/-- **Positive definiteness is strictly stronger than the positivity-matrix bound.** For
`0 ≤ x ≤ 1` the zero-skewness profile of `gaussianDifferenceModel` is not positive definite,
although its positivity matrix is positive semidefinite throughout the quark region
(`posSemidef_positivityMatrix_gaussianDifferenceModel`). -/
theorem not_posSemidef_zeroSkewnessProfile_gaussianDifferenceModel {i : Flavor} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ¬ Matrix.PosSemidef fun a b : Transverse =>
      zeroSkewnessProfile (gaussianDifferenceModel Flavor).H i x (a - b) := by
  intro hpd
  have hcont : Continuous (zeroSkewnessProfile (gaussianDifferenceModel Flavor).H i x) := by
    have hcontinuous : Continuous fun t : ℝ => 2 * Real.exp (4 * t) - Real.exp t := by fun_prop
    refine continuous_zeroSkewnessProfile ((continuousOn_congr fun t _ => ?_).2
      hcontinuous.continuousOn)
    simp [gaussianDifferenceModel_H, hx0, hx1]
  have h := impactParameterTransform_nonneg hpd hcont 0
  rw [impactParameterTransform_gaussianDifferenceModel_zero hx0 hx1] at h
  linarith [Real.pi_pos]

end EpsilonEridani.Particles.Parton.GPD
