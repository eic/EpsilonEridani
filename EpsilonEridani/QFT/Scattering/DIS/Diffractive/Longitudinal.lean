/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.CrossSection
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Positivity
/-!

# The longitudinal diffractive structure function

The diffractive structure functions `F₂^{D(4)}` and `F_L^{D(4)}` are projections of the hadronic
tensor of the target-side systems accepted by a dissociation bound
(`Diffractive.HadronicTensor`). This file proves the constraints that positivity of that tensor
puts on them, defines the ratio `R^{D(4)}` of longitudinal to transverse absorption, and shows
that the reduced cross section `σ_r^{D(4)}` at two inelasticities determines `F₂^{D(4)}` and
`F_L^{D(4)}`.

Positivity of the restricted tensor on every vector, which follows from positivity of the
contribution of almost every accepted configuration (`hadronicTensorD4_apply_self_nonneg`), is
equivalent to the structure functions `(F₁^{D(4)}, F₂^{D(4)}, 0)` being those of a
positive-semidefinite photon-helicity matrix (`Inclusive.IsHelicityMatrixOf`), whose diagonal
entries are the absorption cross sections `σ₊`, `σ_L`, `σ₋`. The bounds on `F₂^{D(4)}` and
`F_L^{D(4)}` are read off from those diagonal entries. They hold exactly in the target mass `M`,
where the upper bound on `F_L^{D(4)}` is `(1 + 4 M² x² / Q²) F₂^{D(4)}` rather than `F₂^{D(4)}`:
`F_L^{D(4)} ≤ F₂^{D(4)}` is its massless instance.

## Main definitions

* `longitudinalRatioD4 F2 FL h`: the ratio `R^{D(4)} = F_L / (F₂ - F_L)`, defined only where
  the denominator is non-zero (`h`).
* `separationMatrixD4 y`: the matrix of the coefficients of `(F₂^{D(4)}, F_L^{D(4)})` in
  `σ_r^{D(4)}` at two inelasticities `y 0`, `y 1`.

## Main results

* `forall_hadronicTensorD4_apply_self_nonneg_iff_exists_isHelicityMatrixOf`: in the physical
  region, the restricted tensor is non-negative on every vector exactly when
  `(F₁^{D(4)}, F₂^{D(4)}, 0)` has a positive-semidefinite helicity matrix.
* `F2D4_nonneg`, `FLD4_mem_Icc`: positivity of the restricted tensor gives `F₂^{D(4)} ≥ 0` and
  `0 ≤ F_L^{D(4)} ≤ (1 + 4 M² x² / Q²) F₂^{D(4)}`; for a massless target
  `0 ≤ F_L^{D(4)} ≤ F₂^{D(4)}` (`FLD4_mem_Icc_F2D4`).
* `longitudinalRatioD4_FLExact_eq_div`: for a massless target `R^{D(4)} = σ_L / σ_T`, the ratio
  of the longitudinal diagonal entry of the helicity matrix to the transverse average `F₁`.
* `longitudinalRatioD4_nonneg`, `longitudinalRatioD4_F2D4_FLD4_nonneg`: for a massless target
  positivity gives `R^{D(4)} ≥ 0`. No upper bound follows: `R^{D(4)}` only fixes the fraction
  `F_L / F₂ = R / (1 + R)` (`FL_mul_one_add_longitudinalRatioD4`).
* `longitudinalRatioD4_nonneg_or_le_neg_one`, `longitudinalRatioD4_F2D4_FLD4_nonneg_or_le_neg_one`:
  at any target mass positivity only gives `F_L^{D(4)}, F₂^{D(4)} ≥ 0`, so `R^{D(4)} ≥ 0` or
  `R^{D(4)} ≤ -1`.
* `det_separationMatrixD4`: the determinant of the two-inelasticity system is
  `2 (y₀ - y₁)(y₀ + y₁ - y₀ y₁) / (Y₊(y₀) Y₊(y₁))`. It vanishes exactly when `y₀ = y₁` or
  `y₀ + y₁ = y₀ y₁` (`det_separationMatrixD4_ne_zero_iff`), and not for two distinct
  inelasticities in `[0, 1]` (`det_separationMatrixD4_ne_zero_of_mem_Icc`).
* `injective_reducedCrossSectionD4_iff`, `F2_eq_and_FL_eq_of_forall_reducedCrossSectionD4_eq`,
  `existsUnique_reducedCrossSectionD4_eq`: `σ_r^{D(4)}` at two inelasticities determines
  `(F₂^{D(4)}, F_L^{D(4)})` exactly when the determinant does not vanish, and then any two values
  of `σ_r^{D(4)}` come from exactly one pair.

## References

* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2, for `σ_r^D` and `F_L^D`.
* H1 Collaboration, *Measurement of the diffractive longitudinal structure function F_L^D at
  HERA*, Eur. Phys. J. C **71** (2011) 1836, for the ratio `R^D = F_L^D / (F₂^D - F_L^D)` and
  the separation of `F₂^D` and `F_L^D` from reduced cross sections at different
  inelasticities.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive

open MeasureTheory Set
open Tensors (HadronicTensorDensity)
open _root_.EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Inclusive (HelicityMatrix IsHelicityMatrixOf Yplus Yplus_ne_zero Yplus_pos)
open Inclusive.HelicityMatrix (idxLong)
open Tensors.Hadronic (Assumptions SpectatorAssumptions pTransverse projectedF2_apply)
open Tensors.Longitudinal (FLExact FLExact_def structureF2)

/-! ## The ratio `R^{D(4)}` -/

/-- **The longitudinal-to-transverse ratio** `R^{D(4)} = F_L / (F₂ - F_L)`, from the values `F₂`
of `F₂^{D(4)}` and `F_L` of `F_L^{D(4)}`. It is defined only where the denominator is non-zero,
which is the hypothesis `h`. For a massless target the denominator is `2 x F₁`, so the ratio is
`σ_L / σ_T` (`longitudinalRatioD4_FLExact_eq_div`) and diverges at pure longitudinal absorption.
At target mass `M` the transverse combination is `(1 + 4 M² x² / Q²) F₂ - F_L` instead, so
`R^{D(4)}` is not `σ_L / σ_T` there. -/
def longitudinalRatioD4 (F2 FL : ℝ) (_h : F2 - FL ≠ 0) : ℝ :=
  FL / (F2 - FL)

lemma longitudinalRatioD4_def (F2 FL : ℝ) (h : F2 - FL ≠ 0) :
    longitudinalRatioD4 F2 FL h = FL / (F2 - FL) := (rfl)

/-- **`R^{D(4)} = σ_L / σ_T` for a massless target.** For structure functions `F₁`, `F₂`, `F₃` of
a helicity matrix `H` at target mass zero and `x ≠ 0`, the ratio of
`F_L^{exact} = F₂ - 2 x F₁` is the longitudinal diagonal entry `σ_L` of `H` divided by the
transverse average `F₁ = (σ₊ + σ₋) / 2`. The denominator of the ratio is `2 x F₁`, so the
hypothesis `h` is `F₁ ≠ 0`. -/
theorem longitudinalRatioD4_FLExact_eq_div {H : HelicityMatrix} {x Q2 F1 F2 F3 : ℝ}
    (hH : IsHelicityMatrixOf H 0 x Q2 F1 F2 F3) (hx : x ≠ 0)
    (h : F2 - FLExact 0 x Q2 F1 F2 ≠ 0) :
    longitudinalRatioD4 F2 (FLExact 0 x Q2 F1 F2) h = H.mat idxLong idxLong / F1 := by
  have hden : F2 - FLExact 0 x Q2 F1 F2 = 2 * x * F1 := by
    rw [FLExact_def]
    ring
  rw [longitudinalRatioD4_def, hden, ← hH.long, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hx)]

/-- **`R^{D(4)} ≥ 0`** whenever `0 ≤ F_L ≤ F₂`, the bounds of `FLD4_mem_Icc_F2D4`. -/
theorem longitudinalRatioD4_nonneg {F2 FL : ℝ} (h : F2 - FL ≠ 0) (h0 : 0 ≤ FL) (h1 : FL ≤ F2) :
    0 ≤ longitudinalRatioD4 F2 FL h := by
  rw [longitudinalRatioD4_def]
  exact div_nonneg h0 (sub_nonneg.2 h1)

/-- **`R^{D(4)} ∉ (-1, 0)`** whenever `F_L ≥ 0` and `F₂ ≥ 0`, the bounds of `FLD4_mem_Icc` and
`F2D4_nonneg` at any target mass: the ratio is non-negative if `F_L < F₂` and at most `-1` if
`F_L > F₂`. -/
theorem longitudinalRatioD4_nonneg_or_le_neg_one {F2 FL : ℝ} (h : F2 - FL ≠ 0) (h0 : 0 ≤ FL)
    (h2 : 0 ≤ F2) : 0 ≤ longitudinalRatioD4 F2 FL h ∨ longitudinalRatioD4 F2 FL h ≤ -1 := by
  rw [longitudinalRatioD4_def]
  rcases h.lt_or_gt with hlt | hgt
  · exact Or.inr ((div_le_iff_of_neg hlt).2 (by linarith))
  · exact Or.inl (div_nonneg h0 hgt.le)

/-- **`F_L` from `R^{D(4)}` and `F₂`.** `F_L (1 + R) = R F₂`: the ratio fixes the fraction
`F_L / F₂ = R / (1 + R)`. -/
theorem FL_mul_one_add_longitudinalRatioD4 {F2 FL : ℝ} (h : F2 - FL ≠ 0) :
    FL * (1 + longitudinalRatioD4 F2 FL h) = longitudinalRatioD4 F2 FL h * F2 := by
  rw [longitudinalRatioD4_def]
  field_simp
  ring

/-! ## Positivity of the diffractive structure functions -/

section Positivity

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} {g : Bilin V} {K : DisKinematics V} {e : V} {w : HadronicTensorDensity V ν}
  {mY : Ω → ℝ} {MYmax M : ℝ}

/-- **Positivity of the restricted tensor is the existence of its helicity matrix.** Let the
diffractive hadronic tensor with dissociation bound `M_Y^max` be covariant, conserved and
symmetric, as it is under the hypothesis of `assumptions_hadronicTensorD4`, in the physical
region `Q² > 0`, `x > 0` with target mass `M`, and let `e` be an admissible spectator. Then the
tensor is non-negative on every vector exactly when `(F₁^{D(4)}, F₂^{D(4)}, 0)` are the
structure functions of a positive-semidefinite photon-helicity matrix
(`Inclusive.forall_apply_self_nonneg_iff_exists_isHelicityMatrixOf`). -/
theorem forall_hadronicTensorD4_apply_self_nonneg_iff_exists_isHelicityMatrixOf
    (hW : Assumptions g K (hadronicTensorD4 w mY MYmax)) (hSymm : g.IsSymm)
    (hQ2 : 0 < K.Q2 g) (hx : 0 < K.xBj g) (hM : g K.p K.p = M ^ 2)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) :
    (∀ v, 0 ≤ hadronicTensorD4 w mY MYmax v v) ↔
      ∃ H, IsHelicityMatrixOf H M (K.xBj g) (K.Q2 g) (F1D4 g e w mY MYmax)
        (F2D4 g K e w mY MYmax) 0 := by
  have hqq := (Tensors.Hadronic.q_sq_ne_zero_iff g K).mpr hQ2.ne'
  have hspec : ∀ u : V, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0 := by
    intro u huq huT
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hS.definite u huT huq hu).le
  have hF2 : structureF2 g K (Tensors.Hadronic.projectedF2Coeff g K e
      (hadronicTensorD4 w mY MYmax)) = F2D4 g K e w mY MYmax := by
    rw [F2D4_def, projectedF2_apply, structureF2]
  rw [Inclusive.forall_apply_self_nonneg_iff_exists_isHelicityMatrixOf g K hSymm hQ2 hx hM hspec
    hqe hTe (hS.definite e hTe hqe he)
    (isF1F2Decomposition_hadronicTensorD4 hW hSymm hqq hS hqe hTe he), hF2]

/-- **`F₂^{D(4)} ≥ 0`.** In the physical region, positivity of the restricted tensor makes
`F₂^{D(4)}` non-negative, since `(1 + 4 M² x² / Q²) F₂^{D(4)}` is `2 x` times the sum of the
longitudinal and the transverse absorption cross sections. -/
theorem F2D4_nonneg (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hpos : ∀ v, 0 ≤ hadronicTensorD4 w mY MYmax v v) (hSymm : g.IsSymm) (hQ2 : 0 < K.Q2 g)
    (hx : 0 < K.xBj g) (hM : g K.p K.p = M ^ 2) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    0 ≤ F2D4 g K e w mY MYmax := by
  obtain ⟨H, hH⟩ := (forall_hadronicTensorD4_apply_self_nonneg_iff_exists_isHelicityMatrixOf
    hW hSymm hQ2 hx hM hS hqe hTe he).1 hpos
  exact hH.F2_nonneg hx.le hQ2.le

/-- **`0 ≤ F_L^{D(4)} ≤ (1 + 4 M² x² / Q²) F₂^{D(4)}`.** In the physical region, positivity of
the restricted tensor bounds `F_L^{D(4)}`, which is `2 x σ_L`, below by zero and above by
`(1 + 4 M² x² / Q²) F₂^{D(4)} = 2 x (σ_L + σ_T)`. The massless instance is `FLD4_mem_Icc_F2D4`. -/
theorem FLD4_mem_Icc (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hpos : ∀ v, 0 ≤ hadronicTensorD4 w mY MYmax v v) (hSymm : g.IsSymm) (hQ2 : 0 < K.Q2 g)
    (hx : 0 < K.xBj g) (hM : g K.p K.p = M ^ 2) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    FLD4 g K w mY MYmax ∈
      Icc 0 ((1 + 4 * M ^ 2 * K.xBj g ^ 2 / K.Q2 g) * F2D4 g K e w mY MYmax) := by
  obtain ⟨H, hH⟩ := (forall_hadronicTensorD4_apply_self_nonneg_iff_exists_isHelicityMatrixOf
    hW hSymm hQ2 hx hM hS hqe hTe he).1 hpos
  have hqq := (Tensors.Hadronic.q_sq_ne_zero_iff g K).mpr hQ2.ne'
  have hpq := K.pq_ne_zero_of_xBj_ne_zero g hx.ne'
  have hTT := Tensors.Hadronic.pTransverse_self_pos g K hSymm hQ2 hpq (hM ▸ sq_nonneg M)
  rw [FLD4_eq_FLExact hW hSymm hqq hpq hM hTT.ne' hS hqe hTe he]
  refine ⟨hH.FLExact_nonneg hx.le, ?_⟩
  rw [FLExact_def]
  have := mul_nonneg (mul_nonneg zero_le_two hx.le) hH.F1_nonneg
  linarith

/-- **`0 ≤ F_L^{D(4)} ≤ F₂^{D(4)}` for a massless target**: the instance `M = 0` of
`FLD4_mem_Icc`. -/
theorem FLD4_mem_Icc_F2D4 (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hpos : ∀ v, 0 ≤ hadronicTensorD4 w mY MYmax v v) (hSymm : g.IsSymm) (hQ2 : 0 < K.Q2 g)
    (hx : 0 < K.xBj g) (hM : g K.p K.p = 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    FLD4 g K w mY MYmax ∈ Icc 0 (F2D4 g K e w mY MYmax) := by
  simpa using FLD4_mem_Icc hW hpos hSymm hQ2 hx (M := 0) (by rw [hM]; ring) hS hqe hTe he

/-- **`R^{D(4)} ≥ 0` for the diffractive structure functions of a massless target.** In the
physical region, positivity of the restricted tensor makes the ratio of `F_L^{D(4)}` and
`F₂^{D(4)}` non-negative (`FLD4_mem_Icc_F2D4`) wherever it is defined (`hden`). -/
theorem longitudinalRatioD4_F2D4_FLD4_nonneg (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hpos : ∀ v, 0 ≤ hadronicTensorD4 w mY MYmax v v) (hSymm : g.IsSymm) (hQ2 : 0 < K.Q2 g)
    (hx : 0 < K.xBj g) (hM : g K.p K.p = 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0)
    (hden : F2D4 g K e w mY MYmax - FLD4 g K w mY MYmax ≠ 0) :
    0 ≤ longitudinalRatioD4 (F2D4 g K e w mY MYmax) (FLD4 g K w mY MYmax) hden :=
  have h := FLD4_mem_Icc_F2D4 hW hpos hSymm hQ2 hx hM hS hqe hTe he
  longitudinalRatioD4_nonneg hden h.1 h.2

/-- **`R^{D(4)} ∉ (-1, 0)` for the diffractive structure functions at any target mass.** In the
physical region, positivity of the restricted tensor makes `F_L^{D(4)}` and `F₂^{D(4)}`
non-negative (`FLD4_mem_Icc`, `F2D4_nonneg`), so their ratio, wherever it is defined (`hden`),
is either non-negative or at most `-1`. -/
theorem longitudinalRatioD4_F2D4_FLD4_nonneg_or_le_neg_one
    (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hpos : ∀ v, 0 ≤ hadronicTensorD4 w mY MYmax v v) (hSymm : g.IsSymm) (hQ2 : 0 < K.Q2 g)
    (hx : 0 < K.xBj g) (hM : g K.p K.p = M ^ 2) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0)
    (hden : F2D4 g K e w mY MYmax - FLD4 g K w mY MYmax ≠ 0) :
    0 ≤ longitudinalRatioD4 (F2D4 g K e w mY MYmax) (FLD4 g K w mY MYmax) hden ∨
      longitudinalRatioD4 (F2D4 g K e w mY MYmax) (FLD4 g K w mY MYmax) hden ≤ -1 :=
  longitudinalRatioD4_nonneg_or_le_neg_one hden
    (FLD4_mem_Icc hW hpos hSymm hQ2 hx hM hS hqe hTe he).1
    (F2D4_nonneg hW hpos hSymm hQ2 hx hM hS hqe hTe he)

end Positivity

/-! ## Separation of `F₂^{D(4)}` and `F_L^{D(4)}` from two inelasticities -/

/-- The matrix of the coefficients of `(F₂^{D(4)}, F_L^{D(4)})` in `σ_r^{D(4)}` at two
inelasticities `y i`: row `i` is `(1, -y_i² / Y₊(y_i))` (`separationMatrixD4_mulVec`). -/
def separationMatrixD4 (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i => ![1, -(y i ^ 2 / Yplus (y i))]

@[simp] lemma separationMatrixD4_apply (y : Fin 2 → ℝ) (i j : Fin 2) :
    separationMatrixD4 y i j = ![1, -(y i ^ 2 / Yplus (y i))] j := (rfl)

/-- Row `i` of the separation matrix applied to `(F₂, F_L)` is `σ_r^{D(4)}` at `y i`. -/
theorem separationMatrixD4_mulVec (y F : Fin 2 → ℝ) (i : Fin 2) :
    (separationMatrixD4 y).mulVec F i = reducedCrossSectionD4 (y i) (F 0) (F 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, separationMatrixD4_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, reducedCrossSectionD4_def]
  ring

/-- **The determinant of the two-inelasticity system**:
`2 (y₀ - y₁)(y₀ + y₁ - y₀ y₁) / (Y₊(y₀) Y₊(y₁))`. -/
theorem det_separationMatrixD4 (y : Fin 2 → ℝ) :
    (separationMatrixD4 y).det =
      2 * (y 0 - y 1) * (y 0 + y 1 - y 0 * y 1) / (Yplus (y 0) * Yplus (y 1)) := by
  have h0 := Yplus_ne_zero (y 0)
  have h1 := Yplus_ne_zero (y 1)
  rw [Matrix.det_fin_two]
  simp only [separationMatrixD4_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [Inclusive.Yplus_def, Inclusive.Yplus_def]
  ring

/-- **The non-vanishing condition**: the two-inelasticity system is non-singular exactly when
`y₀ ≠ y₁` and `y₀ + y₁ ≠ y₀ y₁`. The second condition is `(1 - y₀)(1 - y₁) ≠ 1`. -/
theorem det_separationMatrixD4_ne_zero_iff (y : Fin 2 → ℝ) :
    (separationMatrixD4 y).det ≠ 0 ↔ y 0 ≠ y 1 ∧ y 0 + y 1 ≠ y 0 * y 1 := by
  rw [det_separationMatrixD4]
  simp [Yplus_ne_zero, sub_eq_zero]

/-- Two distinct inelasticities in the physical range `[0, 1]` give a non-singular system. -/
theorem det_separationMatrixD4_ne_zero_of_mem_Icc {y : Fin 2 → ℝ} (hy0 : y 0 ∈ Icc 0 1)
    (hy1 : y 1 ∈ Icc 0 1) (hne : y 0 ≠ y 1) : (separationMatrixD4 y).det ≠ 0 := by
  refine (det_separationMatrixD4_ne_zero_iff y).2 ⟨hne, fun h => hne ?_⟩
  have ha : 0 ≤ y 0 * (1 - y 1) := mul_nonneg hy0.1 (sub_nonneg.2 hy1.2)
  have hb : y 1 = 0 := by linarith [hy1.1]
  have hc : y 0 = 0 := by rw [hb] at h; linarith
  rw [hb, hc]

/-- **`σ_r^{D(4)}` at two inelasticities determines `(F₂^{D(4)}, F_L^{D(4)})` exactly when the
system is non-singular**: the map sending `(F₂, F_L)` to the two reduced cross sections is
injective if and only if `y₀ ≠ y₁` and `y₀ + y₁ ≠ y₀ y₁`. -/
theorem injective_reducedCrossSectionD4_iff (y : Fin 2 → ℝ) :
    Function.Injective (fun F : Fin 2 → ℝ => fun i => reducedCrossSectionD4 (y i) (F 0) (F 1)) ↔
      y 0 ≠ y 1 ∧ y 0 + y 1 ≠ y 0 * y 1 := by
  have h : (fun F : Fin 2 → ℝ => fun i => reducedCrossSectionD4 (y i) (F 0) (F 1)) =
      (separationMatrixD4 y).mulVec :=
    funext fun F => funext fun i => (separationMatrixD4_mulVec y F i).symm
  rw [h, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_separationMatrixD4_ne_zero_iff]

/-- **Separation of `F₂^{D(4)}` and `F_L^{D(4)}`.** At fixed `β`, `Q²`, `ξ`, `t`, if the
two-inelasticity system is non-singular, two pairs `(F₂, F_L)` with the same reduced cross
sections at both inelasticities are equal. -/
theorem F2_eq_and_FL_eq_of_forall_reducedCrossSectionD4_eq {y : Fin 2 → ℝ}
    (hdet : (separationMatrixD4 y).det ≠ 0) {F2 FL F2' FL' : ℝ}
    (h : ∀ i, reducedCrossSectionD4 (y i) F2 FL = reducedCrossSectionD4 (y i) F2' FL') :
    F2 = F2' ∧ FL = FL' := by
  have hinj := (injective_reducedCrossSectionD4_iff y).2
    ((det_separationMatrixD4_ne_zero_iff y).1 hdet)
  have := hinj (a₁ := ![F2, FL]) (a₂ := ![F2', FL']) (funext fun i => by simpa using h i)
  exact ⟨congrFun this 0, congrFun this 1⟩

/-- **Existence and uniqueness of the separated structure functions.** If the two-inelasticity
system is non-singular, then for any two values `σ i` there is exactly one pair
`(F₂, F_L) = (F 0, F 1)` whose reduced cross section at each `y i` is `σ i`. -/
theorem existsUnique_reducedCrossSectionD4_eq {y : Fin 2 → ℝ}
    (hdet : (separationMatrixD4 y).det ≠ 0) (σ : Fin 2 → ℝ) :
    ∃! F : Fin 2 → ℝ, ∀ i, reducedCrossSectionD4 (y i) (F 0) (F 1) = σ i := by
  have hU : IsUnit (separationMatrixD4 y) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨F, hF, hu⟩ := Function.Bijective.existsUnique
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hU, Matrix.mulVec_surjective_iff_isUnit.2 hU⟩ σ
  refine ⟨F, fun i => by rw [← separationMatrixD4_mulVec, hF], fun F' hF' => hu F' ?_⟩
  exact funext fun i => by rw [separationMatrixD4_mulVec, hF']

end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
