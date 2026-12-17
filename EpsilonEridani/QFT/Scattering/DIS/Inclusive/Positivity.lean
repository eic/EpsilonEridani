/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.CrossSection
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.StructureFunctions
public import EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef

/-!
# Positivity of the inclusive structure functions from the helicity matrix

The forward virtual-boson–nucleon amplitude of an unpolarised target, written in the helicity
basis `(+1, 0, -1)` of the exchanged current, is a `3 × 3` positive-semidefinite matrix: its
diagonal entries are the absorption cross sections `σ₊`, `σ_L`, `σ₋` of the three current
polarisations, and positive semidefiniteness is the statement that every polarisation state of
the current is absorbed with non-negative probability. In terms of the dimensionless structure
functions, exactly in the target mass `M`,

  `σ₊ = F₁ - √(1 + γ²) F₃ / 2`,  `σ₋ = F₁ + √(1 + γ²) F₃ / 2`,  `2 x σ_L = F_L^{exact}`,

with `γ² = 4 M² x² / Q²` and `F_L^{exact} = (1 + γ²) F₂ - 2 x F₁` (`Tensors.Longitudinal.FLExact`).
The factor `√(1 + γ²) = |𝐪| / ν` in the target rest frame is the size of the parity-odd structure
`ε(e₁, e₂, p, q) / (p·q)` on the two transverse polarisation directions; at `M = 0` it is `1`.

This module bundles that matrix as `HelicityMatrix`, records the identification of its diagonal
entries with the structure functions as the predicate `IsHelicityMatrixOf`, and derives the
positivity constraints on `F₁`, `F₂`, `F₃` and `F_L^{exact}` from positive semidefiniteness
alone, as theorems rather than assumptions.

## Main results

* `IsHelicityMatrixOf.unique`: the helicity matrix determines the structure functions
  (`IsHelicityMatrixOf.F1_eq`, `IsHelicityMatrixOf.one_add_gammaSq_mul_F2_eq`,
  `IsHelicityMatrixOf.F3_eq`).
* `IsHelicityMatrixOf.F1_nonneg`, `IsHelicityMatrixOf.abs_F3_le_two_mul_F1`,
  `IsHelicityMatrixOf.FLExact_nonneg`, `IsHelicityMatrixOf.F2_nonneg`: the bounds
  `F₁ ≥ 0`, `|F₃| ≤ 2 F₁` (sharpened by the factor `√(1 + γ²)` in
  `IsHelicityMatrixOf.sqrt_mul_abs_F3_le_two_mul_F1`), `F_L^{exact} ≥ 0` and `F₂ ≥ 0`.
* `IsHelicityMatrixOf.two_mul_mul_F1_le`: `2 x F₁ ≤ (1 + 4 M² x² / Q²) F₂`, which is
  `F_L^{exact} ≥ 0` rewritten. It is strictly weaker than the Callan-Gross relation
  (`exists_isHelicityMatrixOf_iff_of_isCallanGross`,
  `exists_isHelicityMatrixOf_and_not_isCallanGross`).
* `exists_isHelicityMatrixOf_iff`: the bounds are complete. A triple `(F₁, F₂, F₃)` is
  represented by some positive-semidefinite helicity matrix exactly when
  `√(1 + γ²) |F₃| ≤ 2 F₁` and `F_L^{exact} ≥ 0`.
* `IsHelicityMatrixOf.sq_apply_plus_minus_le`, `IsHelicityMatrixOf.two_mul_mul_sq_apply_long_le`
  and its instances `IsHelicityMatrixOf.two_mul_mul_sq_apply_plus_long_le`,
  `IsHelicityMatrixOf.two_mul_mul_sq_apply_minus_long_le`: the Cauchy-Schwarz bounds on the
  interference entries — the helicity-flip one in terms of the transverse absorption cross
  sections, and the transverse-longitudinal ones, stated once in the row index, in terms of
  `F_L^{exact}`.
* `IsHelicityMatrixOf.crossSectionBracket_nonneg`: the cross-section bracket of
  `Inclusive.CrossSection` is non-negative throughout the physical region
  `1 - y - M² x² y² / Q² ≥ 0`, for either sign of the parity-odd term. It is a non-negative
  combination of `σ₊`, `σ₋` and `σ_L`
  (`IsHelicityMatrixOf.one_add_gammaSq_mul_crossSectionBracket_eq`).
* `IsHelicityMatrixOf.dSigmaDxDQ2_nonneg`, `IsHelicityMatrixOf.reducedCrossSection_nonneg`: the
  corresponding statements that the inclusive cross section and the reduced cross section are
  non-negative.
* `forall_apply_self_nonneg_iff_exists_isHelicityMatrixOf`: for a parity-even hadronic tensor in
  the transverse basis of `Tensors.Hadronic`, positivity of the tensor on every vector is
  equivalent to the existence of a positive-semidefinite helicity matrix for its structure
  functions with `F₃ = 0`. This derives the transverse and longitudinal identifications of the
  diagonal entries from the tensor.
* `IsF1F2Decomposition.forall_apply_self_nonneg_iff_projectedF1_nonneg_and_projectedFL_nonneg`
  gives the same positivity test directly in terms of the two measured absorptions.

## Conventions

The diagonal entries are the absorption cross sections divided by a common positive flux factor
(the Hand normalisation of the virtual-photon flux, which is convention dependent); the
identifications with the structure functions above are equalities of these normalised entries,
and the flux factor drops out of every bound below.

The matrix is taken real, as in `Particles.Parton.PDF.SpinDensity`. Here this is a restriction
rather than a consequence of time reversal: the off-diagonal entries of the forward boson–nucleon
matrix (for example the `(+1, 0)` interference behind `σ_LT`) are complex in general. The
diagonal bounds are unaffected, while the interference bounds (`sq_apply_plus_minus_le`,
`two_mul_mul_sq_apply_long_le`, `two_mul_mul_sq_apply_plus_long_le`,
`two_mul_mul_sq_apply_minus_long_le`) cover real interference amplitudes only; the complex
case is `Matrix.PosSemidef.normSq_le`. The structure functions are
the dimensionless ones of `Inclusive.CrossSection`, with `F₂` in the physical normalisation of
`Tensors.Longitudinal.structureF2`. The sign attaching `-F₃` to helicity `+1` is a convention for
the orientation of the transverse plane; every bound below is symmetric under `F₃ ↦ -F₃`.

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press
  (2004), ch. 4.
* Particle Data Group, *Review of Particle Physics*, section "Structure functions".
* L. N. Hand, *Experimental investigation of pion electroproduction*, Phys. Rev. **129** (1963)
  1834, for the virtual-photon absorption cross sections.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Inclusive

open Tensors.Longitudinal (FL FLExact IsCallanGross one_le_sqrt_one_add_gammaSq structureF2)

/-!
## The helicity matrix
-/

/-- The forward virtual-boson–nucleon helicity-amplitude matrix of an unpolarised target, at one
value of `(x, Q²)`, in the helicity basis `(+1, 0, -1)` of the exchanged current
(`HelicityMatrix.idxPlus`, `HelicityMatrix.idxLong`, `HelicityMatrix.idxMinus`). Its diagonal
entries are the absorption cross sections of the three current polarisations; the only field
beyond the matrix is positive semidefiniteness, which is what the probability interpretation of
the amplitudes provides. -/
@[ext]
structure HelicityMatrix where
  /-- The matrix of forward helicity amplitudes, in the basis `(+1, 0, -1)`. -/
  mat : Matrix (Fin 3) (Fin 3) ℝ
  /-- Positive semidefiniteness of the forward helicity amplitudes. -/
  posSemidef : mat.PosSemidef

namespace HelicityMatrix

/-- Basis index of current helicity `+1`. -/
def idxPlus : Fin 3 := 0

/-- Basis index of current helicity `0`, the longitudinal polarisation. -/
def idxLong : Fin 3 := 1

/-- Basis index of current helicity `-1`. -/
def idxMinus : Fin 3 := 2

lemma idxPlus_def : idxPlus = 0 := (rfl)

lemma idxLong_def : idxLong = 1 := (rfl)

lemma idxMinus_def : idxMinus = 2 := (rfl)

/-- The diagonal helicity matrix with non-negative absorption cross sections `d`. -/
def diagonal (d : Fin 3 → ℝ) (hd : 0 ≤ d) : HelicityMatrix where
  mat := Matrix.diagonal d
  posSemidef := Matrix.PosSemidef.diagonal hd

@[simp] lemma diagonal_mat (d : Fin 3 → ℝ) (hd : 0 ≤ d) :
    (diagonal d hd).mat = Matrix.diagonal d := (rfl)

end HelicityMatrix

open HelicityMatrix

/-!
## Identification with the structure functions
-/

/-- The diagonal entries of the helicity matrix `H` are the absorption cross sections of the
structure functions `F₁`, `F₂`, `F₃` at target mass `M`, Bjorken variable `x` and virtuality
`Q²`:
`σ₊ = F₁ - √(1 + γ²) F₃ / 2`, `σ₋ = F₁ + √(1 + γ²) F₃ / 2` and `2 x σ_L = F_L^{exact}`, with
`γ² = 4 M² x² / Q²`. The off-diagonal interference entries are not constrained. -/
structure IsHelicityMatrixOf (H : HelicityMatrix) (M x Q2 F1 F2 F3 : ℝ) : Prop where
  /-- The helicity `+1` absorption cross section. -/
  plus : H.mat idxPlus idxPlus = F1 - Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F3 / 2
  /-- The helicity `-1` absorption cross section. -/
  minus : H.mat idxMinus idxMinus = F1 + Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F3 / 2
  /-- The longitudinal absorption cross section. -/
  long : 2 * x * H.mat idxLong idxLong = FLExact M x Q2 F1 F2

namespace IsHelicityMatrixOf

variable {H : HelicityMatrix} {M x Q2 F1 F2 F3 : ℝ}

/-- `F₁` is the average of the two transverse absorption cross sections. -/
lemma F1_eq (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) :
    F1 = (H.mat idxPlus idxPlus + H.mat idxMinus idxMinus) / 2 := by
  rw [h.plus, h.minus]
  ring

/-- `√(1 + γ²) F₃` is the difference of the two transverse absorption cross sections. -/
lemma sqrt_mul_F3_eq (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) :
    Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F3
      = H.mat idxMinus idxMinus - H.mat idxPlus idxPlus := by
  rw [h.plus, h.minus]
  ring

/-- At non-negative virtuality, `F₃` is the difference of the two transverse absorption cross
sections divided by `√(1 + γ²)`. -/
lemma F3_eq (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hQ2 : 0 ≤ Q2) :
    F3 = (H.mat idxMinus idxMinus - H.mat idxPlus idxPlus)
      / Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) := by
  rw [← h.sqrt_mul_F3_eq, mul_div_cancel_left₀ _
    (zero_lt_one.trans_le (one_le_sqrt_one_add_gammaSq M x hQ2)).ne']

/-- `(1 + γ²) F₂` is `2 x` times the sum of the longitudinal absorption cross section and `F₁`. -/
lemma one_add_gammaSq_mul_F2_eq (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) :
    (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F2 = 2 * x * (H.mat idxLong idxLong + F1) := by
  have hlong := h.long
  rw [Tensors.Longitudinal.FLExact_def] at hlong
  linarith

/-- **The structure functions are determined by the helicity matrix.** At non-negative
virtuality, two triples of structure functions represented by the same helicity matrix are
equal. -/
theorem unique (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) {F1' F2' F3' : ℝ}
    (h' : IsHelicityMatrixOf H M x Q2 F1' F2' F3') (hQ2 : 0 ≤ Q2) :
    F1 = F1' ∧ F2 = F2' ∧ F3 = F3' := by
  have hF1 : F1 = F1' := by rw [h.F1_eq, h'.F1_eq]
  have hpos : (1 + 4 * M ^ 2 * x ^ 2 / Q2) ≠ 0 := by positivity
  refine ⟨hF1, mul_left_cancel₀ hpos ?_, by rw [h.F3_eq hQ2, h'.F3_eq hQ2]⟩
  rw [h.one_add_gammaSq_mul_F2_eq, h'.one_add_gammaSq_mul_F2_eq, hF1]

/-- **`F₁ ≥ 0`**, from the non-negativity of the two transverse absorption cross sections. -/
theorem F1_nonneg (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) : 0 ≤ F1 := by
  rw [h.F1_eq]
  have hp := H.posSemidef.diag_nonneg (i := idxPlus)
  have hm := H.posSemidef.diag_nonneg (i := idxMinus)
  positivity

/-- **The parity-odd structure function is bounded by the parity-even one**, exactly in the
target mass: `√(1 + γ²) |F₃| ≤ 2 F₁`, from the non-negativity of each transverse absorption
cross section separately. -/
theorem sqrt_mul_abs_F3_le_two_mul_F1 (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) :
    Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * |F3| ≤ 2 * F1 := by
  have hp := H.posSemidef.diag_nonneg (i := idxPlus)
  have hm := H.posSemidef.diag_nonneg (i := idxMinus)
  rw [h.plus] at hp
  rw [h.minus] at hm
  rw [← abs_of_nonneg (Real.sqrt_nonneg (1 + 4 * M ^ 2 * x ^ 2 / Q2)), ← abs_mul, abs_le]
  constructor <;> linarith

/-- **`|F₃| ≤ 2 F₁`.** The parity-odd structure function cannot exceed twice `F₁`; at finite
target mass this is weakened from `sqrt_mul_abs_F3_le_two_mul_F1` by `√(1 + γ²) ≥ 1`. -/
theorem abs_F3_le_two_mul_F1 (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hQ2 : 0 ≤ Q2) :
    |F3| ≤ 2 * F1 :=
  le_trans (le_mul_of_one_le_left (abs_nonneg F3) (one_le_sqrt_one_add_gammaSq M x hQ2))
    h.sqrt_mul_abs_F3_le_two_mul_F1

/-- **`F_L^{exact} ≥ 0`**, from the non-negativity of the longitudinal absorption cross
section. -/
theorem FLExact_nonneg (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hx : 0 ≤ x) :
    0 ≤ FLExact M x Q2 F1 F2 := by
  rw [← h.long]
  have := H.posSemidef.diag_nonneg (i := idxLong)
  positivity

/-- **`2 x F₁ ≤ (1 + 4 M² x² / Q²) F₂`**, the non-negativity of the longitudinal absorption
cross section written in `F₁` and `F₂`. -/
theorem two_mul_mul_F1_le (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hx : 0 ≤ x) :
    2 * x * F1 ≤ (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F2 := by
  have := h.FLExact_nonneg hx
  rw [Tensors.Longitudinal.FLExact_def] at this
  linarith

/-- **`F₂ ≥ 0`.** Since `F₁ ≥ 0`, the longitudinal bound `two_mul_mul_F1_le` forces `F₂` to be
non-negative. -/
theorem F2_nonneg (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hx : 0 ≤ x) (hQ2 : 0 ≤ Q2) :
    0 ≤ F2 := by
  have hle := h.two_mul_mul_F1_le hx
  have hF1 := h.F1_nonneg
  have hpos : 0 < 1 + 4 * M ^ 2 * x ^ 2 / Q2 := by positivity
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hle) hpos

/-- **Cauchy-Schwarz for the helicity-flip interference.** The square of the `(+1, -1)` entry of
the helicity matrix is bounded by the product of the transverse absorption cross sections,
`F₁² - (1 + γ²) F₃² / 4`. -/
theorem sq_apply_plus_minus_le (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hQ2 : 0 ≤ Q2) :
    H.mat idxPlus idxMinus ^ 2 ≤ F1 ^ 2 - (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F3 ^ 2 / 4 := by
  have hs : Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) ^ 2 = 1 + 4 * M ^ 2 * x ^ 2 / Q2 :=
    Real.sq_sqrt (by positivity)
  have hcs := H.posSemidef.sq_apply_le idxPlus idxMinus
  rw [h.plus, h.minus] at hcs
  linear_combination hcs - F3 ^ 2 / 4 * hs

/-- **Cauchy-Schwarz for the transverse-longitudinal interference, in the row index.** `2 x`
times the square of the entry of the helicity matrix in row `i` and the longitudinal column
is bounded by `2 x` times the product of the absorption cross section `σ_i` of row `i` and the
longitudinal one `σ_L`, written `H.mat i i * F_L^{exact}` since `2 x σ_L = F_L^{exact}`. It is
stated with no division by `x`, so that it applies without `x ≠ 0`. -/
theorem two_mul_mul_sq_apply_long_le (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hx : 0 ≤ x)
    (i : Fin 3) :
    2 * x * H.mat i idxLong ^ 2 ≤ H.mat i i * FLExact M x Q2 F1 F2 := by
  have hcs := H.posSemidef.sq_apply_le i idxLong
  calc 2 * x * H.mat i idxLong ^ 2
      ≤ 2 * x * (H.mat i i * H.mat idxLong idxLong) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two hx)
    _ = H.mat i i * (2 * x * H.mat idxLong idxLong) := by ring
    _ = H.mat i i * FLExact M x Q2 F1 F2 := by rw [h.long]

/-- **Cauchy-Schwarz for the transverse-longitudinal interference.** `2 x` times the square of
the `(+1, 0)` entry of the helicity matrix, behind `σ_LT`, is bounded by `2 x` times the product
of the `+1` transverse and the longitudinal absorption cross sections, `2 x σ₊ σ_L`, written
`(F₁ - √(1 + γ²) F₃ / 2) F_L^{exact}`. It is stated with no division by `x`, so that it applies
without `x ≠ 0`. -/
theorem two_mul_mul_sq_apply_plus_long_le (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3)
    (hx : 0 ≤ x) :
    2 * x * H.mat idxPlus idxLong ^ 2
      ≤ (F1 - Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F3 / 2) * FLExact M x Q2 F1 F2 := by
  simpa [h.plus] using h.two_mul_mul_sq_apply_long_le hx idxPlus

/-- **Cauchy-Schwarz for the transverse-longitudinal interference of the other helicity.**
`2 x` times the square of the `(-1, 0)` entry of the helicity matrix is bounded by `2 x` times
the product of the `-1` transverse and the longitudinal absorption cross sections, `2 x σ₋ σ_L`,
written `(F₁ + √(1 + γ²) F₃ / 2) F_L^{exact}`. As above, it is stated with no division by
`x`. -/
theorem two_mul_mul_sq_apply_minus_long_le (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3)
    (hx : 0 ≤ x) :
    2 * x * H.mat idxMinus idxLong ^ 2
      ≤ (F1 + Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * F3 / 2) * FLExact M x Q2 F1 F2 := by
  simpa [h.minus] using h.two_mul_mul_sq_apply_long_le hx idxMinus

end IsHelicityMatrixOf

/-!
## Completeness of the bounds
-/

/-- **The positivity bounds are complete.** At positive `x`, a triple of structure functions is
represented by a positive-semidefinite helicity matrix exactly when `√(1 + γ²) |F₃| ≤ 2 F₁`
and `F_L^{exact} ≥ 0`; a diagonal matrix then suffices. -/
theorem exists_isHelicityMatrixOf_iff {M x Q2 F1 F2 F3 : ℝ} (hx : 0 < x) :
    (∃ H, IsHelicityMatrixOf H M x Q2 F1 F2 F3) ↔
      Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * |F3| ≤ 2 * F1 ∧ 0 ≤ FLExact M x Q2 F1 F2 := by
  refine ⟨fun ⟨H, h⟩ => ⟨h.sqrt_mul_abs_F3_le_two_mul_F1, h.FLExact_nonneg hx.le⟩,
    fun ⟨h3, hL⟩ => ?_⟩
  set r := Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h3' : |r * F3| ≤ 2 * F1 := by rwa [abs_mul, abs_of_nonneg hr]
  obtain ⟨h3l, h3r⟩ := abs_le.mp h3'
  let d : Fin 3 → ℝ := ![F1 - r * F3 / 2, FLExact M x Q2 F1 F2 / (2 * x), F1 + r * F3 / 2]
  have hd : 0 ≤ d := by
    intro i
    fin_cases i
    · simpa [d] using (by linarith : 0 ≤ F1 - r * F3 / 2)
    · simpa [d] using (by positivity : 0 ≤ FLExact M x Q2 F1 F2 / (2 * x))
    · simpa [d] using (by linarith : 0 ≤ F1 + r * F3 / 2)
  refine ⟨HelicityMatrix.diagonal d hd, ⟨?_, ?_, ?_⟩⟩
  · simp [idxPlus_def, d, r]
  · simp [idxMinus_def, d, r]
  · simp only [diagonal_mat, idxLong_def, Matrix.diagonal_apply_eq, d]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp

/-- **Callan-Gross implies the longitudinal bound.** Under the Callan-Gross relation, at positive
`x` and non-negative `Q²`, a triple of structure functions is represented by a
positive-semidefinite helicity matrix exactly when `√(1 + γ²) |F₃| ≤ 2 F₁`: the longitudinal
entry is the non-negative target-mass term. -/
theorem exists_isHelicityMatrixOf_iff_of_isCallanGross {M x Q2 F1 F2 F3 : ℝ} (hx : 0 < x)
    (hQ2 : 0 ≤ Q2) (hCG : IsCallanGross x F1 F2) :
    (∃ H, IsHelicityMatrixOf H M x Q2 F1 F2 F3) ↔
      Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) * |F3| ≤ 2 * F1 := by
  rw [exists_isHelicityMatrixOf_iff hx, and_iff_left_iff_imp]
  intro h3
  have hF1 : 0 ≤ F1 := by
    have := mul_nonneg (Real.sqrt_nonneg (1 + 4 * M ^ 2 * x ^ 2 / Q2)) (abs_nonneg F3)
    linarith
  rw [Tensors.Longitudinal.FLExact_eq_targetMassTerm_of_isCallanGross M x Q2 F1 F2 hCG,
    (Tensors.Longitudinal.isCallanGross_iff x F1 F2).mp hCG]
  positivity

/-- **The longitudinal bound is strictly weaker than Callan-Gross.** At every positive `x` and
non-negative `Q²` the triple `(F₁, F₂, F₃) = (0, 1, 0)`, pure longitudinal absorption, is
represented by a positive-semidefinite helicity matrix but violates the Callan-Gross
relation. -/
theorem exists_isHelicityMatrixOf_and_not_isCallanGross (M : ℝ) {x Q2 : ℝ} (hx : 0 < x)
    (hQ2 : 0 ≤ Q2) :
    (∃ H, IsHelicityMatrixOf H M x Q2 0 1 0) ∧ ¬ IsCallanGross x 0 1 := by
  refine ⟨(exists_isHelicityMatrixOf_iff hx).mpr ⟨by simp, ?_⟩, ?_⟩
  · rw [Tensors.Longitudinal.FLExact_def, mul_one, mul_zero, sub_zero]
    positivity
  · simp [Tensors.Longitudinal.isCallanGross_iff]

/-!
## Positivity of the inclusive cross section
-/

/-- **The cross-section bracket in the helicity basis.** `(1 + γ²)` times the bracket of
`Inclusive.CrossSection` is `x` times a combination of the three absorption cross sections:
`A ± s Y₋ √(1 + γ²)` multiplies `σ₊` and `σ₋` respectively, and `4 (1 - y - M² x² y² / Q²)`
multiplies `σ_L`, where `A = Y₊ + γ² y² / 2` and `γ² = 4 M² x² / Q²`. -/
theorem IsHelicityMatrixOf.one_add_gammaSq_mul_crossSectionBracket_eq {H : HelicityMatrix}
    {M x Q2 F1 F2 F3 : ℝ} (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (s y : ℝ) (hQ2 : 0 ≤ Q2) :
    (1 + 4 * M ^ 2 * x ^ 2 / Q2) * crossSectionBracket M s x Q2 y F1 F2 F3 =
      x * ((Yplus y + 4 * M ^ 2 * x ^ 2 / Q2 * y ^ 2 / 2
            + s * Yminus y * Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2)) * H.mat idxPlus idxPlus
        + (Yplus y + 4 * M ^ 2 * x ^ 2 / Q2 * y ^ 2 / 2
            - s * Yminus y * Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2)) * H.mat idxMinus idxMinus
        + 4 * (1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * H.mat idxLong idxLong) := by
  have hr2 : Real.sqrt (1 + 4 * M ^ 2 * x ^ 2 / Q2) ^ 2 = 1 + 4 * M ^ 2 * x ^ 2 / Q2 :=
    Real.sq_sqrt (by positivity)
  have hlong := h.long
  rw [Tensors.Longitudinal.FLExact_def] at hlong
  rw [crossSectionBracket_def, Yplus_def, h.plus, h.minus]
  linear_combination (-2 * (1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2)) * hlong
    + (s * Yminus y * x * F3) * hr2

/-- **The inclusive cross section is non-negative.** In the physical region
`1 - y - M² x² y² / Q² ≥ 0`, for a parity-odd sign `|s| ≤ 1`, the bracket of
`Inclusive.CrossSection` is non-negative whenever the structure functions are represented by a
positive-semidefinite helicity matrix: by
`IsHelicityMatrixOf.one_add_gammaSq_mul_crossSectionBracket_eq`, `(1 + γ²)` times the bracket
is `x` times a combination of the three absorption cross sections with non-negative
coefficients (`abs_mul_Yminus_mul_sqrt_le`). -/
theorem IsHelicityMatrixOf.crossSectionBracket_nonneg {H : HelicityMatrix}
    {M s x Q2 y F1 F2 F3 : ℝ} (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hx : 0 ≤ x)
    (hQ2 : 0 ≤ Q2) (hs : |s| ≤ 1) (hphys : 0 ≤ 1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2) :
    0 ≤ crossSectionBracket M s x Q2 y F1 F2 F3 := by
  have hG : 0 ≤ 4 * M ^ 2 * x ^ 2 / Q2 := by positivity
  obtain ⟨hsl, hsr⟩ := abs_le.mp (abs_mul_Yminus_mul_sqrt_le hs y hG)
  have hp := H.posSemidef.diag_nonneg (i := idxPlus)
  have hm := H.posSemidef.diag_nonneg (i := idxMinus)
  have hl := H.posSemidef.diag_nonneg (i := idxLong)
  refine (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 + 4 * M ^ 2 * x ^ 2 / Q2)).mp ?_
  rw [h.one_add_gammaSq_mul_crossSectionBracket_eq s y hQ2]
  exact mul_nonneg hx (add_nonneg (add_nonneg (mul_nonneg (by linarith) hp)
    (mul_nonneg (by linarith) hm)) (mul_nonneg (by linarith) hl))

/-- **The inclusive cross section is non-negative**: `crossSectionBracket_nonneg` scaled by a
non-negative flux factor. -/
theorem IsHelicityMatrixOf.dSigmaDxDQ2_nonneg {H : HelicityMatrix} {K M s x Q2 y F1 F2 F3 : ℝ}
    (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hK : 0 ≤ K) (hx : 0 ≤ x) (hQ2 : 0 ≤ Q2)
    (hs : |s| ≤ 1) (hphys : 0 ≤ 1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2) :
    0 ≤ dSigmaDxDQ2 K M s x Q2 y F1 F2 F3 := by
  rw [dSigmaDxDQ2_def]
  have := h.crossSectionBracket_nonneg hx hQ2 hs hphys
  positivity

/-- **The reduced cross section is non-negative** in the physical region. -/
theorem IsHelicityMatrixOf.reducedCrossSection_nonneg {H : HelicityMatrix}
    {M s x Q2 y F1 F2 F3 : ℝ} (h : IsHelicityMatrixOf H M x Q2 F1 F2 F3) (hx : 0 ≤ x)
    (hQ2 : 0 ≤ Q2) (hs : |s| ≤ 1) (hphys : 0 ≤ 1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2) :
    0 ≤ reducedCrossSection M s x Q2 y F1 F2 F3 := by
  rw [reducedCrossSection_def]
  have := h.crossSectionBracket_nonneg hx hQ2 hs hphys
  have := Yplus_pos y
  positivity

/-!
## The parity-even hadronic tensor

For a hadronic tensor in the transverse basis of `Tensors.Hadronic`, the transverse and
longitudinal entries of the helicity matrix are values of the tensor itself: on a spectator
direction `e`, `g`-orthogonal to `q` and to `p_T`, the tensor is `-(e·e) F₁`
(`Tensors.Hadronic.apply_self_of_isF1F2Decomposition_of_spectator`), and on the
longitudinal direction `p_T` it is `F_L^{exact}` up to the positive factor `(p_T·p_T) / (2 x)`
(`Tensors.Longitudinal.two_xBj_mul_apply_pTransverse`). Splitting a general vector along `q`,
`p_T` and the spectator subspace (`Tensors.Hadronic.exists_apply_self_eq_of_isF1F2Decomposition`),
positivity of the tensor is then equivalent to the existence of a helicity matrix with
`F₃ = 0`.
-/

end Inclusive

section Tensor

open Kinematics (Bilin DisKinematics)
open Tensors.Hadronic (IsF1F2Decomposition pTransverse)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Tensors.Hadronic.IsF1F2Decomposition

/-- On a negative semidefinite spectator subspace with a spacelike direction, the sign
of `F₁` and the longitudinal diagonal entry determine positivity of the whole tensor. -/
theorem forall_apply_self_nonneg_iff_F1_nonneg_and_apply_pTransverse_nonneg
    {g W : Bilin V} {K : DisKinematics V} {F1 F2c : ℝ} (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hspec : ∀ u : V, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0) {e : V}
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e < 0) :
    (∀ v, 0 ≤ W v v) ↔ 0 ≤ F1 ∧ 0 ≤ W (pTransverse g K) (pTransverse g K) := by
  refine ⟨fun h => ⟨?_, h _⟩, fun ⟨hF1, hL⟩ v => ?_⟩
  · rw [← hW.projectedF1_eq hqe hTe hee.ne]
    exact projectedF1_nonneg hee.le (h e)
  obtain ⟨u, hqu, hTu, hWv⟩ :=
    exists_apply_self_eq_of_isF1F2Decomposition g K hSymm hqq hTT hW v
  rw [hWv]
  exact add_nonneg (mul_nonneg (neg_nonneg.mpr (hspec u hqu hTu)) hF1)
    (mul_nonneg (sq_nonneg _) hL)

end Tensors.Hadronic.IsF1F2Decomposition

namespace Inclusive

open Tensors.Longitudinal (structureF2)

/-- **Positivity of a parity-even hadronic tensor is the existence of its helicity matrix.**
Let `W` be a tensor in the transverse basis with coefficients `F₁` and `F₂ / (p·q)`, in the
physical region `Q² > 0`, `x > 0` with real target mass `M`. Suppose the spectator subspace,
`g`-orthogonal to `q` and to `p_T`, is negative semidefinite (as
`Tensors.Hadronic.SpectatorAssumptions.definite` provides) and contains a spacelike direction
`e`. Then `W v v ≥ 0` for every `v` exactly when the structure functions `(F₁, F₂, 0)` are
represented by a positive-semidefinite helicity matrix. -/
theorem forall_apply_self_nonneg_iff_exists_isHelicityMatrixOf (g : Bilin V)
    (K : DisKinematics V) {W : Bilin V} (hSymm : g.IsSymm) (hQ2 : 0 < K.Q2 g)
    (hx : 0 < K.xBj g) {M : ℝ} (hM : g K.p K.p = M ^ 2)
    (hspec : ∀ u : V, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0) {e : V}
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e < 0) {F1 F2c : ℝ}
    (hW : IsF1F2Decomposition g K W F1 F2c) :
    (∀ v, 0 ≤ W v v) ↔
      ∃ H, IsHelicityMatrixOf H M (K.xBj g) (K.Q2 g) F1 (structureF2 g K F2c) 0 := by
  rw [exists_isHelicityMatrixOf_iff hx, abs_zero, mul_zero,
    Tensors.Longitudinal.FLExact_nonneg_iff_apply_pTransverse_nonneg g K W hSymm hQ2 hM hx F1
      F2c hW]
  have hqq := (Tensors.Hadronic.q_sq_ne_zero_iff g K).mpr hQ2.ne'
  have hpq := K.pq_ne_zero_of_xBj_ne_zero g hx.ne'
  have hTT := Tensors.Hadronic.pTransverse_self_pos g K hSymm hQ2 hpq (hM ▸ sq_nonneg M)
  rw [mul_nonneg_iff_of_pos_left (zero_lt_two : (0 : ℝ) < 2)]
  exact hW.forall_apply_self_nonneg_iff_F1_nonneg_and_apply_pTransverse_nonneg
    hSymm hqq hTT.ne' hspec hqe hTe hee

end Inclusive

namespace Tensors.Hadronic.IsF1F2Decomposition

/-- At positive Bjorken `x` with timelike `p_T`, positivity of the tensor is equivalent
to nonnegative transverse and longitudinal absorption. Both probes lie in the physical
polarisation subspace orthogonal to `q`. -/
theorem forall_apply_self_nonneg_iff_projectedF1_nonneg_and_projectedFL_nonneg
    {g W : Bilin V} {K : DisKinematics V} {F1 F2c : ℝ} (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hx : 0 < K.xBj g)
    (hTT : 0 < g (pTransverse g K) (pTransverse g K))
    (hspec : ∀ u : V, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0) {e : V}
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e < 0) :
    (∀ v, 0 ≤ W v v) ↔ 0 ≤ projectedF1 g e W ∧ 0 ≤ projectedFL g K W := by
  rw [hW.projectedF1_eq hqe hTe hee.ne, projectedFL_apply,
    mul_nonneg_iff_of_pos_left (div_pos (mul_pos zero_lt_two hx) hTT)]
  exact hW.forall_apply_self_nonneg_iff_F1_nonneg_and_apply_pTransverse_nonneg
    hSymm (K.q_sq_ne_zero_of_xBj_ne_zero g hx.ne') hTT.ne' hspec hqe hTe hee

end Tensors.Hadronic.IsF1F2Decomposition

end Tensor

end DIS
end Scattering
end QFT
end EpsilonEridani
