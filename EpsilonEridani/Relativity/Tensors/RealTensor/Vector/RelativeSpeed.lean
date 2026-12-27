/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Mathlib.Analysis.Real.Sqrt
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Invariant relative speed

For two timelike momenta `p` and `q`, their relative speed is
`√(1 - p² q² / (p · q)²)`, the magnitude of the velocity of either particle
in the rest frame of the other. It is unchanged by a simultaneous Lorentz transformation
and lies strictly between zero and one when the momenta have nonzero relative velocity.
This is the speed entering the angular coefficient of soft radiation.
For equal-mass on-shell momenta we also express the relative speed and the hyperbolic
tangent of half the relative rapidity in terms of the spacelike squared momentum transfer.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz.Vector Set
open scoped Lorentz.Vector

variable {d : ℕ}

/-- The invariant relative speed of two timelike momenta, expressed through Minkowski products. -/
def invariantRelativeSpeed (p q : Lorentz.Vector d) : ℝ :=
  Real.sqrt (1 - ⟪p, p⟫ₘ * ⟪q, q⟫ₘ / ⟪p, q⟫ₘ ^ 2)

/-- The relative speed in terms of the two squared masses and their Minkowski product. -/
lemma invariantRelativeSpeed_def (p q : Lorentz.Vector d) :
    invariantRelativeSpeed p q = Real.sqrt (1 - ⟪p, p⟫ₘ * ⟪q, q⟫ₘ / ⟪p, q⟫ₘ ^ 2) := (rfl)

lemma invariantRelativeSpeed_nonneg (p q : Lorentz.Vector d) :
    0 ≤ invariantRelativeSpeed p q := Real.sqrt_nonneg _

/-- The relative speed vanishes when the product of the squared masses equals the square of
the nonzero Minkowski product. -/
lemma invariantRelativeSpeed_eq_zero {p q : Lorentz.Vector d} (hcross : ⟪p, q⟫ₘ ≠ 0)
    (hrel : ⟪p, p⟫ₘ * ⟪q, q⟫ₘ = ⟪p, q⟫ₘ ^ 2) : invariantRelativeSpeed p q = 0 := by
  simp [invariantRelativeSpeed_def, hrel, hcross]

/-- Exchanging the two momenta preserves their relative speed. -/
theorem invariantRelativeSpeed_comm (p q : Lorentz.Vector d) :
    invariantRelativeSpeed p q = invariantRelativeSpeed q p := by
  rw [invariantRelativeSpeed_def, invariantRelativeSpeed_def, minkowskiProduct_symm p q,
    mul_comm ⟪p, p⟫ₘ ⟪q, q⟫ₘ]

/-- A simultaneous Lorentz transformation of the two momenta preserves their relative speed. -/
@[simp] theorem invariantRelativeSpeed_invariant (p q : Lorentz.Vector d) (Λ : LorentzGroup d) :
    invariantRelativeSpeed (Λ • p) (Λ • q) = invariantRelativeSpeed p q := by
  simp only [invariantRelativeSpeed_def, minkowskiProduct_invariant]

/-- Rescaling the second momentum by a nonzero factor preserves the relative speed. -/
@[simp] theorem invariantRelativeSpeed_smul_right {c : ℝ} (hc : c ≠ 0) (p q : Lorentz.Vector d) :
    invariantRelativeSpeed p (c • q) = invariantRelativeSpeed p q := by
  have hpq : ⟪p, c • q⟫ₘ = c * ⟪p, q⟫ₘ := by rw [map_smul, smul_eq_mul]
  rw [invariantRelativeSpeed_def, invariantRelativeSpeed_def, hpq, minkowskiProduct_smul_self,
    mul_pow, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Rescaling the first momentum by a nonzero factor preserves the relative speed. -/
@[simp] theorem invariantRelativeSpeed_smul_left {c : ℝ} (hc : c ≠ 0) (p q : Lorentz.Vector d) :
    invariantRelativeSpeed (c • p) q = invariantRelativeSpeed p q := by
  rw [invariantRelativeSpeed_comm, invariantRelativeSpeed_smul_right hc,
    invariantRelativeSpeed_comm]

/-- For timelike momenta with strictly positive relative speed, that speed belongs to `(0, 1)`.
The strict inequality of Minkowski products excludes vanishing relative velocity. -/
theorem invariantRelativeSpeed_mem_Ioo {p q : Lorentz.Vector d}
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ)
    (hrel : ⟪p, p⟫ₘ * ⟪q, q⟫ₘ < ⟪p, q⟫ₘ ^ 2) :
    invariantRelativeSpeed p q ∈ Ioo (0 : ℝ) 1 := by
  rw [invariantRelativeSpeed_def]
  have hprod := mul_pos hp hq
  have hcross := hprod.trans hrel
  have hratio : 0 < ⟪p, p⟫ₘ * ⟪q, q⟫ₘ / ⟪p, q⟫ₘ ^ 2 := div_pos hprod hcross
  have hrad := sub_pos.mpr ((div_lt_one hcross).mpr hrel)
  refine ⟨Real.sqrt_pos.mpr hrad, (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
  rw [one_pow]
  exact sub_lt_self _ hratio

/-- The hyperbolic tangent of half the relative rapidity for two equal-mass on-shell
momenta, in terms of their mass and spacelike squared momentum transfer. -/
def vertexHalfRapidityTanh (m Q2 : ℝ) : ℝ := Real.sqrt (Q2 / (4 * m ^ 2 + Q2))

/-- The half-rapidity parameter in terms of mass and momentum transfer. -/
lemma vertexHalfRapidityTanh_def (m Q2 : ℝ) :
    vertexHalfRapidityTanh m Q2 = Real.sqrt (Q2 / (4 * m ^ 2 + Q2)) := (rfl)

/-- The square of the half-rapidity parameter at nonnegative spacelike transfer. -/
lemma vertexHalfRapidityTanh_sq (m : ℝ) {Q2 : ℝ} (hQ : 0 ≤ Q2) :
    vertexHalfRapidityTanh m Q2 ^ 2 = Q2 / (4 * m ^ 2 + Q2) := by
  rw [vertexHalfRapidityTanh_def, Real.sq_sqrt (by positivity)]

lemma vertexHalfRapidityTanh_nonneg (m Q2 : ℝ) : 0 ≤ vertexHalfRapidityTanh m Q2 :=
  Real.sqrt_nonneg _

@[simp] lemma vertexHalfRapidityTanh_zero_transfer (m : ℝ) :
    vertexHalfRapidityTanh m 0 = 0 := by
  simp [vertexHalfRapidityTanh_def]

/-- At nonzero mass and strictly positive spacelike transfer the half-rapidity parameter
lies in `(0, 1)`. -/
lemma vertexHalfRapidityTanh_mem_Ioo {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 < Q2) :
    vertexHalfRapidityTanh m Q2 ∈ Ioo (0 : ℝ) 1 := by
  rw [vertexHalfRapidityTanh_def]
  have hmass : 0 < 4 * m ^ 2 + Q2 := by positivity
  refine ⟨Real.sqrt_pos.mpr (div_pos hQ hmass), (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
  rw [one_pow, div_lt_one hmass]
  nlinarith [sq_pos_of_ne_zero hm]

/-- The invariant relative speed of two equal-mass on-shell momenta as a function of their
mass and spacelike squared momentum transfer. -/
def vertexRelativeSpeed (m Q2 : ℝ) : ℝ :=
  Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2)

lemma vertexRelativeSpeed_def (m Q2 : ℝ) : vertexRelativeSpeed m Q2 =
    Real.sqrt (1 - (m ^ 2) ^ 2 / (m ^ 2 + Q2 / 2) ^ 2) := (rfl)

lemma vertexRelativeSpeed_nonneg (m Q2 : ℝ) : 0 ≤ vertexRelativeSpeed m Q2 := by
  rw [vertexRelativeSpeed_def]
  exact Real.sqrt_nonneg _

@[simp] lemma vertexRelativeSpeed_zero_transfer {m : ℝ} (hm : m ≠ 0) :
    vertexRelativeSpeed m 0 = 0 := by
  simp [vertexRelativeSpeed_def, hm]

/-- At nonzero mass and spacelike transfer the relative speed has magnitude strictly below one. -/
lemma abs_vertexRelativeSpeed_lt_one {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    |vertexRelativeSpeed m Q2| < 1 := by
  rw [abs_of_nonneg (vertexRelativeSpeed_nonneg m Q2), vertexRelativeSpeed_def,
    Real.sqrt_lt' zero_lt_one, one_pow]
  exact sub_lt_self _ (div_pos (by positivity) (by positivity))

/-- The relative speed in terms of the half-rapidity parameter `ρ`, whose square is
`Q2 / (4*m² + Q2)`. -/
lemma vertexRelativeSpeed_eq_two_mul_vertexHalfRapidityTanh_div_one_add_sq {m Q2 : ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    let ρ := vertexHalfRapidityTanh m Q2
    vertexRelativeSpeed m Q2 = 2 * ρ / (1 + ρ ^ 2) := by
  dsimp only
  set ρ := vertexHalfRapidityTanh m Q2
  have hd : 0 < 4 * m ^ 2 + Q2 := by positivity
  have hp : 0 < m ^ 2 + Q2 / 2 := by positivity
  have hρsq : ρ ^ 2 = Q2 / (4 * m ^ 2 + Q2) := vertexHalfRapidityTanh_sq m hQ
  have hρ : 0 ≤ ρ := vertexHalfRapidityTanh_nonneg m Q2
  rw [vertexRelativeSpeed_def]
  apply (Real.sqrt_eq_iff_eq_sq ?_ (by positivity)).mpr
  · rw [div_pow, mul_pow, hρsq]
    field_simp [hd.ne', hp.ne']
    ring
  · rw [sub_nonneg, div_le_one (sq_pos_of_pos hp)]
    nlinarith [mul_nonneg (sq_nonneg m) hQ, sq_nonneg Q2]

/-- At nonzero mass and strictly positive spacelike transfer the relative speed lies in
`(0, 1)`. -/
lemma vertexRelativeSpeed_mem_Ioo {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 < Q2) :
    vertexRelativeSpeed m Q2 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [vertexRelativeSpeed_eq_two_mul_vertexHalfRapidityTanh_div_one_add_sq hm hQ.le]
    exact div_pos (mul_pos two_pos (vertexHalfRapidityTanh_mem_Ioo hm hQ).1) (by positivity)
  · simpa only [abs_of_nonneg (vertexRelativeSpeed_nonneg m Q2)] using
      abs_vertexRelativeSpeed_lt_one hm hQ.le

/-- The speed ratio appearing in the angular logarithm is the square of the corresponding
half-rapidity ratio. -/
lemma one_add_vertexRelativeSpeed_div_one_sub_vertexRelativeSpeed {m Q2 : ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    let ρ := vertexHalfRapidityTanh m Q2
    (1 + vertexRelativeSpeed m Q2) / (1 - vertexRelativeSpeed m Q2) =
      ((1 + ρ) / (1 - ρ)) ^ 2 := by
  dsimp only
  rw [vertexRelativeSpeed_eq_two_mul_vertexHalfRapidityTanh_div_one_add_sq hm hQ]
  set ρ := vertexHalfRapidityTanh m Q2
  have hplus : 1 + 2 * ρ / (1 + ρ ^ 2) = (1 + ρ) ^ 2 / (1 + ρ ^ 2) := by
    field_simp
    ring
  have hminus : 1 - 2 * ρ / (1 + ρ ^ 2) = (1 - ρ) ^ 2 / (1 + ρ ^ 2) := by
    field_simp
    ring
  rw [hplus, hminus, div_div_div_cancel_right₀ (by positivity), div_pow]

/-- For equal-mass on-shell momenta the invariant relative speed depends only on the mass
and squared momentum transfer. -/
theorem invariantRelativeSpeed_eq_vertexRelativeSpeed {m : ℝ} {p p' : Lorentz.Vector d}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) :
    invariantRelativeSpeed p p' = vertexRelativeSpeed m (-⟪p - p', p - p'⟫ₘ) := by
  have htransfer : ⟪p, p'⟫ₘ = m ^ 2 + (-⟪p - p', p - p'⟫ₘ) / 2 := by
    rw [minkowskiProduct_symm p p', minkowskiProduct_eq_of_minkowskiProduct_self_eq hp' hp]
    ring
  simp only [invariantRelativeSpeed_def, vertexRelativeSpeed_def, hp, hp', htransfer, pow_two]

end EpsilonEridani
