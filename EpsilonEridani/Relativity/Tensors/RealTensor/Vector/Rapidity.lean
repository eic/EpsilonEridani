/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.SpecialFunctions.Artanh
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.ApplyExtensions
public import EpsilonEridani.Mathematics.Algebra.Order.Field.Basic
public import EpsilonEridani.Mathematics.Analysis.Real.Sqrt.Extensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# The rapidity of a four-vector along an axis

The rapidity of a four-vector `v` along a spatial direction `n` is
`y = artanh (⟪v.spatialPart, n⟫ / (‖n‖ v⁰))` (`Lorentz.Vector.rapidity`). The direction is
normalised in the definition, so the rapidity along `n` depends only on the direction of `n`
(`Lorentz.Vector.rapidity_smul_right_of_pos`); for a unit vector `n` it is `artanh (v_∥ / v⁰)`,
where `v_∥ = ⟪v.spatialPart, n⟫` is the component of the spatial part along `n`. The value is the
rapidity of `v` only for `|v_∥| < v⁰`. For `|v⁰| ≤ |v_∥|` (on or outside the light cone along `n`
in either time direction, so for a null vector along `n`, whose rapidity is physically infinite,
and at `v⁰ = 0`) and for `n = 0` it is the junk value `0` of Mathlib's `Real.artanh`
(`Lorentz.Vector.rapidity_eq_zero_of_abs_mul_timeComponent_le_abs_inner`,
`Lorentz.Vector.rapidity_zero_right`).
The rapidity is unchanged by `v ↦ -v` (`Lorentz.Vector.rapidity_neg_left`), so for a
past-directed `v` with `|v_∥| < -v⁰` it is the rapidity of `-v`, and it changes sign when the axis
is reversed (`Lorentz.Vector.rapidity_neg_right`).

For `|v_∥| < |v⁰|` along a unit vector `n` (inside the light cone of the projection of `v` onto
the plane spanned by the time axis and `n`, in either time direction), the rapidity recovers the
velocity, `tanh y = v_∥ / v⁰` (`Lorentz.Vector.tanh_rapidity`), and is half the logarithm of the
ratio of the two light-cone components along `n`:
`e^{2y} = (v⁰ + v_∥) / (v⁰ - v_∥)` (`Lorentz.Vector.exp_two_mul_rapidity`), that is
`y = ½ log ((v⁰ + v_∥) / (v⁰ - v_∥))` (`Lorentz.Vector.rapidity_eq_half_log`); for `v⁰ < 0` both
light-cone components are negative and their ratio is positive. For `|v_∥| < v⁰` the exponential
of the rapidity is the ratio of the square roots of the light-cone components along `n`:
`e^{y} = √(v⁰ + v_∥) / √(v⁰ - v_∥)` (`Lorentz.Vector.exp_rapidity`). These four lemmas, and the
junk-value lemma `Lorentz.Vector.rapidity_eq_zero_of_abs_mul_timeComponent_le_abs_inner`, are
stated for any `n`, with `‖n‖ v⁰` in place of `v⁰`. For any `v`, `n` and real `y`, a `y` with
`tanh y = v_∥ / v⁰` is the rapidity (`Lorentz.Vector.rapidity_eq_of_tanh_eq`).

The two light-cone components multiply to the square `m_T² = (v⁰)² - v_∥²` of the transverse mass
along `n`, so for `|v_∥| < v⁰` the energy and the component along `n` of a four-vector are fixed
by its transverse mass and its rapidity: `v⁰ ± v_∥ = m_T e^{±y}`
(`Lorentz.Vector.timeComponent_add_inner_spatialPart_eq_sqrt_mul_exp_rapidity`,
`Lorentz.Vector.timeComponent_sub_inner_spatialPart_eq_sqrt_mul_exp_neg_rapidity`), equivalently
`v⁰ = m_T cosh y` and `v_∥ = m_T sinh y`.

For a four-vector whose spatial part lies along a unit vector `n`, the transverse mass is the
invariant mass `W = √⟪v, v⟫ₘ`
(`Lorentz.Vector.minkowskiProduct_self_eq_sq_sub_inner_sq_of_spatialPart_eq_smul`, in
`EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions`). Two collinear
forms are stated: the backward component `v⁰ - a = W e^{-y}`, used by the null-vector lemma below,
which is
`timeComponent_sub_coeff_eq_sqrt_minkowskiProduct_self_mul_exp_neg_rapidity_of_spatialPart_eq_smul`,
and the energy `v⁰ = W cosh y`, used by the photoproduction energy-fraction lemma
(`timeComponent_eq_sqrt_minkowskiProduct_self_mul_cosh_rapidity_of_spatialPart_eq_smul`). Any other
collinear form is a general form above rewritten with
`Lorentz.Vector.minkowskiProduct_self_eq_sq_sub_inner_sq_of_spatialPart_eq_smul` and
`Lorentz.Vector.inner_spatialPart_eq_of_spatialPart_eq_smul`.

Collinearity is preserved by sums
(`Lorentz.Vector.spatialPart_add_eq_smul_of_spatialPart_eq_smul`), so these relations apply to
the system `u + v` of two four-vectors with spatial parts `a • n` and `b • n`, with `a + b` and
`(u + v)⁰ = u⁰ + v⁰` (`Lorentz.Vector.timeComponent_add`) in place of `a` and `v⁰`; `W > 0` for
`|a + b| < |u⁰ + v⁰|` is `Lorentz.Vector.sqrt_minkowskiProduct_add_self_pos_of_spatialPart_eq_smul`.
For two null vectors of positive energy, one along and one against `n` (`a = u⁰`, `b = -v⁰`),
they reduce to `e^{2y} = u⁰ / v⁰`, `2 u⁰ = W e^{y}` and `2 v⁰ = W e^{-y}`. For `u` null along `n`
(`a = u⁰`) and a collinear partner `v` with spatial part `b • n`, under `|u⁰ + b| < u⁰ + v⁰`,
`u⁰ = e^{y} (W² - ⟪v, v⟫ₘ) / (2 W)`
(`timeComponent_eq_exp_rapidity_mul_sub_div_sqrt_of_spatialPart_eq_timeComponent_smul`).

Along a coordinate axis `i` the rapidity is `artanh (vⁱ / v⁰)` (`Lorentz.Vector.rapidity_single`),
and it is additive under boosts along that axis: the boost with speed `β` along the axis `i`
lowers the rapidity along it by `artanh β` (`Lorentz.Vector.rapidity_boost_single`), for any `v`
inside the light cone along the axis; equivalently the inverse of the boost with speed `tanh ψ`
raises it by `ψ` (`Lorentz.Vector.rapidity_inv_boost_tanh_single`).
Rapidity differences along a coordinate axis are therefore unchanged by a boost along that axis,
for vectors inside the light cone along it.

These are the variables in which collider kinematics along a beam axis is reported, and the form
in which an invariant mass and a rapidity are traded for energies.
-/

public section

noncomputable section

namespace Lorentz
namespace Vector

open Real
open scoped InnerProductSpace Lorentz.Vector

variable {d : ℕ}

/-- The rapidity `artanh (⟪v.spatialPart, n⟫ / (‖n‖ v⁰))` of the four-vector `v` along the
spatial direction `n`; for a unit vector `n` it is `artanh (v_∥ / v⁰)`, with
`v_∥ = ⟪v.spatialPart, n⟫` the component of the spatial part along `n`. It is the rapidity of `v`
only for `|v_∥| < v⁰`. For `|v⁰| ≤ |v_∥|` (on or outside the light cone along `n`, so for a null
vector along `n`, whose rapidity is physically infinite, and at `v⁰ = 0`) and at `n = 0` it is the
junk value `0` of `Real.artanh`; for a past-directed `v` with `|v_∥| < -v⁰` it is the rapidity of
`-v` (`Lorentz.Vector.rapidity_neg_left`). -/
def rapidity (v : Vector d) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  artanh (⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent))

/-- Defining expression for `Lorentz.Vector.rapidity`. -/
theorem rapidity_def (v : Vector d) (n : EuclideanSpace ℝ (Fin d)) :
    v.rapidity n = artanh (⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent)) :=
  (rfl)

/-- The rapidity along `n` depends only on the direction of `n`: rescaling `n` by a positive
factor leaves it unchanged. -/
theorem rapidity_smul_right_of_pos (v : Vector d) {c : ℝ} (hc : 0 < c)
    (n : EuclideanSpace ℝ (Fin d)) : v.rapidity (c • n) = v.rapidity n := by
  rw [rapidity_def, rapidity_def, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc.le,
    mul_assoc, mul_div_mul_left _ _ hc.ne']

/-- Reversing a four-vector leaves its rapidity unchanged: `(-v).rapidity n = v.rapidity n`. In
particular, a past-directed `v` with `|v_∥| < -v⁰` has the rapidity of the future-directed `-v`. -/
@[simp]
theorem rapidity_neg_left (v : Vector d) (n : EuclideanSpace ℝ (Fin d)) :
    (-v).rapidity n = v.rapidity n := by
  rw [rapidity_def, rapidity_def, spatialPart_neg, timeComponent_neg, inner_neg_left, mul_neg,
    neg_div_neg_eq]

/-- Reversing the axis reverses the sign of the rapidity: `v.rapidity (-n) = -v.rapidity n`. -/
@[simp]
theorem rapidity_neg_right (v : Vector d) (n : EuclideanSpace ℝ (Fin d)) :
    v.rapidity (-n) = -v.rapidity n := by
  rw [rapidity_def, rapidity_def, inner_neg_right, norm_neg, neg_div, artanh_neg_eq_neg_artanh]

/-- Along the zero vector the rapidity is the junk value `0`. -/
@[simp]
theorem rapidity_zero_right (v : Vector d) : v.rapidity 0 = 0 := by
  rw [rapidity_def, inner_zero_right, zero_div, artanh_zero]

/-- On or outside the light cone along `n`, `|‖n‖ v⁰| ≤ |⟪v.spatialPart, n⟫|` (for a unit vector
`n`, `|v⁰| ≤ |v_∥|`), the rapidity is the junk value `0`; this includes a null vector along `n`,
whose rapidity is physically infinite. -/
theorem rapidity_eq_zero_of_abs_mul_timeComponent_le_abs_inner (v : Vector d)
    {n : EuclideanSpace ℝ (Fin d)}
    (h : |‖n‖ * v.timeComponent| ≤ |⟪v.spatialPart, n⟫_ℝ|) : v.rapidity n = 0 := by
  rw [rapidity_def, artanh_eq_zero_iff]
  rcases eq_or_ne (‖n‖ * v.timeComponent) 0 with h0 | h0
  · exact Or.inr (Or.inl (by rw [h0, div_zero]))
  · have h1 : 1 ≤ |⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent)| := by
      rwa [abs_div, one_le_div (abs_pos.2 h0)]
    rcases le_abs'.1 h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)

/-- For `|⟪v.spatialPart, n⟫| < |‖n‖ v⁰|`, the rapidity `y` along `n` recovers the velocity
along `n`, `tanh y = ⟪v.spatialPart, n⟫ / (‖n‖ v⁰)`; for a unit vector `n` this is `v_∥ / v⁰`,
for `v` inside the light cone along `n` in either time direction. -/
theorem tanh_rapidity {v : Vector d} {n : EuclideanSpace ℝ (Fin d)}
    (h : |⟪v.spatialPart, n⟫_ℝ| < |‖n‖ * v.timeComponent|) :
    tanh (v.rapidity n) = ⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent) :=
  tanh_artanh (div_mem_Ioo_neg_one_one_of_abs_lt_abs h)

/-- **The rapidity is determined by the velocity.** A real `y` with
`tanh y = ⟪v.spatialPart, n⟫ / (‖n‖ v⁰)` (for a unit vector `n`, `tanh y = v_∥ / v⁰`) is the
rapidity of `v` along `n`. -/
theorem rapidity_eq_of_tanh_eq {v : Vector d} {n : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy : tanh y = ⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent)) : v.rapidity n = y := by
  rw [rapidity_def, ← hy, artanh_tanh]

/-- For `|⟪v.spatialPart, n⟫| < ‖n‖ v⁰`,
`e^{y} = √(‖n‖ v⁰ + ⟪v.spatialPart, n⟫) / √(‖n‖ v⁰ - ⟪v.spatialPart, n⟫)`; for a unit vector `n`
this is `√(v⁰ + v_∥) / √(v⁰ - v_∥)`. -/
theorem exp_rapidity {v : Vector d} {n : EuclideanSpace ℝ (Fin d)}
    (h : |⟪v.spatialPart, n⟫_ℝ| < ‖n‖ * v.timeComponent) :
    exp (v.rapidity n) = √(‖n‖ * v.timeComponent + ⟪v.spatialPart, n⟫_ℝ) /
      √(‖n‖ * v.timeComponent - ⟪v.spatialPart, n⟫_ℝ) := by
  have ht : ‖n‖ * v.timeComponent ≠ 0 := ((abs_nonneg _).trans_lt h).ne'
  have hA : 0 ≤ ‖n‖ * v.timeComponent + ⟪v.spatialPart, n⟫_ℝ := by
    linarith [neg_abs_le ⟪v.spatialPart, n⟫_ℝ]
  rw [rapidity_def, exp_artanh (div_mem_Ioo_neg_one_one_of_abs_lt_abs (h.trans_le (le_abs_self _))),
    ← Real.sqrt_div hA,
    one_add_div ht, one_sub_div ht, div_div_div_cancel_right₀ ht]

/-- **The rapidity is half the logarithm of the ratio of the light-cone components.** For
`|⟪v.spatialPart, n⟫| < |‖n‖ v⁰|`, in either time direction,
`e^{2y} = (‖n‖ v⁰ + ⟪v.spatialPart, n⟫) / (‖n‖ v⁰ - ⟪v.spatialPart, n⟫)`; for a unit vector `n`
this is `(v⁰ + v_∥) / (v⁰ - v_∥)`. For `v⁰ < 0` both light-cone components are negative, so
their ratio is still positive. -/
theorem exp_two_mul_rapidity {v : Vector d} {n : EuclideanSpace ℝ (Fin d)}
    (h : |⟪v.spatialPart, n⟫_ℝ| < |‖n‖ * v.timeComponent|) :
    exp (2 * v.rapidity n) = (‖n‖ * v.timeComponent + ⟪v.spatialPart, n⟫_ℝ) /
      (‖n‖ * v.timeComponent - ⟪v.spatialPart, n⟫_ℝ) := by
  have hT : ‖n‖ * v.timeComponent ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt h)
  have hmem : ⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent) ∈ Set.Ioo (-1) 1 :=
    div_mem_Ioo_neg_one_one_of_abs_lt_abs h
  have h1 := hmem.1
  have h2 := hmem.2
  -- `(1 + t) / (1 - t) ≥ 0` for `t ∈ (-1, 1)`, so the two square roots multiply back to it
  have hnn : 0 ≤ (1 + ⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent)) /
      (1 - ⟪v.spatialPart, n⟫_ℝ / (‖n‖ * v.timeComponent)) :=
    div_nonneg (by linarith) (by linarith)
  rw [rapidity_def, two_mul, exp_add, exp_artanh hmem, Real.mul_self_sqrt hnn,
    one_add_div hT, one_sub_div hT, div_div_div_cancel_right₀ hT]

/-- **The rapidity as a logarithm.** For `|⟪v.spatialPart, n⟫| < |‖n‖ v⁰|`, in either time
direction, `y = ½ log ((‖n‖ v⁰ + ⟪v.spatialPart, n⟫) / (‖n‖ v⁰ - ⟪v.spatialPart, n⟫))`; for a
unit vector `n` this is `½ log ((v⁰ + v_∥) / (v⁰ - v_∥))`. -/
theorem rapidity_eq_half_log {v : Vector d} {n : EuclideanSpace ℝ (Fin d)}
    (h : |⟪v.spatialPart, n⟫_ℝ| < |‖n‖ * v.timeComponent|) :
    v.rapidity n = 1 / 2 * log ((‖n‖ * v.timeComponent + ⟪v.spatialPart, n⟫_ℝ) /
      (‖n‖ * v.timeComponent - ⟪v.spatialPart, n⟫_ℝ)) := by
  rw [← exp_two_mul_rapidity h, log_exp]
  ring

/-- **The forward light-cone component from the rapidity.** For a unit vector `n` and
`|v_∥| < v⁰`, `v⁰ + v_∥ = m_T e^{y}`, with `m_T = √((v⁰)² - v_∥²)` the transverse mass and `y`
the rapidity along `n`. -/
theorem timeComponent_add_inner_spatialPart_eq_sqrt_mul_exp_rapidity {v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (h : |⟪v.spatialPart, n⟫_ℝ| < v.timeComponent) :
    v.timeComponent + ⟪v.spatialPart, n⟫_ℝ =
      √(v.timeComponent ^ 2 - ⟪v.spatialPart, n⟫_ℝ ^ 2) * exp (v.rapidity n) := by
  rw [exp_rapidity (by rwa [hn, one_mul]), hn, one_mul, sq_sub_sq]
  exact (sqrt_mul_mul_sqrt_div_sqrt (by linarith [neg_abs_le ⟪v.spatialPart, n⟫_ℝ])
    (by linarith [le_abs_self ⟪v.spatialPart, n⟫_ℝ])).symm

/-- **The backward light-cone component from the rapidity.** For a unit vector `n` and
`|v_∥| < v⁰`, `v⁰ - v_∥ = m_T e^{-y}`, with `m_T = √((v⁰)² - v_∥²)` the transverse mass and `y`
the rapidity along `n`. -/
theorem timeComponent_sub_inner_spatialPart_eq_sqrt_mul_exp_neg_rapidity {v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (h : |⟪v.spatialPart, n⟫_ℝ| < v.timeComponent) :
    v.timeComponent - ⟪v.spatialPart, n⟫_ℝ =
      √(v.timeComponent ^ 2 - ⟪v.spatialPart, n⟫_ℝ ^ 2) * exp (-v.rapidity n) := by
  -- the forward component of `v` along the reflected axis `-n`, by `rapidity_neg_right`
  have hforward := timeComponent_add_inner_spatialPart_eq_sqrt_mul_exp_rapidity
    (n := -n) (by rwa [norm_neg]) (by rwa [inner_neg_right, abs_neg])
  rwa [inner_neg_right, neg_sq, rapidity_neg_right] at hforward

/-- For a unit vector `n` and `|v_∥| < v⁰`, the energy of a four-vector is `m_T cosh y`, with
`m_T = √((v⁰)² - v_∥²)` its transverse mass and `y` its rapidity along `n`. -/
theorem timeComponent_eq_sqrt_mul_cosh_rapidity {v : Vector d} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (h : |⟪v.spatialPart, n⟫_ℝ| < v.timeComponent) :
    v.timeComponent = √(v.timeComponent ^ 2 - ⟪v.spatialPart, n⟫_ℝ ^ 2) * cosh (v.rapidity n) := by
  rw [cosh_eq]
  linear_combination (timeComponent_add_inner_spatialPart_eq_sqrt_mul_exp_rapidity hn h +
    timeComponent_sub_inner_spatialPart_eq_sqrt_mul_exp_neg_rapidity hn h) / 2

/-- For a unit vector `n` and `|v_∥| < v⁰`, the momentum `v_∥ = ⟪v.spatialPart, n⟫` of a
four-vector along `n` is `m_T sinh y`, with `m_T = √((v⁰)² - v_∥²)` its transverse mass and `y`
its rapidity along `n`. -/
theorem inner_spatialPart_eq_sqrt_mul_sinh_rapidity {v : Vector d} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (h : |⟪v.spatialPart, n⟫_ℝ| < v.timeComponent) :
    ⟪v.spatialPart, n⟫_ℝ =
      √(v.timeComponent ^ 2 - ⟪v.spatialPart, n⟫_ℝ ^ 2) * sinh (v.rapidity n) := by
  rw [sinh_eq]
  linear_combination (timeComponent_add_inner_spatialPart_eq_sqrt_mul_exp_rapidity hn h -
    timeComponent_sub_inner_spatialPart_eq_sqrt_mul_exp_neg_rapidity hn h) / 2

/-! ### A four-vector along an axis -/

/-- **A collinear four-vector from its invariant mass and rapidity, backward component.** If the
spatial part of `v` is `a • n` for a unit vector `n` and `|a| < v⁰`, then
`v⁰ - a = W e^{-y}`, with `W = √⟪v, v⟫ₘ` and `y` the rapidity along `n`. -/
theorem
  timeComponent_sub_coeff_eq_sqrt_minkowskiProduct_self_mul_exp_neg_rapidity_of_spatialPart_eq_smul
    {v : Vector d} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ}
    (hv : v.spatialPart = a • n) (h : |a| < v.timeComponent) :
    v.timeComponent - a = √⟪v, v⟫ₘ * exp (-v.rapidity n) := by
  rw [minkowskiProduct_self_eq_sq_sub_inner_sq_of_spatialPart_eq_smul hn hv,
    ← inner_spatialPart_eq_of_spatialPart_eq_smul hn hv]
  exact timeComponent_sub_inner_spatialPart_eq_sqrt_mul_exp_neg_rapidity hn
    (by rwa [inner_spatialPart_eq_of_spatialPart_eq_smul hn hv])

/-- **A collinear four-vector from its invariant mass and rapidity, energy.** If the spatial part
of `v` is `a • n` for a unit vector `n` and `|a| < v⁰`, then `v⁰ = W cosh y`, with
`W = √⟪v, v⟫ₘ` and `y` the rapidity along `n`. -/
theorem timeComponent_eq_sqrt_minkowskiProduct_self_mul_cosh_rapidity_of_spatialPart_eq_smul
    {v : Vector d} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ}
    (hv : v.spatialPart = a • n) (h : |a| < v.timeComponent) :
    v.timeComponent = √⟪v, v⟫ₘ * cosh (v.rapidity n) := by
  rw [minkowskiProduct_self_eq_sq_sub_inner_sq_of_spatialPart_eq_smul hn hv]
  exact timeComponent_eq_sqrt_mul_cosh_rapidity hn
    (by rwa [inner_spatialPart_eq_of_spatialPart_eq_smul hn hv])

/-- **A null four-vector against a collinear partner from the invariant mass and rapidity.** If
`u` is null along a unit vector `n`, with spatial part `u⁰ • n`, the spatial part of `v` is
`b • n` and `|u⁰ + b| < u⁰ + v⁰`, then `u⁰ = e^{y} (W² - ⟪v, v⟫ₘ) / (2 W)`, with
`W = √⟪u + v, u + v⟫ₘ` and `y` the rapidity of `u + v` along `n`. -/
theorem timeComponent_eq_exp_rapidity_mul_sub_div_sqrt_of_spatialPart_eq_timeComponent_smul
    {u v : Vector d} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {b : ℝ}
    (hu : u.spatialPart = u.timeComponent • n) (hv : v.spatialPart = b • n)
    (h : |u.timeComponent + b| < u.timeComponent + v.timeComponent) :
    u.timeComponent = exp ((u + v).rapidity n) * (⟪u + v, u + v⟫ₘ - ⟪v, v⟫ₘ) /
      (2 * √⟪u + v, u + v⟫ₘ) := by
  -- `W² = ⟪v, v⟫ₘ + 2 u⁰ (v⁰ - b)`, since `u` is null along `n`
  have hW := minkowskiProduct_add_self_of_spatialPart_eq_timeComponent_smul hn hu hv
  -- `v⁰ - b = W e^{-y}`
  have hB :=
   timeComponent_sub_coeff_eq_sqrt_minkowskiProduct_self_mul_exp_neg_rapidity_of_spatialPart_eq_smul
      hn (spatialPart_add_eq_smul_of_spatialPart_eq_smul hu hv) (by rwa [timeComponent_add])
  rw [timeComponent_add] at hB
  have hpos := sqrt_minkowskiProduct_add_self_pos_of_spatialPart_eq_smul hn hu hv
    (h.trans_le (le_abs_self _))
  have he : exp ((u + v).rapidity n) * exp (-(u + v).rapidity n) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [eq_div_iff (mul_ne_zero two_ne_zero hpos.ne')]
  -- `e^{y} (W² - ⟪v, v⟫ₘ) = 2 u⁰ e^{y} (v⁰ - b) = 2 u⁰ W e^{y} e^{-y} = 2 u⁰ W`
  linear_combination (-exp ((u + v).rapidity n)) * hW -
    2 * u.timeComponent * exp ((u + v).rapidity n) * hB -
    2 * u.timeComponent * √⟪u + v, u + v⟫ₘ * he

/-! ### Boosts along a coordinate axis -/

/-- Along the coordinate axis `i`, the rapidity is `artanh (vⁱ / v⁰)`. -/
theorem rapidity_single (v : Vector d) (i : Fin d) :
    v.rapidity (EuclideanSpace.single i 1) = artanh (v (Sum.inr i) / v (Sum.inl 0)) := by
  simp [rapidity_def, EuclideanSpace.inner_single_right]

/-- The rapidity of a timelike vector with time component `E` and spatial momentum
`z` along the coordinate axis `i`, in either time direction. -/
theorem rapidity_ofTimeAndSpatial_single (i : Fin d) (E z : ℝ) (h : |z| < |E|) :
    (ofTimeAndSpatial E (EuclideanSpace.single i z)).rapidity (EuclideanSpace.single i 1) =
      1 / 2 * Real.log ((E + z) / (E - z)) := by
  rw [rapidity_eq_half_log (by simpa [EuclideanSpace.inner_single_right] using h)]
  simp [EuclideanSpace.inner_single_right]

/-- **Rapidity is additive under boosts along the axis.** The boost with speed `β`, `|β| < 1`,
along the coordinate axis `i` lowers the rapidity along that axis by `artanh β`, the rapidity of
the boost, for any `v` inside the light cone along the axis, `|vⁱ| < |v⁰|`, in either time
direction. -/
theorem rapidity_boost_single (i : Fin d) {β : ℝ} (hβ : |β| < 1) {v : Vector d}
    (hv : |v (Sum.inr i)| < |v (Sum.inl 0)|) :
    (LorentzGroup.boost i β hβ • v).rapidity (EuclideanSpace.single i 1) =
      v.rapidity (EuclideanSpace.single i 1) - artanh β := by
  have h0 : v (Sum.inl 0) ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt hv)
  -- the boosted energy `γ (v⁰ - β vⁱ)` does not vanish
  have hβv := boost_time_ne_zero_of_abs_lt_abs i hβ hv
  rw [Vector.boost_time_eq] at hβv
  have hγ : LorentzGroup.γ β ≠ 0 := (LorentzGroup.γ_pos hβ).ne'
  have hden : 1 - v (Sum.inr i) / v (Sum.inl 0) * β =
      LorentzGroup.γ β * (v (Sum.inl 0) - β * v (Sum.inr i)) /
        (LorentzGroup.γ β * v (Sum.inl 0)) := by
    rw [mul_div_mul_left _ _ hγ]
    field_simp
  have hβv' : 1 - v (Sum.inr i) / v (Sum.inl 0) * β ≠ 0 := by
    rw [hden]
    exact div_ne_zero hβv (mul_ne_zero hγ h0)
  rw [rapidity_single, rapidity_single, Vector.boost_inr_self_eq, Vector.boost_time_eq,
    Real.artanh_sub (div_mem_Ioo_neg_one_one_of_abs_lt_abs hv) (abs_lt.1 hβ)]
  congr 1
  rw [div_eq_div_iff hβv hβv']
  field_simp

/-- **The inverse boost of rapidity `ψ` along the axis raises the rapidity by `ψ`.** The boost
with speed `tanh ψ` along the coordinate axis `i` lowers the rapidity along it by `ψ`, so its
inverse, the boost with speed `-tanh ψ` (`LorentzGroup.boost_inverse`), raises it by `ψ`, for any
`v` inside the light cone along the axis, `|vⁱ| < |v⁰|`. -/
theorem rapidity_inv_boost_tanh_single (i : Fin d) (ψ : ℝ) {v : Vector d}
    (hv : |v (Sum.inr i)| < |v (Sum.inl 0)|) :
    ((LorentzGroup.boost i (tanh ψ) (abs_tanh_lt_one ψ))⁻¹ • v).rapidity
        (EuclideanSpace.single i 1) =
      v.rapidity (EuclideanSpace.single i 1) + ψ := by
  rw [LorentzGroup.boost_inverse, rapidity_boost_single i _ hv, artanh_neg_eq_neg_artanh,
    artanh_tanh, sub_neg_eq_add]

end Vector
end Lorentz
