/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightConeFraction
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Mathlib.MeasureTheory.Group.Integral

/-!
# The light-cone momentum fraction of one body of an on-shell pair

Two particles of masses `m₁` and `m₂` on their mass shells have momenta `k` and `-k` in their
centre-of-momentum frame. For a unit vector `n`, the light-cone momentum of a four-momentum
`(E, p)` along `n` is `p⁺ = E + n · p`, its Minkowski product with the light-like vector `(1, -n)`.
The first body carries the fraction

`x₁(k) = (E₁(k) + n · k) / (E₁(k) + E₂(k))`, `Eᵢ(k) = √(mᵢ² + |k|²)`,

of the light-cone momentum of the pair (`twoBodyLightConeFraction_eq_div`). It is the fraction
that the second body, the spectator, leaves behind, and it is defined as such with
`lightConeFractionLost`. The two fractions add up to one
(`twoBodyLightConeFraction_add_twoBodyLightConeFraction_swap_neg`), and for massive bodies each lies
strictly between zero and one (`twoBodyLightConeFraction_mem_Ioo`). Averaged over a distribution
of `k` that is invariant under `k ↦ -k`, the fraction is the average share `E₁ / (E₁ + E₂)` of the
energy (`integral_twoBodyLightConeFraction`).

The fraction is what turns a relative-momentum wave function of a two-body bound state into a
light-cone momentum distribution of its constituents.

## References

* L. L. Frankfurt and M. I. Strikman, *High-energy phenomena, short-range nuclear structure and
  QCD*, Phys. Rept. **76** (1981) 215 (the light-cone fraction and the relative momentum of a
  two-nucleon system).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Kinematics

open Lorentz.Vector MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ}

/-- The fraction of the light-cone momentum of a pair of on-shell bodies of masses `m₁` and `m₂`,
with momenta `k` and `-k`, that is carried by the first body: the fraction not carried by the
second one. The light-cone momentum of `(E, p)` is `E + n · p`, its Minkowski product with
`(1, -n)`; for a unit vector `n` this vector is light-like. -/
def twoBodyLightConeFraction (m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lightConeFractionLost (onShellMomentum m₁ k + onShellMomentum m₂ (-k)) (ofTimeAndSpatial 1 (-n))
    (onShellMomentum m₂ (-k))

theorem twoBodyLightConeFraction_def (m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k =
      lightConeFractionLost (onShellMomentum m₁ k + onShellMomentum m₂ (-k))
        (ofTimeAndSpatial 1 (-n)) (onShellMomentum m₂ (-k)) := (rfl)

/-- The light-cone fraction of the first body is `(E₁ + n · k) / (E₁ + E₂)`. -/
theorem twoBodyLightConeFraction_eq_div (m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k =
      (onShellEnergy m₁ k + ⟪n, k⟫_ℝ) / (onShellEnergy m₁ k + onShellEnergy m₂ k) := by
  rw [twoBodyLightConeFraction_def, lightConeFractionLost_def, add_sub_cancel_right, map_add,
    add_apply]
  simp only [onShellMomentum_def, minkowskiProduct_ofTimeAndSpatial_eq, onShellEnergy_neg,
    inner_neg_left, inner_neg_right, real_inner_comm n k]
  ring_nf

/-- At rest the bodies share the light-cone momentum in proportion to their masses. -/
@[simp]
theorem twoBodyLightConeFraction_zero_right (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n 0 = |m₁| / (|m₁| + |m₂|) := by
  simp [twoBodyLightConeFraction_eq_div]

/-- Reversing both the light-cone direction and the relative momentum leaves the fraction
unchanged. -/
@[simp]
theorem twoBodyLightConeFraction_neg_neg (m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ (-n) (-k) = twoBodyLightConeFraction m₁ m₂ n k := by
  simp [twoBodyLightConeFraction_eq_div]

/-- The fraction depends continuously on the relative momentum when the first body is massive. -/
theorem continuous_twoBodyLightConeFraction {m₁ : ℝ} (h₁ : m₁ ≠ 0) (m₂ : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : Continuous (twoBodyLightConeFraction m₁ m₂ n) := by
  rw [funext (twoBodyLightConeFraction_eq_div m₁ m₂ n)]
  exact ((continuous_onShellEnergy m₁).add (by fun_prop)).div
    ((continuous_onShellEnergy m₁).add (continuous_onShellEnergy m₂)) fun k ↦
      (add_pos_of_pos_of_nonneg (onShellEnergy_pos_of_mass_ne_zero h₁ k)
        (onShellEnergy_nonneg m₂ k)).ne'

/-- The fraction is a measurable function of the relative momentum, for any masses. -/
@[fun_prop]
theorem measurable_twoBodyLightConeFraction (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    Measurable (twoBodyLightConeFraction m₁ m₂ n) := by
  rw [funext (twoBodyLightConeFraction_eq_div m₁ m₂ n)]
  fun_prop

/-- The fractions carried by the two bodies, of relative momenta `k` and `-k`, add up to one. -/
theorem twoBodyLightConeFraction_add_twoBodyLightConeFraction_swap_neg {m₁ : ℝ} (h₁ : m₁ ≠ 0)
    (m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k + twoBodyLightConeFraction m₂ m₁ n (-k) = 1 := by
  have hE : onShellEnergy m₁ k + onShellEnergy m₂ k ≠ 0 :=
    (add_pos_of_pos_of_nonneg (onShellEnergy_pos_of_mass_ne_zero h₁ k)
      (onShellEnergy_nonneg m₂ k)).ne'
  rw [twoBodyLightConeFraction_eq_div, twoBodyLightConeFraction_eq_div, onShellEnergy_neg,
    onShellEnergy_neg, add_comm (onShellEnergy m₂ k) (onShellEnergy m₁ k), ← add_div,
    inner_neg_right, div_eq_one_iff_eq hE]
  ring

/-- The fractions of the first body at opposite relative momenta average to its share
`E₁ / (E₁ + E₂)` of the energy. -/
theorem twoBodyLightConeFraction_add_twoBodyLightConeFraction_neg_right (m₁ m₂ : ℝ)
    (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k + twoBodyLightConeFraction m₁ m₂ n (-k) =
      2 * (onShellEnergy m₁ k / (onShellEnergy m₁ k + onShellEnergy m₂ k)) := by
  rw [twoBodyLightConeFraction_eq_div, twoBodyLightConeFraction_eq_div, onShellEnergy_neg,
    onShellEnergy_neg, inner_neg_right]
  ring

/-- Each of two massive bodies carries a fraction strictly between zero and one. -/
theorem twoBodyLightConeFraction_mem_Ioo {m₁ m₂ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ 1) (k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k ∈ Set.Ioo (0 : ℝ) 1 := by
  -- `|n · k| ≤ |k| < Eᵢ(k)` for a massive body.
  have hlt {m : ℝ} (hm : m ≠ 0) : |⟪n, k⟫_ℝ| < onShellEnergy m k := by
    refine (abs_real_inner_le_norm n k).trans_lt ?_
    exact (mul_le_of_le_one_left (norm_nonneg k) hn).trans_lt (norm_lt_onShellEnergy hm k)
  have h1 := abs_lt.1 (hlt h₁)
  have h2 := abs_lt.1 (hlt h₂)
  have hE : 0 < onShellEnergy m₁ k + onShellEnergy m₂ k :=
    add_pos (onShellEnergy_pos_of_mass_ne_zero h₁ k) (onShellEnergy_pos_of_mass_ne_zero h₂ k)
  rw [twoBodyLightConeFraction_eq_div]
  exact ⟨div_pos (by linarith) hE, (div_lt_one hE).2 (by linarith)⟩

/-- The fraction is bounded uniformly in the relative momentum, for any masses. -/
theorem abs_twoBodyLightConeFraction_le (m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    |twoBodyLightConeFraction m₁ m₂ n k| ≤ 1 + ‖n‖ := by
  have h₁ := onShellEnergy_nonneg m₁ k
  have h₂ := onShellEnergy_nonneg m₂ k
  have hn := norm_nonneg n
  rw [twoBodyLightConeFraction_eq_div, abs_div, abs_of_nonneg (add_nonneg h₁ h₂)]
  refine div_le_of_le_mul₀ (add_nonneg h₁ h₂) (by positivity) ?_
  calc |onShellEnergy m₁ k + ⟪n, k⟫_ℝ| ≤ onShellEnergy m₁ k + ‖n‖ * ‖k‖ :=
        (abs_add_le _ _).trans
          (add_le_add (abs_of_nonneg h₁).le (abs_real_inner_le_norm n k))
    _ ≤ onShellEnergy m₁ k + ‖n‖ * onShellEnergy m₁ k := by
        gcongr
        exact norm_le_onShellEnergy m₁ k
    _ = (1 + ‖n‖) * onShellEnergy m₁ k := by ring
    _ ≤ (1 + ‖n‖) * (onShellEnergy m₁ k + onShellEnergy m₂ k) := by
        gcongr
        exact le_add_of_nonneg_right h₂

/-- Averaged over a distribution of the relative momentum that is invariant under `k ↦ -k`, the
light-cone fraction of the first of two bodies is its average share `E₁ / (E₁ + E₂)` of the
energy: the term odd in the momentum averages to zero. -/
theorem integral_twoBodyLightConeFraction (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] [ρ.IsNegInvariant] :
    ∫ k, twoBodyLightConeFraction m₁ m₂ n k ∂ρ =
      ∫ k, onShellEnergy m₁ k / (onShellEnergy m₁ k + onShellEnergy m₂ k) ∂ρ := by
  have hint : Integrable (twoBodyLightConeFraction m₁ m₂ n) ρ :=
    .of_bound (measurable_twoBodyLightConeFraction m₁ m₂ n).aestronglyMeasurable (1 + ‖n‖)
      (.of_forall (abs_twoBodyLightConeFraction_le m₁ m₂ n))
  -- The average over `k` equals the average over `-k`, hence the average of the half sum.
  have hsum := integral_add hint hint.comp_neg
  simp only [twoBodyLightConeFraction_add_twoBodyLightConeFraction_neg_right,
    integral_neg_eq_self, integral_const_mul] at hsum
  linarith

end EpsilonEridani.QFT.Scattering.Kinematics
