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
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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

The fraction turns a distribution `ρ` of the relative momentum, such as that of a two-body bound
state, into the light-cone momentum distribution of the first body
(`twoBodyLightConeDistribution`): the law of `α = 2 x₁(k)`, the fraction relative to an equal
share of the light-cone momentum. For massive bodies it is carried by `(0, 2)`
(`ae_twoBodyLightConeDistribution_mem_Ioo`). When `ρ` is invariant under `k ↦ -k`, exchanging the
bodies reflects the distribution, `α ↦ 2 - α` (`map_two_sub_twoBodyLightConeDistribution`), and
the first moments of the two bodies add up to twice the total mass of `ρ`
(`integral_id_twoBodyLightConeDistribution_add_swap`). If `ρ` is moreover nonzero and absolutely
continuous, one of the bodies carries more than an equal share, `α > 1`, with positive probability
(`twoBodyLightConeDistribution_add_swap_Ioi_one_ne_zero`).

## References

* L. L. Frankfurt and M. I. Strikman, *High-energy phenomena, short-range nuclear structure and
  QCD*, Phys. Rept. **76** (1981) 215 (the light-cone fraction and the relative momentum of a
  two-nucleon system).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Kinematics

open Lorentz.Vector MeasureTheory
open scoped ENNReal InnerProductSpace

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
  simp only [onShellMomentum_def, minkowskiProduct_ofTimeAndSpatial_eq, onShellEnergy_neg_right,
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

/-- The energy of the pair is strictly positive when the first body is massive. -/
theorem onShellEnergy_add_onShellEnergy_pos {m₁ : ℝ} (h₁ : m₁ ≠ 0) (m₂ : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : 0 < onShellEnergy m₁ k + onShellEnergy m₂ k :=
  add_pos_of_pos_of_nonneg (onShellEnergy_pos_of_mass_ne_zero h₁ k) (onShellEnergy_nonneg m₂ k)

/-- The fraction depends continuously on the relative momentum when the first body is massive. -/
@[fun_prop]
theorem continuous_twoBodyLightConeFraction {m₁ : ℝ} (h₁ : m₁ ≠ 0) (m₂ : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : Continuous (twoBodyLightConeFraction m₁ m₂ n) := by
  rw [funext (twoBodyLightConeFraction_eq_div m₁ m₂ n)]
  exact ((continuous_onShellEnergy m₁).add (by fun_prop)).div
    ((continuous_onShellEnergy m₁).add (continuous_onShellEnergy m₂)) fun k ↦
      (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k).ne'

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
  have hE := (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k).ne'
  rw [twoBodyLightConeFraction_eq_div, twoBodyLightConeFraction_eq_div, onShellEnergy_neg_right,
    onShellEnergy_neg_right, add_comm (onShellEnergy m₂ k) (onShellEnergy m₁ k), ← add_div,
    inner_neg_right, div_eq_one_iff_eq hE]
  ring

/-- The fractions of the first body at opposite relative momenta average to its share
`E₁ / (E₁ + E₂)` of the energy. -/
theorem twoBodyLightConeFraction_add_twoBodyLightConeFraction_neg_right (m₁ m₂ : ℝ)
    (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k + twoBodyLightConeFraction m₁ m₂ n (-k) =
      2 * (onShellEnergy m₁ k / (onShellEnergy m₁ k + onShellEnergy m₂ k)) := by
  rw [twoBodyLightConeFraction_eq_div, twoBodyLightConeFraction_eq_div, onShellEnergy_neg_right,
    onShellEnergy_neg_right, inner_neg_right]
  ring

/-- For a massive body the magnitude `|n · k|` of the momentum along `n`, with `|n| ≤ 1`, lies
strictly below the energy. -/
private theorem abs_inner_lt_onShellEnergy {m : ℝ} (hm : m ≠ 0) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ ≤ 1) (k : EuclideanSpace ℝ (Fin d)) : |⟪n, k⟫_ℝ| < onShellEnergy m k :=
  ((abs_real_inner_le_norm n k).trans (mul_le_of_le_one_left (norm_nonneg k) hn)).trans_lt
    (norm_lt_onShellEnergy hm k)

/-- A massive body carries a strictly positive fraction, whatever the mass of the other body. -/
theorem twoBodyLightConeFraction_pos {m₁ : ℝ} (h₁ : m₁ ≠ 0) (m₂ : ℝ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ 1) (k : EuclideanSpace ℝ (Fin d)) :
    0 < twoBodyLightConeFraction m₁ m₂ n k := by
  rw [twoBodyLightConeFraction_eq_div]
  exact div_pos (by linarith [(abs_lt.1 (abs_inner_lt_onShellEnergy h₁ hn k)).1])
    (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k)

/-- Each of two massive bodies carries a fraction strictly between zero and one. -/
theorem twoBodyLightConeFraction_mem_Ioo {m₁ m₂ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ 1) (k : EuclideanSpace ℝ (Fin d)) :
    twoBodyLightConeFraction m₁ m₂ n k ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨twoBodyLightConeFraction_pos h₁ m₂ hn k, ?_⟩
  rw [twoBodyLightConeFraction_eq_div, div_lt_one (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k)]
  linarith [(abs_lt.1 (abs_inner_lt_onShellEnergy h₂ hn k)).2]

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

/-- The fraction is integrable over any finite distribution of the relative momentum. -/
theorem integrable_twoBodyLightConeFraction (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] :
    Integrable (twoBodyLightConeFraction m₁ m₂ n) ρ :=
  .of_bound (measurable_twoBodyLightConeFraction m₁ m₂ n).aestronglyMeasurable (1 + ‖n‖)
    (.of_forall (abs_twoBodyLightConeFraction_le m₁ m₂ n))

/-- Averaged over a distribution of the relative momentum that is invariant under `k ↦ -k`, the
light-cone fraction of the first of two bodies is its average share `E₁ / (E₁ + E₂)` of the
energy: the term odd in the momentum averages to zero. -/
theorem integral_twoBodyLightConeFraction (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] [ρ.IsNegInvariant] :
    ∫ k, twoBodyLightConeFraction m₁ m₂ n k ∂ρ =
      ∫ k, onShellEnergy m₁ k / (onShellEnergy m₁ k + onShellEnergy m₂ k) ∂ρ := by
  have hint := integrable_twoBodyLightConeFraction m₁ m₂ n ρ
  -- The average over `k` equals the average over `-k`, hence the average of the half sum.
  have hsum := integral_add hint hint.comp_neg
  simp only [twoBodyLightConeFraction_add_twoBodyLightConeFraction_neg_right,
    integral_neg_eq_self, integral_const_mul] at hsum
  linarith

/-! ### The light-cone momentum distribution of one body -/

/-- The light-cone momentum distribution of the first of two on-shell bodies of masses `m₁` and
`m₂`: the law of its light-cone fraction `α = 2 (E₁ + n · k) / (E₁ + E₂)`, relative to an equal
share of the light-cone momentum of the pair, when its momentum `k` in the centre-of-momentum
frame has distribution `ρ`. -/
def twoBodyLightConeDistribution (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Measure ℝ :=
  ρ.map fun k ↦ 2 * twoBodyLightConeFraction m₁ m₂ n k

variable (m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d)) (ρ : Measure (EuclideanSpace ℝ (Fin d)))

theorem twoBodyLightConeDistribution_def : twoBodyLightConeDistribution m₁ m₂ n ρ =
    ρ.map fun k ↦ 2 * twoBodyLightConeFraction m₁ m₂ n k := (rfl)

/-- The integral of a function of the light-cone fraction, as an average over the relative
momentum. -/
theorem integral_twoBodyLightConeDistribution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F}
    (hf : AEStronglyMeasurable f (twoBodyLightConeDistribution m₁ m₂ n ρ)) :
    ∫ α, f α ∂twoBodyLightConeDistribution m₁ m₂ n ρ =
      ∫ k, f (2 * twoBodyLightConeFraction m₁ m₂ n k) ∂ρ :=
  integral_map (by fun_prop) hf

/-- The light-cone momentum distribution has the total mass of the distribution of the relative
momentum. -/
@[simp]
theorem twoBodyLightConeDistribution_univ :
    twoBodyLightConeDistribution m₁ m₂ n ρ Set.univ = ρ Set.univ := by
  rw [twoBodyLightConeDistribution_def, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ]

instance [IsFiniteMeasure ρ] : IsFiniteMeasure (twoBodyLightConeDistribution m₁ m₂ n ρ) := by
  rw [twoBodyLightConeDistribution_def]
  infer_instance

instance [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (twoBodyLightConeDistribution m₁ m₂ n ρ) :=
  ⟨by rw [twoBodyLightConeDistribution_univ, measure_univ]⟩

/-- The light-cone momentum distribution is homogeneous in the distribution of the relative
momentum. -/
@[simp]
theorem twoBodyLightConeDistribution_smul_right (c : ℝ≥0∞) :
    twoBodyLightConeDistribution m₁ m₂ n (c • ρ) = c • twoBodyLightConeDistribution m₁ m₂ n ρ := by
  rw [twoBodyLightConeDistribution_def, twoBodyLightConeDistribution_def,
    Measure.map_smul _ (by fun_prop)]

/-- For two massive bodies the distribution is carried by the open interval from zero to the
number of bodies. -/
theorem ae_twoBodyLightConeDistribution_mem_Ioo {m₁ m₂ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ 1) :
    ∀ᵐ α ∂twoBodyLightConeDistribution m₁ m₂ n ρ, α ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [twoBodyLightConeDistribution_def,
    ae_map_iff (p := (· ∈ Set.Ioo (0 : ℝ) 2)) (by fun_prop) measurableSet_Ioo]
  refine .of_forall fun k ↦ ?_
  have h := twoBodyLightConeFraction_mem_Ioo h₁ h₂ hn k
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The light-cone fraction is integrable over its distribution. -/
theorem integrable_id_twoBodyLightConeDistribution [IsFiniteMeasure ρ] :
    Integrable (fun α ↦ α) (twoBodyLightConeDistribution m₁ m₂ n ρ) := by
  rw [twoBodyLightConeDistribution_def,
    integrable_map_measure (g := fun α ↦ α) aestronglyMeasurable_id (by fun_prop)]
  exact (integrable_twoBodyLightConeFraction m₁ m₂ n ρ).const_mul 2

variable [ρ.IsNegInvariant]

/-- When the distribution of the relative momentum is invariant under `k ↦ -k`, the second body,
of momentum `-k`, has the distribution of a first body with the masses exchanged. -/
theorem map_twoBodyLightConeFraction_neg_right :
    ρ.map (fun k ↦ 2 * twoBodyLightConeFraction m₁ m₂ n (-k)) =
      twoBodyLightConeDistribution m₁ m₂ n ρ := by
  rw [twoBodyLightConeDistribution_def]
  conv_rhs => rw [← (Measure.measurePreserving_neg ρ).map_eq]
  rw [Measure.map_map (by fun_prop) measurable_neg]
  rfl

/-- When the distribution of the relative momentum is invariant under `k ↦ -k`, the light-cone
momentum distribution does not depend on the sign of the light-cone direction. -/
@[simp]
theorem twoBodyLightConeDistribution_neg_left :
    twoBodyLightConeDistribution m₁ m₂ (-n) ρ = twoBodyLightConeDistribution m₁ m₂ n ρ := by
  rw [← map_twoBodyLightConeFraction_neg_right m₁ m₂ (-n)]
  simp only [twoBodyLightConeFraction_neg_neg, twoBodyLightConeDistribution_def]

/-- The distribution of the second body is the reflection `α ↦ 2 - α` of that of the first: each
carries the light-cone momentum that the other leaves. -/
theorem map_two_sub_twoBodyLightConeDistribution {m₁ : ℝ} (h₁ : m₁ ≠ 0) :
    (twoBodyLightConeDistribution m₁ m₂ n ρ).map (2 - ·) =
      twoBodyLightConeDistribution m₂ m₁ n ρ := by
  rw [← map_twoBodyLightConeFraction_neg_right m₂ m₁, twoBodyLightConeDistribution_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext k
  have h := twoBodyLightConeFraction_add_twoBodyLightConeFraction_swap_neg h₁ m₂ n k
  simp only [Function.comp_apply]
  linarith

/-- **A bound state reaches light-cone fractions above an equal share.** Let the relative momentum
of two bodies, the first of them massive, have a nonzero distribution that is invariant under
`k ↦ -k` and absolutely continuous. Then one of the two bodies carries more than an equal share of
the light-cone momentum with positive probability. -/
theorem twoBodyLightConeDistribution_add_swap_Ioi_one_ne_zero {m₁ : ℝ} (h₁ : m₁ ≠ 0)
    {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) (hac : ρ ≪ volume) (hρ : ρ ≠ 0) :
    (twoBodyLightConeDistribution m₁ m₂ n ρ + twoBodyLightConeDistribution m₂ m₁ n ρ)
      (Set.Ioi 1) ≠ 0 := by
  intro h
  rw [_root_.add_apply, add_eq_zero] at h
  -- Neither fraction exceeds one, and they add up to two, so the first equals one.
  have hle : ∀ᵐ k ∂ρ, 2 * twoBodyLightConeFraction m₁ m₂ n k ≤ 1 := by
    have := measure_eq_zero_iff_ae_notMem.1 h.1
    rw [twoBodyLightConeDistribution_def] at this
    filter_upwards [ae_of_ae_map (by fun_prop) this] with k hk using not_lt.1 hk
  have hge : ∀ᵐ k ∂ρ, 1 ≤ 2 * twoBodyLightConeFraction m₁ m₂ n k := by
    have := measure_eq_zero_iff_ae_notMem.1 h.2
    rw [← map_twoBodyLightConeFraction_neg_right] at this
    filter_upwards [ae_of_ae_map (by fun_prop) this] with k hk
    have hk := not_lt.1 hk
    linarith [twoBodyLightConeFraction_add_twoBodyLightConeFraction_swap_neg h₁ m₂ n k]
  have heq : ∀ᵐ k ∂ρ, 2 * twoBodyLightConeFraction m₁ m₂ n k = 1 := by
    filter_upwards [hle, hge] with k hk hk' using le_antisymm hk hk'
  -- The same holds at `-k`, so `n · k` vanishes: `ρ` is carried by a hyperplane.
  have hperp : ∀ᵐ k ∂ρ, k ∈ (ℝ ∙ n)ᗮ := by
    filter_upwards [heq, (Measure.measurePreserving_neg ρ).quasiMeasurePreserving.ae heq]
      with k hk hk'
    have hE := (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k).ne'
    rw [twoBodyLightConeFraction_eq_div] at hk hk'
    rw [onShellEnergy_neg_right, onShellEnergy_neg_right, inner_neg_right] at hk'
    field_simp at hk hk'
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    linarith
  have hzero : ∀ᵐ k ∂ρ, k ∉ (ℝ ∙ n)ᗮ :=
    measure_eq_zero_iff_ae_notMem.1 (hac (Measure.addHaar_submodule volume _ (by simpa using hn)))
  refine hρ (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 ?_))
  filter_upwards [hperp, hzero] with k hk hk' using hk' hk

/-- The first moment of the light-cone momentum distribution is twice the average share
`E₁ / (E₁ + E₂)` of the body in the energy of the pair. -/
theorem integral_id_twoBodyLightConeDistribution [IsFiniteMeasure ρ] :
    ∫ α, α ∂twoBodyLightConeDistribution m₁ m₂ n ρ =
      2 * ∫ k, onShellEnergy m₁ k / (onShellEnergy m₁ k + onShellEnergy m₂ k) ∂ρ := by
  rw [integral_twoBodyLightConeDistribution m₁ m₂ n ρ (f := fun α ↦ α) aestronglyMeasurable_id,
    integral_const_mul, integral_twoBodyLightConeFraction]

/-- **The two-body momentum sum rule.** The first moments of the light-cone momentum distributions
of the two bodies add up to twice the total mass: together they carry all of the light-cone
momentum of the pair. -/
theorem integral_id_twoBodyLightConeDistribution_add_swap [IsFiniteMeasure ρ] {m₁ : ℝ}
    (h₁ : m₁ ≠ 0) :
    ∫ α, α ∂twoBodyLightConeDistribution m₁ m₂ n ρ +
      ∫ α, α ∂twoBodyLightConeDistribution m₂ m₁ n ρ = 2 * ρ.real Set.univ := by
  rw [← map_two_sub_twoBodyLightConeDistribution m₂ n ρ h₁,
    integral_map (f := fun α ↦ α) (by fun_prop) aestronglyMeasurable_id,
    integral_sub (integrable_const _) (integrable_id_twoBodyLightConeDistribution m₁ m₂ n ρ),
    integral_const, measureReal_def, twoBodyLightConeDistribution_univ, ← measureReal_def,
    smul_eq_mul]
  ring

/-- For two bodies of equal mass, the first moment of the light-cone momentum distribution is the
total mass: each body carries half of the light-cone momentum on average. -/
theorem integral_id_twoBodyLightConeDistribution_self [IsFiniteMeasure ρ] {m : ℝ} (hm : m ≠ 0) :
    ∫ α, α ∂twoBodyLightConeDistribution m m n ρ = ρ.real Set.univ := by
  linarith [integral_id_twoBodyLightConeDistribution_add_swap m n ρ hm]

end EpsilonEridani.QFT.Scattering.Kinematics
