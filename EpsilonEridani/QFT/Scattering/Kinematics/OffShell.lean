/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Kinematics.LightConeFraction
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# The off-shell mass of the struck body of a two-body bound state

A bound state of mass `M` consists of two bodies of masses `m₁` and `m₂` with relative momentum
`k`. In light-front dynamics the interaction changes neither the light-cone momentum
`p⁺ = E + n · p` nor the momentum transverse to `n`, so the bound state has these components in
common with the pair of on-shell bodies, of energy `W = E₁(k) + E₂(k)`, and differs from it by a
multiple of the light-like vector `(1, -n)`, fixed by the mass `M` (`twoBodyBoundMomentum`).

When a probe strikes the first body and the second, the spectator, is left on its mass shell, the
struck body has the momentum `p = P - p₂` that the spectator leaves behind. Its invariant mass
squared (`twoBodyOffShellMassSq`) is

`p² = m₁² - x₁(k) (W² - M²)`,

with `x₁(k)` the light-cone fraction `twoBodyLightConeFraction` of the first body
(`twoBodyOffShellMassSq_eq_sub`). Below the threshold, `M < m₁ + m₂`, the struck body is always off
its mass shell, `p² < m₁²` (`twoBodyOffShellMassSq_lt_sq`): the mass shell is reached only where
`W = M` (`twoBodyOffShellMassSq_eq_sq_iff`), which happens for no real relative momentum.

A distribution `ρ` of the relative momentum gives the joint distribution of the light-cone fraction
`α = 2 x₁(k)` and of `p²` (`twoBodyOffShellDistribution`). Its marginal in `α` is the light-cone
momentum distribution `twoBodyLightConeDistribution`.

## References

* L. L. Frankfurt and M. I. Strikman, *High-energy phenomena, short-range nuclear structure and
  QCD*, Phys. Rept. **76** (1981) 215.
* W. Melnitchouk, A. W. Schreiber and A. W. Thomas, *Relativistic deuteron structure function*,
  Phys. Lett. B **335** (1994) 11 (the dependence on the invariant mass of the struck nucleon).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Kinematics

open Lorentz.Vector MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-! ### The momentum of the bound state and of the struck body -/

/-- The momentum of a bound state of mass `M` of two bodies of masses `m₁` and `m₂` with relative
momentum `k`, in the centre-of-momentum frame of the on-shell pair: the momentum of the pair, less
the multiple of `(1, -n)` that brings the invariant mass from `W = E₁ + E₂` to `M`. The light-cone
momentum along `n` and the momentum transverse to `n` are those of the pair. -/
def twoBodyBoundMomentum (M m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) : Lorentz.Vector d :=
  onShellMomentum m₁ k + onShellMomentum m₂ (-k) -
    (((onShellEnergy m₁ k + onShellEnergy m₂ k) ^ 2 - M ^ 2) /
      (2 * (onShellEnergy m₁ k + onShellEnergy m₂ k))) • ofTimeAndSpatial 1 (-n)

theorem twoBodyBoundMomentum_def (M m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyBoundMomentum M m₁ m₂ n k = onShellMomentum m₁ k + onShellMomentum m₂ (-k) -
      (((onShellEnergy m₁ k + onShellEnergy m₂ k) ^ 2 - M ^ 2) /
        (2 * (onShellEnergy m₁ k + onShellEnergy m₂ k))) • ofTimeAndSpatial 1 (-n) := (rfl)

/-- The on-shell pair is at rest in its centre-of-momentum frame, with energy `E₁ + E₂`. -/
private theorem onShellMomentum_add_onShellMomentum_neg (m₁ m₂ : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : onShellMomentum m₁ k + onShellMomentum m₂ (-k) =
      ofTimeAndSpatial (onShellEnergy m₁ k + onShellEnergy m₂ k) 0 := by
  rw [onShellMomentum_def, onShellMomentum_def, ← ofTimeAndSpatial_add, add_neg_cancel,
    onShellEnergy_neg_right]

/-- For a unit vector `n`, the vector `(1, -n)` is light-like. -/
private theorem minkowskiProduct_ofTimeAndSpatial_one_neg_self {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) :
    ⟪(ofTimeAndSpatial 1 (-n) : Lorentz.Vector d), ofTimeAndSpatial 1 (-n)⟫ₘ = 0 := by
  rw [minkowskiProduct_ofTimeAndSpatial_eq, real_inner_self_eq_norm_sq, norm_neg, hn]
  norm_num

/-- The bound state has the light-cone momentum `E₁ + E₂` of the on-shell pair. -/
theorem minkowskiProduct_twoBodyBoundMomentum_ofTimeAndSpatial_one_neg (M m₁ m₂ : ℝ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (k : EuclideanSpace ℝ (Fin d)) :
    ⟪twoBodyBoundMomentum M m₁ m₂ n k, ofTimeAndSpatial 1 (-n)⟫ₘ =
      onShellEnergy m₁ k + onShellEnergy m₂ k := by
  rw [twoBodyBoundMomentum_def, onShellMomentum_add_onShellMomentum_neg, map_sub, sub_apply,
    map_smul, smul_apply, minkowskiProduct_ofTimeAndSpatial_one_neg_self hn,
    minkowskiProduct_ofTimeAndSpatial_eq]
  simp

/-- The bound state has invariant mass `M`. -/
theorem minkowskiProduct_twoBodyBoundMomentum_self (M : ℝ) {m₁ : ℝ} (h₁ : m₁ ≠ 0) (m₂ : ℝ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (k : EuclideanSpace ℝ (Fin d)) :
    ⟪twoBodyBoundMomentum M m₁ m₂ n k, twoBodyBoundMomentum M m₁ m₂ n k⟫ₘ = M ^ 2 := by
  have hW := (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k).ne'
  have h := minkowskiProduct_twoBodyBoundMomentum_ofTimeAndSpatial_one_neg M m₁ m₂ hn k
  nth_rw 2 [twoBodyBoundMomentum_def]
  rw [map_sub, map_smul, h, minkowskiProduct_symm, twoBodyBoundMomentum_def,
    onShellMomentum_add_onShellMomentum_neg, map_sub, map_smul,
    minkowskiProduct_ofTimeAndSpatial_eq, minkowskiProduct_ofTimeAndSpatial_eq]
  simp only [inner_zero_left, smul_eq_mul]
  field_simp
  ring

/-- The invariant mass squared `p²` of the first of two bodies bound in a state of mass `M`, when
the second is on its mass shell: `p = P - p₂` is the momentum that the second body, the spectator,
leaves of the momentum `P` of the bound state. -/
def twoBodyOffShellMassSq (M m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪twoBodyBoundMomentum M m₁ m₂ n k - onShellMomentum m₂ (-k),
    twoBodyBoundMomentum M m₁ m₂ n k - onShellMomentum m₂ (-k)⟫ₘ

theorem twoBodyOffShellMassSq_def (M m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyOffShellMassSq M m₁ m₂ n k =
      ⟪twoBodyBoundMomentum M m₁ m₂ n k - onShellMomentum m₂ (-k),
        twoBodyBoundMomentum M m₁ m₂ n k - onShellMomentum m₂ (-k)⟫ₘ := (rfl)

/-- The invariant mass of the struck body for a vector `n` of any length; the last term vanishes
for a unit vector. -/
private theorem twoBodyOffShellMassSq_eq_sub_add (M m₁ m₂ : ℝ) (n k : EuclideanSpace ℝ (Fin d)) :
    twoBodyOffShellMassSq M m₁ m₂ n k = m₁ ^ 2 - twoBodyLightConeFraction m₁ m₂ n k *
      ((onShellEnergy m₁ k + onShellEnergy m₂ k) ^ 2 - M ^ 2) +
        (((onShellEnergy m₁ k + onShellEnergy m₂ k) ^ 2 - M ^ 2) /
          (2 * (onShellEnergy m₁ k + onShellEnergy m₂ k))) ^ 2 * (1 - ‖n‖ ^ 2) := by
  have hp : ⟪onShellMomentum m₁ k, ofTimeAndSpatial 1 (-n)⟫ₘ = onShellEnergy m₁ k + ⟪n, k⟫_ℝ := by
    rw [onShellMomentum_def, minkowskiProduct_ofTimeAndSpatial_eq, inner_neg_right,
      real_inner_comm]
    ring
  rw [twoBodyOffShellMassSq_def, twoBodyBoundMomentum_def, sub_right_comm, add_sub_cancel_right]
  simp only [map_sub, sub_apply, map_smul, smul_apply, minkowskiProduct_onShellMomentum_self,
    minkowskiProduct_ofTimeAndSpatial_eq, real_inner_self_eq_norm_sq, norm_neg,
    minkowskiProduct_symm (ofTimeAndSpatial 1 (-n)) (onShellMomentum m₁ k), hp, smul_eq_mul,
    twoBodyLightConeFraction_eq_div]
  rw [div_mul_eq_div_div]
  ring

/-- The struck body is off its mass shell by its light-cone fraction times the difference between
the squared invariant masses of the on-shell pair and of the bound state:
`p² = m₁² - x₁ ((E₁ + E₂)² - M²)`. -/
theorem twoBodyOffShellMassSq_eq_sub (M m₁ m₂ : ℝ) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (k : EuclideanSpace ℝ (Fin d)) :
    twoBodyOffShellMassSq M m₁ m₂ n k = m₁ ^ 2 - twoBodyLightConeFraction m₁ m₂ n k *
      ((onShellEnergy m₁ k + onShellEnergy m₂ k) ^ 2 - M ^ 2) := by
  rw [twoBodyOffShellMassSq_eq_sub_add, hn]
  ring

/-- **A bound body is off its mass shell.** For a bound state with mass below the threshold
`m₁ + m₂` of two massive bodies, the invariant mass of the struck body lies strictly below its
mass, for every relative momentum. -/
theorem twoBodyOffShellMassSq_lt_sq {M m₁ m₂ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (hM : |M| < |m₁| + |m₂|) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (k : EuclideanSpace ℝ (Fin d)) : twoBodyOffShellMassSq M m₁ m₂ n k < m₁ ^ 2 := by
  rw [twoBodyOffShellMassSq_eq_sub M m₁ m₂ hn]
  have hW := hM.trans_le
    (add_le_add (abs_mass_le_onShellEnergy m₁ k) (abs_mass_le_onShellEnergy m₂ k))
  exact sub_lt_self _ (mul_pos (twoBodyLightConeFraction_mem_Ioo h₁ h₂ hn.le k).1
    (sub_pos.2 (sq_lt_sq.2 (hW.trans_le (le_abs_self _)))))

/-- The struck body is on its mass shell exactly where the on-shell pair has the mass of the
bound state. -/
theorem twoBodyOffShellMassSq_eq_sq_iff {M m₁ m₂ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (k : EuclideanSpace ℝ (Fin d)) :
    twoBodyOffShellMassSq M m₁ m₂ n k = m₁ ^ 2 ↔
      onShellEnergy m₁ k + onShellEnergy m₂ k = |M| := by
  rw [twoBodyOffShellMassSq_eq_sub M m₁ m₂ hn, sub_eq_self, mul_eq_zero,
    or_iff_right (twoBodyLightConeFraction_mem_Ioo h₁ h₂ hn.le k).1.ne', sub_eq_zero,
    ← sq_abs M, sq_eq_sq₀ (onShellEnergy_add_onShellEnergy_pos h₁ m₂ k).le (abs_nonneg M)]

/-- The invariant mass of the struck body is a measurable function of the relative momentum. -/
@[fun_prop]
theorem measurable_twoBodyOffShellMassSq (M m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    Measurable (twoBodyOffShellMassSq M m₁ m₂ n) := by
  rw [funext (twoBodyOffShellMassSq_eq_sub_add M m₁ m₂ n)]
  fun_prop

/-! ### The joint distribution of the light-cone fraction and the off-shell mass -/

/-- The joint distribution of the light-cone fraction `α = 2 x₁(k)` of the first of two bodies,
relative to an equal share of the light-cone momentum, and of its invariant mass squared `p²` when
the second body is on its mass shell: the law of `(α, p²)` when the relative momentum `k` of the
bound state of mass `M` has distribution `ρ`. -/
def twoBodyOffShellDistribution (M m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (ℝ × ℝ) :=
  ρ.map fun k ↦ (2 * twoBodyLightConeFraction m₁ m₂ n k, twoBodyOffShellMassSq M m₁ m₂ n k)

variable (M m₁ m₂ : ℝ) (n : EuclideanSpace ℝ (Fin d)) (ρ : Measure (EuclideanSpace ℝ (Fin d)))

theorem twoBodyOffShellDistribution_def : twoBodyOffShellDistribution M m₁ m₂ n ρ =
    ρ.map fun k ↦
      (2 * twoBodyLightConeFraction m₁ m₂ n k, twoBodyOffShellMassSq M m₁ m₂ n k) := (rfl)

/-- The marginal in the light-cone fraction is the light-cone momentum distribution. It does not
depend on the mass of the bound state. -/
@[simp]
theorem fst_twoBodyOffShellDistribution :
    (twoBodyOffShellDistribution M m₁ m₂ n ρ).fst = twoBodyLightConeDistribution m₁ m₂ n ρ := by
  rw [twoBodyOffShellDistribution_def, twoBodyLightConeDistribution_def,
    Measure.fst_map_prodMk (by fun_prop) (measurable_twoBodyOffShellMassSq M m₁ m₂ n)]

/-- The integral of a function of the light-cone fraction and the invariant mass, as an average
over the relative momentum. -/
theorem integral_twoBodyOffShellDistribution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : AEStronglyMeasurable f (twoBodyOffShellDistribution M m₁ m₂ n ρ)) :
    ∫ p, f p ∂twoBodyOffShellDistribution M m₁ m₂ n ρ =
      ∫ k, f (2 * twoBodyLightConeFraction m₁ m₂ n k, twoBodyOffShellMassSq M m₁ m₂ n k) ∂ρ :=
  integral_map (by fun_prop) hf

/-- The joint distribution is homogeneous in the distribution of the relative momentum. -/
@[simp]
theorem twoBodyOffShellDistribution_smul_right (c : ℝ≥0∞) :
    twoBodyOffShellDistribution M m₁ m₂ n (c • ρ) =
      c • twoBodyOffShellDistribution M m₁ m₂ n ρ := by
  rw [twoBodyOffShellDistribution_def, twoBodyOffShellDistribution_def,
    Measure.map_smul _ (by fun_prop)]

instance [IsFiniteMeasure ρ] : IsFiniteMeasure (twoBodyOffShellDistribution M m₁ m₂ n ρ) := by
  rw [twoBodyOffShellDistribution_def]
  infer_instance

variable {M m₁ m₂ n}

/-- Below the threshold of two massive bodies, the joint distribution is carried by the light-cone
fractions between zero and the number of bodies and the invariant masses below the mass shell. -/
theorem ae_twoBodyOffShellDistribution_mem (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hM : |M| < |m₁| + |m₂|)
    (hn : ‖n‖ = 1) : ∀ᵐ p ∂twoBodyOffShellDistribution M m₁ m₂ n ρ,
      p ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Iio (m₁ ^ 2) := by
  rw [twoBodyOffShellDistribution_def,
    ae_map_iff (p := (· ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Iio (m₁ ^ 2))) (by fun_prop)
      (measurableSet_Ioo.prod measurableSet_Iio)]
  refine .of_forall fun k ↦ ⟨?_, twoBodyOffShellMassSq_lt_sq h₁ h₂ hM hn k⟩
  have h := twoBodyLightConeFraction_mem_Ioo h₁ h₂ hn.le k
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end EpsilonEridani.QFT.Scattering.Kinematics
