/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Asymptotics
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Basic

/-!
# The radial profiles of the light-cone wave functions of a virtual photon

The squared light-cone wave functions of a virtual photon splitting into a quark-antiquark dipole
(`EpsilonEridani.QFT.SmallX.photonWaveFunctionSqT`,
`EpsilonEridani.QFT.SmallX.photonWaveFunctionSqL` in
`EpsilonEridani.QFT.SmallX.Dipole.PhotonWaveFunction.Basic`, which has the physics, the
normalisation and the references) depend on the transverse separation `r` only through the dipole
size `ρ = ‖r‖`:

```
|Ψ_T|² = (2 N_c α_em e_f² / π) [(z² + (1-z)²) ε² K₁(ε ρ)² + m_f² K₀(ε ρ)²],
|Ψ_L|² = (2 N_c α_em e_f² / π) [4 Q² z² (1-z)² K₀(ε ρ)²],
```

with `ε² = z (1 - z) Q² + m_f²`. This file defines the scale `ε` and these radial profiles, as
functions of a real `ρ`, and proves the statements about them that involve no transverse plane:
the form a polar-coordinate integral meets. The vector forms are their corollaries at `ρ = ‖r‖`.

Since `besselK ν x` is defined as `0` for `x ≤ 0`, both profiles take the junk value `0` at
`ρ ≤ 0` and wherever `ε = 0`. Hence the bounds `_le_mul_add_inv_sq_mul_exp_neg` and
`_le_mul_one_div_sq` and the integrability in `z` need no hypothesis on `ρ`, while
`photonWaveFunctionSqLRadial_le_mul_exp_neg_div` and `photonWaveFunctionSqLRadial_le_mul_sqrt_div`
assume `0 ≤ ρ`.

## Main definitions

* `EpsilonEridani.QFT.SmallX.photonEpsilon m Q2 z`: the scale `ε = √(z (1 - z) Q² + m²)`.
* `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqTRadial`,
  `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqLRadial`: the squared transverse and longitudinal
  wave functions as functions of the dipole size `ρ`.

## Main statements

* `photonWaveFunctionSqTRadial_zero_virtuality`, `photonWaveFunctionSqLRadial_zero_virtuality`,
  `photonWaveFunctionSqTRadial_zero_mass`, `photonWaveFunctionSqLRadial_zero_mass`: the values at
  `Q² = 0` and at `m_f = 0`, and `photonWaveFunctionSqTRadial_of_nonpos`,
  `photonWaveFunctionSqLRadial_of_nonpos`,
  `photonWaveFunctionSqTRadial_eq_zero_of_photonEpsilon_eq_zero`,
  `photonWaveFunctionSqLRadial_eq_zero_of_photonEpsilon_eq_zero`: the junk value `0` at `ρ ≤ 0`
  and at `ε = 0`.
* `photonWaveFunctionSqTRadial_eq_mul`, `photonWaveFunctionSqLRadial_eq_mul`: both are
  `N_c α_em e_f²` times their value at unit couplings.
* `photonWaveFunctionSqTRadial_nonneg`, `photonWaveFunctionSqLRadial_nonneg`,
  `photonWaveFunctionSqTRadial_pos`, `photonWaveFunctionSqLRadial_pos`: positivity.
* `photonWaveFunctionSqTRadial_le_mul_add_inv_sq_mul_exp_neg`,
  `photonWaveFunctionSqLRadial_le_mul_add_inv_sq_mul_exp_neg`: exponential suppression of large
  dipoles.
* `photonWaveFunctionSqTRadial_le_mul_one_div_sq`, `photonWaveFunctionSqLRadial_le_mul_one_div_sq`:
  the uniform `1 / ρ²` bound, of the right order for `|Ψ_T|²` as `ρ → 0` at fixed `ε > 0`, by
  `mul_exp_neg_div_sq_le_photonWaveFunctionSqTRadial`.
* `photonWaveFunctionSqLRadial_le_mul_exp_neg_div`: the bound on `|Ψ_L|²` through `K_{1/2}`.
* `photonWaveFunctionSqLRadial_le_mul_sqrt_div`: `|Ψ_L|²` vanishes at least as fast as `√Q²` as
  `Q² → 0⁺`.
* `Measurable.photonWaveFunctionSqTRadial`, `Measurable.photonWaveFunctionSqLRadial`:
  measurability.
* `integrableOn_Icc_photonWaveFunctionSqTRadial`, `integrableOn_Icc_photonWaveFunctionSqLRadial`:
  integrability in `z`.
* `ContinuousAt.photonWaveFunctionSqTRadial`, `ContinuousAt.photonWaveFunctionSqLRadial`:
  continuity of the composition with continuous kinematics where `ε > 0` and `ρ ≠ 0`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Real MeasureTheory Set Filter Topology

/-! ### The scale `ε` -/

/-- The scale `ε = √(z (1 - z) Q² + m²)` that governs the transverse extent of a quark-antiquark
fluctuation of mass `m` and light-cone momentum fraction `z` of a photon of virtuality `Q²`. -/
def photonEpsilon (m Q2 z : ℝ) : ℝ :=
  √(z * (1 - z) * Q2 + m ^ 2)

/-- The defining formula of `photonEpsilon`. -/
theorem photonEpsilon_def (m Q2 z : ℝ) : photonEpsilon m Q2 z = √(z * (1 - z) * Q2 + m ^ 2) :=
  (rfl)

/-- `ε` is a square root, hence non-negative. -/
theorem photonEpsilon_nonneg (m Q2 z : ℝ) : 0 ≤ photonEpsilon m Q2 z :=
  sqrt_nonneg _

/-- `ε > 0` exactly when its square `z (1 - z) Q² + m²` is positive. -/
theorem photonEpsilon_pos_iff {m Q2 z : ℝ} :
    0 < photonEpsilon m Q2 z ↔ 0 < z * (1 - z) * Q2 + m ^ 2 :=
  sqrt_pos

/-- At a positive virtuality and an interior momentum fraction, `ε > 0` for every quark mass. -/
theorem photonEpsilon_pos {m Q2 z : ℝ} (hQ : 0 < Q2) (hz : z ∈ Ioo 0 1) :
    0 < photonEpsilon m Q2 z :=
  photonEpsilon_pos_iff.2 (by have := hz.1; have := sub_pos.2 hz.2; positivity)

/-- `ε` is symmetric under exchanging the quark and the antiquark, `z ↦ 1 - z`. -/
@[simp]
theorem photonEpsilon_one_sub (m Q2 z : ℝ) : photonEpsilon m Q2 (1 - z) = photonEpsilon m Q2 z := by
  rw [photonEpsilon_def, photonEpsilon_def]
  ring_nf

/-- For a real photon, `ε = |m|`. -/
@[simp]
theorem photonEpsilon_zero_virtuality (m z : ℝ) : photonEpsilon m 0 z = |m| := by
  rw [photonEpsilon_def, mul_zero, zero_add, sqrt_sq_eq_abs]

/-- For a massless quark, `ε = √(z (1 - z) Q²)`. -/
theorem photonEpsilon_zero_mass (Q2 z : ℝ) : photonEpsilon 0 Q2 z = √(z * (1 - z) * Q2) := by
  rw [photonEpsilon_def, zero_pow two_ne_zero, add_zero]

/-- `ε² = z (1 - z) Q² + m²` wherever the right-hand side is non-negative, in particular on the
physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`. -/
theorem photonEpsilon_sq {m Q2 z : ℝ} (h : 0 ≤ z * (1 - z) * Q2 + m ^ 2) :
    photonEpsilon m Q2 z ^ 2 = z * (1 - z) * Q2 + m ^ 2 :=
  sq_sqrt h

/-- On the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1` the virtuality term `z (1 - z) Q²` of `ε²` is
non-negative. -/
private theorem mul_one_sub_mul_nonneg {Q2 z : ℝ} (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1) :
    0 ≤ z * (1 - z) * Q2 :=
  mul_nonneg (mul_nonneg hz.1 (sub_nonneg.2 hz.2)) hQ

/-- `ε² = z (1 - z) Q² + m²` on the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`. -/
theorem photonEpsilon_sq_of_mem_Icc {m Q2 z : ℝ} (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1) :
    photonEpsilon m Q2 z ^ 2 = z * (1 - z) * Q2 + m ^ 2 :=
  photonEpsilon_sq (add_nonneg (mul_one_sub_mul_nonneg hQ hz) (sq_nonneg m))

/-- `ε` depends continuously on the quark mass, the virtuality and the momentum fraction. -/
@[fun_prop]
protected theorem _root_.Continuous.photonEpsilon {X : Type*} [TopologicalSpace X]
    {m Q2 z : X → ℝ} (hm : Continuous m) (hQ : Continuous Q2) (hz : Continuous z) :
    Continuous fun x ↦ SmallX.photonEpsilon (m x) (Q2 x) (z x) := by
  simp only [photonEpsilon_def]
  fun_prop

/-- `ε` depends continuously on the quark mass, the virtuality and the momentum fraction, pointwise
form. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonEpsilon {X : Type*} [TopologicalSpace X]
    {m Q2 z : X → ℝ} {x : X} (hm : ContinuousAt m x) (hQ : ContinuousAt Q2 x)
    (hz : ContinuousAt z x) :
    ContinuousAt (fun y ↦ SmallX.photonEpsilon (m y) (Q2 y) (z y)) x := by
  simp only [photonEpsilon_def]
  fun_prop

/-- `ε` depends measurably on the quark mass, the virtuality and the momentum fraction. -/
@[fun_prop]
protected theorem _root_.Measurable.photonEpsilon {X : Type*} [MeasurableSpace X]
    {m Q2 z : X → ℝ} (hm : Measurable m) (hQ : Measurable Q2) (hz : Measurable z) :
    Measurable fun x ↦ SmallX.photonEpsilon (m x) (Q2 x) (z x) := by
  simp only [photonEpsilon_def]
  fun_prop

/-! ### The squared wave functions -/

/-- The radial profile of the squared light-cone wave function `|Ψ_T|²` of a transversely
polarised photon of virtuality `Q2` splitting into a quark-antiquark pair of charge `e` (in units of
the positron charge) and mass `m`, with momentum fraction `z` and dipole size `ρ`, summed over
helicities and the `Nc` colours, at fine-structure constant `αem`. -/
def photonWaveFunctionSqTRadial (Nc : ℕ) (αem e m Q2 z ρ : ℝ) : ℝ :=
  2 * Nc * αem * e ^ 2 / π *
    ((z ^ 2 + (1 - z) ^ 2) * photonEpsilon m Q2 z ^ 2 * besselK 1 (photonEpsilon m Q2 z * ρ) ^ 2
      + m ^ 2 * besselK 0 (photonEpsilon m Q2 z * ρ) ^ 2)

/-- The radial profile of the squared light-cone wave function `|Ψ_L|²` of a longitudinally
polarised photon, in the normalisation of `photonWaveFunctionSqTRadial`. -/
def photonWaveFunctionSqLRadial (Nc : ℕ) (αem e m Q2 z ρ : ℝ) : ℝ :=
  2 * Nc * αem * e ^ 2 / π *
    (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (photonEpsilon m Q2 z * ρ) ^ 2)

variable {Nc : ℕ} {αem e m Q2 z ρ : ℝ}

/-- The defining formula of `photonWaveFunctionSqTRadial`. -/
theorem photonWaveFunctionSqTRadial_def (Nc : ℕ) (αem e m Q2 z ρ : ℝ) :
    photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ = 2 * Nc * αem * e ^ 2 / π *
      ((z ^ 2 + (1 - z) ^ 2) * photonEpsilon m Q2 z ^ 2 *
          besselK 1 (photonEpsilon m Q2 z * ρ) ^ 2 +
        m ^ 2 * besselK 0 (photonEpsilon m Q2 z * ρ) ^ 2) :=
  (rfl)

/-- The defining formula of `photonWaveFunctionSqLRadial`. -/
theorem photonWaveFunctionSqLRadial_def (Nc : ℕ) (αem e m Q2 z ρ : ℝ) :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ = 2 * Nc * αem * e ^ 2 / π *
      (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (photonEpsilon m Q2 z * ρ) ^ 2) :=
  (rfl)

/-- The radial profile of the transverse wave function of a real photon, where `ε = |m|`. -/
theorem photonWaveFunctionSqTRadial_zero_virtuality :
    photonWaveFunctionSqTRadial Nc αem e m 0 z ρ = 2 * Nc * αem * e ^ 2 / π * m ^ 2 *
      ((z ^ 2 + (1 - z) ^ 2) * besselK 1 (|m| * ρ) ^ 2 + besselK 0 (|m| * ρ) ^ 2) := by
  rw [photonWaveFunctionSqTRadial_def, photonEpsilon_zero_virtuality, sq_abs]
  ring

/-- A real photon has no longitudinal polarisation: the radial profile of `|Ψ_L|²` vanishes at
`Q² = 0`. -/
@[simp]
theorem photonWaveFunctionSqLRadial_zero_virtuality :
    photonWaveFunctionSqLRadial Nc αem e m 0 z ρ = 0 := by
  simp only [photonWaveFunctionSqLRadial_def, mul_zero, zero_mul]

/-- The radial profile of the transverse wave function for a massless quark, where
`ε = √(z (1 - z) Q²)` and the `m² K₀²` term drops. -/
theorem photonWaveFunctionSqTRadial_zero_mass :
    photonWaveFunctionSqTRadial Nc αem e 0 Q2 z ρ = 2 * Nc * αem * e ^ 2 / π *
      ((z ^ 2 + (1 - z) ^ 2) * √(z * (1 - z) * Q2) ^ 2 *
        besselK 1 (√(z * (1 - z) * Q2) * ρ) ^ 2) := by
  rw [photonWaveFunctionSqTRadial_def, photonEpsilon_zero_mass]
  ring

/-- The radial profile of the longitudinal wave function for a massless quark, where
`ε = √(z (1 - z) Q²)`. -/
theorem photonWaveFunctionSqLRadial_zero_mass :
    photonWaveFunctionSqLRadial Nc αem e 0 Q2 z ρ = 2 * Nc * αem * e ^ 2 / π *
      (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (√(z * (1 - z) * Q2) * ρ) ^ 2) := by
  rw [photonWaveFunctionSqLRadial_def, photonEpsilon_zero_mass]

/-- At dipole sizes `ρ ≤ 0` the radial profile of `|Ψ_T|²` takes the junk value `0` of `besselK`
on `(-∞, 0]`. -/
theorem photonWaveFunctionSqTRadial_of_nonpos (hρ : ρ ≤ 0) :
    photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ = 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (photonEpsilon_nonneg m Q2 z) hρ
  rw [photonWaveFunctionSqTRadial_def, besselK_of_nonpos 0 h, besselK_of_nonpos 1 h]
  ring

/-- At dipole sizes `ρ ≤ 0` the radial profile of `|Ψ_L|²` takes the junk value `0` of `besselK`
on `(-∞, 0]`. -/
theorem photonWaveFunctionSqLRadial_of_nonpos (hρ : ρ ≤ 0) :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ = 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (photonEpsilon_nonneg m Q2 z) hρ
  rw [photonWaveFunctionSqLRadial_def, besselK_of_nonpos 0 h]
  ring

/-- At `ε = 0` the radial profile of `|Ψ_T|²` takes the junk value `0` of `besselK` at the origin at
every dipole size. This is a convention, not physics: at `ρ > 0`, `ε² K₁(ε ρ)² → 1 / ρ²` as
`ε → 0⁺`, so for a real photon coupling to a massless quark with `0 < z < 1` the limit as `Q² → 0⁺`
is `(2 N_c α_em e_f² / π) (z² + (1-z)²) / ρ²` (`tendsto_photonWaveFunctionSqT_zero_mass_nhdsGT_zero`
at `‖r‖ = ρ`). -/
theorem photonWaveFunctionSqTRadial_eq_zero_of_photonEpsilon_eq_zero
    (h : photonEpsilon m Q2 z = 0) : photonWaveFunctionSqTRadial Nc αem e m Q2 z = 0 := by
  ext ρ
  rw [photonWaveFunctionSqTRadial_def, h, zero_mul, besselK_of_nonpos 0 le_rfl,
    besselK_of_nonpos 1 le_rfl, Pi.zero_apply]
  ring

/-- At `ε = 0` the radial profile of `|Ψ_L|²` takes the junk value `0` of `besselK` at the origin
at every dipole size. -/
theorem photonWaveFunctionSqLRadial_eq_zero_of_photonEpsilon_eq_zero
    (h : photonEpsilon m Q2 z = 0) : photonWaveFunctionSqLRadial Nc αem e m Q2 z = 0 := by
  ext ρ
  rw [photonWaveFunctionSqLRadial_def, h, zero_mul, besselK_of_nonpos 0 le_rfl, Pi.zero_apply]
  ring

/-- The radial profile of `|Ψ_T|²` is symmetric under exchanging the quark and the antiquark. -/
@[simp]
theorem photonWaveFunctionSqTRadial_one_sub :
    photonWaveFunctionSqTRadial Nc αem e m Q2 (1 - z) ρ =
      photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ := by
  simp only [photonWaveFunctionSqTRadial_def, photonEpsilon_one_sub]
  ring

/-- The radial profile of `|Ψ_L|²` is symmetric under exchanging the quark and the antiquark. -/
@[simp]
theorem photonWaveFunctionSqLRadial_one_sub :
    photonWaveFunctionSqLRadial Nc αem e m Q2 (1 - z) ρ =
      photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ := by
  simp only [photonWaveFunctionSqLRadial_def, photonEpsilon_one_sub]
  ring

/-- The coupling prefactor `N_c α_em e_f²` factors out of the radial profile of `|Ψ_T|²`, leaving
its value at unit couplings, which depends only on the quark mass and the kinematics. -/
theorem photonWaveFunctionSqTRadial_eq_mul :
    photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ =
      Nc * αem * e ^ 2 * photonWaveFunctionSqTRadial 1 1 1 m Q2 z ρ := by
  simp only [photonWaveFunctionSqTRadial_def]
  push_cast
  ring

/-- The coupling prefactor `N_c α_em e_f²` factors out of the radial profile of `|Ψ_L|²`, leaving
its value at unit couplings, which depends only on the quark mass and the kinematics. -/
theorem photonWaveFunctionSqLRadial_eq_mul :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ =
      Nc * αem * e ^ 2 * photonWaveFunctionSqLRadial 1 1 1 m Q2 z ρ := by
  simp only [photonWaveFunctionSqLRadial_def]
  push_cast
  ring

/-! ### Positivity -/

/-- For `α_em ≥ 0` the radial profile of `|Ψ_T|²` is non-negative for every momentum fraction,
virtuality, quark mass and dipole size. -/
theorem photonWaveFunctionSqTRadial_nonneg (hα : 0 ≤ αem) :
    0 ≤ photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ := by
  rw [photonWaveFunctionSqTRadial_def]
  positivity

/-- For `α_em ≥ 0` the radial profile of `|Ψ_L|²` is non-negative at every non-negative
virtuality. -/
theorem photonWaveFunctionSqLRadial_nonneg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) :
    0 ≤ photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ := by
  rw [photonWaveFunctionSqLRadial_def]
  positivity

/-- For nonzero `N_c` and `e_f` and `α_em > 0`, the radial profile of `|Ψ_T|²` is positive at every
positive dipole size once `ε > 0`. -/
theorem photonWaveFunctionSqTRadial_pos [NeZero Nc] (hα : 0 < αem) (he : e ≠ 0)
    (hε : 0 < photonEpsilon m Q2 z) (hρ : 0 < ρ) :
    0 < photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ := by
  have hNc := NeZero.ne Nc
  have hz : 0 < z ^ 2 + (1 - z) ^ 2 := by nlinarith [sq_nonneg (2 * z - 1)]
  have hK := besselK_pos 1 (mul_pos hε hρ)
  rw [photonWaveFunctionSqTRadial_def]
  positivity

/-- For nonzero `N_c` and `e_f` and `α_em > 0`, the radial profile of `|Ψ_L|²` is positive at every
positive dipole size once `ε > 0` and its coefficient `Q² z² (1 - z)²` is positive, for instance
for `Q² > 0` and `0 < z < 1`. -/
theorem photonWaveFunctionSqLRadial_pos [NeZero Nc] (hα : 0 < αem) (he : e ≠ 0)
    (hQz : 0 < Q2 * z ^ 2 * (1 - z) ^ 2) (hε : 0 < photonEpsilon m Q2 z) (hρ : 0 < ρ) :
    0 < photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ := by
  have hNc := NeZero.ne Nc
  have hK := besselK_pos 0 (mul_pos hε hρ)
  rw [photonWaveFunctionSqLRadial_def]
  exact mul_pos (by positivity) (mul_pos (by linarith) (pow_pos hK 2))

/-! ### Bounds in the dipole size -/

/-- Large dipoles are exponentially suppressed in the radial profile of the transverse wave
function: on the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`, for `α_em ≥ 0`, it is at most
`(4 N_c α_em e_f² / π) (ε + 1/ρ)² exp (-2 ε ρ)`. -/
theorem photonWaveFunctionSqTRadial_le_mul_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ ≤ 4 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ρ⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ρ)))) := by
  have hε₂ := photonEpsilon_sq_of_mem_Icc (m := m) hQ hz
  set ε := photonEpsilon m Q2 z
  have hzz : z ^ 2 + (1 - z) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have h₁ := mul_besselK_sq_le_add_inv_sq_mul_exp_neg (a := ε) (b := ρ) (ν := 1)
    (mul_le_of_le_one_left (sq_nonneg _) hzz) (by norm_num)
  have h₂ := mul_besselK_sq_le_add_inv_sq_mul_exp_neg (a := ε) (b := ρ) (c := m ^ 2) (ν := 0)
    (by rw [hε₂]; linarith [mul_one_sub_mul_nonneg hQ hz]) (by norm_num)
  rw [photonWaveFunctionSqTRadial_def]
  calc 2 * Nc * αem * e ^ 2 / π * ((z ^ 2 + (1 - z) ^ 2) * ε ^ 2 * besselK 1 (ε * ρ) ^ 2 +
        m ^ 2 * besselK 0 (ε * ρ) ^ 2)
      ≤ 2 * Nc * αem * e ^ 2 / π * (2 * ((ε + ρ⁻¹) ^ 2 * exp (-(2 * (ε * ρ))))) := by
        gcongr
        linarith
    _ = _ := by ring

/-- Large dipoles are exponentially suppressed in the radial profile of the longitudinal wave
function: on the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`, for `α_em ≥ 0`, it is at most
`(2 N_c α_em e_f² / π) (ε + 1/ρ)² exp (-2 ε ρ)`. -/
theorem photonWaveFunctionSqLRadial_le_mul_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ ≤ 2 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ρ⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ρ)))) := by
  have hε : 4 * Q2 * z ^ 2 * (1 - z) ^ 2 ≤ photonEpsilon m Q2 z ^ 2 := by
    rw [photonEpsilon_sq_of_mem_Icc hQ hz]
    nlinarith [sq_nonneg (2 * z - 1), sq_nonneg m, mul_one_sub_mul_nonneg hQ hz]
  rw [photonWaveFunctionSqLRadial_def]
  exact mul_le_mul_of_nonneg_left (mul_besselK_sq_le_add_inv_sq_mul_exp_neg (ν := 0) hε
    (by norm_num)) (by positivity)

/-- The radial profile of the transverse wave function is bounded by `4 N_c α_em e_f² / (π ρ²)`
for `α_em ≥ 0`, uniformly in the quark mass and in the momentum fraction `z ∈ [0, 1]`
and the virtuality `Q² ≥ 0`. -/
theorem photonWaveFunctionSqTRadial_le_mul_one_div_sq (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ ≤ 4 * Nc * αem * e ^ 2 / π * (1 / ρ ^ 2) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [photonWaveFunctionSqTRadial_of_nonpos hρ]
    positivity
  refine (photonWaveFunctionSqTRadial_le_mul_add_inv_sq_mul_exp_neg hα hQ hz).trans ?_
  gcongr
  exact add_inv_sq_mul_exp_neg_le_one_div_sq (photonEpsilon_nonneg m Q2 z) hρ

/-- The radial profile of the longitudinal wave function is bounded by `2 N_c α_em e_f² / (π ρ²)`
for `α_em ≥ 0`, uniformly in the quark mass and in the momentum fraction `z ∈ [0, 1]`
and the virtuality `Q² ≥ 0`. -/
theorem photonWaveFunctionSqLRadial_le_mul_one_div_sq (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ ≤ 2 * Nc * αem * e ^ 2 / π * (1 / ρ ^ 2) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [photonWaveFunctionSqLRadial_of_nonpos hρ]
    positivity
  refine (photonWaveFunctionSqLRadial_le_mul_add_inv_sq_mul_exp_neg hα hQ hz).trans ?_
  gcongr
  exact add_inv_sq_mul_exp_neg_le_one_div_sq (photonEpsilon_nonneg m Q2 z) hρ

/-- The radial profile of the longitudinal wave function in terms of `K_{1/2}`: for
`α_em ≥ 0` and `Q² ≥ 0`, since `K₀(y) ≤ √(π / 2y) exp (-y)`, it is at most
`4 N_c α_em e_f² Q² z² (1-z)² exp (-2 ε ρ) / (ε ρ)` for `ρ ≥ 0`. Unlike
`photonWaveFunctionSqLRadial_le_mul_add_inv_sq_mul_exp_neg` this is integrable against
`ρ dρ` at the origin. -/
theorem photonWaveFunctionSqLRadial_le_mul_exp_neg_div (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hρ : 0 ≤ ρ) :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ ≤ 4 * Nc * αem * e ^ 2 *
      (Q2 * z ^ 2 * (1 - z) ^ 2) * exp (-(2 * (photonEpsilon m Q2 z * ρ))) /
        (photonEpsilon m Q2 z * ρ) := by
  rcases (mul_nonneg (photonEpsilon_nonneg m Q2 z) hρ).eq_or_lt with hy | hy
  · -- At `ε ρ = 0` both sides vanish.
    rw [← hy, div_zero]
    rcases mul_eq_zero.1 hy.symm with h | h
    · rw [photonWaveFunctionSqLRadial_eq_zero_of_photonEpsilon_eq_zero h, Pi.zero_apply]
    · rw [photonWaveFunctionSqLRadial_of_nonpos h.le]
  set y := photonEpsilon m Q2 z * ρ
  have hK := besselK_sq_le_div_mul_exp_neg (ν := 0) (by norm_num) hy
  rw [photonWaveFunctionSqLRadial_def]
  calc 2 * Nc * αem * e ^ 2 / π * (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 y ^ 2)
      ≤ 2 * Nc * αem * e ^ 2 / π * (4 * Q2 * z ^ 2 * (1 - z) ^ 2 *
          (π / (2 * y) * exp (-(2 * y)))) := by
        gcongr
    _ = _ := by
        field_simp

/-! ### Measurability and integrability -/

/-- The radial profile of `|Ψ_T|²` depends measurably on the quark mass, the virtuality, the
momentum fraction and the dipole size. -/
@[fun_prop]
protected theorem _root_.Measurable.photonWaveFunctionSqTRadial {X : Type*} [MeasurableSpace X]
    {m Q2 z ρ : X → ℝ} (hm : Measurable m) (hQ : Measurable Q2) (hz : Measurable z)
    (hρ : Measurable ρ) :
    Measurable fun x ↦ SmallX.photonWaveFunctionSqTRadial Nc αem e (m x) (Q2 x) (z x) (ρ x) := by
  simp only [photonWaveFunctionSqTRadial_def]
  fun_prop

/-- The radial profile of `|Ψ_L|²` depends measurably on the quark mass, the virtuality, the
momentum fraction and the dipole size. -/
@[fun_prop]
protected theorem _root_.Measurable.photonWaveFunctionSqLRadial {X : Type*} [MeasurableSpace X]
    {m Q2 z ρ : X → ℝ} (hm : Measurable m) (hQ : Measurable Q2) (hz : Measurable z)
    (hρ : Measurable ρ) :
    Measurable fun x ↦ SmallX.photonWaveFunctionSqLRadial Nc αem e (m x) (Q2 x) (z x) (ρ x) := by
  simp only [photonWaveFunctionSqLRadial_def]
  fun_prop

/-- For `Q² ≥ 0`, at fixed dipole size, the radial profile of `|Ψ_T|²` is integrable in the
momentum fraction. -/
theorem integrableOn_Icc_photonWaveFunctionSqTRadial (hQ : 0 ≤ Q2) :
    IntegrableOn (fun z ↦ photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ) (Icc 0 1) := by
  -- Reduce to unit couplings, where `α_em = 1 ≥ 0` makes the non-negativity and `1 / ρ²` bounds
  -- available.
  simp_rw [photonWaveFunctionSqTRadial_eq_mul (Nc := Nc) (αem := αem) (e := e)]
  have h1 : IntegrableOn (fun z ↦ photonWaveFunctionSqTRadial 1 1 1 m Q2 z ρ) (Icc 0 1) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top (by fun_prop)
      (4 / π * (1 / ρ ^ 2)) ((ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (photonWaveFunctionSqTRadial_nonneg zero_le_one)]
    simpa using
      photonWaveFunctionSqTRadial_le_mul_one_div_sq (Nc := 1) (e := 1) (m := m) zero_le_one hQ hz
  exact h1.const_mul _

/-- For `Q² ≥ 0`, at fixed dipole size, the radial profile of `|Ψ_L|²` is integrable in the
momentum fraction. -/
theorem integrableOn_Icc_photonWaveFunctionSqLRadial (hQ : 0 ≤ Q2) :
    IntegrableOn (fun z ↦ photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ) (Icc 0 1) := by
  -- Reduce to unit couplings, where `α_em = 1 ≥ 0` makes the non-negativity and `1 / ρ²` bounds
  -- available.
  simp_rw [photonWaveFunctionSqLRadial_eq_mul (Nc := Nc) (αem := αem) (e := e)]
  have h1 : IntegrableOn (fun z ↦ photonWaveFunctionSqLRadial 1 1 1 m Q2 z ρ) (Icc 0 1) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top (by fun_prop)
      (2 / π * (1 / ρ ^ 2)) ((ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (photonWaveFunctionSqLRadial_nonneg zero_le_one hQ)]
    simpa using
      photonWaveFunctionSqLRadial_le_mul_one_div_sq (Nc := 1) (e := 1) (m := m) zero_le_one hQ hz
  exact h1.const_mul _

/-- The `1 / ρ²` behaviour of the radial profile of `|Ψ_T|²` at small `ρ` is sharp: for
`α_em ≥ 0`, once `ε > 0`, it is at least `(N_c α_em e_f² / π) exp (-2 ε ρ) / ρ²` for `ρ ≥ 0`,
from `exp (-y) / y < K₁(y)`. -/
theorem mul_exp_neg_div_sq_le_photonWaveFunctionSqTRadial (hα : 0 ≤ αem)
    (hε : 0 < photonEpsilon m Q2 z) (hρ₀ : 0 ≤ ρ) :
    Nc * αem * e ^ 2 / π * (exp (-(2 * (photonEpsilon m Q2 z * ρ))) / ρ ^ 2) ≤
      photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ := by
  rcases hρ₀.eq_or_lt with rfl | hρ
  · rw [photonWaveFunctionSqTRadial_of_nonpos le_rfl]
    simp
  set ε := photonEpsilon m Q2 z
  have hK2 := (exp_neg_div_sq_lt_sq_mul_besselK_one_sq hε hρ).le
  have hzz : 1 / 2 ≤ z ^ 2 + (1 - z) ^ 2 := by nlinarith [sq_nonneg (2 * z - 1)]
  rw [photonWaveFunctionSqTRadial_def]
  calc Nc * αem * e ^ 2 / π * (exp (-(2 * (ε * ρ))) / ρ ^ 2)
      = 2 * Nc * αem * e ^ 2 / π * (1 / 2 * (exp (-(2 * (ε * ρ))) / ρ ^ 2)) := by ring
    _ ≤ 2 * Nc * αem * e ^ 2 / π * ((z ^ 2 + (1 - z) ^ 2) * ε ^ 2 * besselK 1 (ε * ρ) ^ 2 +
          m ^ 2 * besselK 0 (ε * ρ) ^ 2) := by
        gcongr ?_ * ?_
        have : 0 ≤ m ^ 2 * besselK 0 (ε * ρ) ^ 2 := by positivity
        nlinarith [mul_le_mul hzz hK2 (by positivity) (by positivity)]

/-! ### Continuity -/

/-- The radial profile of `|Ψ_T|²` depends continuously on the quark mass, the virtuality, the
momentum fraction and the dipole size at every point where these do, provided `ε > 0` and `ρ ≠ 0`
there. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonWaveFunctionSqTRadial {X : Type*} [TopologicalSpace X]
    {m Q2 z ρ : X → ℝ} {x : X} (hm : ContinuousAt m x) (hQ : ContinuousAt Q2 x)
    (hz : ContinuousAt z x) (hρ : ContinuousAt ρ x) (hε : 0 < photonEpsilon (m x) (Q2 x) (z x))
    (hρ0 : ρ x ≠ 0) :
    ContinuousAt (fun y ↦ SmallX.photonWaveFunctionSqTRadial Nc αem e (m y) (Q2 y) (z y) (ρ y))
      x := by
  have hK₀ : ContinuousAt (fun y ↦ besselK 0 (photonEpsilon (m y) (Q2 y) (z y) * ρ y)) x :=
    ContinuousAt.besselK 0 (by fun_prop) (mul_ne_zero hε.ne' hρ0)
  have hK₁ : ContinuousAt (fun y ↦ besselK 1 (photonEpsilon (m y) (Q2 y) (z y) * ρ y)) x :=
    ContinuousAt.besselK 1 (by fun_prop) (mul_ne_zero hε.ne' hρ0)
  simp only [photonWaveFunctionSqTRadial_def]
  fun_prop

/-- The radial profile of `|Ψ_L|²` depends continuously on the quark mass, the virtuality, the
momentum fraction and the dipole size at every point where these do, provided `ε > 0` and `ρ ≠ 0`
there. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonWaveFunctionSqLRadial {X : Type*} [TopologicalSpace X]
    {m Q2 z ρ : X → ℝ} {x : X} (hm : ContinuousAt m x) (hQ : ContinuousAt Q2 x)
    (hz : ContinuousAt z x) (hρ : ContinuousAt ρ x) (hε : 0 < photonEpsilon (m x) (Q2 x) (z x))
    (hρ0 : ρ x ≠ 0) :
    ContinuousAt (fun y ↦ SmallX.photonWaveFunctionSqLRadial Nc αem e (m y) (Q2 y) (z y) (ρ y))
      x := by
  have hK₀ : ContinuousAt (fun y ↦ besselK 0 (photonEpsilon (m y) (Q2 y) (z y) * ρ y)) x :=
    ContinuousAt.besselK 0 (by fun_prop) (mul_ne_zero hε.ne' hρ0)
  simp only [photonWaveFunctionSqLRadial_def]
  fun_prop

/-! ### The real-photon limit -/

/-- The radial profile of the longitudinal wave function is bounded by
`N_c α_em e_f² √(z (1 - z) Q²) / ρ` on the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`, for `α_em ≥ 0`
and `ρ ≥ 0`, so it vanishes at least as fast as `√Q²` as `Q² → 0⁺`, uniformly in the quark mass. -/
theorem photonWaveFunctionSqLRadial_le_mul_sqrt_div (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1)
    (hρ₀ : 0 ≤ ρ) :
    photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ ≤ Nc * αem * e ^ 2 * √(z * (1 - z) * Q2) / ρ := by
  rcases hρ₀.eq_or_lt with rfl | hρ
  · rw [photonWaveFunctionSqLRadial_of_nonpos le_rfl, div_zero]
  have hε₂ := photonEpsilon_sq_of_mem_Icc (m := m) hQ hz
  set ε := photonEpsilon m Q2 z
  set w := z * (1 - z) * Q2
  have hw : 0 ≤ w := mul_one_sub_mul_nonneg hQ hz
  rcases (photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqLRadial_eq_zero_of_photonEpsilon_eq_zero h.symm, Pi.zero_apply]
    positivity
  have hwε : √w ≤ ε := sqrt_le_iff.2 ⟨h.le, by rw [hε₂]; linarith [sq_nonneg m]⟩
  -- `Q² z² (1 - z)² / ε = z (1 - z) w / ε ≤ √w / 4`.
  have hkey : Q2 * z ^ 2 * (1 - z) ^ 2 / ε ≤ √w / 4 := by
    rw [div_le_iff₀ h]
    have hsq : w = √w * √w := (mul_self_sqrt hw).symm
    have h4 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * z - 1)]
    calc Q2 * z ^ 2 * (1 - z) ^ 2 = z * (1 - z) * w := by ring
      _ ≤ 1 / 4 * w := by gcongr
      _ = 1 / 4 * (√w * √w) := by rw [← hsq]
      _ ≤ √w / 4 * ε := by nlinarith [sqrt_nonneg w]
  calc photonWaveFunctionSqLRadial Nc αem e m Q2 z ρ
      ≤ 4 * Nc * αem * e ^ 2 * (Q2 * z ^ 2 * (1 - z) ^ 2) * exp (-(2 * (ε * ρ))) /
          (ε * ρ) := photonWaveFunctionSqLRadial_le_mul_exp_neg_div hα hQ hρ.le
    _ ≤ 4 * Nc * αem * e ^ 2 * (Q2 * z ^ 2 * (1 - z) ^ 2) / (ε * ρ) := by
        gcongr ?_ / _
        have := mul_pos h hρ
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))
    _ = 4 * Nc * αem * e ^ 2 * (Q2 * z ^ 2 * (1 - z) ^ 2 / ε) / ρ := by
        field_simp
    _ ≤ 4 * Nc * αem * e ^ 2 * (√w / 4) / ρ := by gcongr
    _ = Nc * αem * e ^ 2 * √w / ρ := by ring

end SmallX
end QFT
end EpsilonEridani
