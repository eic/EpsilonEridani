/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The light-cone wave functions of a virtual photon

In the colour-dipole picture of deep-inelastic scattering at small `x`, the virtual photon of
virtuality `Q²` fluctuates into a quark-antiquark pair of flavour `f` (charge `e_f` in units of the
positron charge, mass `m_f`) long before the target. The quark carries the fraction `z` of the
photon's light-cone momentum and the pair has transverse separation `r`. The squared light-cone
wave functions, summed over helicities and colours, are (Nikolaev and Zakharov 1991; in the
normalisation of Kowalski and Teaney 2003)

```
|Ψ_T|² = (2 N_c α_em e_f² / π) [(z² + (1-z)²) ε² K₁(ε r)² + m_f² K₀(ε r)²],
|Ψ_L|² = (2 N_c α_em e_f² / π) [4 Q² z² (1-z)² K₀(ε r)²],
```

with `ε² = z (1 - z) Q² + m_f²` and `K₀`, `K₁` the modified Bessel functions of the second kind
(`EpsilonEridani.besselK`). The normalisation is that of Kowalski and Teaney, fixed by the
virtual-photon cross sections `σ_{T,L} = Σ_f ∫ d²r ∫₀¹ dz / (4π) |Ψ_{T,L}|² σ_dipole(r)`; the
coupling prefactor `N_c α_em e_f²` factors out of both (`photonWaveFunctionSqT_eq_mul`).

Since `besselK ν x` is defined as `0` for `x ≤ 0`, both wave functions evaluate to `0` at `r = 0`
and wherever `ε = 0`. These are conventions, not limits: `|Ψ_T|²` diverges like `1 / r²` as
`r → 0` once `ε > 0`.

The results are the analytic properties a dipole cross section is integrated against:

* both squared wave functions are non-negative, symmetric under `z ↦ 1 - z`, and positive away
  from the degenerate configurations;
* on the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`, both are bounded by a multiple of
  `(ε + 1/r)² exp (-2 ε r)`, so dipoles much larger than `1 / ε` are exponentially suppressed,
  and by a multiple of `1 / r²` uniformly in `m_f` and in `(z, Q²)` on that region; hence both are
  integrable in `z` over `[0, 1]` at every fixed `r`;
* the longitudinal one is integrable over the transverse plane, while for nonzero `N_c`, `α_em`
  and `e_f` the transverse one is *not* whenever `ε > 0`: it is bounded below by a multiple of
  `exp (-2 ε r) / r²`, so its normalisation diverges logarithmically at small `r`. Only after
  weighting by a dipole cross section that vanishes like `r²` at the origin (colour transparency)
  is the transverse cross section finite;
* both are measurable in all their variables, and jointly continuous in `(m_f, Q², z, r)` where
  `ε > 0` and `r ≠ 0`; in particular the massless limit of either exists at `Q² > 0` and
  `0 < z < 1`;
* the real-photon limit: as `Q² → 0⁺`, for `0 ≤ z ≤ 1`, the longitudinal wave function vanishes
  at least as fast as `√Q²` (`photonWaveFunctionSqL_le_mul_sqrt_div`), uniformly in the quark mass
  (including `m_f = 0`, where `ε → 0`), while the transverse one does not vanish: for `m_f ≠ 0`
  it tends to its value `(2 N_c α_em e_f² / π) m_f² [(z² + (1-z)²) K₁(|m_f| r)² + K₀(|m_f| r)²]`
  at `Q² = 0`, which is positive for `N_c ≠ 0`, `α_em > 0`, `e_f ≠ 0` and `r ≠ 0`, and for
  `m_f = 0` and `0 < z < 1` it tends to `(2 N_c α_em e_f² / π) (z² + (1-z)²) / r²`, through
  `x K₁(x) → 1` as `x → 0⁺`. The latter limit is not the formal value at `Q² = 0`, which is the
  junk value `0` forced by `ε = 0` and `besselK ν 0 = 0`.

## Main definitions

* `EpsilonEridani.QFT.SmallX.photonEpsilon m Q2 z`: the scale `ε = √(z (1 - z) Q² + m²)`.
* `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqTRadial`,
  `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqLRadial`: the squared transverse and longitudinal
  wave functions as functions of the dipole size `ρ`.
* `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqT`,
  `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqL`: the squared wave functions `|Ψ_T|²`,
  `|Ψ_L|²` as functions of the transverse separation vector `r`, the radial profiles at `‖r‖`.

## Main statements

Every statement about `|Ψ_T|²` or `|Ψ_L|²` below, except the vector-only ones listed next, is first
proved for the radial profile, under the name with `Radial` appended to the wave function (for
instance `photonWaveFunctionSqTRadial_le_mul_one_div_sq`,
`ContinuousAt.photonWaveFunctionSqLRadial`), with the dipole size `ρ` in place of `‖r‖`; the
statement for the vector form then follows at `ρ = ‖r‖` (`photonWaveFunctionSqT_eq_radial_norm`).
The radial counterparts of `photonWaveFunctionSqT_zero_separation` and
`photonWaveFunctionSqL_zero_separation` are `photonWaveFunctionSqTRadial_of_nonpos` and
`photonWaveFunctionSqLRadial_of_nonpos`, which cover all `ρ ≤ 0`. The statements that exist only
in the vector form, with no radial version, are the radiality `photonWaveFunctionSqT_eq_comp_norm`
and `photonWaveFunctionSqL_eq_comp_norm`, the integrability of `|Ψ_L|²` over the transverse plane
`integrable_photonWaveFunctionSqL` and the non-integrability of `|Ψ_T|²`
`not_integrable_photonWaveFunctionSqT`, the joint continuity `continuousAt_photonWaveFunctionSqT`
and `continuousAt_photonWaveFunctionSqL`, the continuity in the separation
`continuousOn_photonWaveFunctionSqT` and `continuousOn_photonWaveFunctionSqL`, and the real-photon
limits `continuousAt_photonWaveFunctionSqT_zero_virtuality`,
`tendsto_photonWaveFunctionSqT_zero_mass_nhdsGT_zero` and
`continuousWithinAt_photonWaveFunctionSqL_zero_virtuality`. At `ρ ≤ 0` the profiles take the junk
value `0` (`photonWaveFunctionSqTRadial_of_nonpos`), so the upper bounds on the vector forms, the
radial bounds `_le_mul_add_inv_sq_mul_exp_neg` and `_le_mul_one_div_sq`, and the integrability in
`z` need no hypothesis on `ρ` or `r`; the radial bounds
`photonWaveFunctionSqLRadial_le_mul_exp_neg_div` and `photonWaveFunctionSqLRadial_le_mul_sqrt_div`
assume `0 ≤ ρ`.

* `photonWaveFunctionSqT_zero_virtuality`, `photonWaveFunctionSqL_zero_virtuality`,
  `photonWaveFunctionSqT_zero_mass`, `photonWaveFunctionSqL_zero_mass`,
  `photonWaveFunctionSqT_zero_separation`, `photonWaveFunctionSqL_zero_separation`: the values
  at `Q² = 0`, at `m_f = 0` and at `r = 0`, and
  `photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero`,
  `photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero`: the junk value `0` at `ε = 0`.
* `photonWaveFunctionSqT_eq_comp_norm`, `photonWaveFunctionSqL_eq_comp_norm`: both are radial,
  given by their radial profiles, and
  `photonWaveFunctionSqT_eq_mul`, `photonWaveFunctionSqL_eq_mul`: both are `N_c α_em e_f²` times
  their value at unit couplings.
* `photonWaveFunctionSqT_nonneg`, `photonWaveFunctionSqL_nonneg`, `photonWaveFunctionSqT_pos`,
  `photonWaveFunctionSqL_pos`: positivity.
* `photonWaveFunctionSqT_le_mul_add_inv_sq_mul_exp_neg`,
  `photonWaveFunctionSqL_le_mul_add_inv_sq_mul_exp_neg`: exponential suppression of large dipoles.
* `photonWaveFunctionSqT_le_mul_one_div_sq`, `photonWaveFunctionSqL_le_mul_one_div_sq`: the uniform
  `1 / r²` bound, of the right order for `|Ψ_T|²` as `r → 0` at fixed `ε > 0`, by
  `mul_exp_neg_div_sq_le_photonWaveFunctionSqT`.
* `photonWaveFunctionSqL_le_mul_exp_neg_div`: the bound on `|Ψ_L|²` through `K_{1/2}`, integrable
  at `r = 0`.
* `Measurable.photonWaveFunctionSqT`, `Measurable.photonWaveFunctionSqL`: measurability.
* `integrableOn_photonWaveFunctionSqT_momentumFraction`,
  `integrableOn_photonWaveFunctionSqL_momentumFraction`: integrability in `z`.
* `integrable_photonWaveFunctionSqL`: integrability of `|Ψ_L|²` over the transverse plane.
* `not_integrable_photonWaveFunctionSqT`: non-integrability of `|Ψ_T|²` over the transverse plane.
* `ContinuousAt.photonWaveFunctionSqT`, `ContinuousAt.photonWaveFunctionSqL`: continuity of the
  composition with continuous kinematics where `ε > 0` and `r ≠ 0`; in particular
  `continuousAt_photonWaveFunctionSqT`, `continuousAt_photonWaveFunctionSqL`: joint continuity in
  the quark mass, the virtuality, the momentum fraction and the separation, and
  `continuousOn_photonWaveFunctionSqT`, `continuousOn_photonWaveFunctionSqL`: continuity in the
  separation away from `r = 0`.
* `continuousAt_photonWaveFunctionSqT_zero_virtuality`,
  `tendsto_photonWaveFunctionSqT_zero_mass_nhdsGT_zero`,
  `continuousWithinAt_photonWaveFunctionSqL_zero_virtuality`: the real-photon limit, with the rate
  bound `photonWaveFunctionSqL_le_mul_sqrt_div`.

## References

* N. N. Nikolaev and B. G. Zakharov, *Colour transparency and scaling properties of nuclear
  shadowing in deep inelastic scattering*, Z. Phys. C **49** (1991) 607.
* H. Kowalski and D. Teaney, *An impact parameter dipole saturation model*, Phys. Rev. D **68**
  (2003) 114005, eqs. (5)–(6).
* Yu. V. Kovchegov and E. Levin, *Quantum Chromodynamics at High Energy*, Cambridge University
  Press (2012), §4.1.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Real MeasureTheory Set Filter Topology Metric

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
theorem photonEpsilon_one_sub (m Q2 z : ℝ) : photonEpsilon m Q2 (1 - z) = photonEpsilon m Q2 z := by
  rw [photonEpsilon_def, photonEpsilon_def]
  ring_nf

/-- For a real photon, `ε = |m|`. -/
@[simp]
theorem photonEpsilon_zero_virtuality (m z : ℝ) : photonEpsilon m 0 z = |m| := by
  rw [photonEpsilon_def, mul_zero, zero_add, sqrt_sq_eq_abs]

/-- For a massless quark, `ε = √(z (1 - z) Q²)`. -/
@[simp]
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

/-- The squared light-cone wave function `|Ψ_T|²` of a transversely polarised photon as a function
of the transverse separation vector `r` of the pair: its radial profile at the dipole size `‖r‖`. -/
def photonWaveFunctionSqT (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  photonWaveFunctionSqTRadial Nc αem e m Q2 z ‖r‖

/-- The squared light-cone wave function `|Ψ_L|²` of a longitudinally polarised photon as a
function of the transverse separation vector `r` of the pair: its radial profile at the dipole size
`‖r‖`. -/
def photonWaveFunctionSqL (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  photonWaveFunctionSqLRadial Nc αem e m Q2 z ‖r‖

variable {Nc : ℕ} {αem e m Q2 z ρ : ℝ} {r : EuclideanSpace ℝ (Fin 2)}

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

/-- `|Ψ_T|²` at the separation `r` is its radial profile at `‖r‖`. -/
theorem photonWaveFunctionSqT_eq_radial_norm (Nc : ℕ) (αem e m Q2 z : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    photonWaveFunctionSqT Nc αem e m Q2 z r = photonWaveFunctionSqTRadial Nc αem e m Q2 z ‖r‖ :=
  (rfl)

/-- `|Ψ_L|²` at the separation `r` is its radial profile at `‖r‖`. -/
theorem photonWaveFunctionSqL_eq_radial_norm (Nc : ℕ) (αem e m Q2 z : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    photonWaveFunctionSqL Nc αem e m Q2 z r = photonWaveFunctionSqLRadial Nc αem e m Q2 z ‖r‖ :=
  (rfl)

/-- `|Ψ_T|²` is radial: it is its radial profile composed with the norm of the separation. -/
theorem photonWaveFunctionSqT_eq_comp_norm (Nc : ℕ) (αem e m Q2 z : ℝ) :
    photonWaveFunctionSqT Nc αem e m Q2 z =
      photonWaveFunctionSqTRadial Nc αem e m Q2 z ∘ (‖·‖) :=
  (rfl)

/-- `|Ψ_L|²` is radial: it is its radial profile composed with the norm of the separation. -/
theorem photonWaveFunctionSqL_eq_comp_norm (Nc : ℕ) (αem e m Q2 z : ℝ) :
    photonWaveFunctionSqL Nc αem e m Q2 z =
      photonWaveFunctionSqLRadial Nc αem e m Q2 z ∘ (‖·‖) :=
  (rfl)

/-- The formula for `photonWaveFunctionSqT`. -/
theorem photonWaveFunctionSqT_def (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    photonWaveFunctionSqT Nc αem e m Q2 z r = 2 * Nc * αem * e ^ 2 / π *
      ((z ^ 2 + (1 - z) ^ 2) * photonEpsilon m Q2 z ^ 2 *
          besselK 1 (photonEpsilon m Q2 z * ‖r‖) ^ 2 +
        m ^ 2 * besselK 0 (photonEpsilon m Q2 z * ‖r‖) ^ 2) := by
  rw [photonWaveFunctionSqT_eq_radial_norm, photonWaveFunctionSqTRadial_def]

/-- The formula for `photonWaveFunctionSqL`. -/
theorem photonWaveFunctionSqL_def (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    photonWaveFunctionSqL Nc αem e m Q2 z r = 2 * Nc * αem * e ^ 2 / π *
      (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (photonEpsilon m Q2 z * ‖r‖) ^ 2) := by
  rw [photonWaveFunctionSqL_eq_radial_norm, photonWaveFunctionSqLRadial_def]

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
theorem photonWaveFunctionSqTRadial_one_sub :
    photonWaveFunctionSqTRadial Nc αem e m Q2 (1 - z) ρ =
      photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ := by
  simp only [photonWaveFunctionSqTRadial_def, photonEpsilon_one_sub]
  ring

/-- The radial profile of `|Ψ_L|²` is symmetric under exchanging the quark and the antiquark. -/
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

/-- The transverse wave function of a real photon, where `ε = |m|`. -/
theorem photonWaveFunctionSqT_zero_virtuality :
    photonWaveFunctionSqT Nc αem e m 0 z r = 2 * Nc * αem * e ^ 2 / π * m ^ 2 *
      ((z ^ 2 + (1 - z) ^ 2) * besselK 1 (|m| * ‖r‖) ^ 2 + besselK 0 (|m| * ‖r‖) ^ 2) := by
  rw [photonWaveFunctionSqT_eq_radial_norm, photonWaveFunctionSqTRadial_zero_virtuality]

/-- A real photon has no longitudinal polarisation: `|Ψ_L|² = 0` at `Q² = 0`. -/
@[simp]
theorem photonWaveFunctionSqL_zero_virtuality : photonWaveFunctionSqL Nc αem e m 0 z r = 0 := by
  rw [photonWaveFunctionSqL_eq_radial_norm, photonWaveFunctionSqLRadial_zero_virtuality]

/-- The transverse wave function for a massless quark, where `ε = √(z (1 - z) Q²)` and the
`m² K₀²` term drops. -/
theorem photonWaveFunctionSqT_zero_mass :
    photonWaveFunctionSqT Nc αem e 0 Q2 z r = 2 * Nc * αem * e ^ 2 / π *
      ((z ^ 2 + (1 - z) ^ 2) * √(z * (1 - z) * Q2) ^ 2 *
        besselK 1 (√(z * (1 - z) * Q2) * ‖r‖) ^ 2) := by
  rw [photonWaveFunctionSqT_eq_radial_norm, photonWaveFunctionSqTRadial_zero_mass]

/-- The longitudinal wave function for a massless quark, where `ε = √(z (1 - z) Q²)`. -/
theorem photonWaveFunctionSqL_zero_mass :
    photonWaveFunctionSqL Nc αem e 0 Q2 z r = 2 * Nc * αem * e ^ 2 / π *
      (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (√(z * (1 - z) * Q2) * ‖r‖) ^ 2) := by
  rw [photonWaveFunctionSqL_eq_radial_norm, photonWaveFunctionSqLRadial_zero_mass]

/-- At zero separation `|Ψ_T|²` takes the junk value `0` of `besselK` at the origin. -/
@[simp]
theorem photonWaveFunctionSqT_zero_separation : photonWaveFunctionSqT Nc αem e m Q2 z 0 = 0 := by
  rw [photonWaveFunctionSqT_eq_radial_norm, norm_zero, photonWaveFunctionSqTRadial_of_nonpos le_rfl]

/-- At zero separation `|Ψ_L|²` takes the junk value `0` of `besselK` at the origin. -/
@[simp]
theorem photonWaveFunctionSqL_zero_separation : photonWaveFunctionSqL Nc αem e m Q2 z 0 = 0 := by
  rw [photonWaveFunctionSqL_eq_radial_norm, norm_zero, photonWaveFunctionSqLRadial_of_nonpos le_rfl]

/-- At `ε = 0` `|Ψ_T|²` takes the junk value `0` of `besselK` at the origin at every separation.
This is a convention, not physics: for a real photon coupling to a massless quark, with
`0 < z < 1` and `r ≠ 0`, the limit as `Q² → 0⁺` is `(2 N_c α_em e_f² / π) (z² + (1-z)²) / ‖r‖²`
(`tendsto_photonWaveFunctionSqT_zero_mass_nhdsGT_zero`). -/
theorem photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero (h : photonEpsilon m Q2 z = 0) :
    photonWaveFunctionSqT Nc αem e m Q2 z = 0 := by
  rw [photonWaveFunctionSqT_eq_comp_norm,
    photonWaveFunctionSqTRadial_eq_zero_of_photonEpsilon_eq_zero h, Pi.zero_comp]

/-- At `ε = 0` `|Ψ_L|²` takes the junk value `0` of `besselK` at the origin at every separation. -/
theorem photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero (h : photonEpsilon m Q2 z = 0) :
    photonWaveFunctionSqL Nc αem e m Q2 z = 0 := by
  rw [photonWaveFunctionSqL_eq_comp_norm,
    photonWaveFunctionSqLRadial_eq_zero_of_photonEpsilon_eq_zero h, Pi.zero_comp]

/-- `|Ψ_T|²` is symmetric under exchanging the quark and the antiquark. -/
theorem photonWaveFunctionSqT_one_sub :
    photonWaveFunctionSqT Nc αem e m Q2 (1 - z) r = photonWaveFunctionSqT Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqT_eq_radial_norm, photonWaveFunctionSqT_eq_radial_norm,
    photonWaveFunctionSqTRadial_one_sub]

/-- `|Ψ_L|²` is symmetric under exchanging the quark and the antiquark. -/
theorem photonWaveFunctionSqL_one_sub :
    photonWaveFunctionSqL Nc αem e m Q2 (1 - z) r = photonWaveFunctionSqL Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqL_eq_radial_norm, photonWaveFunctionSqL_eq_radial_norm,
    photonWaveFunctionSqLRadial_one_sub]

/-- The coupling prefactor `N_c α_em e_f²` factors out of `|Ψ_T|²`, leaving its value at unit
couplings, which depends only on the quark mass and the kinematics. -/
theorem photonWaveFunctionSqT_eq_mul :
    photonWaveFunctionSqT Nc αem e m Q2 z r =
      Nc * αem * e ^ 2 * photonWaveFunctionSqT 1 1 1 m Q2 z r := by
  rw [photonWaveFunctionSqT_eq_radial_norm, photonWaveFunctionSqT_eq_radial_norm,
    photonWaveFunctionSqTRadial_eq_mul]

/-- The coupling prefactor `N_c α_em e_f²` factors out of `|Ψ_L|²`, leaving its value at unit
couplings, which depends only on the quark mass and the kinematics. -/
theorem photonWaveFunctionSqL_eq_mul :
    photonWaveFunctionSqL Nc αem e m Q2 z r =
      Nc * αem * e ^ 2 * photonWaveFunctionSqL 1 1 1 m Q2 z r := by
  rw [photonWaveFunctionSqL_eq_radial_norm, photonWaveFunctionSqL_eq_radial_norm,
    photonWaveFunctionSqLRadial_eq_mul]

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

/-- For `α_em ≥ 0`, `|Ψ_T|² ≥ 0` for every momentum fraction, virtuality, quark mass and
separation. -/
theorem photonWaveFunctionSqT_nonneg (hα : 0 ≤ αem) :
    0 ≤ photonWaveFunctionSqT Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqT_eq_radial_norm]
  exact photonWaveFunctionSqTRadial_nonneg hα

/-- For `α_em ≥ 0`, `|Ψ_L|² ≥ 0` at every non-negative virtuality. -/
theorem photonWaveFunctionSqL_nonneg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) :
    0 ≤ photonWaveFunctionSqL Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqL_eq_radial_norm]
  exact photonWaveFunctionSqLRadial_nonneg hα hQ

/-- For nonzero `N_c` and `e_f` and `α_em > 0`, `|Ψ_T|² > 0` at every nonzero separation once
`ε > 0`. -/
theorem photonWaveFunctionSqT_pos [NeZero Nc] (hα : 0 < αem) (he : e ≠ 0)
    (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) : 0 < photonWaveFunctionSqT Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqT_eq_radial_norm]
  exact photonWaveFunctionSqTRadial_pos hα he hε (norm_pos_iff.2 hr)

/-- For nonzero `N_c` and `e_f` and `α_em > 0`, `|Ψ_L|² > 0` at every nonzero separation once
`ε > 0` and its coefficient `Q² z² (1 - z)²` is positive, for instance for `Q² > 0` and
`0 < z < 1`. -/
theorem photonWaveFunctionSqL_pos [NeZero Nc] (hα : 0 < αem) (he : e ≠ 0)
    (hQz : 0 < Q2 * z ^ 2 * (1 - z) ^ 2) (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    0 < photonWaveFunctionSqL Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqL_eq_radial_norm]
  exact photonWaveFunctionSqLRadial_pos hα he hQz hε (norm_pos_iff.2 hr)

/-! ### Bounds in the dipole size -/

/-- Large dipoles are exponentially suppressed in the radial profile of the transverse wave
function: on the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`, for `α_em ≥ 0`, it is at most
`(4 N_c α_em e_f² / π) (ε + 1/ρ)² exp (-2 ε ρ)`. -/
theorem photonWaveFunctionSqTRadial_le_mul_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqTRadial Nc αem e m Q2 z ρ ≤ 4 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ρ⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ρ)))) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [photonWaveFunctionSqTRadial_of_nonpos hρ]
    positivity
  have hε₂ := photonEpsilon_sq_of_mem_Icc (m := m) hQ hz
  set ε := photonEpsilon m Q2 z
  have hzz : z ^ 2 + (1 - z) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hε := photonEpsilon_nonneg m Q2 z
  have h₁ := mul_besselK_sq_le_add_inv_sq_mul_exp_neg (ν := 1) hε hρ
    (mul_le_of_le_one_left (sq_nonneg _) hzz) (by norm_num)
  have h₂ := mul_besselK_sq_le_add_inv_sq_mul_exp_neg (c := m ^ 2) (ν := 0) hε hρ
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
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [photonWaveFunctionSqLRadial_of_nonpos hρ]
    positivity
  have hε : 4 * Q2 * z ^ 2 * (1 - z) ^ 2 ≤ photonEpsilon m Q2 z ^ 2 := by
    rw [photonEpsilon_sq_of_mem_Icc hQ hz]
    nlinarith [sq_nonneg (2 * z - 1), sq_nonneg m, mul_one_sub_mul_nonneg hQ hz]
  rw [photonWaveFunctionSqLRadial_def]
  exact mul_le_mul_of_nonneg_left (mul_besselK_sq_le_add_inv_sq_mul_exp_neg (ν := 0)
    (photonEpsilon_nonneg m Q2 z) hρ hε (by norm_num)) (by positivity)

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

/-- Large dipoles are exponentially suppressed in the transverse wave function: on the physical
region `Q² ≥ 0`, `0 ≤ z ≤ 1` and for `α_em ≥ 0`,
`|Ψ_T|² ≤ (4 N_c α_em e_f² / π) (ε + 1/r)² exp (-2 ε r)`. -/
theorem photonWaveFunctionSqT_le_mul_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqT Nc αem e m Q2 z r ≤ 4 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ‖r‖⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖)))) := by
  rw [photonWaveFunctionSqT_eq_radial_norm]
  exact photonWaveFunctionSqTRadial_le_mul_add_inv_sq_mul_exp_neg hα hQ hz

/-- Large dipoles are exponentially suppressed in the longitudinal wave function: on the physical
region `Q² ≥ 0`, `0 ≤ z ≤ 1` and for `α_em ≥ 0`,
`|Ψ_L|² ≤ (2 N_c α_em e_f² / π) (ε + 1/r)² exp (-2 ε r)`. -/
theorem photonWaveFunctionSqL_le_mul_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ 2 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ‖r‖⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖)))) := by
  rw [photonWaveFunctionSqL_eq_radial_norm]
  exact photonWaveFunctionSqLRadial_le_mul_add_inv_sq_mul_exp_neg hα hQ hz

/-- The transverse wave function is bounded by `4 N_c α_em e_f² / (π r²)` for `α_em ≥ 0`,
uniformly in the quark mass and in the momentum fraction `z ∈ [0, 1]` and the virtuality
`Q² ≥ 0`. -/
theorem photonWaveFunctionSqT_le_mul_one_div_sq (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqT Nc αem e m Q2 z r ≤ 4 * Nc * αem * e ^ 2 / π * (1 / ‖r‖ ^ 2) := by
  rw [photonWaveFunctionSqT_eq_radial_norm]
  exact photonWaveFunctionSqTRadial_le_mul_one_div_sq hα hQ hz

/-- The longitudinal wave function is bounded by `2 N_c α_em e_f² / (π r²)` for `α_em ≥ 0`,
uniformly in the quark mass and in the momentum fraction `z ∈ [0, 1]` and the virtuality
`Q² ≥ 0`. -/
theorem photonWaveFunctionSqL_le_mul_one_div_sq (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ 2 * Nc * αem * e ^ 2 / π * (1 / ‖r‖ ^ 2) := by
  rw [photonWaveFunctionSqL_eq_radial_norm]
  exact photonWaveFunctionSqLRadial_le_mul_one_div_sq hα hQ hz

/-- The radial profile of the longitudinal wave function in terms of `K_{1/2}`: since
`K₀(y) ≤ √(π / 2y) exp (-y)`, it is at most `4 N_c α_em e_f² Q² z² (1-z)² exp (-2 ε ρ) / (ε ρ)` for
`ρ ≥ 0`. Unlike `photonWaveFunctionSqLRadial_le_mul_add_inv_sq_mul_exp_neg` this is integrable
against `ρ dρ` at the origin. -/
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

/-- The longitudinal wave function in terms of `K_{1/2}`: since `K₀(y) ≤ √(π / 2y) exp (-y)`,
`|Ψ_L|² ≤ 4 N_c α_em e_f² Q² z² (1-z)² exp (-2 ε r) / (ε r)`. Unlike
`photonWaveFunctionSqL_le_mul_add_inv_sq_mul_exp_neg` this is integrable against `d²r` at the
origin. -/
theorem photonWaveFunctionSqL_le_mul_exp_neg_div (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ 4 * Nc * αem * e ^ 2 *
      (Q2 * z ^ 2 * (1 - z) ^ 2) * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖))) /
        (photonEpsilon m Q2 z * ‖r‖) := by
  rw [photonWaveFunctionSqL_eq_radial_norm]
  exact photonWaveFunctionSqLRadial_le_mul_exp_neg_div hα hQ (norm_nonneg r)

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

/-- `|Ψ_T|²` depends measurably on the quark mass, the virtuality, the momentum fraction and the
separation; in particular it is measurable in `r` and in `z` separately. -/
@[fun_prop]
protected theorem _root_.Measurable.photonWaveFunctionSqT {X : Type*} [MeasurableSpace X]
    {m Q2 z : X → ℝ} {r : X → EuclideanSpace ℝ (Fin 2)} (hm : Measurable m) (hQ : Measurable Q2)
    (hz : Measurable z) (hr : Measurable r) :
    Measurable fun x ↦ SmallX.photonWaveFunctionSqT Nc αem e (m x) (Q2 x) (z x) (r x) := by
  simp only [photonWaveFunctionSqT_eq_radial_norm]
  exact Measurable.photonWaveFunctionSqTRadial hm hQ hz hr.norm

/-- `|Ψ_L|²` depends measurably on the quark mass, the virtuality, the momentum fraction and the
separation; in particular it is measurable in `r` and in `z` separately. -/
@[fun_prop]
protected theorem _root_.Measurable.photonWaveFunctionSqL {X : Type*} [MeasurableSpace X]
    {m Q2 z : X → ℝ} {r : X → EuclideanSpace ℝ (Fin 2)} (hm : Measurable m) (hQ : Measurable Q2)
    (hz : Measurable z) (hr : Measurable r) :
    Measurable fun x ↦ SmallX.photonWaveFunctionSqL Nc αem e (m x) (Q2 x) (z x) (r x) := by
  simp only [photonWaveFunctionSqL_eq_radial_norm]
  exact Measurable.photonWaveFunctionSqLRadial hm hQ hz hr.norm

/-- At fixed dipole size, the radial profile of `|Ψ_T|²` is integrable in the momentum
fraction. -/
theorem integrableOn_photonWaveFunctionSqTRadial_momentumFraction (hQ : 0 ≤ Q2) :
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

/-- At fixed separation, `|Ψ_T|²` is integrable in the momentum fraction. -/
theorem integrableOn_photonWaveFunctionSqT_momentumFraction (hQ : 0 ≤ Q2) :
    IntegrableOn (fun z ↦ photonWaveFunctionSqT Nc αem e m Q2 z r) (Icc 0 1) := by
  simp only [photonWaveFunctionSqT_eq_radial_norm]
  exact integrableOn_photonWaveFunctionSqTRadial_momentumFraction hQ

/-- At fixed dipole size, the radial profile of `|Ψ_L|²` is integrable in the momentum
fraction. -/
theorem integrableOn_photonWaveFunctionSqLRadial_momentumFraction (hQ : 0 ≤ Q2) :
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

/-- At fixed separation, `|Ψ_L|²` is integrable in the momentum fraction. -/
theorem integrableOn_photonWaveFunctionSqL_momentumFraction (hQ : 0 ≤ Q2) :
    IntegrableOn (fun z ↦ photonWaveFunctionSqL Nc αem e m Q2 z r) (Icc 0 1) := by
  simp only [photonWaveFunctionSqL_eq_radial_norm]
  exact integrableOn_photonWaveFunctionSqLRadial_momentumFraction hQ

/-- `|Ψ_L|²` is integrable over the transverse plane: `K₀` diverges only logarithmically at
the origin. -/
theorem integrable_photonWaveFunctionSqL :
    Integrable (photonWaveFunctionSqL Nc αem e m Q2 z) := by
  set ε := photonEpsilon m Q2 z
  rcases (show 0 ≤ ε from photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero h.symm]
    exact integrable_zero _ _ _
  have hfun : photonWaveFunctionSqL Nc αem e m Q2 z = fun r ↦
      2 * Nc * αem * e ^ 2 / π * (4 * Q2 * z ^ 2 * (1 - z) ^ 2) * besselK 0 (ε * ‖r‖) ^ 2 := by
    ext r
    rw [photonWaveFunctionSqL_def]
    ring
  rw [hfun]
  refine Integrable.const_mul ?_ _
  rw [integrable_fun_norm_addHaar volume (f := fun ρ ↦ besselK 0 (ε * ρ) ^ 2),
    finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul]
  -- `ρ K₀(ε ρ)² ≤ π / (2 ε) exp (-2 ε ρ)`.
  refine ((exp_neg_integrableOn_Ioi 0 (mul_pos two_pos h)).const_mul (π / (2 * ε))).mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun ρ (hρ : 0 < ρ) ↦ ?_)
  have hK := besselK_sq_le_div_mul_exp_neg (ν := 0) (by norm_num) (mul_pos h hρ)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ρ * besselK 0 (ε * ρ) ^ 2 ≤ ρ * (π / (2 * (ε * ρ)) * exp (-(2 * (ε * ρ)))) := by gcongr
    _ = π / (2 * ε) * exp (-(2 * ε) * ρ) := by
        rw [show -(2 * ε) * ρ = -(2 * (ε * ρ)) by ring]
        field_simp

/-- The `1 / ρ²` behaviour of the radial profile of `|Ψ_T|²` at small `ρ` is sharp: once `ε > 0`,
it is at least `(N_c α_em e_f² / π) exp (-2 ε ρ) / ρ²` for `ρ ≥ 0`, from `exp (-y) / y < K₁(y)`. -/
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

/-- The `1 / r²` behaviour of `|Ψ_T|²` at small `r` is sharp: once `ε > 0`,
`(N_c α_em e_f² / π) exp (-2 ε r) / r² ≤ |Ψ_T|²`, from `exp (-y) / y < K₁(y)`. -/
theorem mul_exp_neg_div_sq_le_photonWaveFunctionSqT (hα : 0 ≤ αem)
    (hε : 0 < photonEpsilon m Q2 z) :
    Nc * αem * e ^ 2 / π * (exp (-(2 * (photonEpsilon m Q2 z * ‖r‖))) / ‖r‖ ^ 2) ≤
      photonWaveFunctionSqT Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqT_eq_radial_norm]
  exact mul_exp_neg_div_sq_le_photonWaveFunctionSqTRadial hα hε (norm_nonneg r)

/-- For nonzero `N_c`, `α_em` and `e_f`, `|Ψ_T|²` is **not** integrable over the transverse plane
once `ε > 0`: by
`mul_exp_neg_div_sq_le_photonWaveFunctionSqT` its integral against `d²r` diverges
logarithmically at the origin. A dipole cross section vanishing like `r²` at the origin is needed
to make the transverse cross section finite. -/
theorem not_integrable_photonWaveFunctionSqT [NeZero Nc] (hα : αem ≠ 0) (he : e ≠ 0)
    (hε : 0 < photonEpsilon m Q2 z) :
    ¬ Integrable (photonWaveFunctionSqT Nc αem e m Q2 z) := by
  set ε := photonEpsilon m Q2 z
  intro hint
  -- Reduce to unit couplings.
  have hNc := NeZero.ne Nc
  have hc : (Nc * αem * e ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : Integrable (photonWaveFunctionSqT 1 1 1 m Q2 z) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _).1
      (hint.congr (ae_of_all _ fun _ ↦ photonWaveFunctionSqT_eq_mul))
  -- On the unit ball, `‖r‖⁻² ≤ π exp (2 ε) |Ψ_T|²` at unit couplings, so `‖r‖⁻²` would be
  -- integrable there.
  have hpow : IntegrableOn (fun r : EuclideanSpace ℝ (Fin 2) ↦ ‖r‖ ^ (-2 : ℝ)) (ball 0 1) := by
    have hmeas : Measurable fun r : EuclideanSpace ℝ (Fin 2) ↦ ‖r‖ ^ (-2 : ℝ) := by fun_prop
    refine (h1.const_mul (π * exp (2 * ε))).integrableOn.mono' hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_ball).mono fun r (hr : r ∈ ball 0 1) ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hρ : 0 < ‖r‖ := norm_pos_iff.2 hr0
    have hexp : exp (-(2 * ε)) ≤ exp (-(2 * (ε * ‖r‖))) := by
      gcongr
      nlinarith [mem_ball_zero_iff.1 hr]
    have hf : π⁻¹ * (exp (-(2 * (ε * ‖r‖))) / ‖r‖ ^ 2) ≤ photonWaveFunctionSqT 1 1 1 m Q2 z r := by
      simpa using mul_exp_neg_div_sq_le_photonWaveFunctionSqT (Nc := 1) (e := 1) zero_le_one hε
    have hmono : π⁻¹ * (exp (-(2 * ε)) / ‖r‖ ^ 2) ≤ π⁻¹ * (exp (-(2 * (ε * ‖r‖))) / ‖r‖ ^ 2) := by
      gcongr
    calc ‖r‖ ^ (-2 : ℝ) = π * exp (2 * ε) * (π⁻¹ * (exp (-(2 * ε)) / ‖r‖ ^ 2)) := by
          rw [rpow_neg hρ.le, rpow_two, exp_neg]
          field_simp
      _ ≤ π * exp (2 * ε) * photonWaveFunctionSqT 1 1 1 m Q2 z r := by
          gcongr
          exact hmono.trans hf
  have := (TauCeti.integrableOn_norm_rpow_ball_iff zero_lt_one).1 hpow
  rw [finrank_euclideanSpace_fin] at this
  norm_num at this

/-! ### Continuity -/

/-- `K_ν(ε ρ)` is continuous at every point where the quark mass, the virtuality, the momentum
fraction and the dipole size are, provided `ε > 0` and `ρ > 0` there. -/
private theorem continuousAt_besselK_photonEpsilon_mul {X : Type*} [TopologicalSpace X]
    {m Q2 z ρ : X → ℝ} {x : X} (ν : ℝ) (hm : ContinuousAt m x) (hQ : ContinuousAt Q2 x)
    (hz : ContinuousAt z x) (hρ : ContinuousAt ρ x) (hε : 0 < photonEpsilon (m x) (Q2 x) (z x))
    (hρ0 : 0 < ρ x) :
    ContinuousAt (fun y ↦ besselK ν (photonEpsilon (m y) (Q2 y) (z y) * ρ y)) x :=
  ContinuousAt.besselK ν (by fun_prop) (mul_pos hε hρ0)

/-- The radial profile of `|Ψ_T|²` depends continuously on the quark mass, the virtuality, the
momentum fraction and the dipole size at every point where these do, provided `ε > 0` and `ρ > 0`
there. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonWaveFunctionSqTRadial {X : Type*} [TopologicalSpace X]
    {m Q2 z ρ : X → ℝ} {x : X} (hm : ContinuousAt m x) (hQ : ContinuousAt Q2 x)
    (hz : ContinuousAt z x) (hρ : ContinuousAt ρ x) (hε : 0 < photonEpsilon (m x) (Q2 x) (z x))
    (hρ0 : 0 < ρ x) :
    ContinuousAt (fun y ↦ SmallX.photonWaveFunctionSqTRadial Nc αem e (m y) (Q2 y) (z y) (ρ y))
      x := by
  have hK₀ := continuousAt_besselK_photonEpsilon_mul 0 hm hQ hz hρ hε hρ0
  have hK₁ := continuousAt_besselK_photonEpsilon_mul 1 hm hQ hz hρ hε hρ0
  simp only [photonWaveFunctionSqTRadial_def]
  fun_prop

/-- The radial profile of `|Ψ_L|²` depends continuously on the quark mass, the virtuality, the
momentum fraction and the dipole size at every point where these do, provided `ε > 0` and `ρ > 0`
there. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonWaveFunctionSqLRadial {X : Type*} [TopologicalSpace X]
    {m Q2 z ρ : X → ℝ} {x : X} (hm : ContinuousAt m x) (hQ : ContinuousAt Q2 x)
    (hz : ContinuousAt z x) (hρ : ContinuousAt ρ x) (hε : 0 < photonEpsilon (m x) (Q2 x) (z x))
    (hρ0 : 0 < ρ x) :
    ContinuousAt (fun y ↦ SmallX.photonWaveFunctionSqLRadial Nc αem e (m y) (Q2 y) (z y) (ρ y))
      x := by
  have hK₀ := continuousAt_besselK_photonEpsilon_mul 0 hm hQ hz hρ hε hρ0
  simp only [photonWaveFunctionSqLRadial_def]
  fun_prop

/-- `|Ψ_T|²` depends continuously on the quark mass, the virtuality, the momentum fraction and the
separation at every point where these do, provided `ε > 0` and `r ≠ 0` there. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonWaveFunctionSqT {X : Type*} [TopologicalSpace X]
    {m Q2 z : X → ℝ} {r : X → EuclideanSpace ℝ (Fin 2)} {x : X} (hm : ContinuousAt m x)
    (hQ : ContinuousAt Q2 x) (hz : ContinuousAt z x) (hr : ContinuousAt r x)
    (hε : 0 < photonEpsilon (m x) (Q2 x) (z x)) (hr0 : r x ≠ 0) :
    ContinuousAt (fun y ↦ SmallX.photonWaveFunctionSqT Nc αem e (m y) (Q2 y) (z y) (r y)) x := by
  simp only [photonWaveFunctionSqT_eq_radial_norm]
  exact ContinuousAt.photonWaveFunctionSqTRadial hm hQ hz hr.norm hε (norm_pos_iff.2 hr0)

/-- `|Ψ_L|²` depends continuously on the quark mass, the virtuality, the momentum fraction and the
separation at every point where these do, provided `ε > 0` and `r ≠ 0` there. -/
@[fun_prop]
protected theorem _root_.ContinuousAt.photonWaveFunctionSqL {X : Type*} [TopologicalSpace X]
    {m Q2 z : X → ℝ} {r : X → EuclideanSpace ℝ (Fin 2)} {x : X} (hm : ContinuousAt m x)
    (hQ : ContinuousAt Q2 x) (hz : ContinuousAt z x) (hr : ContinuousAt r x)
    (hε : 0 < photonEpsilon (m x) (Q2 x) (z x)) (hr0 : r x ≠ 0) :
    ContinuousAt (fun y ↦ SmallX.photonWaveFunctionSqL Nc αem e (m y) (Q2 y) (z y) (r y)) x := by
  simp only [photonWaveFunctionSqL_eq_radial_norm]
  exact ContinuousAt.photonWaveFunctionSqLRadial hm hQ hz hr.norm hε (norm_pos_iff.2 hr0)

/-- `|Ψ_T|²` is jointly continuous in the quark mass, the virtuality, the momentum fraction and the
separation at every point with `ε > 0` and `r ≠ 0`. -/
theorem continuousAt_photonWaveFunctionSqT (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      photonWaveFunctionSqT Nc αem e q.1 q.2.1 q.2.2.1 q.2.2.2) (m, Q2, z, r) :=
  ContinuousAt.photonWaveFunctionSqT (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hε hr

/-- `|Ψ_L|²` is jointly continuous in the quark mass, the virtuality, the momentum fraction and the
separation at every point with `ε > 0` and `r ≠ 0`; in particular its massless limit exists at
`Q² > 0` and `0 < z < 1`. -/
theorem continuousAt_photonWaveFunctionSqL (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      photonWaveFunctionSqL Nc αem e q.1 q.2.1 q.2.2.1 q.2.2.2) (m, Q2, z, r) :=
  ContinuousAt.photonWaveFunctionSqL (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hε hr

/-- At fixed kinematics `|Ψ_T|²` is continuous in the separation away from `r = 0`; at `ε = 0` it
is identically the junk value `0`. -/
theorem continuousOn_photonWaveFunctionSqT :
    ContinuousOn (photonWaveFunctionSqT Nc αem e m Q2 z) {0}ᶜ := by
  rcases (photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero h.symm]
    exact continuousOn_const
  · exact fun r hr ↦ (ContinuousAt.photonWaveFunctionSqT continuousAt_const continuousAt_const
      continuousAt_const continuousAt_id h hr).continuousWithinAt

/-- At fixed kinematics `|Ψ_L|²` is continuous in the separation away from `r = 0`; at `ε = 0` it
is identically the junk value `0`. -/
theorem continuousOn_photonWaveFunctionSqL :
    ContinuousOn (photonWaveFunctionSqL Nc αem e m Q2 z) {0}ᶜ := by
  rcases (photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero h.symm]
    exact continuousOn_const
  · exact fun r hr ↦ (ContinuousAt.photonWaveFunctionSqL continuousAt_const continuousAt_const
      continuousAt_const continuousAt_id h hr).continuousWithinAt

/-! ### The real-photon limit -/

/-- The real-photon limit of the transverse wave function: for a massive quark `|Ψ_T|²` is
continuous in the virtuality at `Q² = 0`, so as `Q² → 0` it tends to its real-photon value
`photonWaveFunctionSqT_zero_virtuality`, which is positive (`photonWaveFunctionSqT_pos`) for
`N_c ≠ 0`, `α_em > 0`, `e_f ≠ 0` and `r ≠ 0`. -/
theorem continuousAt_photonWaveFunctionSqT_zero_virtuality (hm : m ≠ 0) :
    ContinuousAt (fun Q2 ↦ photonWaveFunctionSqT Nc αem e m Q2 z r) 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [photonWaveFunctionSqT_zero_separation]
    exact continuousAt_const
  exact ContinuousAt.photonWaveFunctionSqT continuousAt_const continuousAt_id continuousAt_const
    continuousAt_const (by simpa using hm) hr

/-- The real-photon limit of the transverse wave function for a massless quark: for `0 < z < 1` and
`r ≠ 0`, as `Q² → 0⁺` the scale `ε = √(z (1 - z) Q²)` tends to `0⁺` and `|Ψ_T|²` tends to
`(2 N_c α_em e_f² / π) (z² + (1-z)²) / ‖r‖²`, since `x K₁(x) → 1` as `x → 0⁺`
(`tendsto_mul_besselK_one_nhdsGT_zero`). This is not the junk value `0` that `|Ψ_T|²` takes at
`Q² = 0` (`photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero`). -/
theorem tendsto_photonWaveFunctionSqT_zero_mass_nhdsGT_zero (hz : z ∈ Ioo 0 1) (hr : r ≠ 0) :
    Tendsto (fun Q2 ↦ photonWaveFunctionSqT Nc αem e 0 Q2 z r) (𝓝[>] 0)
      (𝓝 (2 * Nc * αem * e ^ 2 / π * (z ^ 2 + (1 - z) ^ 2) / ‖r‖ ^ 2)) := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.2 hr
  have hzz : 0 < z * (1 - z) := mul_pos hz.1 (sub_pos.2 hz.2)
  -- The argument `x = √(z (1 - z) Q²) ‖r‖` of `K₁` tends to `0⁺` with `Q²`.
  have hx : Tendsto (fun Q2 ↦ √(z * (1 - z) * Q2) * ‖r‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun Q2 ↦ √(z * (1 - z) * Q2) * ‖r‖) (𝓝 0)
          (𝓝 (√(z * (1 - z) * 0) * ‖r‖)) :=
        (by fun_prop : Continuous fun Q2 ↦ √(z * (1 - z) * Q2) * ‖r‖).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Q2 (hQ : 0 < Q2)
      exact mul_pos (sqrt_pos.2 (mul_pos hzz hQ)) hr'
  have hK := ((tendsto_mul_besselK_one_nhdsGT_zero.comp hx).pow 2).const_mul
    (2 * Nc * αem * e ^ 2 / π * (z ^ 2 + (1 - z) ^ 2) / ‖r‖ ^ 2)
  rw [one_pow, mul_one] at hK
  refine hK.congr' (Eventually.of_forall fun Q2 ↦ ?_)
  -- `|Ψ_T|² = (2 N_c α_em e_f² / π) (z² + (1-z)²) (x K₁(x))² / ‖r‖²` at `m = 0`.
  dsimp only [Function.comp_apply]
  rw [photonWaveFunctionSqT_zero_mass]
  field_simp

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

/-- The longitudinal wave function is bounded by `N_c α_em e_f² √(z (1 - z) Q²) / r` on the
physical region `Q² ≥ 0`, `0 ≤ z ≤ 1` and for `α_em ≥ 0`, so it vanishes at least as fast as
`√Q²` as `Q² → 0⁺`, uniformly in the quark mass. -/
theorem photonWaveFunctionSqL_le_mul_sqrt_div (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ Nc * αem * e ^ 2 * √(z * (1 - z) * Q2) / ‖r‖ := by
  rw [photonWaveFunctionSqL_eq_radial_norm]
  exact photonWaveFunctionSqLRadial_le_mul_sqrt_div hα hQ hz (norm_nonneg r)

/-- The real-photon limit of the longitudinal wave function: `|Ψ_L|²` is continuous from the right
in the virtuality at `Q² = 0`, so as `Q² → 0⁺` it tends to its real-photon value `0`
(`photonWaveFunctionSqL_zero_virtuality`), for every quark mass including `m = 0`. -/
theorem continuousWithinAt_photonWaveFunctionSqL_zero_virtuality (hz : z ∈ Icc 0 1) :
    ContinuousWithinAt (fun Q2 ↦ photonWaveFunctionSqL Nc αem e m Q2 z r) (Ici 0) 0 := by
  rw [ContinuousWithinAt, photonWaveFunctionSqL_zero_virtuality]
  -- Reduce to unit couplings, where `α_em = 1 ≥ 0` makes the non-negativity and `√Q²` bounds
  -- available.
  simp_rw [photonWaveFunctionSqL_eq_mul (Nc := Nc) (αem := αem) (e := e)]
  suffices h : Tendsto (fun Q2 ↦ photonWaveFunctionSqL 1 1 1 m Q2 z r) (𝓝[≥] 0) (𝓝 0) by
    simpa using h.const_mul (Nc * αem * e ^ 2 : ℝ)
  -- Squeeze between `0` and the rate bound `photonWaveFunctionSqL_le_mul_sqrt_div`.
  have hlim : Tendsto (fun Q2 ↦ √(z * (1 - z) * Q2) / ‖r‖) (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun Q2 ↦ √(z * (1 - z) * Q2) / ‖r‖) (𝓝 0)
        (𝓝 (√(z * (1 - z) * 0) / ‖r‖)) :=
      (by fun_prop : Continuous fun Q2 ↦ √(z * (1 - z) * Q2) / ‖r‖).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Q2 (hQ : 0 ≤ Q2)
    exact photonWaveFunctionSqL_nonneg zero_le_one hQ
  · filter_upwards [self_mem_nhdsWithin] with Q2 (hQ : 0 ≤ Q2)
    simpa using
      photonWaveFunctionSqL_le_mul_sqrt_div (Nc := 1) (e := 1) (m := m) zero_le_one hQ hz

end SmallX
end QFT
end EpsilonEridani
