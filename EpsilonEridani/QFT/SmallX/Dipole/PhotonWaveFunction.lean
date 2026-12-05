/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.ExpDecay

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
  integrable in `z` over `[0, 1]` at fixed `r ≠ 0`;
* the longitudinal one is integrable over the transverse plane, while for nonzero `N_c`, `α_em`
  and `e_f` the transverse one is *not* whenever `ε > 0`: it is bounded below by a multiple of
  `exp (-2 ε r) / r²`, so its normalisation diverges logarithmically at small `r`. Only after
  weighting by a dipole cross section that vanishes like `r²` at the origin (colour transparency)
  is the transverse cross section finite;
* both are measurable in all their variables, and jointly continuous in `(m_f, Q², z, r)` where
  `ε > 0` and `r ≠ 0`; in particular the massless limit of either exists at `Q² > 0` and
  `0 < z < 1`;
* the real-photon limit: as `Q² → 0` the longitudinal wave function vanishes like `√Q²`
  uniformly in the quark mass (including `m_f = 0`, where `ε → 0`), while for `m_f ≠ 0` the
  transverse one tends to its value
  `(2 N_c α_em e_f² / π) m_f² [(z² + (1-z)²) K₁(|m_f| r)² + K₀(|m_f| r)²]` at `Q² = 0`, which is
  positive for `N_c ≠ 0`, `α_em > 0`, `e_f ≠ 0` and `r ≠ 0`.

## Main definitions

* `EpsilonEridani.QFT.SmallX.photonEpsilon m Q2 z`: the scale `ε = √(z (1 - z) Q² + m²)`.
* `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqT`,
  `EpsilonEridani.QFT.SmallX.photonWaveFunctionSqL`: the squared transverse and longitudinal
  wave functions `|Ψ_T|²`, `|Ψ_L|²` as functions of the transverse separation vector `r`.

## Main statements

* `photonWaveFunctionSqT_zero_virtuality`, `photonWaveFunctionSqL_zero_virtuality`,
  `photonWaveFunctionSqT_zero_separation`, `photonWaveFunctionSqL_zero_separation`: the values
  at `Q² = 0` and at `r = 0`, and `photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero`,
  `photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero`: the vanishing at `ε = 0`.
* `photonWaveFunctionSqT_eq_comp_norm`, `photonWaveFunctionSqL_eq_comp_norm`: both are radial, and
  `photonWaveFunctionSqT_eq_mul`, `photonWaveFunctionSqL_eq_mul`: both are `N_c α_em e_f²` times
  their value at unit couplings.
* `photonWaveFunctionSqT_nonneg`, `photonWaveFunctionSqL_nonneg`, `photonWaveFunctionSqT_pos`,
  `photonWaveFunctionSqL_pos`: positivity.
* `photonWaveFunctionSqT_le_add_inv_sq_mul_exp_neg`,
  `photonWaveFunctionSqL_le_add_inv_sq_mul_exp_neg`: exponential suppression of large dipoles.
* `photonWaveFunctionSqT_le_one_div_sq`, `photonWaveFunctionSqL_le_one_div_sq`: the uniform `1 / r²`
  bound, sharp for `|Ψ_T|²` by `mul_exp_neg_div_sq_le_photonWaveFunctionSqT`.
* `photonWaveFunctionSqL_le_mul_exp_neg_div`: the bound on `|Ψ_L|²` through `K_{1/2}`, integrable
  at `r = 0`.
* `Measurable.photonWaveFunctionSqT`, `Measurable.photonWaveFunctionSqL`: measurability.
* `integrableOn_photonWaveFunctionSqT_momentumFraction`,
  `integrableOn_photonWaveFunctionSqL_momentumFraction`: integrability in `z`.
* `integrable_photonWaveFunctionSqL`: integrability of `|Ψ_L|²` over the transverse plane.
* `not_integrable_photonWaveFunctionSqT`: non-integrability of `|Ψ_T|²` over the transverse plane.
* `continuousAt_photonWaveFunctionSqT`, `continuousAt_photonWaveFunctionSqL`: joint continuity in
  the quark mass, the virtuality, the momentum fraction and the separation, and
  `continuousOn_photonWaveFunctionSqT`, `continuousOn_photonWaveFunctionSqL`: continuity in the
  separation away from `r = 0`.
* `continuousAt_photonWaveFunctionSqT_zero_virtuality`,
  `continuousWithinAt_photonWaveFunctionSqL_zero_virtuality`: the real-photon limit, with the rate
  `photonWaveFunctionSqL_le_mul_sqrt_div`.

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
theorem photonEpsilon_one_sub (m Q2 z : ℝ) : photonEpsilon m Q2 (1 - z) = photonEpsilon m Q2 z := by
  rw [photonEpsilon_def, photonEpsilon_def]
  ring_nf

/-- For a real photon, `ε = |m|`. -/
@[simp]
theorem photonEpsilon_zero_virtuality (m z : ℝ) : photonEpsilon m 0 z = |m| := by
  rw [photonEpsilon_def, mul_zero, zero_add, sqrt_sq_eq_abs]

/-- `ε² = z (1 - z) Q² + m²` wherever the right-hand side is non-negative, in particular on the
physical region `Q² ≥ 0`, `0 ≤ z ≤ 1`. -/
theorem photonEpsilon_sq {m Q2 z : ℝ} (h : 0 ≤ z * (1 - z) * Q2 + m ^ 2) :
    photonEpsilon m Q2 z ^ 2 = z * (1 - z) * Q2 + m ^ 2 :=
  sq_sqrt h

/-- `ε` depends continuously on the quark mass, the virtuality and the momentum fraction. -/
@[fun_prop]
protected theorem _root_.Continuous.photonEpsilon {X : Type*} [TopologicalSpace X]
    {m Q2 z : X → ℝ} (hm : Continuous m) (hQ : Continuous Q2) (hz : Continuous z) :
    Continuous fun x ↦ SmallX.photonEpsilon (m x) (Q2 x) (z x) := by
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

/-- The squared light-cone wave function `|Ψ_T|²` of a transversely polarised photon of virtuality
`Q2` splitting into a quark-antiquark pair of charge `e` (in units of the positron charge) and
mass `m`, with momentum fraction `z` and transverse separation `r`, summed over helicities and
the `Nc` colours, at fine-structure constant `αem`. -/
def photonWaveFunctionSqT (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Nc * αem * e ^ 2 / π *
    ((z ^ 2 + (1 - z) ^ 2) * photonEpsilon m Q2 z ^ 2 * besselK 1 (photonEpsilon m Q2 z * ‖r‖) ^ 2
      + m ^ 2 * besselK 0 (photonEpsilon m Q2 z * ‖r‖) ^ 2)

/-- The squared light-cone wave function `|Ψ_L|²` of a longitudinally polarised photon, in the
normalisation of `photonWaveFunctionSqT`. -/
def photonWaveFunctionSqL (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Nc * αem * e ^ 2 / π *
    (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (photonEpsilon m Q2 z * ‖r‖) ^ 2)

variable {Nc : ℕ} {αem e m Q2 z : ℝ} {r : EuclideanSpace ℝ (Fin 2)}

/-- The defining formula of `photonWaveFunctionSqT`. -/
theorem photonWaveFunctionSqT_def (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    photonWaveFunctionSqT Nc αem e m Q2 z r = 2 * Nc * αem * e ^ 2 / π *
      ((z ^ 2 + (1 - z) ^ 2) * photonEpsilon m Q2 z ^ 2 *
          besselK 1 (photonEpsilon m Q2 z * ‖r‖) ^ 2 +
        m ^ 2 * besselK 0 (photonEpsilon m Q2 z * ‖r‖) ^ 2) :=
  (rfl)

/-- The defining formula of `photonWaveFunctionSqL`. -/
theorem photonWaveFunctionSqL_def (Nc : ℕ) (αem e m Q2 z : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    photonWaveFunctionSqL Nc αem e m Q2 z r = 2 * Nc * αem * e ^ 2 / π *
      (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (photonEpsilon m Q2 z * ‖r‖) ^ 2) :=
  (rfl)

/-- The transverse wave function of a real photon, where `ε = |m|`. -/
theorem photonWaveFunctionSqT_zero_virtuality :
    photonWaveFunctionSqT Nc αem e m 0 z r = 2 * Nc * αem * e ^ 2 / π * m ^ 2 *
      ((z ^ 2 + (1 - z) ^ 2) * besselK 1 (|m| * ‖r‖) ^ 2 + besselK 0 (|m| * ‖r‖) ^ 2) := by
  rw [photonWaveFunctionSqT_def, photonEpsilon_zero_virtuality, sq_abs]
  ring

/-- A real photon has no longitudinal polarisation: `|Ψ_L|² = 0` at `Q² = 0`. -/
@[simp]
theorem photonWaveFunctionSqL_zero_virtuality : photonWaveFunctionSqL Nc αem e m 0 z r = 0 := by
  simp only [photonWaveFunctionSqL_def, mul_zero, zero_mul]

/-- At zero separation `|Ψ_T|²` takes the junk value `0` of `besselK` at the origin. -/
@[simp]
theorem photonWaveFunctionSqT_zero_separation : photonWaveFunctionSqT Nc αem e m Q2 z 0 = 0 := by
  rw [photonWaveFunctionSqT_def, norm_zero, mul_zero, besselK_of_nonpos 0 le_rfl,
    besselK_of_nonpos 1 le_rfl]
  ring

/-- At zero separation `|Ψ_L|²` takes the junk value `0` of `besselK` at the origin. -/
@[simp]
theorem photonWaveFunctionSqL_zero_separation : photonWaveFunctionSqL Nc αem e m Q2 z 0 = 0 := by
  rw [photonWaveFunctionSqL_def, norm_zero, mul_zero, besselK_of_nonpos 0 le_rfl]
  ring

/-- At `ε = 0` (for instance a real photon coupling to a massless quark) `|Ψ_T|²` vanishes at
every separation, through the convention `besselK ν 0 = 0`. -/
theorem photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero (h : photonEpsilon m Q2 z = 0) :
    photonWaveFunctionSqT Nc αem e m Q2 z = 0 := by
  ext r
  rw [photonWaveFunctionSqT_def, h, zero_mul, besselK_of_nonpos 0 le_rfl,
    besselK_of_nonpos 1 le_rfl, Pi.zero_apply]
  ring

/-- At `ε = 0` `|Ψ_L|²` vanishes at every separation, through the convention `besselK ν 0 = 0`. -/
theorem photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero (h : photonEpsilon m Q2 z = 0) :
    photonWaveFunctionSqL Nc αem e m Q2 z = 0 := by
  ext r
  rw [photonWaveFunctionSqL_def, h, zero_mul, besselK_of_nonpos 0 le_rfl, Pi.zero_apply]
  ring

/-- `|Ψ_T|²` is radial: it depends on the separation `r` only through its length `‖r‖`. -/
theorem photonWaveFunctionSqT_eq_comp_norm (Nc : ℕ) (αem e m Q2 z : ℝ) :
    photonWaveFunctionSqT Nc αem e m Q2 z = (fun ρ ↦ 2 * Nc * αem * e ^ 2 / π *
      ((z ^ 2 + (1 - z) ^ 2) * photonEpsilon m Q2 z ^ 2 *
          besselK 1 (photonEpsilon m Q2 z * ρ) ^ 2 +
        m ^ 2 * besselK 0 (photonEpsilon m Q2 z * ρ) ^ 2)) ∘ (‖·‖) := by
  ext r
  rw [Function.comp_apply, photonWaveFunctionSqT_def]

/-- `|Ψ_L|²` is radial: it depends on the separation `r` only through its length `‖r‖`. -/
theorem photonWaveFunctionSqL_eq_comp_norm (Nc : ℕ) (αem e m Q2 z : ℝ) :
    photonWaveFunctionSqL Nc αem e m Q2 z = (fun ρ ↦ 2 * Nc * αem * e ^ 2 / π *
      (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 (photonEpsilon m Q2 z * ρ) ^ 2)) ∘ (‖·‖) := by
  ext r
  rw [Function.comp_apply, photonWaveFunctionSqL_def]

/-- `|Ψ_T|²` is symmetric under exchanging the quark and the antiquark. -/
theorem photonWaveFunctionSqT_one_sub :
    photonWaveFunctionSqT Nc αem e m Q2 (1 - z) r = photonWaveFunctionSqT Nc αem e m Q2 z r := by
  simp only [photonWaveFunctionSqT_def, photonEpsilon_one_sub]
  ring

/-- `|Ψ_L|²` is symmetric under exchanging the quark and the antiquark. -/
theorem photonWaveFunctionSqL_one_sub :
    photonWaveFunctionSqL Nc αem e m Q2 (1 - z) r = photonWaveFunctionSqL Nc αem e m Q2 z r := by
  simp only [photonWaveFunctionSqL_def, photonEpsilon_one_sub]
  ring

/-! ### Positivity -/

/-- `|Ψ_T|² ≥ 0` for every momentum fraction, virtuality, quark mass and separation. -/
theorem photonWaveFunctionSqT_nonneg (hα : 0 ≤ αem) :
    0 ≤ photonWaveFunctionSqT Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqT_def]
  positivity

/-- `|Ψ_L|² ≥ 0` at every non-negative virtuality. -/
theorem photonWaveFunctionSqL_nonneg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) :
    0 ≤ photonWaveFunctionSqL Nc αem e m Q2 z r := by
  rw [photonWaveFunctionSqL_def]
  positivity

/-- For nonzero `N_c` and `e_f` and `α_em > 0`, `|Ψ_T|² > 0` at every nonzero separation once
`ε > 0`. -/
theorem photonWaveFunctionSqT_pos (hNc : Nc ≠ 0) (hα : 0 < αem) (he : e ≠ 0)
    (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) : 0 < photonWaveFunctionSqT Nc αem e m Q2 z r := by
  have hz : 0 < z ^ 2 + (1 - z) ^ 2 := by nlinarith [sq_nonneg (2 * z - 1)]
  have hK := besselK_pos 1 (mul_pos hε (norm_pos_iff.2 hr))
  rw [photonWaveFunctionSqT_def]
  positivity

/-- For nonzero `N_c` and `e_f` and `α_em > 0`, `|Ψ_L|² > 0` at every nonzero separation for
`Q² > 0` and `0 < z < 1`. -/
theorem photonWaveFunctionSqL_pos (hNc : Nc ≠ 0) (hα : 0 < αem) (he : e ≠ 0) (hQ : 0 < Q2)
    (hz : z ∈ Ioo 0 1) (hr : r ≠ 0) : 0 < photonWaveFunctionSqL Nc αem e m Q2 z r := by
  have hK := besselK_pos 0 (mul_pos (photonEpsilon_pos (m := m) hQ hz) (norm_pos_iff.2 hr))
  have := hz.1
  have := sub_pos.2 hz.2
  rw [photonWaveFunctionSqL_def]
  positivity

/-- The coupling prefactor `N_c α_em e_f²` factors out of `|Ψ_T|²`, leaving its value at unit
couplings, which depends only on the quark mass and the kinematics. -/
theorem photonWaveFunctionSqT_eq_mul :
    photonWaveFunctionSqT Nc αem e m Q2 z r =
      Nc * αem * e ^ 2 * photonWaveFunctionSqT 1 1 1 m Q2 z r := by
  simp only [photonWaveFunctionSqT_def]
  push_cast
  ring

/-- The coupling prefactor `N_c α_em e_f²` factors out of `|Ψ_L|²`, leaving its value at unit
couplings, which depends only on the quark mass and the kinematics. -/
theorem photonWaveFunctionSqL_eq_mul :
    photonWaveFunctionSqL Nc αem e m Q2 z r =
      Nc * αem * e ^ 2 * photonWaveFunctionSqL 1 1 1 m Q2 z r := by
  simp only [photonWaveFunctionSqL_def]
  push_cast
  ring

/-! ### Bounds in the dipole size -/

/-- The common step of the large-dipole bounds: a coefficient `c ≤ ε²` times `K_ν(ε r)²`, for
`|ν| ≤ 1`, is at most `(ε + 1/r)² exp (-2 ε r)`. -/
private theorem mul_sq_besselK_le_add_inv_sq_mul_exp_neg {c ν : ℝ}
    (hc : c ≤ photonEpsilon m Q2 z ^ 2) (hν : |ν| ≤ 1) (hr : r ≠ 0) :
    c * besselK ν (photonEpsilon m Q2 z * ‖r‖) ^ 2 ≤
      (photonEpsilon m Q2 z + ‖r‖⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖))) := by
  set ε := photonEpsilon m Q2 z
  calc c * besselK ν (ε * ‖r‖) ^ 2 ≤ ε ^ 2 * besselK 1 (ε * ‖r‖) ^ 2 :=
        mul_le_mul hc (besselK_sq_le_besselK_sq (by rwa [abs_one]) _) (sq_nonneg _) (sq_nonneg _)
    _ = (ε * besselK 1 (ε * ‖r‖)) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (ε + ‖r‖⁻¹) ^ 2 * exp (-(2 * (ε * ‖r‖))) :=
        sq_mul_besselK_one_le_add_inv_sq_mul_exp_neg (photonEpsilon_nonneg m Q2 z)
          (norm_pos_iff.2 hr)

/-- Large dipoles are exponentially suppressed in the transverse wave function: on the physical
region `Q² ≥ 0`, `0 ≤ z ≤ 1` and for `α_em ≥ 0`,
`|Ψ_T|² ≤ (4 N_c α_em e_f² / π) (ε + 1/r)² exp (-2 ε r)`. -/
theorem photonWaveFunctionSqT_le_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) (hr : r ≠ 0) :
    photonWaveFunctionSqT Nc αem e m Q2 z r ≤ 4 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ‖r‖⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖)))) := by
  set ε := photonEpsilon m Q2 z
  have hzQ : 0 ≤ z * (1 - z) * Q2 := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.2 hz.2)) hQ
  have hzz : z ^ 2 + (1 - z) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have h₁ := mul_sq_besselK_le_add_inv_sq_mul_exp_neg (c := (z ^ 2 + (1 - z) ^ 2) * ε ^ 2)
    (ν := 1) (mul_le_of_le_one_left (sq_nonneg _) hzz) (by norm_num) hr
  have h₂ := mul_sq_besselK_le_add_inv_sq_mul_exp_neg (m := m) (Q2 := Q2) (z := z) (c := m ^ 2)
    (ν := 0)
    (by rw [photonEpsilon_sq (by positivity)]; linarith) (by norm_num) hr
  rw [photonWaveFunctionSqT_def]
  calc 2 * Nc * αem * e ^ 2 / π * ((z ^ 2 + (1 - z) ^ 2) * ε ^ 2 * besselK 1 (ε * ‖r‖) ^ 2 +
        m ^ 2 * besselK 0 (ε * ‖r‖) ^ 2)
      ≤ 2 * Nc * αem * e ^ 2 / π * (2 * ((ε + ‖r‖⁻¹) ^ 2 * exp (-(2 * (ε * ‖r‖))))) := by
        gcongr
        linarith
    _ = _ := by ring

/-- Large dipoles are exponentially suppressed in the longitudinal wave function: on the physical
region `Q² ≥ 0`, `0 ≤ z ≤ 1` and for `α_em ≥ 0`,
`|Ψ_L|² ≤ (2 N_c α_em e_f² / π) (ε + 1/r)² exp (-2 ε r)`. -/
theorem photonWaveFunctionSqL_le_add_inv_sq_mul_exp_neg (hα : 0 ≤ αem) (hQ : 0 ≤ Q2)
    (hz : z ∈ Icc 0 1) (hr : r ≠ 0) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ 2 * Nc * αem * e ^ 2 / π *
      ((photonEpsilon m Q2 z + ‖r‖⁻¹) ^ 2 * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖)))) := by
  have hzQ : 0 ≤ z * (1 - z) * Q2 := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.2 hz.2)) hQ
  have hε : 4 * Q2 * z ^ 2 * (1 - z) ^ 2 ≤ photonEpsilon m Q2 z ^ 2 := by
    rw [photonEpsilon_sq (by positivity)]
    nlinarith [sq_nonneg (2 * z - 1), sq_nonneg m]
  rw [photonWaveFunctionSqL_def]
  exact mul_le_mul_of_nonneg_left
    (mul_sq_besselK_le_add_inv_sq_mul_exp_neg (ν := 0) hε (by norm_num) hr) (by positivity)

/-- The transverse wave function is bounded by `4 N_c α_em e_f² / (π r²)` for `α_em ≥ 0`,
uniformly in the quark mass and in the momentum fraction `z ∈ [0, 1]` and the virtuality
`Q² ≥ 0`. -/
theorem photonWaveFunctionSqT_le_one_div_sq (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1)
    (hr : r ≠ 0) :
    photonWaveFunctionSqT Nc αem e m Q2 z r ≤ 4 * Nc * αem * e ^ 2 / π * (1 / ‖r‖ ^ 2) :=
  (photonWaveFunctionSqT_le_add_inv_sq_mul_exp_neg hα hQ hz hr).trans (by
    gcongr
    exact add_inv_sq_mul_exp_neg_le_one_div_sq (photonEpsilon_nonneg m Q2 z) (norm_pos_iff.2 hr))

/-- The longitudinal wave function is bounded by `2 N_c α_em e_f² / (π r²)` for `α_em ≥ 0`,
uniformly in the quark mass and in the momentum fraction `z ∈ [0, 1]` and the virtuality
`Q² ≥ 0`. -/
theorem photonWaveFunctionSqL_le_one_div_sq (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1)
    (hr : r ≠ 0) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ 2 * Nc * αem * e ^ 2 / π * (1 / ‖r‖ ^ 2) :=
  (photonWaveFunctionSqL_le_add_inv_sq_mul_exp_neg hα hQ hz hr).trans (by
    gcongr
    exact add_inv_sq_mul_exp_neg_le_one_div_sq (photonEpsilon_nonneg m Q2 z) (norm_pos_iff.2 hr))

/-- The longitudinal wave function in terms of `K_{1/2}`: since `K₀(y) ≤ √(π / 2y) exp (-y)`,
`|Ψ_L|² ≤ 4 N_c α_em e_f² Q² z² (1-z)² exp (-2 ε r) / (ε r)`. Unlike
`photonWaveFunctionSqL_le_add_inv_sq_mul_exp_neg` this is integrable against `d²r` at the
origin. -/
theorem photonWaveFunctionSqL_le_mul_exp_neg_div (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hr : r ≠ 0)
    (hε : 0 < photonEpsilon m Q2 z) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ 4 * Nc * αem * e ^ 2 *
      (Q2 * z ^ 2 * (1 - z) ^ 2) * exp (-(2 * (photonEpsilon m Q2 z * ‖r‖))) /
        (photonEpsilon m Q2 z * ‖r‖) := by
  set y := photonEpsilon m Q2 z * ‖r‖
  have hy : 0 < y := mul_pos hε (norm_pos_iff.2 hr)
  have hK := besselK_sq_le_div_mul_exp_neg (ν := 0) (by norm_num) hy
  rw [photonWaveFunctionSqL_def]
  calc 2 * Nc * αem * e ^ 2 / π * (4 * Q2 * z ^ 2 * (1 - z) ^ 2 * besselK 0 y ^ 2)
      ≤ 2 * Nc * αem * e ^ 2 / π * (4 * Q2 * z ^ 2 * (1 - z) ^ 2 *
          (π / (2 * y) * exp (-(2 * y)))) := by
        gcongr
    _ = _ := by
        field_simp

/-! ### Measurability and integrability -/

/-- `|Ψ_T|²` depends measurably on the quark mass, the virtuality, the momentum fraction and the
separation; in particular it is measurable in `r` and in `z` separately. -/
@[fun_prop]
protected theorem _root_.Measurable.photonWaveFunctionSqT {X : Type*} [MeasurableSpace X]
    {m Q2 z : X → ℝ} {r : X → EuclideanSpace ℝ (Fin 2)} (hm : Measurable m) (hQ : Measurable Q2)
    (hz : Measurable z) (hr : Measurable r) :
    Measurable fun x ↦ SmallX.photonWaveFunctionSqT Nc αem e (m x) (Q2 x) (z x) (r x) := by
  simp only [photonWaveFunctionSqT_def]
  fun_prop

/-- `|Ψ_L|²` depends measurably on the quark mass, the virtuality, the momentum fraction and the
separation; in particular it is measurable in `r` and in `z` separately. -/
@[fun_prop]
protected theorem _root_.Measurable.photonWaveFunctionSqL {X : Type*} [MeasurableSpace X]
    {m Q2 z : X → ℝ} {r : X → EuclideanSpace ℝ (Fin 2)} (hm : Measurable m) (hQ : Measurable Q2)
    (hz : Measurable z) (hr : Measurable r) :
    Measurable fun x ↦ SmallX.photonWaveFunctionSqL Nc αem e (m x) (Q2 x) (z x) (r x) := by
  simp only [photonWaveFunctionSqL_def]
  fun_prop

/-- At fixed nonzero separation, `|Ψ_T|²` is integrable in the momentum fraction. -/
theorem integrableOn_photonWaveFunctionSqT_momentumFraction (hQ : 0 ≤ Q2) (hr : r ≠ 0) :
    IntegrableOn (fun z ↦ photonWaveFunctionSqT Nc αem e m Q2 z r) (Icc 0 1) := by
  simp_rw [photonWaveFunctionSqT_eq_mul (Nc := Nc) (αem := αem) (e := e)]
  have h1 : IntegrableOn (fun z ↦ photonWaveFunctionSqT 1 1 1 m Q2 z r) (Icc 0 1) :=
    IntegrableOn.of_bound measure_Icc_lt_top (by fun_prop)
      (4 * ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 / π * (1 / ‖r‖ ^ 2))
      ((ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ ?_)
  · exact h1.const_mul _
  · rw [Real.norm_of_nonneg (photonWaveFunctionSqT_nonneg zero_le_one)]
    exact photonWaveFunctionSqT_le_one_div_sq zero_le_one hQ hz hr

/-- At fixed nonzero separation, `|Ψ_L|²` is integrable in the momentum fraction. -/
theorem integrableOn_photonWaveFunctionSqL_momentumFraction (hQ : 0 ≤ Q2) (hr : r ≠ 0) :
    IntegrableOn (fun z ↦ photonWaveFunctionSqL Nc αem e m Q2 z r) (Icc 0 1) := by
  simp_rw [photonWaveFunctionSqL_eq_mul (Nc := Nc) (αem := αem) (e := e)]
  have h1 : IntegrableOn (fun z ↦ photonWaveFunctionSqL 1 1 1 m Q2 z r) (Icc 0 1) :=
    IntegrableOn.of_bound measure_Icc_lt_top (by fun_prop)
      (2 * ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 / π * (1 / ‖r‖ ^ 2))
      ((ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ ?_)
  · exact h1.const_mul _
  · rw [Real.norm_of_nonneg (photonWaveFunctionSqL_nonneg zero_le_one hQ)]
    exact photonWaveFunctionSqL_le_one_div_sq zero_le_one hQ hz hr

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
    rw [photonWaveFunctionSqL_eq_comp_norm]
    ext r
    rw [Function.comp_apply]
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
        field_simp

/-- The `1 / r²` behaviour of `|Ψ_T|²` at small `r` is sharp: once `ε > 0`,
`(N_c α_em e_f² / π) exp (-2 ε r) / r² ≤ |Ψ_T|²`, from `exp (-y) / y < K₁(y)`. -/
theorem mul_exp_neg_div_sq_le_photonWaveFunctionSqT (hα : 0 ≤ αem)
    (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    Nc * αem * e ^ 2 / π * (exp (-(2 * (photonEpsilon m Q2 z * ‖r‖))) / ‖r‖ ^ 2) ≤
      photonWaveFunctionSqT Nc αem e m Q2 z r := by
  set ε := photonEpsilon m Q2 z
  have hρ : 0 < ‖r‖ := norm_pos_iff.2 hr
  have hK2 : exp (-(2 * (ε * ‖r‖))) / ‖r‖ ^ 2 ≤ ε ^ 2 * besselK 1 (ε * ‖r‖) ^ 2 := by
    rw [← mul_pow]
    exact (exp_neg_div_sq_lt_sq_mul_besselK_one hε hρ).le
  have hzz : 1 / 2 ≤ z ^ 2 + (1 - z) ^ 2 := by nlinarith [sq_nonneg (2 * z - 1)]
  rw [photonWaveFunctionSqT_def]
  calc Nc * αem * e ^ 2 / π * (exp (-(2 * (ε * ‖r‖))) / ‖r‖ ^ 2)
      = 2 * Nc * αem * e ^ 2 / π * (1 / 2 * (exp (-(2 * (ε * ‖r‖))) / ‖r‖ ^ 2)) := by ring
    _ ≤ 2 * Nc * αem * e ^ 2 / π * ((z ^ 2 + (1 - z) ^ 2) * ε ^ 2 * besselK 1 (ε * ‖r‖) ^ 2 +
          m ^ 2 * besselK 0 (ε * ‖r‖) ^ 2) := by
        gcongr ?_ * ?_
        have : 0 ≤ m ^ 2 * besselK 0 (ε * ‖r‖) ^ 2 := by positivity
        nlinarith [mul_le_mul hzz hK2 (by positivity) (by positivity)]

/-- For nonzero `N_c`, `α_em` and `e_f`, `|Ψ_T|²` is **not** integrable over the transverse plane
once `ε > 0`: by
`mul_exp_neg_div_sq_le_photonWaveFunctionSqT` its integral against `d²r` diverges
logarithmically at the origin. A dipole cross section vanishing like `r²` at the origin is needed
to make the transverse cross section finite. -/
theorem not_integrable_photonWaveFunctionSqT (hNc : Nc ≠ 0) (hα : αem ≠ 0) (he : e ≠ 0)
    (hε : 0 < photonEpsilon m Q2 z) :
    ¬ Integrable (photonWaveFunctionSqT Nc αem e m Q2 z) := by
  set ε := photonEpsilon m Q2 z
  intro hint
  -- Reduce to unit couplings.
  have h1 : Integrable (photonWaveFunctionSqT 1 1 1 m Q2 z) := by
    have hc : (Nc * αem * e ^ 2 : ℝ) ≠ 0 := by positivity
    refine (hint.const_mul (Nc * αem * e ^ 2 : ℝ)⁻¹).congr (ae_of_all _ fun r ↦ ?_)
    dsimp only
    rw [photonWaveFunctionSqT_eq_mul (Nc := Nc) (αem := αem) (e := e), inv_mul_cancel_left₀ hc]
  -- Pass to the radial integral `∫₀^∞ ρ f(ρ) dρ`.
  set f : ℝ → ℝ := fun ρ ↦ 2 * ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 / π * ((z ^ 2 + (1 - z) ^ 2) * ε ^ 2 *
    besselK 1 (ε * ρ) ^ 2 + m ^ 2 * besselK 0 (ε * ρ) ^ 2)
  have hfun : photonWaveFunctionSqT 1 1 1 m Q2 z = f ∘ (‖·‖) :=
    photonWaveFunctionSqT_eq_comp_norm 1 1 1 m Q2 z
  rw [hfun, Function.comp_def, integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    at h1
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul] at h1
  -- On `(0, 1)`, `1 / ρ ≤ π exp (2 ε) ρ f(ρ)`, so `1 / ρ` would be integrable there.
  set c := ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 / π
  have hc : 0 < c := by positivity
  have hinv : IntegrableOn (fun ρ : ℝ ↦ ρ⁻¹) (Ioo 0 1) := by
    refine ((h1.mono_set Ioo_subset_Ioi_self).const_mul (exp (2 * ε) / c)).mono'
      (by fun_prop) ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ ?_)
    have hρ0 : 0 < ρ := hρ.1
    obtain ⟨r, hr⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) hρ0.le
    have hf := mul_exp_neg_div_sq_le_photonWaveFunctionSqT (Nc := 1) (e := 1) zero_le_one hε
      (r := r) (by rintro rfl; simp at hr; linarith)
    rw [hfun, Function.comp_apply, hr] at hf
    have hexp : exp (-(2 * ε)) ≤ exp (-(2 * (ε * ρ))) := by
      gcongr
      nlinarith [hρ.2]
    rw [Real.norm_of_nonneg (inv_pos.2 hρ0).le]
    calc ρ⁻¹ = exp (2 * ε) / c * (ρ * (c * (exp (-(2 * ε)) / ρ ^ 2))) := by
          rw [exp_neg]
          field_simp
      _ ≤ exp (2 * ε) / c * (ρ * f ρ) := by
          gcongr
          refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans hf
          exact div_le_div_of_nonneg_right hexp (by positivity)
  have := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hinv
  rw [intervalIntegrable_inv_iff, uIcc_of_le zero_le_one] at this
  exact this.elim zero_ne_one (· ⟨le_rfl, zero_le_one⟩)

/-! ### Continuity -/

/-- `K_ν(ε r)` is jointly continuous in `(m, Q², z, r)` wherever `ε > 0` and `r ≠ 0`. -/
private theorem continuousAt_besselK_photonEpsilon_mul_norm (ν : ℝ)
    (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      besselK ν (photonEpsilon q.1 q.2.1 q.2.2.1 * ‖q.2.2.2‖)) (m, Q2, z, r) :=
  ContinuousAt.besselK ν (by fun_prop) (mul_pos hε (norm_pos_iff.2 hr))

/-- `|Ψ_T|²` is jointly continuous in the quark mass, the virtuality, the momentum fraction and the
separation at every point with `ε > 0` and `r ≠ 0`. -/
theorem continuousAt_photonWaveFunctionSqT (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      photonWaveFunctionSqT Nc αem e q.1 q.2.1 q.2.2.1 q.2.2.2) (m, Q2, z, r) := by
  have hK₀ := continuousAt_besselK_photonEpsilon_mul_norm 0 hε hr
  have hK₁ := continuousAt_besselK_photonEpsilon_mul_norm 1 hε hr
  simp only [photonWaveFunctionSqT_def]
  fun_prop

/-- `|Ψ_L|²` is jointly continuous in the quark mass, the virtuality, the momentum fraction and the
separation at every point with `ε > 0` and `r ≠ 0`; in particular its massless limit exists at
`Q² > 0` and `0 < z < 1`. -/
theorem continuousAt_photonWaveFunctionSqL (hε : 0 < photonEpsilon m Q2 z) (hr : r ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      photonWaveFunctionSqL Nc αem e q.1 q.2.1 q.2.2.1 q.2.2.2) (m, Q2, z, r) := by
  have hK₀ := continuousAt_besselK_photonEpsilon_mul_norm 0 hε hr
  simp only [photonWaveFunctionSqL_def]
  fun_prop

/-- At fixed kinematics `|Ψ_T|²` is continuous in the separation away from `r = 0`; at `ε = 0` it
vanishes identically. -/
theorem continuousOn_photonWaveFunctionSqT :
    ContinuousOn (photonWaveFunctionSqT Nc αem e m Q2 z) {0}ᶜ := by
  rcases (photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqT_eq_zero_of_photonEpsilon_eq_zero h.symm]
    exact continuousOn_const
  · exact fun r hr ↦ ((continuousAt_photonWaveFunctionSqT h hr).comp
      (f := fun r ↦ (m, Q2, z, r)) (by fun_prop)).continuousWithinAt

/-- At fixed kinematics `|Ψ_L|²` is continuous in the separation away from `r = 0`; at `ε = 0` it
vanishes identically. -/
theorem continuousOn_photonWaveFunctionSqL :
    ContinuousOn (photonWaveFunctionSqL Nc αem e m Q2 z) {0}ᶜ := by
  rcases (photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero h.symm]
    exact continuousOn_const
  · exact fun r hr ↦ ((continuousAt_photonWaveFunctionSqL h hr).comp
      (f := fun r ↦ (m, Q2, z, r)) (by fun_prop)).continuousWithinAt

/-! ### The real-photon limit -/

/-- The real-photon limit of the transverse wave function: for a massive quark `|Ψ_T|²` is
continuous in the virtuality at `Q² = 0`, so as `Q² → 0` it tends to its real-photon value
`photonWaveFunctionSqT_zero_virtuality`, which is positive (`photonWaveFunctionSqT_pos`) for
`N_c ≠ 0`, `α_em > 0`, `e_f ≠ 0` and `r ≠ 0`. -/
theorem continuousAt_photonWaveFunctionSqT_zero_virtuality (hm : m ≠ 0) (hr : r ≠ 0) :
    ContinuousAt (fun Q2 ↦ photonWaveFunctionSqT Nc αem e m Q2 z r) 0 :=
  (continuousAt_photonWaveFunctionSqT (Q2 := 0) (by simpa using hm) hr).comp
    (f := fun Q2 ↦ (m, Q2, z, r)) (by fun_prop)

/-- The longitudinal wave function vanishes like `√Q²` as `Q² → 0`, uniformly in the quark mass: on
the physical region `Q² ≥ 0`, `0 ≤ z ≤ 1` and for `α_em ≥ 0`,
`|Ψ_L|² ≤ N_c α_em e_f² √(z (1 - z) Q²) / r`. -/
theorem photonWaveFunctionSqL_le_mul_sqrt_div (hα : 0 ≤ αem) (hQ : 0 ≤ Q2) (hz : z ∈ Icc 0 1)
    (hr : r ≠ 0) :
    photonWaveFunctionSqL Nc αem e m Q2 z r ≤ Nc * αem * e ^ 2 * √(z * (1 - z) * Q2) / ‖r‖ := by
  have hρ : 0 < ‖r‖ := norm_pos_iff.2 hr
  set ε := photonEpsilon m Q2 z
  set w := z * (1 - z) * Q2
  have hw : 0 ≤ w := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.2 hz.2)) hQ
  rcases (photonEpsilon_nonneg m Q2 z).eq_or_lt with h | h
  · rw [photonWaveFunctionSqL_eq_zero_of_photonEpsilon_eq_zero h.symm, Pi.zero_apply]
    positivity
  have hwε : √w ≤ ε := sqrt_le_sqrt (by nlinarith [sq_nonneg m])
  -- `Q² z² (1 - z)² / ε = z (1 - z) w / ε ≤ √w / 4`.
  have hkey : Q2 * z ^ 2 * (1 - z) ^ 2 / ε ≤ √w / 4 := by
    rw [div_le_iff₀ h]
    have hsq : w = √w * √w := (mul_self_sqrt hw).symm
    have h4 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * z - 1)]
    calc Q2 * z ^ 2 * (1 - z) ^ 2 = z * (1 - z) * w := by ring
      _ ≤ 1 / 4 * w := by gcongr
      _ = 1 / 4 * (√w * √w) := by rw [← hsq]
      _ ≤ √w / 4 * ε := by nlinarith [sqrt_nonneg w]
  calc photonWaveFunctionSqL Nc αem e m Q2 z r
      ≤ 4 * Nc * αem * e ^ 2 * (Q2 * z ^ 2 * (1 - z) ^ 2) * exp (-(2 * (ε * ‖r‖))) /
          (ε * ‖r‖) := photonWaveFunctionSqL_le_mul_exp_neg_div hα hQ hr h
    _ ≤ 4 * Nc * αem * e ^ 2 * (Q2 * z ^ 2 * (1 - z) ^ 2) / (ε * ‖r‖) := by
        gcongr ?_ / _
        have := mul_pos h hρ
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))
    _ = 4 * Nc * αem * e ^ 2 * (Q2 * z ^ 2 * (1 - z) ^ 2 / ε) / ‖r‖ := by
        field_simp
    _ ≤ 4 * Nc * αem * e ^ 2 * (√w / 4) / ‖r‖ := by gcongr
    _ = Nc * αem * e ^ 2 * √w / ‖r‖ := by ring

/-- The real-photon limit of the longitudinal wave function: `|Ψ_L|²` is continuous from the right
in the virtuality at `Q² = 0`, so as `Q² → 0⁺` it tends to its real-photon value `0`
(`photonWaveFunctionSqL_zero_virtuality`), for every quark mass including `m = 0`. -/
theorem continuousWithinAt_photonWaveFunctionSqL_zero_virtuality (hz : z ∈ Icc 0 1)
    (hr : r ≠ 0) :
    ContinuousWithinAt (fun Q2 ↦ photonWaveFunctionSqL Nc αem e m Q2 z r) (Ici 0) 0 := by
  rw [ContinuousWithinAt, photonWaveFunctionSqL_zero_virtuality]
  simp_rw [photonWaveFunctionSqL_eq_mul (Nc := Nc) (αem := αem) (e := e)]
  suffices h : Tendsto (fun Q2 ↦ photonWaveFunctionSqL 1 1 1 m Q2 z r) (𝓝[≥] 0) (𝓝 0) by
    simpa using h.const_mul (Nc * αem * e ^ 2 : ℝ)
  -- Squeeze between `0` and the rate `photonWaveFunctionSqL_le_mul_sqrt_div`.
  have hlim : Tendsto (fun Q2 ↦ ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 * √(z * (1 - z) * Q2) / ‖r‖)
      (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun Q2 ↦ ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 * √(z * (1 - z) * Q2) / ‖r‖) (𝓝 0)
        (𝓝 (((1 : ℕ) : ℝ) * 1 * 1 ^ 2 * √(z * (1 - z) * 0) / ‖r‖)) :=
      (by fun_prop : Continuous fun Q2 ↦
        ((1 : ℕ) : ℝ) * 1 * 1 ^ 2 * √(z * (1 - z) * Q2) / ‖r‖).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Q2 (hQ : 0 ≤ Q2)
    exact photonWaveFunctionSqL_nonneg zero_le_one hQ
  · filter_upwards [self_mem_nhdsWithin] with Q2 (hQ : 0 ≤ Q2)
    exact photonWaveFunctionSqL_le_mul_sqrt_div zero_le_one hQ hz hr

end SmallX
end QFT
end EpsilonEridani
