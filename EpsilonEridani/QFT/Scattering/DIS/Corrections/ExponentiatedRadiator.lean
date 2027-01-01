/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Distribution.PlusFunctional.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Beta
public import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# The exponentiated radiator and its Mellin moments

Near the soft endpoint `z → 1` of the momentum fraction `z` kept by a lepton after photon
emission, the resummed QED lepton density is approximated by the exponentiated radiator

  `D_β(z) = β (1 - z) ^ (β - 1)`,  `0 < z < 1`,

with a positive exponent `β`. The power `(1 - z) ^ (β - 1)` arises from exponentiating the
first-order soft emission spectrum `β / (1 - z)` to any number of soft photons. The normalisation
`β` makes the zeroth moment `∫₀¹ D_β(z) dz` equal to one: the radiator is a probability density
in `z`, namely that of the Beta distribution with shape parameters `1` and `β`. It is therefore
defined here as Mathlib's `ProbabilityTheory.betaPDFReal 1 β`, which also fixes its value `0` off
the open unit interval.

The exponent is a parameter. Its value in terms of the fine-structure constant and the collinear
logarithm `ln(Q² / m²)` depends on how many lepton lines radiate, and it is fixed when the radiator
is matched to a lepton density. The Gribov–Lipatov and Yennie–Frautschi–Suura forms of the
radiator multiply `D_β` by a constant depending only on `β`, such as `exp(c β) / Γ(1 + β)`. That
constant multiplies every moment and moves the zeroth moment away from one; it is not part of the
definition here.

In the moment-space convention `mellinDis f N = ∫_{(0,1]} z ^ (N - 1) f(z) dz` of
`EpsilonEridani.QFT.Factorization.Convolution.Mellin`, the moments are the ratios of Gamma
functions

  `∫₀¹ z ^ (N - 1) D_β(z) dz = Γ(N) Γ(1 + β) / Γ(N + β)`,  `0 < Re N`,

so that the zeroth moment `N = 1` is one. As `β → 0⁺` every moment tends to one, the moments of
the point mass `δ(1 - z)`, and the moments vary as

  `Γ(N) Γ(1 + β) / Γ(N + β) = 1 - β S₁(N - 1) + o(β)`,

where `S₁` is the first harmonic sum continued to complex index (`complexHarmonic`). At a real
index `σ > 0` the coefficient `-S₁(σ - 1)` is the moment of the plus distribution
`[1 / (1 - z)]₊` (`plusOneMinus`), so in moment space (at real index `σ > 0`) the radiator is
`δ(1 - z) + β [1 / (1 - z)]₊` to first order in `β`: the soft part of the first-order lepton
emission spectrum.

## Main definitions

* `exponentiatedRadiator β`: the exponentiated radiator `β (1 - z) ^ (β - 1)` on `(0, 1)`.

## Main statements

* `exponentiatedRadiator_of_mem_Ioo`, `exponentiatedRadiator_of_notMem_Ioo`: the value inside
  and outside the open unit interval.
* `mellinDis_exponentiatedRadiator`: the Mellin moments are `Γ(N) Γ(β + 1) / Γ(N + β)`.
* `mellinDis_exponentiatedRadiator_one`: the zeroth moment is one.
* `tendsto_mellinDis_exponentiatedRadiator`: as `β → 0⁺` the moments tend to one.
* `tendsto_mellinDis_exponentiatedRadiator_sub_one_div`: the first-order coefficient in `β` of
  the moments is `-S₁(N - 1)`; `tendsto_mellinDis_exponentiatedRadiator_sub_one_div_plusOneMinus`
  identifies it, at a real index, with the moment of `[1 / (1 - z)]₊`.

## References

* V. N. Gribov and L. N. Lipatov, *Deep inelastic e p scattering in perturbation theory*,
  Sov. J. Nucl. Phys. **15** (1972) 438.
* E. A. Kuraev and V. S. Fadin, *On radiative corrections to e⁺e⁻ single photon annihilation at
  high energy*, Sov. J. Nucl. Phys. **41** (1985) 466.
* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. **13** (1961) 379.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open EpsilonEridani.QFT.Factorization.Convolution

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Corrections

/-- The exponentiated radiator with exponent `β`, the soft-photon resummed density of the
momentum fraction `z` kept by a radiating lepton, defined as Mathlib's Beta density
`betaPDFReal 1 β`. It vanishes off the open unit interval. For `0 ≤ β` it is
`D_β(z) = β (1 - z) ^ (β - 1)` on `(0, 1)` (`exponentiatedRadiator_of_mem_Ioo`), and for `0 < β`
it is the probability density of the Beta distribution with shape parameters `1` and `β`. Other
values of `β` give junk values of `betaPDFReal`: at `β = -1, -2, …` Mathlib's `beta 1 β` is `0`,
through the junk value of `Real.Gamma` at its poles, and so is the radiator. -/
def exponentiatedRadiator (β : ℝ) : ℝ → ℝ :=
  betaPDFReal 1 β

/-- The exponentiated radiator is the Beta density with shape parameters `1` and `β`. -/
theorem exponentiatedRadiator_def (β : ℝ) : exponentiatedRadiator β = betaPDFReal 1 β :=
  (rfl)

variable {β : ℝ}

/-- On the open unit interval the exponentiated radiator is `β (1 - z) ^ (β - 1)`. -/
theorem exponentiatedRadiator_of_mem_Ioo (hβ : 0 ≤ β) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    exponentiatedRadiator β z = β * (1 - z) ^ (β - 1) := by
  rw [mem_Ioo] at hz
  simp [exponentiatedRadiator_def, betaPDFReal, hz.1, hz.2, beta_one_left hβ]

/-- Off the open unit interval the exponentiated radiator vanishes. -/
theorem exponentiatedRadiator_of_notMem_Ioo {z : ℝ} (hz : z ∉ Ioo 0 1) :
    exponentiatedRadiator β z = 0 := by
  rw [exponentiatedRadiator_def, betaPDFReal, ite_eq_right_iff]
  exact fun h => absurd h hz

/-- The exponentiated radiator is nonnegative for a nonnegative exponent. -/
theorem exponentiatedRadiator_nonneg (hβ : 0 ≤ β) (z : ℝ) : 0 ≤ exponentiatedRadiator β z := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simp [exponentiatedRadiator_def, TauCeti.Probability.betaPDFReal_zero_right]
  · exact TauCeti.Probability.betaPDFReal_nonneg one_pos hβ z

/-- Almost everywhere on `(0, 1]` the exponentiated radiator is `β (1 - z) ^ (β - 1)`: the two
differ only at `z = 1`. -/
theorem exponentiatedRadiator_ae_eq (hβ : 0 ≤ β) :
    exponentiatedRadiator β =ᵐ[volume.restrict (Ioc 0 1)] fun z => β * (1 - z) ^ (β - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz hz1
  exact exponentiatedRadiator_of_mem_Ioo hβ ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩

/-! ## The Mellin moments -/

/-- For a positive exponent the Mellin transform of the exponentiated radiator converges on the
half plane `0 < Re N`. -/
theorem mellinDisConvergent_exponentiatedRadiator (hβ : 0 < β) {N : ℂ} (hN : 0 < N.re) :
    MellinDisConvergent (exponentiatedRadiator β) N := by
  refine (mellinDisConvergent_congr_ae (exponentiatedRadiator_ae_eq hβ.le)).2 ?_
  exact (mellinDisConvergent_one_sub_rpow_iff.2 ⟨hN, by linarith⟩).const_mul β

/-- **The Mellin moments of the exponentiated radiator.** On the half plane `0 < Re N`,
`∫₀¹ z ^ (N - 1) β (1 - z) ^ (β - 1) dz = Γ(N) Γ(β + 1) / Γ(N + β)`. -/
theorem mellinDis_exponentiatedRadiator (hβ : 0 < β) {N : ℂ} (hN : 0 < N.re) :
    mellinDis (exponentiatedRadiator β) N =
      Complex.Gamma N * Complex.Gamma (β + 1) / Complex.Gamma (N + β) := by
  rw [mellinDis_congr_ae (exponentiatedRadiator_ae_eq hβ.le), mellinDis_const_mul,
    mellinDis_one_sub_rpow (by linarith) hN,
    Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.2 hβ.ne')]
  have e₁ : ((β - 1 : ℝ) : ℂ) + 1 = β := by push_cast; ring
  have e₂ : N + ((β - 1 : ℝ) : ℂ) + 1 = N + β := by push_cast; ring
  rw [e₁, e₂]
  ring

/-- **The zeroth moment of the exponentiated radiator is one**: `∫₀¹ D_β(z) dz = 1`. -/
@[simp]
theorem mellinDis_exponentiatedRadiator_one (hβ : 0 < β) :
    mellinDis (exponentiatedRadiator β) 1 = 1 := by
  rw [mellinDis_exponentiatedRadiator hβ (by simp), Complex.Gamma_one, one_mul,
    add_comm (β : ℂ) 1]
  refine div_self (Complex.Gamma_ne_zero_of_re_pos ?_)
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
  linarith

/-! ## The soft limit `β → 0⁺` -/

/-- **The first-order term of the exponentiated radiator.** On the half plane `0 < Re N`, the
moments satisfy `(Γ(N) Γ(1 + β) / Γ(N + β) - 1) / β → -S₁(N - 1)` as `β → 0⁺`, with `S₁` the
continued first harmonic sum: the moments are `1 - β S₁(N - 1) + o(β)`. -/
theorem tendsto_mellinDis_exponentiatedRadiator_sub_one_div {N : ℂ} (hN : 0 < N.re) :
    Tendsto (fun β : ℝ => (mellinDis (exponentiatedRadiator β) N - 1) / β) (𝓝[>] 0)
      (𝓝 (-complexHarmonic (N - 1))) := by
  have hΓN : Complex.Gamma N ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hN
  have h1 : HasDerivAt (fun b : ℂ => Complex.Gamma (b + 1)) (Complex.digamma 1) 0 := by
    have h : HasDerivAt Complex.Gamma (Complex.digamma 1) (0 + 1) := by
      simpa using hasDerivAt_Gamma (Complex.ne_neg_natCast_of_re_pos (b := 1) (by simp))
    exact h.comp_add_const 0 1
  have h2 : HasDerivAt (fun b : ℂ => Complex.Gamma (N + b))
      (Complex.digamma N * Complex.Gamma N) 0 := by
    have h : HasDerivAt Complex.Gamma (Complex.digamma N * Complex.Gamma N) (N + 0) := by
      simpa using hasDerivAt_Gamma (Complex.ne_neg_natCast_of_re_pos hN)
    exact h.comp_const_add N 0
  -- the moment function `b ↦ Γ(N) Γ(b + 1) / Γ(N + b)` has derivative `ψ(1) - ψ(N)` at `0`
  have hG : HasDerivAt
      (fun b : ℂ => Complex.Gamma N * Complex.Gamma (b + 1) / Complex.Gamma (N + b))
      (-complexHarmonic (N - 1)) 0 := by
    convert (h1.const_mul (Complex.Gamma N)).div h2 (by simpa using hΓN) using 1
    simp only [zero_add, add_zero, Complex.Gamma_one, mul_one, complexHarmonic_apply,
      sub_add_cancel, Complex.digamma_one]
    field_simp
    ring
  -- for `β > 0` the difference quotient of the moments is the slope of the moment function
  refine ((hG.comp_ofReal (z := 0)).tendsto_slope.mono_left (nhdsWithin_mono _
    fun β (hβ : β ∈ Ioi 0) => mem_compl_singleton_iff.2 (ne_of_gt hβ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  simp [mellinDis_exponentiatedRadiator hβ hN, slope_def_module, div_self hΓN, inv_mul_eq_div]

/-- **The soft limit of the exponentiated radiator.** As `β → 0⁺` every moment with `0 < Re N`
tends to one, the corresponding moment of the point mass `δ(1 - z)`. -/
theorem tendsto_mellinDis_exponentiatedRadiator {N : ℂ} (hN : 0 < N.re) :
    Tendsto (fun β : ℝ => mellinDis (exponentiatedRadiator β) N) (𝓝[>] 0) (𝓝 1) := by
  have hβ : Tendsto (fun β : ℝ => (β : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have h := ((tendsto_mellinDis_exponentiatedRadiator_sub_one_div hN).mul hβ).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hβ.ne'), sub_add_cancel]

/-- **The first-order term of the exponentiated radiator is the plus distribution.** At a real
index `σ > 0`, the first-order coefficient in `β` of the moments of `D_β` is the moment
`∫₀¹ (z ^ (σ - 1) - 1) / (1 - z) dz` of `[1 / (1 - z)]₊`: in moment space (at real index
`σ > 0`), `D_β(z) = δ(1 - z) + β [1 / (1 - z)]₊` to first order. -/
theorem tendsto_mellinDis_exponentiatedRadiator_sub_one_div_plusOneMinus {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β : ℝ => (mellinDis (exponentiatedRadiator β) σ - 1) / β) (𝓝[>] 0)
      (𝓝 (plusOneMinus fun z => z ^ (σ - 1) : ℝ)) := by
  rw [ofReal_plusOneMinus_rpow_sub_one_eq_neg_complexHarmonic hσ]
  exact tendsto_mellinDis_exponentiatedRadiator_sub_one_div (by simpa using hσ)

end Corrections
end DIS
end Scattering
end QFT
end EpsilonEridani
