/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Determinacy
public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Moments
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# The leading-twist light-cone distribution amplitude of a pseudoscalar meson

The leading-twist light-cone distribution amplitude `φ(u, Q²)` of a pseudoscalar meson is the
amplitude for the meson to consist of a valence quark carrying the light-cone fraction `u` of its
momentum and a valence antiquark carrying `1 - u`, resolved at the scale `Q²`. It is read off the
vacuum-to-meson matrix element of the non-local axial-vector quark bilinear at light-like
separation, with the decay constant `f_M` and the meson momentum factored out. In that
normalisation the amplitude vanishes outside the unit interval and has unit integral at every
scale, the local limit of the bilinear being the axial current that defines `f_M`. The decay
constant is carried separately, by `EpsilonEridani.Particles.Meson.PseudoscalarMeson`.

`DistributionAmplitude` records the amplitude as a function of the fraction and of the scale,
together with exactly these properties: support in `[0, 1]`, integrability on `[0, 1]`, and unit
integral, each at every scale. The matrix element itself is not constructed here.

The amplitude is expanded as `φ(u, Q²) = 6 u (1 - u) ∑ₙ aₙ(Q²) C_n^{(3/2)}(2u - 1)` in the
Gegenbauer polynomials of index `3/2`. By the orthogonality of these polynomials for the weight
`u (1 - u)` on the unit interval, with squared norms `(n + 1) (n + 2) / (4 (2n + 3))`, the
coefficients are recovered by integrating against the polynomials alone,
`aₙ(Q²) = (3 / 4 ∫₋₁¹ C_n^{(3/2)}(x)² (1 - x²) dx)⁻¹ ∫₀¹ C_n^{(3/2)}(2u - 1) φ(u, Q²) du`, the
Gegenbauer moment of `φ` divided by three quarters of the squared norm
`∫₋₁¹ C_n^{(3/2)}(x)² (1 - x²) dx = 2 (n + 1) (n + 2) / (2n + 3)` of `C_n^{(3/2)}`, which is how
`DistributionAmplitude.gegenbauerCoeff` is defined. This needs only the integrability of `φ`, and
no convergence of the series. The coefficients are a complete invariant of the amplitude at each
scale up to null sets, by the completeness of the Gegenbauer polynomials in `L¹[0, 1]`
(`ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq_zero`), and
the zeroth coefficient is the unit normalisation.

Exchanging the roles of quark and antiquark sends `φ(u, Q²)` to `φ(1 - u, Q²)`, which is again a
distribution amplitude, `DistributionAmplitude.reflect`; it multiplies the `n`-th Gegenbauer
coefficient by `(-1)ⁿ`, by the parity of `C_n^{(3/2)}`. An amplitude invariant under this
reflection, as the pion's amplitude is in the isospin limit, therefore has vanishing odd
coefficients, and conversely an amplitude whose odd coefficients vanish is reflection invariant,
almost everywhere in general and everywhere when it is continuous on `[0, 1]`.

The asymptotic amplitude `6 u (1 - u)` is the distribution amplitude whose coefficients beyond the
zeroth all vanish, and up to null sets the only one. The flat amplitude, `1` on `[0, 1]`, is a
reflection-invariant distribution amplitude that does not vanish at the endpoints.

## Main definitions

* `EpsilonEridani.Particles.Meson.DistributionAmplitude`: a leading-twist distribution amplitude,
  supported in `[0, 1]`, integrable, with unit integral at every scale.
* `DistributionAmplitude.reflect`: the amplitude `φ(1 - u, Q²)`.
* `DistributionAmplitude.IsReflectionInvariant`: `φ(1 - u, Q²) = φ(u, Q²)` for all `u` and `Q²`.
* `DistributionAmplitude.gegenbauerCoeff`: the Gegenbauer coefficient `aₙ(Q²)`.
* `DistributionAmplitude.asymptotic`: the asymptotic amplitude `6 u (1 - u)`.
* `DistributionAmplitude.ofGegenbauerCoeff`: the amplitude with prescribed Gegenbauer
  coefficients at a finite set of degrees, the normalised zeroth term included automatically.
* `DistributionAmplitude.flat`: the flat amplitude, `1` on the unit interval.

## Main statements

* `DistributionAmplitude.gegenbauerCoeff_zero`: `a₀(Q²) = 1`.
* `DistributionAmplitude.setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul`: the `n`-th
  Gegenbauer moment in terms of `aₙ(Q²)`.
* `DistributionAmplitude.gegenbauerCoeff_eq_of_ae_eq`: the coefficients of an amplitude that is
  `6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` almost everywhere on `[0, 1]`, for a finite set
  `S` of degrees, are the `b_n` for `n ∈ S` and vanish for `n ∉ S`.
* `DistributionAmplitude.forall_gegenbauerCoeff_eq_iff_ae_eq`: two amplitudes have the same
  Gegenbauer coefficients at a scale if and only if they agree almost everywhere at that scale.
* `DistributionAmplitude.eqOn_of_forall_gegenbauerCoeff_eq`: two amplitudes continuous on `[0, 1]`
  with the same Gegenbauer coefficients at one scale agree on `[0, 1]` at that scale, and
  `DistributionAmplitude.eq_of_forall_gegenbauerCoeff_eq`: two amplitudes continuous on `[0, 1]`
  at every scale with the same coefficients at every scale are equal.
* `DistributionAmplitude.gegenbauerCoeff_reflect`: reflection multiplies `aₙ` by `(-1)ⁿ`.
* `DistributionAmplitude.reflect_ae_eq_iff_forall_odd_gegenbauerCoeff_eq_zero`: at a given scale,
  the amplitude is almost everywhere reflection invariant if and only if its odd coefficients
  vanish.
* `DistributionAmplitude.isReflectionInvariant_iff_forall_odd_gegenbauerCoeff_eq_zero`: for an
  amplitude continuous on `[0, 1]` at every scale, reflection invariance is equivalent to the
  vanishing of every odd coefficient at every scale.
* `DistributionAmplitude.gegenbauerCoeff_asymptotic`: the coefficients of the asymptotic amplitude
  are `δ_{n0}`, and `DistributionAmplitude.ae_eq_asymptotic_iff`: an amplitude agrees with it
  almost everywhere at a scale if and only if its coefficients beyond the zeroth vanish there.
* `DistributionAmplitude.gegenbauerCoeff_ofGegenbauerCoeff`: the coefficients of a finite expansion
  are the prescribed ones, and `DistributionAmplitude.ae_eq_ofGegenbauerCoeff_iff`: an amplitude
  agrees with it almost everywhere at a scale if and only if it has these coefficients there.
* `DistributionAmplitude.isReflectionInvariant_ofGegenbauerCoeff_iff`: a finite expansion is
  reflection invariant if and only if the prescribed coefficients of odd degree vanish.
* `DistributionAmplitude.reflect_ofGegenbauerCoeff`: the reflection of a finite expansion is the
  expansion with the coefficients multiplied by `(-1)ⁿ`.
* `DistributionAmplitude.gegenbauerCoeff_flat`: the coefficients of the flat amplitude,
  `(2n + 3) (1 + (-1)ⁿ) / (3 (n + 1) (n + 2))`, which decay only like `1 / n`.

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, §II, for the amplitude, its normalisation and its Gegenbauer
  expansion.
* A. V. Efremov and A. V. Radyushkin, *Factorization and asymptotical behaviour of pion form
  factor in QCD*, Phys. Lett. B **94** (1980) 245.
* V. L. Chernyak and A. R. Zhitnitsky, *Asymptotic behavior of exclusive processes in QCD*,
  Phys. Rep. **112** (1984) 173, §3, for the coefficient formula and the symmetry of the pion
  amplitude.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open MeasureTheory Polynomial Set

/-- A **leading-twist light-cone distribution amplitude** `φ(u, Q²)` of a pseudoscalar meson, a
function of the light-cone fraction `u` carried by the valence quark and of the scale `Q²`. It
vanishes outside the unit interval and is integrable with unit integral over it at every scale;
the decay constant is carried separately. -/
structure DistributionAmplitude where
  /-- The amplitude `φ(u, Q²)`, as a function of the fraction `u` and the scale `Q²`. -/
  toFun : ℝ → ℝ → ℝ
  /-- The amplitude vanishes outside the unit interval. -/
  eq_zero_of_notMem_Icc' : ∀ ⦃u : ℝ⦄, u ∉ Icc (0 : ℝ) 1 → ∀ Q2, toFun u Q2 = 0
  /-- The amplitude is integrable on the unit interval at every scale. -/
  integrableOn_Icc' : ∀ Q2, IntegrableOn (fun u => toFun u Q2) (Icc 0 1)
  /-- The amplitude has unit integral at every scale. -/
  setIntegral_Icc_eq_one' : ∀ Q2, ∫ u in Icc (0 : ℝ) 1, toFun u Q2 = 1

namespace DistributionAmplitude

instance : FunLike DistributionAmplitude ℝ (ℝ → ℝ) where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

variable (φ ψ : DistributionAmplitude) {u Q2 : ℝ} {n : ℕ}

@[simp]
theorem toFun_eq_coe : φ.toFun = φ := (rfl)

@[simp]
theorem coe_mk (f : ℝ → ℝ → ℝ) (h₁ h₂ h₃) : ⇑(⟨f, h₁, h₂, h₃⟩ : DistributionAmplitude) = f :=
  (rfl)

@[ext]
theorem ext {φ ψ : DistributionAmplitude} (h : ∀ u Q2, φ u Q2 = ψ u Q2) : φ = ψ :=
  DFunLike.ext _ _ fun u => funext (h u)

/-- A distribution amplitude vanishes outside the unit interval. -/
theorem eq_zero_of_notMem_Icc (hu : u ∉ Icc (0 : ℝ) 1) (Q2 : ℝ) : φ u Q2 = 0 :=
  φ.eq_zero_of_notMem_Icc' hu Q2

/-- A distribution amplitude is integrable on the unit interval at every scale. -/
theorem integrableOn_Icc (Q2 : ℝ) : IntegrableOn (fun u => φ u Q2) (Icc 0 1) :=
  φ.integrableOn_Icc' Q2

/-- The product of a distribution amplitude with a function continuous on the unit interval is
integrable there at every scale. -/
theorem integrableOn_Icc_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (Q2 : ℝ) :
    IntegrableOn (fun u => g u * φ u Q2) (Icc 0 1) :=
  (φ.integrableOn_Icc Q2).continuousOn_mul hg isCompact_Icc

/-- A distribution amplitude has unit integral at every scale. -/
@[simp]
theorem setIntegral_Icc_eq_one (Q2 : ℝ) : ∫ u in Icc (0 : ℝ) 1, φ u Q2 = 1 :=
  φ.setIntegral_Icc_eq_one' Q2

/-- A distribution amplitude is integrable on the whole line at every scale, vanishing outside
the unit interval. -/
theorem integrable (Q2 : ℝ) : Integrable fun u => φ u Q2 :=
  (φ.integrableOn_Icc Q2).integrable_of_forall_notMem_eq_zero fun _ hu =>
    φ.eq_zero_of_notMem_Icc hu Q2

/-- A distribution amplitude vanishes at `1 - u` when `u` lies outside the unit interval. -/
theorem apply_one_sub_eq_zero_of_notMem_Icc (hu : u ∉ Icc (0 : ℝ) 1) (Q2 : ℝ) :
    φ (1 - u) Q2 = 0 :=
  φ.eq_zero_of_notMem_Icc (sub_mem_Icc_zero_iff_right.not.2 hu) Q2

/-- Against a distribution amplitude, integrals over the unit interval are integrals over the
line. -/
theorem setIntegral_Icc_mul_eq_integral_mul (g : ℝ → ℝ) (Q2 : ℝ) :
    ∫ u in Icc (0 : ℝ) 1, g u * φ u Q2 = ∫ u, g u * φ u Q2 :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hu => by
    rw [φ.eq_zero_of_notMem_Icc hu, mul_zero]

/-- The integral of a distribution amplitude over the unit interval is its integral over the
line. -/
theorem setIntegral_Icc_eq_integral (Q2 : ℝ) : ∫ u in Icc (0 : ℝ) 1, φ u Q2 = ∫ u, φ u Q2 :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hu => φ.eq_zero_of_notMem_Icc hu Q2

/-- A distribution amplitude has unit integral over the line at every scale. -/
@[simp]
theorem integral_eq_one (Q2 : ℝ) : ∫ u, φ u Q2 = 1 := by
  rw [← setIntegral_Icc_eq_integral, setIntegral_Icc_eq_one]

/-! ### Reflection of the fraction -/

/-- The **reflected amplitude** `φ(1 - u, Q²)`, exchanging the fractions carried by the valence
quark and the valence antiquark. -/
def reflect : DistributionAmplitude where
  toFun u Q2 := φ (1 - u) Q2
  eq_zero_of_notMem_Icc' _ hu Q2 := φ.apply_one_sub_eq_zero_of_notMem_Icc hu Q2
  integrableOn_Icc' Q2 := ((φ.integrable Q2).comp_sub_left 1).integrableOn
  setIntegral_Icc_eq_one' Q2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hu =>
      φ.apply_one_sub_eq_zero_of_notMem_Icc hu Q2,
      integral_sub_left_eq_self (fun u => φ u Q2), integral_eq_one]

@[simp]
theorem reflect_apply (u Q2 : ℝ) : φ.reflect u Q2 = φ (1 - u) Q2 := (rfl)

/-- Reflection is an involution. -/
@[simp]
theorem reflect_reflect : φ.reflect.reflect = φ := by
  ext u Q2
  simp

/-- A distribution amplitude is **reflection invariant** when `φ(1 - u, Q²) = φ(u, Q²)` for every
fraction and every scale, as the pion's amplitude is in the isospin limit. -/
def IsReflectionInvariant : Prop :=
  φ.reflect = φ

/-- A reflection-invariant amplitude equals its reflection. -/
theorem IsReflectionInvariant.reflect_eq {φ : DistributionAmplitude}
    (h : φ.IsReflectionInvariant) : φ.reflect = φ :=
  h

/-- An amplitude is reflection invariant exactly when it equals its reflection. -/
theorem isReflectionInvariant_iff_reflect_eq : φ.IsReflectionInvariant ↔ φ.reflect = φ :=
  Iff.rfl

theorem isReflectionInvariant_iff :
    φ.IsReflectionInvariant ↔ ∀ u Q2, φ (1 - u) Q2 = φ u Q2 := by
  rw [isReflectionInvariant_iff_reflect_eq, DistributionAmplitude.ext_iff]
  simp

/-! ### Gegenbauer coefficients -/

/-- The **`n`-th Gegenbauer coefficient** of a distribution amplitude at the scale `Q²`, the
Gegenbauer moment `∫₀¹ C_n^{(3/2)}(2u - 1) φ(u, Q²) du` of `φ` divided by three quarters of the
squared norm `∫₋₁¹ C_n^{(3/2)}(x)² (1 - x²) dx` of `C_n^{(3/2)}`, that is by
`(3 / 4) * gegenbauerThreeHalvesNormSq n` with its value
`3 (n + 1) (n + 2) / (2 (2n + 3))`: the coefficient of
`6 u (1 - u) C_n^{(3/2)}(2u - 1)` in the expansion of `φ(u, Q²)`. -/
def gegenbauerCoeff (n : ℕ) (Q2 : ℝ) : ℝ :=
  ((3 / 4) * gegenbauerThreeHalvesNormSq n)⁻¹ *
    ∫ u in Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * φ u Q2

theorem gegenbauerCoeff_def (n : ℕ) (Q2 : ℝ) :
    φ.gegenbauerCoeff n Q2 = ((3 / 4) * gegenbauerThreeHalvesNormSq n)⁻¹ *
      ∫ u in Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * φ u Q2 :=
  (rfl)

/-- The normalisation factor of the Gegenbauer coefficients, three quarters of the squared norm of
`C_n^{(3/2)}`, does not vanish. -/
private theorem three_div_four_mul_gegenbauerThreeHalvesNormSq_ne_zero (n : ℕ) :
    (3 / 4) * gegenbauerThreeHalvesNormSq n ≠ 0 :=
  mul_ne_zero (by norm_num) (gegenbauerThreeHalvesNormSq_pos n).ne'

/-- The **`n`-th Gegenbauer moment** `∫₀¹ C_n^{(3/2)}(2u - 1) φ(u, Q²) du` of a distribution
amplitude is three quarters of the squared norm of `C_n^{(3/2)}` times its `n`-th Gegenbauer
coefficient. -/
theorem setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul (n : ℕ) (Q2 : ℝ) :
    ∫ u in Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * φ u Q2 =
      (3 / 4) * gegenbauerThreeHalvesNormSq n * φ.gegenbauerCoeff n Q2 := by
  rw [gegenbauerCoeff_def,
    mul_inv_cancel_left₀ (three_div_four_mul_gegenbauerThreeHalvesNormSq_ne_zero n)]

/-- The **zeroth Gegenbauer coefficient is one**: it is the unit normalisation of the amplitude. -/
@[simp]
theorem gegenbauerCoeff_zero (Q2 : ℝ) : φ.gegenbauerCoeff 0 Q2 = 1 := by
  norm_num [gegenbauerCoeff_def, gegenbauerThreeHalvesNormSq_def]

/-- **The Gegenbauer coefficients of a finite expansion.** If at the scale `Q²` the amplitude is
`φ(u, Q²) = 6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` for almost every `u` of the unit
interval, for a finite set `S` of degrees, then its `n`-th Gegenbauer coefficient is `b_n` for
`n ∈ S` and zero otherwise, by the orthogonality of the `C_k^{(3/2)}(2u - 1)` for the weight
`u (1 - u)`. The agreement is needed only up to null sets, and the degrees need not be
consecutive. -/
theorem gegenbauerCoeff_eq_of_ae_eq {S : Finset ℕ} {b : ℕ → ℝ}
    (h : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc 0 1)] fun u =>
      6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1))
    (n : ℕ) : φ.gegenbauerCoeff n Q2 = if n ∈ S then b n else 0 := by
  have hint : ∫ u in Icc (0 : ℝ) 1,
      (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * φ u Q2 =
      ∫ u in Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) *
        (6 * u * (1 - u) *
          ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [h] with u hu
    rw [hu]
  rw [gegenbauerCoeff_def, hint,
    setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_six_mul_mul_one_sub_mul_sum]
  split_ifs
  · rw [inv_mul_cancel_left₀ (three_div_four_mul_gegenbauerThreeHalvesNormSq_ne_zero n)]
  · simp

/-- **The Gegenbauer coefficients determine the amplitude.** Two distribution amplitudes have the
same Gegenbauer coefficients at the scale `Q²` if and only if they agree almost everywhere at that
scale. -/
theorem forall_gegenbauerCoeff_eq_iff_ae_eq :
    (∀ n, φ.gegenbauerCoeff n Q2 = ψ.gegenbauerCoeff n Q2) ↔
      (fun u => φ u Q2) =ᵐ[volume] fun u => ψ u Q2 := by
  constructor
  · intro h
    have hIcc : (fun u => φ u Q2) =ᵐ[volume.restrict (Icc 0 1)] fun u => ψ u Q2 :=
      ae_eq_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq
        (φ.integrableOn_Icc Q2) (ψ.integrableOn_Icc Q2) fun n => by
          simp_rw [setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul, h n]
    exact ae_of_ae_restrict_of_ae_restrict_compl (Icc 0 1) hIcc
      (ae_restrict_of_forall_mem measurableSet_Icc.compl fun u hu =>
        (φ.eq_zero_of_notMem_Icc hu Q2).trans (ψ.eq_zero_of_notMem_Icc hu Q2).symm)
  · intro h n
    rw [gegenbauerCoeff_def, gegenbauerCoeff_def]
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with u hu
    rw [hu]

/-- **The Gegenbauer coefficients determine a continuous amplitude at one scale.** Two
distribution amplitudes that are continuous on the unit interval at the scale `Q²` and have the
same Gegenbauer coefficients there agree on the unit interval at that scale. -/
theorem eqOn_of_forall_gegenbauerCoeff_eq {φ ψ : DistributionAmplitude} {Q2 : ℝ}
    (hφ : ContinuousOn (fun u => φ u Q2) (Icc 0 1))
    (hψ : ContinuousOn (fun u => ψ u Q2) (Icc 0 1))
    (h : ∀ n, φ.gegenbauerCoeff n Q2 = ψ.gegenbauerCoeff n Q2) :
    EqOn (fun u => φ u Q2) (fun u => ψ u Q2) (Icc 0 1) :=
  Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (ae_restrict_of_ae ((forall_gegenbauerCoeff_eq_iff_ae_eq _ _).1 h)) hφ hψ

/-- **The Gegenbauer coefficients determine a continuous amplitude everywhere.** Two distribution
amplitudes that are continuous on the unit interval at every scale and have the same Gegenbauer
coefficients at every scale are equal. -/
theorem eq_of_forall_gegenbauerCoeff_eq {φ ψ : DistributionAmplitude}
    (hφ : ∀ Q2, ContinuousOn (fun u => φ u Q2) (Icc 0 1))
    (hψ : ∀ Q2, ContinuousOn (fun u => ψ u Q2) (Icc 0 1))
    (h : ∀ n Q2, φ.gegenbauerCoeff n Q2 = ψ.gegenbauerCoeff n Q2) : φ = ψ := by
  ext u Q2
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · exact eqOn_of_forall_gegenbauerCoeff_eq (hφ Q2) (hψ Q2) (fun n => h n Q2) hu
  · rw [φ.eq_zero_of_notMem_Icc hu, ψ.eq_zero_of_notMem_Icc hu]

/-- The reflection of an amplitude continuous on the unit interval is continuous there. -/
theorem continuousOn_reflect {φ : DistributionAmplitude}
    (h : ContinuousOn (fun u => φ u Q2) (Icc 0 1)) :
    ContinuousOn (fun u => φ.reflect u Q2) (Icc 0 1) := by
  simp only [reflect_apply]
  exact h.comp (by fun_prop) fun _ hu => sub_mem_Icc_zero_iff_right.2 hu

/-- **Reflection multiplies the `n`-th Gegenbauer coefficient by `(-1)ⁿ`**, by the parity
`C_n^{(3/2)}(-x) = (-1)ⁿ C_n^{(3/2)}(x)`. -/
@[simp]
theorem gegenbauerCoeff_reflect (n : ℕ) (Q2 : ℝ) :
    φ.reflect.gegenbauerCoeff n Q2 = (-1) ^ n * φ.gegenbauerCoeff n Q2 := by
  rw [gegenbauerCoeff_def, gegenbauerCoeff_def, setIntegral_Icc_mul_eq_integral_mul,
    setIntegral_Icc_mul_eq_integral_mul]
  have h : ∀ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * φ.reflect u Q2 =
      (-1) ^ n * ((fun v => (gegenbauerThreeHalves ℝ n).eval (2 * v - 1) * φ v Q2) (1 - u)) := by
    intro u
    rw [reflect_apply, show 2 * u - 1 = -(2 * (1 - u) - 1) by ring, gegenbauerThreeHalves_eval_neg]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_left_eq_self
    (fun v => (gegenbauerThreeHalves ℝ n).eval (2 * v - 1) * φ v Q2)]
  ring

/-- **A reflection-invariant amplitude has vanishing odd Gegenbauer coefficients.** -/
theorem IsReflectionInvariant.gegenbauerCoeff_eq_zero_of_odd {φ : DistributionAmplitude}
    (h : φ.IsReflectionInvariant) (hn : Odd n) (Q2 : ℝ) : φ.gegenbauerCoeff n Q2 = 0 := by
  have h' := φ.gegenbauerCoeff_reflect n Q2
  rw [h.reflect_eq, hn.neg_one_pow] at h'
  linarith

/-- **Reflection invariance at a scale, up to null sets, is the vanishing of the odd Gegenbauer
coefficients.** -/
theorem reflect_ae_eq_iff_forall_odd_gegenbauerCoeff_eq_zero :
    (fun u => φ.reflect u Q2) =ᵐ[volume] (fun u => φ u Q2) ↔
      ∀ n, Odd n → φ.gegenbauerCoeff n Q2 = 0 := by
  rw [← forall_gegenbauerCoeff_eq_iff_ae_eq]
  refine forall_congr' fun n => ?_
  rw [gegenbauerCoeff_reflect]
  rcases n.even_or_odd with hn | hn
  · simp [hn.neg_one_pow, Nat.not_odd_iff_even.2 hn]
  · rw [hn.neg_one_pow]
    simp only [hn, forall_true_left]
    constructor <;> intro h <;> linarith

/-- **Reflection invariance is the vanishing of the odd Gegenbauer coefficients.** For an amplitude
continuous on the unit interval at every scale, `φ(1 - u, Q²) = φ(u, Q²)` holds for every fraction
and every scale if and only if `aₙ(Q²) = 0` for every odd `n` and every scale. Only the converse
uses continuity. -/
theorem isReflectionInvariant_iff_forall_odd_gegenbauerCoeff_eq_zero
    (hc : ∀ Q2, ContinuousOn (fun u => φ u Q2) (Icc 0 1)) :
    φ.IsReflectionInvariant ↔ ∀ n, Odd n → ∀ Q2, φ.gegenbauerCoeff n Q2 = 0 := by
  refine ⟨fun h n hn Q2 => h.gegenbauerCoeff_eq_zero_of_odd hn Q2, fun h => ?_⟩
  have hreflect : φ.reflect = φ :=
    eq_of_forall_gegenbauerCoeff_eq (fun Q2 => continuousOn_reflect (hc Q2)) hc fun n Q2 =>
      (forall_gegenbauerCoeff_eq_iff_ae_eq _ _).2
        (φ.reflect_ae_eq_iff_forall_odd_gegenbauerCoeff_eq_zero.2 fun n hn => h n hn Q2) n
  rw [isReflectionInvariant_iff]
  intro u Q2
  rw [← reflect_apply, hreflect]

/-! ### The asymptotic amplitude -/

/-- The **asymptotic amplitude** `6 u (1 - u)` on the unit interval, independent of the scale. -/
def asymptotic : DistributionAmplitude where
  toFun u _ := (Icc (0 : ℝ) 1).indicator (fun u => 6 * u * (1 - u)) u
  eq_zero_of_notMem_Icc' _ hu _ := indicator_of_notMem hu _
  integrableOn_Icc' _ :=
    ((by fun_prop : Continuous fun u : ℝ => 6 * u * (1 - u)).integrableOn_Icc).congr_fun
      (fun _ hu => (indicator_of_mem hu (fun u : ℝ => 6 * u * (1 - u))).symm) measurableSet_Icc
  setIntegral_Icc_eq_one' _ := by
    rw [setIntegral_congr_fun measurableSet_Icc fun _ hu =>
      indicator_of_mem hu (fun u : ℝ => 6 * u * (1 - u))]
    simpa using setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_six_mul_mul_one_sub 0

theorem asymptotic_apply (u Q2 : ℝ) :
    asymptotic u Q2 = (Icc (0 : ℝ) 1).indicator (fun u => 6 * u * (1 - u)) u :=
  (rfl)

@[simp]
theorem asymptotic_apply_of_mem (hu : u ∈ Icc (0 : ℝ) 1) (Q2 : ℝ) :
    asymptotic u Q2 = 6 * u * (1 - u) := by
  rw [asymptotic_apply, indicator_of_mem hu]

/-- The asymptotic amplitude is reflection invariant. -/
theorem isReflectionInvariant_asymptotic : asymptotic.IsReflectionInvariant := by
  rw [isReflectionInvariant_iff]
  intro u Q2
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [asymptotic_apply_of_mem hu, asymptotic_apply_of_mem (sub_mem_Icc_zero_iff_right.2 hu)]
    ring
  · rw [asymptotic.eq_zero_of_notMem_Icc hu, asymptotic.apply_one_sub_eq_zero_of_notMem_Icc hu]

/-- **The Gegenbauer coefficients of the asymptotic amplitude** are `δ_{n0}`: every coefficient
beyond the zeroth vanishes. -/
@[simp]
theorem gegenbauerCoeff_asymptotic (n : ℕ) (Q2 : ℝ) :
    asymptotic.gegenbauerCoeff n Q2 = if n = 0 then 1 else 0 := by
  rw [asymptotic.gegenbauerCoeff_eq_of_ae_eq (S := {0}) (b := fun _ => 1)
    (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by
      simp [asymptotic_apply_of_mem hu]) n]
  simp

/-- **The asymptotic amplitude is the only one without higher Gegenbauer coefficients**: a
distribution amplitude agrees with `6 u (1 - u)` almost everywhere at the scale `Q²` if and only if
its Gegenbauer coefficients beyond the zeroth vanish at that scale. -/
theorem ae_eq_asymptotic_iff :
    (fun u => φ u Q2) =ᵐ[volume] (fun u => asymptotic u Q2) ↔
      ∀ n, n ≠ 0 → φ.gegenbauerCoeff n Q2 = 0 := by
  rw [← forall_gegenbauerCoeff_eq_iff_ae_eq]
  refine forall_congr' fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-! ### Finite Gegenbauer expansions -/

/-- The amplitude with a **finite Gegenbauer expansion**,
`6 u (1 - u) (1 + ∑_{k ∈ S, k ≠ 0} b_k(Q²) C_k^{(3/2)}(2u - 1))` on the unit interval, for a finite
set `S` of degrees, which need not be consecutive. The zeroth coefficient is one, as the
normalisation requires: the degree zero is always included, whether or not it is in `S`, and the
value of `b` at `0` is not used. -/
def ofGegenbauerCoeff (S : Finset ℕ) (b : ℕ → ℝ → ℝ) : DistributionAmplitude where
  toFun u Q2 := (Icc (0 : ℝ) 1).indicator (fun u => 6 * u * (1 - u) *
    ∑ k ∈ insert 0 S, (if k = 0 then 1 else b k Q2) *
      (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) u
  eq_zero_of_notMem_Icc' _ hu _ := indicator_of_notMem hu _
  integrableOn_Icc' Q2 :=
    (integrableOn_congr_fun (fun _ hu => indicator_of_mem hu _) measurableSet_Icc).2
      (by fun_prop : Continuous fun u : ℝ => 6 * u * (1 - u) *
        ∑ k ∈ insert 0 S, (if k = 0 then 1 else b k Q2) *
          (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)).integrableOn_Icc
  setIntegral_Icc_eq_one' Q2 := by
    rw [setIntegral_congr_fun measurableSet_Icc fun _ hu => indicator_of_mem hu _]
    -- the zeroth Gegenbauer moment of the expansion, to which only the degree zero contributes
    have h := setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_six_mul_mul_one_sub_mul_sum
      (insert 0 S) (fun k => if k = 0 then 1 else b k Q2) 0
    have hmem : (0 : ℕ) ∈ insert 0 S := Finset.mem_insert_self 0 S
    have hone : (3 / 4 : ℝ) * gegenbauerThreeHalvesNormSq 0 = 1 := by
      rw [gegenbauerThreeHalvesNormSq_def]
      norm_num
    simp only [gegenbauerThreeHalves_zero, eval_one, one_mul, ite_eq_left hmem, hone] at h
    exact h

variable (S : Finset ℕ) (b : ℕ → ℝ → ℝ)

/-- The finite Gegenbauer expansion as an indicator function: the amplitude is the indicator of
the unit interval applied to the expansion. -/
theorem ofGegenbauerCoeff_apply (u Q2 : ℝ) :
    ofGegenbauerCoeff S b u Q2 = (Icc (0 : ℝ) 1).indicator (fun u => 6 * u * (1 - u) *
      ∑ k ∈ insert 0 S, (if k = 0 then 1 else b k Q2) *
        (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) u :=
  (rfl)

/-- The finite Gegenbauer expansion on the unit interval, where the amplitude is given by it. -/
@[simp]
theorem ofGegenbauerCoeff_apply_of_mem (hu : u ∈ Icc (0 : ℝ) 1) (Q2 : ℝ) :
    ofGegenbauerCoeff S b u Q2 = 6 * u * (1 - u) *
      ∑ k ∈ insert 0 S, (if k = 0 then 1 else b k Q2) *
        (gegenbauerThreeHalves ℝ k).eval (2 * u - 1) := by
  rw [ofGegenbauerCoeff_apply, indicator_of_mem hu]

/-- The finite Gegenbauer expansion, almost everywhere on the unit interval: the form in which it
enters the lemmas on amplitudes that have such an expansion up to null sets. -/
theorem ofGegenbauerCoeff_ae_eq (Q2 : ℝ) :
    (fun u => ofGegenbauerCoeff S b u Q2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u =>
      6 * u * (1 - u) * ∑ k ∈ insert 0 S, (if k = 0 then 1 else b k Q2) *
        (gegenbauerThreeHalves ℝ k).eval (2 * u - 1) :=
  ae_restrict_of_forall_mem measurableSet_Icc fun _ hu => ofGegenbauerCoeff_apply_of_mem S b hu Q2

/-- The finite Gegenbauer expansion is continuous on the unit interval. -/
theorem continuousOn_ofGegenbauerCoeff (Q2 : ℝ) :
    ContinuousOn (fun u => ofGegenbauerCoeff S b u Q2) (Icc (0 : ℝ) 1) :=
  (by fun_prop : Continuous fun u : ℝ => 6 * u * (1 - u) *
      ∑ k ∈ insert 0 S, (if k = 0 then 1 else b k Q2) *
        (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)).continuousOn.congr
    fun u hu => ofGegenbauerCoeff_apply_of_mem S b hu Q2

/-- **The Gegenbauer coefficients of a finite expansion**: one in degree zero, the prescribed
`b_n(Q²)` for the other `n ∈ S`, and zero in every other degree. -/
@[simp]
theorem gegenbauerCoeff_ofGegenbauerCoeff (n : ℕ) (Q2 : ℝ) :
    (ofGegenbauerCoeff S b).gegenbauerCoeff n Q2 =
      if n = 0 then 1 else if n ∈ S then b n Q2 else 0 := by
  rw [gegenbauerCoeff_eq_of_ae_eq _ (ofGegenbauerCoeff_ae_eq S b Q2)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- **Amplitudes with a finite Gegenbauer expansion**: an amplitude agrees with the finite expansion
almost everywhere at the scale `Q²` if and only if, at that scale, its coefficients in the nonzero
degrees of `S` are the prescribed ones and those in the nonzero degrees outside `S` vanish. -/
theorem ae_eq_ofGegenbauerCoeff_iff :
    (fun u => φ u Q2) =ᵐ[volume] (fun u => ofGegenbauerCoeff S b u Q2) ↔
      (∀ n ∈ S, n ≠ 0 → φ.gegenbauerCoeff n Q2 = b n Q2) ∧
        ∀ n ∉ S, n ≠ 0 → φ.gegenbauerCoeff n Q2 = 0 := by
  rw [← forall_gegenbauerCoeff_eq_iff_ae_eq]
  simp only [gegenbauerCoeff_ofGegenbauerCoeff]
  refine ⟨fun h => ⟨fun n hS hn => by simp [h, hn, hS], fun n hS hn => by simp [h, hn, hS]⟩,
    fun h n => ?_⟩
  split_ifs with hn hS
  · simp [hn]
  · exact h.1 n hS hn
  · exact h.2 n hS hn

/-- **Reflection invariance of a finite expansion**: the amplitude is invariant under
`u ↦ 1 - u` if and only if every prescribed coefficient of odd degree vanishes. -/
theorem isReflectionInvariant_ofGegenbauerCoeff_iff :
    (ofGegenbauerCoeff S b).IsReflectionInvariant ↔ ∀ n ∈ S, Odd n → ∀ Q2, b n Q2 = 0 := by
  rw [isReflectionInvariant_iff_forall_odd_gegenbauerCoeff_eq_zero _
    (continuousOn_ofGegenbauerCoeff S b)]
  refine forall_congr' fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hS : n ∈ S <;> simp [hn, hS]

/-- **Reflection of a finite Gegenbauer expansion acts coefficient by coefficient**: the reflection
of the expansion with the coefficients `b_n` is the expansion with the coefficients `(-1)ⁿ b_n`, at
every momentum fraction and scale. The zeroth coefficient is one in both expansions, so the value
of `b` at `0` is not used. -/
@[simp]
theorem reflect_ofGegenbauerCoeff :
    (ofGegenbauerCoeff S b).reflect = ofGegenbauerCoeff S fun n Q2 => (-1) ^ n * b n Q2 := by
  -- reflection multiplies the `n`-th coefficient by `(-1)ⁿ`, and the coefficients determine both
  refine eq_of_forall_gegenbauerCoeff_eq
    (fun Q2 => continuousOn_reflect (continuousOn_ofGegenbauerCoeff S b Q2))
    (continuousOn_ofGegenbauerCoeff S _) fun n Q2 => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hS : n ∈ S <;> simp [hn, hS]

/-- The expansion with no prescribed coefficients is the asymptotic amplitude. -/
@[simp]
theorem ofGegenbauerCoeff_empty : ofGegenbauerCoeff ∅ b = asymptotic := by
  ext u Q2
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · simp [ofGegenbauerCoeff_apply_of_mem ∅ b hu, asymptotic_apply_of_mem hu]
  · rw [eq_zero_of_notMem_Icc _ hu, eq_zero_of_notMem_Icc _ hu]

/-- The degree zero is always included in a finite expansion, whether or not it is prescribed,
so inserting it into the set of degrees changes nothing. -/
@[simp]
theorem ofGegenbauerCoeff_insert_zero :
    ofGegenbauerCoeff (insert 0 S) b = ofGegenbauerCoeff S b := by
  ext u Q2
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [ofGegenbauerCoeff_apply_of_mem _ _ hu, ofGegenbauerCoeff_apply_of_mem _ _ hu,
      Finset.insert_idem]
  · rw [eq_zero_of_notMem_Icc _ hu, eq_zero_of_notMem_Icc _ hu]

/-- The degree-zero-only expansion is the asymptotic amplitude, by `ofGegenbauerCoeff_insert_zero`
and `ofGegenbauerCoeff_empty`: the degree zero is always included, whether or not it is
prescribed, and the value of `b` at `0` is not used. -/
@[simp]
theorem ofGegenbauerCoeff_singleton_zero :
    ofGegenbauerCoeff ({0} : Finset ℕ) b = asymptotic :=
  (ofGegenbauerCoeff_insert_zero (∅ : Finset ℕ) b).trans (ofGegenbauerCoeff_empty b)

/-! ### The flat amplitude -/

/-- The **flat amplitude**, `1` on the unit interval and independent of the scale. It is a
distribution amplitude that does not vanish at the endpoints. -/
def flat : DistributionAmplitude where
  toFun u _ := (Icc (0 : ℝ) 1).indicator (fun _ => 1) u
  eq_zero_of_notMem_Icc' _ hu _ := indicator_of_notMem hu _
  integrableOn_Icc' _ :=
    (integrableOn_const (by simp)).congr_fun
      (fun _ hu => (indicator_of_mem hu (fun _ : ℝ => (1 : ℝ))).symm) measurableSet_Icc
  setIntegral_Icc_eq_one' _ := by
    rw [setIntegral_congr_fun measurableSet_Icc fun _ hu =>
      indicator_of_mem hu (fun _ : ℝ => (1 : ℝ))]
    simp

theorem flat_apply (u Q2 : ℝ) : flat u Q2 = (Icc (0 : ℝ) 1).indicator (fun _ => 1) u :=
  (rfl)

@[simp]
theorem flat_apply_of_mem (hu : u ∈ Icc (0 : ℝ) 1) (Q2 : ℝ) : flat u Q2 = 1 := by
  rw [flat_apply, indicator_of_mem hu]

/-- The flat amplitude is reflection invariant. -/
theorem isReflectionInvariant_flat : flat.IsReflectionInvariant := by
  rw [isReflectionInvariant_iff]
  intro u Q2
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [flat_apply_of_mem hu, flat_apply_of_mem (sub_mem_Icc_zero_iff_right.2 hu)]
  · rw [flat.eq_zero_of_notMem_Icc hu, flat.apply_one_sub_eq_zero_of_notMem_Icc hu]

/-- **The Gegenbauer coefficients of the flat amplitude** are
`aₙ = (2n + 3) (1 + (-1)ⁿ) / (3 (n + 1) (n + 2))`: the odd ones vanish and the even ones decay only
like `4 / (3n)`. -/
@[simp]
theorem gegenbauerCoeff_flat (n : ℕ) (Q2 : ℝ) :
    flat.gegenbauerCoeff n Q2 = (2 * n + 3) * (1 + (-1) ^ n) / (3 * (n + 1) * (n + 2)) := by
  rw [gegenbauerCoeff_def, gegenbauerThreeHalvesNormSq_def,
    setIntegral_congr_fun measurableSet_Icc fun u hu => by
      rw [flat_apply_of_mem hu, mul_one],
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_gegenbauerThreeHalves_two_mul_sub_one]
  field_simp
  ring

end DistributionAmplitude

end Meson
end Particles
end EpsilonEridani
