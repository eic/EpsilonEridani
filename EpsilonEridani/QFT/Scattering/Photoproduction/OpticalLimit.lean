/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.FormFactor
public import EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker.Basic
public import EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Amplitude
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Pi
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import EpsilonEridani.Mathematics.Analysis.Normed.Ring.Basic
import EpsilonEridani.Mathematics.Data.Nat.Choose.Sum
import EpsilonEridani.Mathematics.MeasureTheory.Function.L1Space.OneSubProd
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.PiExtensions
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The coherent amplitude off a nucleus and its optical limit

A photon crosses a nucleus as a hadronic fluctuation, for instance a quark–antiquark dipole of
fixed transverse size, that scatters off the nucleons it meets. Let `Γ(b)` be the profile of the
fluctuation on one nucleon at transverse distance `b`, so that `1 - Γ` is the nucleon S-matrix
element, and let

  `a(q) = ∫ exp(-i b · q) Γ(b) d²b`

be the nucleon amplitude at transverse momentum transfer `q` (`Diffractive.profileAmplitude`). For a
nucleus of `A` independent nucleons whose transverse positions `sᵢ` have the density `T_A / A`, with
`T_A` the thickness function, two profiles are compared.

* **The Glauber profile** `⟨1 - ∏ᵢ (1 - Γ(b - sᵢ))⟩` (`glauberProfile`) averages the full
  multiple-scattering series over the nucleon positions. Averaging the amplitude is what leaves the
  nucleus in its ground state: the squared modulus of the transform of this profile is the
  Good–Walker coherent cross section of the model (`coherentCrossSection_profileAmplitude`).
  In closed form the profile is `1 - (1 - χ(b) / A) ^ A` (`glauberProfile_eq_one_sub_pow`), for a
  nucleon profile that is integrable over the nucleon positions.
* **The impulse profile** `χ(b) = ∫ T_A(s) Γ(b - s) d²s` (`impulseProfile`) adds the profiles of
  the nucleons.

The **optical limit** of the coherent amplitude is the nucleon amplitude times the mass number times
the nuclear form factor, `A F(q) a(q)` (`opticalAmplitude`). Its squared modulus is
`A² ‖F(q)‖² ‖a(q)‖²` (`norm_opticalAmplitude_sq`), so `dσ/d|t| = A² ‖F(q)‖² ‖a(q)‖² / (4π)`. At
every `q` where the nucleon amplitude does not vanish its zeros are those of the form factor
(`opticalAmplitude_eq_zero_iff`). It is exactly
the transform of the impulse profile (`profileAmplitude_impulseProfile`), and it is the leading term
of the expansion of the Glauber amplitude in the nucleon amplitude. For an integrable and
essentially bounded nucleon profile:

* the Glauber amplitude is a finite sum over the number `k ≤ A` of nucleons struck, with the
  transform of `χ ^ k` in the `k`-th term (`profileAmplitude_glauberProfile`). The term `k = 1` is
  the optical limit, and the term `k = 2` is the double-scattering amplitude, `-((A - 1) / 2A)`
  times the transform of `χ²` (`doubleScatteringAmplitude`);
* for the profiles `r Γ` with `r → 0` these two terms are of order `r` and `r²`, and the remainder
  is of order `r³` (`isBigO_profileAmplitude_glauberProfile_sub`).

Under the unitarity bound `‖1 - Γ‖ ≤ 1` the errors are explicit. The sum over at most `m` nucleons
struck has an error of at most `(A choose m+1) / A ^ (m+1) * ∫ ‖χ(b)‖ ^ (m+1) d²b`
(`norm_profileAmplitude_glauberProfile_sub_sum_le`):

* the Glauber amplitude differs from the optical limit by at most
  `((A - 1) / 2A) ∫ ‖χ(b)‖² d²b` (`norm_profileAmplitude_glauberProfile_sub_le`);
* with the double-scattering amplitude included, the remainder is at most
  `((A - 1) (A - 2) / 6A²) ∫ ‖χ(b)‖³ d²b` (`norm_profileAmplitude_glauberProfile_sub_add_le`).

The coefficients are written with binomial coefficients, `A.choose 2 / A ^ 2 = (A - 1) / 2A` and
`A.choose 3 / A ^ 3 = (A - 1) (A - 2) / 6A²`.

A photoproduction amplitude is the average of the fluctuation amplitudes, weighted by the overlap of
the photon and final-state wave functions. The optical limit is linear in the nucleon amplitude, so
it commutes with this average (`integral_mul_opticalAmplitude`), and the averaged error is bounded
by the average of the errors (`norm_integral_mul_profileAmplitude_glauberProfile_sub_le`). The
weight is arbitrary here; no model of the wave functions is assumed.

## References

* R. J. Glauber, *High-energy collision theory*, in Lectures in Theoretical Physics, vol. 1
  (Interscience, New York, 1959), p. 315.
* R. J. Glauber and G. Matthiae, *High-energy scattering of protons by nuclei*, Nucl. Phys. B **21**
  (1970) 135.
* S. R. Klein and J. Nystrand, *Exclusive vector meson production in relativistic heavy ion
  collisions*, Phys. Rev. C **60** (1999) 014903.
* H. Kowalski, L. Motyka and G. Watt, *Exclusive diffractive processes at HERA within the dipole
  picture*, Phys. Rev. D **74** (2006) 074016, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open MeasureTheory Particles.Nuclei Diffractive Diffractive.GoodWalker Filter Asymptotics Finset
open Particles.Nuclei.Nucleus (DensityProfile)
open scoped Convolution FourierTransform InnerProductSpace Real Topology

variable {nuc : Nucleus} (ρ : DensityProfile nuc)

/-- The coherent amplitude off a nucleus with density profile `ρ` **in the optical limit**: the
nucleon amplitude `M(q)` times the mass number times the nuclear form factor at the transverse
momentum transfer `q`. The nucleon amplitude is an arbitrary function of `q`. -/
def opticalAmplitude (M : Space 2 → ℂ) (q : Space 2) : ℂ :=
  nuc.massNumber * ρ.formFactor ((Space.slice 2).symm (0, q)) * M q

/-- Defining expression for `opticalAmplitude`. -/
theorem opticalAmplitude_def (M : Space 2 → ℂ) (q : Space 2) :
    opticalAmplitude ρ M q =
      nuc.massNumber * ρ.formFactor ((Space.slice 2).symm (0, q)) * M q := (rfl)

/-- **The squared modulus of the optical amplitude** is that of the nucleon amplitude times the
squared mass number times the squared modulus of the form factor. It is the coherent cross section
in the optical limit up to the normalisation of the amplitude, which for `dσ/d|t|` and
`M = profileAmplitude Γ` is the factor `1 / (4π)`. -/
theorem norm_opticalAmplitude_sq (M : Space 2 → ℂ) (q : Space 2) :
    ‖opticalAmplitude ρ M q‖ ^ 2 =
      nuc.massNumber ^ 2 * ‖ρ.formFactor ((Space.slice 2).symm (0, q))‖ ^ 2 * ‖M q‖ ^ 2 := by
  simp [opticalAmplitude_def, mul_pow]

/-- Scaling the nucleon amplitude by a constant scales the optical amplitude by that constant. -/
@[simp]
theorem opticalAmplitude_const_mul (c : ℂ) (M : Space 2 → ℂ) (q : Space 2) :
    opticalAmplitude ρ (fun q ↦ c * M q) q = c * opticalAmplitude ρ M q := by
  simp only [opticalAmplitude_def, mul_left_comm _ c]

/-- In the forward direction the nucleons add coherently: the optical amplitude is `A` times the
nucleon one. -/
@[simp]
theorem opticalAmplitude_zero (M : Space 2 → ℂ) :
    opticalAmplitude ρ M 0 = nuc.massNumber * M 0 := by
  have h : (Space.slice 2).symm ((0 : ℝ), (0 : Space 2)) = 0 := map_zero (Space.slice 2).symm
  rw [opticalAmplitude_def, h, ρ.formFactor_zero, mul_one]

/-- **The diffractive minima of the optical limit are those of the form factor**, wherever the
nucleon amplitude does not vanish. -/
theorem opticalAmplitude_eq_zero_iff {M : Space 2 → ℂ} {q : Space 2} (hM : M q ≠ 0) :
    opticalAmplitude ρ M q = 0 ↔ ρ.formFactor ((Space.slice 2).symm (0, q)) = 0 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  simp [opticalAmplitude_def, hA, hM]

/-- The optical limit commutes with averages over the hadronic fluctuations `x` of the photon: if
the nucleon amplitude is the average of `M x` with weight `w x`, then the optical amplitude is the
average of the optical amplitudes of `M x`. -/
theorem integral_mul_opticalAmplitude {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℂ) (M : X → Space 2 → ℂ) (q : Space 2) :
    ∫ x, w x * opticalAmplitude ρ (M x) q ∂μ =
      opticalAmplitude ρ (fun q ↦ ∫ x, w x * M x q ∂μ) q := by
  simp only [opticalAmplitude_def, mul_left_comm (w _), integral_const_mul]

/-- The impulse profile `χ(b) = ∫ T_A(s) Γ(b - s) d²s` of a nucleus: the sum of the profiles `Γ` of
its nucleons, averaged over their transverse positions. It is the convolution of the thickness
function with the nucleon profile. -/
def impulseProfile (Γ : Space 2 → ℂ) : Space 2 → ℂ :=
  (fun s ↦ (ρ.thickness s : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] Γ

/-- Defining expression for `impulseProfile`, as a convolution. -/
theorem impulseProfile_def (Γ : Space 2 → ℂ) :
    impulseProfile ρ Γ =
      (fun s ↦ (ρ.thickness s : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] Γ := (rfl)

/-- The impulse profile as an integral over the transverse position of the struck nucleon. -/
theorem impulseProfile_eq_integral (Γ : Space 2 → ℂ) (b : Space 2) :
    impulseProfile ρ Γ b = ∫ s, ρ.thickness s * Γ (b - s) := by
  simp [impulseProfile_def, convolution_def]

/-- The Glauber profile of a nucleus: the average of the multiple-scattering profile
`1 - ∏ᵢ (1 - Γ(b - sᵢ))` over the transverse positions `sᵢ` of its `A` nucleons, which are
independent with the density `T_A / A`. -/
def glauberProfile (Γ : Space 2 → ℂ) (b : Space 2) : ℂ :=
  ∫ s : Fin nuc.massNumber → Space 2, (1 - ∏ i, (1 - Γ (b - s i))) ∂Measure.pi fun _ ↦
    volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)

/-- Defining expression for `glauberProfile`. -/
theorem glauberProfile_def (Γ : Space 2 → ℂ) (b : Space 2) :
    glauberProfile ρ Γ b =
      ∫ s : Fin nuc.massNumber → Space 2, (1 - ∏ i, (1 - Γ (b - s i))) ∂Measure.pi fun _ ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber) := (rfl)

/-- Scaling the nucleon profile by a constant scales the impulse profile by that constant. -/
@[simp]
theorem impulseProfile_const_mul (c : ℂ) (Γ : Space 2 → ℂ) (b : Space 2) :
    impulseProfile ρ (fun b ↦ c * Γ b) b = c * impulseProfile ρ Γ b := by
  simp only [impulseProfile_eq_integral, mul_left_comm _ c, integral_const_mul]

/-- The mean profile of one nucleon is the impulse profile divided by the mass number. -/
theorem integral_comp_sub_eq_impulseProfile_div (Γ : Space 2 → ℂ) (b : Space 2) :
    ∫ s, Γ (b - s) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)) =
      impulseProfile ρ Γ b / nuc.massNumber := by
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
    (.of_forall ρ.thickness_div_massNumber_nonneg), impulseProfile_eq_integral,
    ← integral_div]
  congr 1 with s
  rw [Complex.real_smul]
  push_cast
  ring

variable {ρ} {Γ : Space 2 → ℂ}

/-- The impulse profile of an integrable nucleon profile is integrable. -/
@[fun_prop]
theorem integrable_impulseProfile (hΓ : Integrable Γ) : Integrable (impulseProfile ρ Γ) :=
  ρ.integrable_thickness.ofReal.integrable_convolution _ hΓ

/-- **The optical limit is the impulse approximation**: the amplitude of the impulse profile is the
nucleon amplitude times the mass number times the form factor. -/
theorem profileAmplitude_impulseProfile (hΓ : Integrable Γ) (q : Space 2) :
    profileAmplitude (impulseProfile ρ Γ) q = opticalAmplitude ρ (profileAmplitude Γ) q := by
  have hT : Integrable fun s ↦ (ρ.thickness s : ℂ) := ρ.integrable_thickness.ofReal
  rw [profileAmplitude_def, impulseProfile_def, Real.fourier_mul_convolution_eq hT hΓ,
    ρ.fourier_thickness, opticalAmplitude_def, profileAmplitude_def]

section Profile

/-- A property that holds at almost every transverse position holds almost surely at the position
`b - s`, for a nucleon at the random position `s`. -/
private theorem ae_nucleon {p : Space 2 → Prop} (hp : ∀ᵐ b, p b) (b : Space 2) :
    ∀ᵐ s ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)),
      p (b - s) :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((volume.measurePreserving_sub_left b).quasiMeasurePreserving.ae hp)

/-- The profile of a nucleon at a random position is measurable. -/
private theorem aestronglyMeasurable_nucleon (hΓm : AEStronglyMeasurable Γ) (b : Space 2) :
    AEStronglyMeasurable (fun s ↦ Γ (b - s))
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)) :=
  (hΓm.comp_measurePreserving (volume.measurePreserving_sub_left b)).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- An essentially bounded nucleon profile, at any impact parameter `b`, is integrable over the
nucleon position. -/
theorem integrable_comp_sub_withDensity_thickness {C : ℝ} (hΓm : AEStronglyMeasurable Γ)
    (hC : ∀ᵐ b, ‖Γ b‖ ≤ C) (b : Space 2) :
    Integrable (fun s ↦ Γ (b - s))
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)) :=
  .of_bound (aestronglyMeasurable_nucleon hΓm b) C (ae_nucleon hC b)

/-- **Closed form of the Glauber profile**, `1 - (1 - χ(b) / A) ^ A`, at an impact parameter `b`
where the nucleon profile is integrable over the nucleon position. This holds at every `b` for an
essentially bounded profile; see `integrable_comp_sub_withDensity_thickness`. -/
theorem glauberProfile_eq_one_sub_pow {b : Space 2}
    (h : Integrable (fun s ↦ Γ (b - s))
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber))) :
    glauberProfile ρ Γ b =
      1 - (1 - impulseProfile ρ Γ b / nuc.massNumber) ^ nuc.massNumber := by
  rw [glauberProfile_def, integral_one_sub_prod_one_sub (a := fun _ s ↦ Γ (b - s)) fun _ ↦ h]
  simp [integral_comp_sub_eq_impulseProfile_div]

/-- **The multiple-scattering series of the Glauber profile**, at an impact parameter `b` where the
nucleon profile is integrable over the nucleon position: a finite sum over the number `k + 1 ≤ A` of
nucleons struck, with alternating signs. -/
theorem glauberProfile_eq_sum {b : Space 2}
    (h : Integrable (fun s ↦ Γ (b - s))
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber))) :
    glauberProfile ρ Γ b = ∑ k ∈ range nuc.massNumber,
      (-1) ^ k * nuc.massNumber.choose (k + 1) / nuc.massNumber ^ (k + 1) *
        impulseProfile ρ Γ b ^ (k + 1) := by
  rw [glauberProfile_eq_one_sub_pow h, ← neg_sub, pow_sub_one_eq_sum_one_sub_pow_succ,
    ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sub_sub_cancel, div_pow]
  ring

/-- If the nucleon profile is essentially bounded by `C`, the impulse profile is at most `C A`. -/
theorem norm_impulseProfile_le {C : ℝ} (hC : ∀ᵐ b, ‖Γ b‖ ≤ C) (b : Space 2) :
    ‖impulseProfile ρ Γ b‖ ≤ C * nuc.massNumber := by
  rw [impulseProfile_eq_integral, ← ρ.integral_thickness, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ρ.integrable_thickness.const_mul C) ?_
  filter_upwards [(volume.measurePreserving_sub_left b).quasiMeasurePreserving.ae hC] with s hs
  rw [norm_mul, Complex.norm_of_nonneg (ρ.thickness_nonneg s), mul_comm]
  exact mul_le_mul_of_nonneg_right hs (ρ.thickness_nonneg s)

/-- Every positive power of the impulse profile of an integrable and essentially bounded nucleon
profile is integrable. -/
theorem integrable_impulseProfile_pow {C : ℝ} (hΓ : Integrable Γ) (hC : ∀ᵐ b, ‖Γ b‖ ≤ C)
    {n : ℕ} (hn : n ≠ 0) : Integrable fun b ↦ impulseProfile ρ Γ b ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [pow_succ]
  have hχ := integrable_impulseProfile (ρ := ρ) hΓ
  refine hχ.bdd_mul (c := (C * nuc.massNumber) ^ n) (hχ.aestronglyMeasurable.pow n)
    (.of_forall fun b ↦ ?_)
  rw [norm_pow]
  gcongr
  exact norm_impulseProfile_le hC b

/-- The Glauber profile of an integrable and essentially bounded nucleon profile is integrable. -/
theorem integrable_glauberProfile {C : ℝ} (hΓ : Integrable Γ) (hC : ∀ᵐ b, ‖Γ b‖ ≤ C) :
    Integrable (glauberProfile ρ Γ) := by
  rw [funext (glauberProfile_def ρ Γ)]
  exact (hΓ.one_sub_prod_one_sub_comp_sub hC _).integral_prod_right

section Unitarity

/-- The unitarity bound on the nucleon profile bounds the profile itself by two. -/
private theorem ae_norm_le_two (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) : ∀ᵐ b, ‖Γ b‖ ≤ 2 :=
  hΓ₁.mono fun b hb ↦ by
    have h := norm_le_norm_add_norm_sub (1 : ℂ) (Γ b)
    rw [norm_one] at h
    linarith

variable (hΓm : AEStronglyMeasurable Γ) (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1)
include hΓm hΓ₁

/-- The mean nucleon S-matrix element `1 - χ(b) / A` obeys the unitarity bound of the nucleons. -/
theorem norm_one_sub_impulseProfile_div_le (b : Space 2) :
    ‖1 - impulseProfile ρ Γ b / nuc.massNumber‖ ≤ 1 := by
  rw [← integral_comp_sub_eq_impulseProfile_div]
  exact norm_const_sub_integral_le (aestronglyMeasurable_nucleon hΓm b) (ae_nucleon hΓ₁ b)

/-- **The multiple-scattering series of the Glauber profile, truncated after `m` terms.** Under the
unitarity bound on the nucleon profile, the terms with at most `m` nucleons struck approximate the
Glauber profile up to `(A choose m+1) / A ^ (m+1) * ‖χ(b)‖ ^ (m+1)`. -/
theorem norm_glauberProfile_sub_sum_le (m : ℕ) (b : Space 2) :
    ‖glauberProfile ρ Γ b - ∑ k ∈ range m,
        (-1) ^ k * nuc.massNumber.choose (k + 1) / nuc.massNumber ^ (k + 1) *
          impulseProfile ρ Γ b ^ (k + 1)‖ ≤
      nuc.massNumber.choose (m + 1) / nuc.massNumber ^ (m + 1) *
        ‖impulseProfile ρ Γ b‖ ^ (m + 1) := by
  have h := norm_one_sub_pow_sub_sum_le (norm_one_sub_impulseProfile_div_le (ρ := ρ) hΓm hΓ₁ b)
    nuc.massNumber (m + 1)
  rw [norm_div, Complex.norm_natCast, div_pow, mul_div_assoc', ← div_mul_eq_mul_div] at h
  rw [glauberProfile_eq_one_sub_pow
    (integrable_comp_sub_withDensity_thickness hΓm (ae_norm_le_two hΓ₁) b), ← norm_neg]
  refine (congrArg norm ?_).trans_le h
  have hS : ∑ k ∈ range m, (-1) ^ (k + 1) * (nuc.massNumber.choose (k + 1) : ℂ) *
      (impulseProfile ρ Γ b / nuc.massNumber) ^ (k + 1) =
        -∑ k ∈ range m, (-1) ^ k * nuc.massNumber.choose (k + 1) / nuc.massNumber ^ (k + 1) *
          impulseProfile ρ Γ b ^ (k + 1) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [div_pow]
    ring
  rw [sum_range_succ', hS]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  ring

/-- The Glauber profile differs from the impulse profile by at most `((A - 1) / 2A) ‖χ(b)‖²`. -/
theorem norm_glauberProfile_sub_impulseProfile_le (b : Space 2) :
    ‖glauberProfile ρ Γ b - impulseProfile ρ Γ b‖ ≤
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * ‖impulseProfile ρ Γ b‖ ^ 2 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  simpa [hA] using norm_glauberProfile_sub_sum_le (ρ := ρ) hΓm hΓ₁ 1 b

/-- With the double-scattering term `-((A - 1) / 2A) χ(b)²` included, the Glauber profile is
approximated up to `((A - 1) (A - 2) / 6A²) ‖χ(b)‖³`. -/
theorem norm_glauberProfile_sub_impulseProfile_sub_le (b : Space 2) :
    ‖glauberProfile ρ Γ b - (impulseProfile ρ Γ b -
        nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * impulseProfile ρ Γ b ^ 2)‖ ≤
      nuc.massNumber.choose 3 / nuc.massNumber ^ 3 * ‖impulseProfile ρ Γ b‖ ^ 3 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  simpa [sum_range_succ, hA, neg_div, ← sub_eq_add_neg] using
    norm_glauberProfile_sub_sum_le (ρ := ρ) hΓm hΓ₁ 2 b

end Unitarity

end Profile

section Amplitude

/-- **The Glauber amplitude is the coherent amplitude.** For `A` nucleons at independent transverse
positions with density `T_A / A`, the Good–Walker coherent cross section of the multiple-scattering
amplitude at momentum transfer `q` is the squared modulus of the amplitude of the Glauber
profile. -/
theorem coherentCrossSection_profileAmplitude {C : ℝ} (hΓ : Integrable Γ)
    (hC : ∀ᵐ b, ‖Γ b‖ ≤ C) (q : Space 2) :
    coherentCrossSection (Measure.pi fun _ : Fin nuc.massNumber ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber))
      (fun s ↦ profileAmplitude (fun b ↦ 1 - ∏ i, (1 - Γ (b - s i))) q) =
      ‖profileAmplitude (glauberProfile ρ Γ) q‖ ^ 2 := by
  simp only [coherentCrossSection_def, profileAmplitude_def, funext (glauberProfile_def ρ Γ)]
  rw [(hΓ.one_sub_prod_one_sub_comp_sub hC _).swap.fourier_integral_comm]

variable (ρ) in
/-- The double-scattering amplitude `-((A - 1) / 2A) ∫ χ(b)² exp(-i b · q) d²b`, the first
correction to the optical limit in the expansion of the Glauber amplitude in the nucleon
profile `Γ`. -/
def doubleScatteringAmplitude (Γ : Space 2 → ℂ) (q : Space 2) : ℂ :=
  -(nuc.massNumber.choose 2 / nuc.massNumber ^ 2) *
    profileAmplitude (fun b ↦ impulseProfile ρ Γ b ^ 2) q

variable (ρ) in
/-- Defining expression for `doubleScatteringAmplitude`. -/
theorem doubleScatteringAmplitude_def (Γ : Space 2 → ℂ) (q : Space 2) :
    doubleScatteringAmplitude ρ Γ q = -(nuc.massNumber.choose 2 / nuc.massNumber ^ 2) *
      profileAmplitude (fun b ↦ impulseProfile ρ Γ b ^ 2) q := (rfl)

variable (ρ) in
/-- Scaling the nucleon profile by a constant scales the double-scattering amplitude by the square
of that constant. -/
@[simp]
theorem doubleScatteringAmplitude_const_mul (c : ℂ) (Γ : Space 2 → ℂ) (q : Space 2) :
    doubleScatteringAmplitude ρ (fun b ↦ c * Γ b) q = c ^ 2 * doubleScatteringAmplitude ρ Γ q := by
  simp only [doubleScatteringAmplitude_def, impulseProfile_const_mul, mul_pow,
    profileAmplitude_const_mul, mul_left_comm _ (c ^ 2)]

/-- **The multiple-scattering series of the Glauber amplitude.** For an integrable and essentially
bounded nucleon profile, the Glauber amplitude is a finite sum over the number `k + 1 ≤ A` of
nucleons struck, each term a multiple of the transform of `χ ^ (k + 1)`. The term `k = 0` is the
optical amplitude and the term `k = 1` is `doubleScatteringAmplitude`. -/
theorem profileAmplitude_glauberProfile {C : ℝ} (hΓ : Integrable Γ) (hC : ∀ᵐ b, ‖Γ b‖ ≤ C)
    (q : Space 2) :
    profileAmplitude (glauberProfile ρ Γ) q = ∑ k ∈ range nuc.massNumber,
      (-1) ^ k * nuc.massNumber.choose (k + 1) / nuc.massNumber ^ (k + 1) *
        profileAmplitude (fun b ↦ impulseProfile ρ Γ b ^ (k + 1)) q := by
  simp only [← profileAmplitude_const_mul]
  rw [← profileAmplitude_finsetSum _ fun k _ ↦
    (integrable_impulseProfile_pow hΓ hC k.succ_ne_zero).const_mul _]
  congr 1 with b
  exact glauberProfile_eq_sum
    (integrable_comp_sub_withDensity_thickness hΓ.aestronglyMeasurable hC b)

/-- **The optical limit is the leading term of the Glauber amplitude.** For the nucleon profiles
`r Γ` with `r → 0`, where `Γ` is integrable and essentially bounded, the Glauber amplitude is `r`
times the optical amplitude of `Γ`, plus `r²` times its double-scattering amplitude, up to a
remainder of order `r³`. -/
theorem isBigO_profileAmplitude_glauberProfile_sub {C : ℝ} (hΓ : Integrable Γ)
    (hC : ∀ᵐ b, ‖Γ b‖ ≤ C) (q : Space 2) :
    (fun r : ℝ ↦ profileAmplitude (glauberProfile ρ fun b ↦ r * Γ b) q -
        (r * opticalAmplitude ρ (profileAmplitude Γ) q +
          r ^ 2 * doubleScatteringAmplitude ρ Γ q)) =O[𝓝 0] fun r ↦ r ^ 3 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  -- `T k` is the amplitude for `k + 1` nucleons struck. It vanishes for `k ≥ A`, so the first two
  -- terms can be split off for every `A`.
  set T : ℕ → ℂ := fun k ↦ (-1) ^ k * nuc.massNumber.choose (k + 1) / nuc.massNumber ^ (k + 1) *
    profileAmplitude (fun b ↦ impulseProfile ρ Γ b ^ (k + 1)) q with hT
  have hG (r : ℝ) : profileAmplitude (glauberProfile ρ fun b ↦ r * Γ b) q =
      ∑ k ∈ range (nuc.massNumber + 2), (r : ℂ) ^ (k + 1) * T k := by
    rw [profileAmplitude_glauberProfile (hΓ.const_mul _) (C := ‖(r : ℂ)‖ * C)
      (hC.mono fun b hb ↦ by grw [norm_mul, hb])]
    refine (sum_congr rfl fun k _ ↦ ?_).trans
      (sum_subset (range_subset_range.2 (Nat.le_add_right _ 2)) fun k _ hk ↦ ?_)
    · simp only [impulseProfile_const_mul, mul_pow, profileAmplitude_const_mul, hT]
      ring
    · simp [hT, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (by simpa using hk))]
  have h0 : T 0 = opticalAmplitude ρ (profileAmplitude Γ) q := by
    simp [hT, hA, ← profileAmplitude_impulseProfile hΓ]
  have h1 : T 1 = doubleScatteringAmplitude ρ Γ q := by
    simp [hT, doubleScatteringAmplitude_def, neg_div]
  have hsub (r : ℝ) : profileAmplitude (glauberProfile ρ fun b ↦ r * Γ b) q -
      (r * opticalAmplitude ρ (profileAmplitude Γ) q + r ^ 2 * doubleScatteringAmplitude ρ Γ q) =
        ∑ k ∈ range nuc.massNumber, T (k + 2) * (r : ℂ) ^ (k + 3) := by
    rw [hG, sum_range_succ', sum_range_succ', h0, h1]
    simp only [mul_comm (T _)]
    ring
  simp only [hsub]
  refine .fun_sum fun k _ ↦ .const_mul_left (.of_bound 1 ?_) _
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with r hr
  rw [norm_pow, norm_pow, Complex.norm_real, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (by simpa using hr) (Nat.le_add_left 3 k)

/-- **The error of the truncated multiple-scattering series.** Under the unitarity bound, the
amplitudes with at most `m` nucleons struck approximate the Glauber amplitude up to
`(A choose m+1) / A ^ (m+1) * ∫ ‖χ(b)‖ ^ (m+1) d²b` at every momentum transfer. -/
theorem norm_profileAmplitude_glauberProfile_sub_sum_le (hΓ : Integrable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (m : ℕ) (q : Space 2) :
    ‖profileAmplitude (glauberProfile ρ Γ) q - ∑ k ∈ range m,
        (-1) ^ k * nuc.massNumber.choose (k + 1) / nuc.massNumber ^ (k + 1) *
          profileAmplitude (fun b ↦ impulseProfile ρ Γ b ^ (k + 1)) q‖ ≤
      nuc.massNumber.choose (m + 1) / nuc.massNumber ^ (m + 1) *
        ∫ b, ‖impulseProfile ρ Γ b‖ ^ (m + 1) := by
  have hC := ae_norm_le_two hΓ₁
  have hG := integrable_glauberProfile (ρ := ρ) hΓ hC
  have hpow (k : ℕ) := integrable_impulseProfile_pow (ρ := ρ) hΓ hC k.succ_ne_zero
  have hS : ∀ k ∈ range m, Integrable fun b ↦
      (-1) ^ k * (nuc.massNumber.choose (k + 1) : ℂ) / nuc.massNumber ^ (k + 1) *
        impulseProfile ρ Γ b ^ (k + 1) := fun k _ ↦ (hpow k).const_mul _
  have hm := (hpow m).norm
  simp only [norm_pow] at hm
  simp only [← profileAmplitude_const_mul]
  rw [← profileAmplitude_finsetSum _ hS, ← profileAmplitude_sub hG (integrable_finsetSum _ hS),
    ← integral_const_mul]
  exact (norm_profileAmplitude_le _ q).trans (integral_mono
    (hG.sub (integrable_finsetSum _ hS)).norm (hm.const_mul _)
    (norm_glauberProfile_sub_sum_le hΓ.aestronglyMeasurable hΓ₁ m))

/-- **The error of the optical limit.** The Glauber amplitude differs from the optical amplitude by
at most `((A - 1) / 2A) ∫ ‖χ(b)‖² d²b` at every momentum transfer. -/
theorem norm_profileAmplitude_glauberProfile_sub_le (hΓ : Integrable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (q : Space 2) :
    ‖profileAmplitude (glauberProfile ρ Γ) q - opticalAmplitude ρ (profileAmplitude Γ) q‖ ≤
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * ∫ b, ‖impulseProfile ρ Γ b‖ ^ 2 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  simpa [hA, ← profileAmplitude_impulseProfile hΓ] using
    norm_profileAmplitude_glauberProfile_sub_sum_le (ρ := ρ) hΓ hΓ₁ 1 q

/-- **The error after double scattering.** The Glauber amplitude differs from the sum of the optical
and the double-scattering amplitude by at most `((A - 1) (A - 2) / 6A²) ∫ ‖χ(b)‖³ d²b` at every
momentum transfer. -/
theorem norm_profileAmplitude_glauberProfile_sub_add_le (hΓ : Integrable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (q : Space 2) :
    ‖profileAmplitude (glauberProfile ρ Γ) q -
        (opticalAmplitude ρ (profileAmplitude Γ) q + doubleScatteringAmplitude ρ Γ q)‖ ≤
      nuc.massNumber.choose 3 / nuc.massNumber ^ 3 * ∫ b, ‖impulseProfile ρ Γ b‖ ^ 3 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  simpa [sum_range_succ, hA, neg_div, ← profileAmplitude_impulseProfile hΓ,
    doubleScatteringAmplitude_def] using
    norm_profileAmplitude_glauberProfile_sub_sum_le (ρ := ρ) hΓ hΓ₁ 2 q

/-- **The error of the optical limit for a photoproduction amplitude.** Let the photon fluctuate
into hadronic states `x` with nucleon profiles `Γ x`, and let `w x` be the overlap of the photon and
final-state wave functions. The average of the Glauber amplitudes with weight `w` differs from the
optical amplitude of the averaged nucleon amplitude by at most the average of the error bounds. -/
theorem norm_integral_mul_profileAmplitude_glauberProfile_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℂ} {Γ : X → Space 2 → ℂ} (hΓ : ∀ᵐ x ∂μ, Integrable (Γ x))
    (hΓ₁ : ∀ᵐ x ∂μ, ∀ᵐ b, ‖1 - Γ x b‖ ≤ 1) (q : Space 2)
    (hG : AEStronglyMeasurable (fun x ↦ w x * profileAmplitude (glauberProfile ρ (Γ x)) q) μ)
    (hM : Integrable (fun x ↦ w x * profileAmplitude (Γ x) q) μ)
    (hχ : Integrable (fun x ↦ ‖w x‖ * ∫ b, ‖impulseProfile ρ (Γ x) b‖ ^ 2) μ) :
    ‖∫ x, w x * profileAmplitude (glauberProfile ρ (Γ x)) q ∂μ -
        opticalAmplitude ρ (fun q ↦ ∫ x, w x * profileAmplitude (Γ x) q ∂μ) q‖ ≤
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 *
        ∫ x, ‖w x‖ * (∫ b, ‖impulseProfile ρ (Γ x) b‖ ^ 2) ∂μ := by
  have hO : Integrable (fun x ↦ w x * opticalAmplitude ρ (profileAmplitude (Γ x)) q) μ := by
    simpa only [opticalAmplitude_def, mul_left_comm (w _)] using hM.const_mul _
  have herr : ∀ᵐ x ∂μ, ‖w x * profileAmplitude (glauberProfile ρ (Γ x)) q -
      w x * opticalAmplitude ρ (profileAmplitude (Γ x)) q‖ ≤
        nuc.massNumber.choose 2 / nuc.massNumber ^ 2 *
          (‖w x‖ * ∫ b, ‖impulseProfile ρ (Γ x) b‖ ^ 2) := by
    filter_upwards [hΓ, hΓ₁] with x hx hx₁
    rw [← mul_sub, norm_mul, mul_left_comm]
    gcongr
    exact norm_profileAmplitude_glauberProfile_sub_le hx hx₁ q
  -- The error bound makes the average of the Glauber amplitudes converge.
  have hG' : Integrable (fun x ↦ w x * profileAmplitude (glauberProfile ρ (Γ x)) q) μ :=
    (hO.norm.add (hχ.const_mul _)).mono' hG <| herr.mono fun x hx ↦
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl hx)
  rw [← integral_mul_opticalAmplitude, ← integral_sub hG' hO, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hχ.const_mul _) herr

end Amplitude

end EpsilonEridani.QFT.Scattering.Photoproduction
