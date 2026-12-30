/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.FormFactor
public import EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Pi
import EpsilonEridani.Mathematics.Analysis.Normed.Ring.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Function.LpSeminorm.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The coherent amplitude off a nucleus and its optical limit

A photon crosses a nucleus as a hadronic fluctuation, for instance a quark–antiquark dipole of
fixed transverse size, that scatters off the nucleons it meets. Let `Γ(b)` be the profile of the
fluctuation on one nucleon at transverse distance `b`, so that `1 - Γ` is the nucleon S-matrix
element, and let

  `a(q) = ∫ exp(-i b · q) Γ(b) d²b`

be the nucleon amplitude at transverse momentum transfer `q` (`profileAmplitude`). In this
normalisation `dσ/d|t| = ‖a(q)‖² / (4π)` with `|t| = ‖q‖²`. For a nucleus of `A` independent
nucleons whose transverse positions `sᵢ` have the density `T_A / A`, with `T_A` the thickness
function, two profiles are compared.

* **The Glauber profile** `⟨1 - ∏ᵢ (1 - Γ(b - sᵢ))⟩` (`glauberProfile`) averages the full
  multiple-scattering series over the nucleon positions. Averaging the amplitude is what leaves the
  nucleus in its ground state: the squared modulus of the transform of this profile is the
  Good–Walker coherent cross section of the model (`coherentCrossSection_profileAmplitude`).
  In closed form the profile is `1 - (1 - χ(b) / A) ^ A` (`glauberProfile_eq_one_sub_pow`).
* **The impulse profile** `χ(b) = ∫ T_A(s) Γ(b - s) d²s` (`impulseProfile`) adds the profiles of
  the nucleons.

The **optical limit** of the coherent amplitude is the nucleon amplitude times the mass number times
the nuclear form factor, `A F(q) a(q)` (`opticalAmplitude`). Its cross section is
`A² ‖F(q)‖² ‖a(q)‖²` (`norm_opticalAmplitude_sq`), so at every `q` where the nucleon amplitude does
not vanish its zeros are those of the form factor (`opticalAmplitude_eq_zero_iff`). It is exactly
the transform of the impulse profile (`profileAmplitude_impulseProfile`), and it is the leading term
of the expansion of the Glauber amplitude in the nucleon amplitude. Under the unitarity bound
`‖1 - Γ‖ ≤ 1`:

* the Glauber amplitude differs from the optical limit by at most
  `((A - 1) / 2A) ∫ ‖χ(b)‖² d²b` (`norm_profileAmplitude_glauberProfile_sub_le`);
* the next term is the double-scattering amplitude, `-((A - 1) / 2A)` times the transform of `χ²`
  (`doubleScatteringAmplitude`), and the remainder after it is at most
  `((A - 1) (A - 2) / 6A²) ∫ ‖χ(b)‖³ d²b` (`norm_profileAmplitude_glauberProfile_sub_add_le`);
* for the profiles `r Γ` with `r → 0⁺` the two terms are of order `r` and `r²`, and the remainder is
  of order `r³` (`isBigO_profileAmplitude_glauberProfile_sub`).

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

open MeasureTheory Particles.Nuclei Diffractive.GoodWalker Filter Asymptotics Finset
open Particles.Nuclei.Nucleus (DensityProfile)
open scoped Convolution FourierTransform InnerProductSpace Real Topology

/-- The scattering amplitude `∫ Γ(b) exp(-i b · q) d²b` at transverse momentum transfer `q` of the
impact-parameter profile `Γ`. The factor `(2π)⁻¹` converts `q` to the variable of Mathlib's `𝓕`; see
`profileAmplitude_eq_integral`. -/
def profileAmplitude (Γ : Space 2 → ℂ) (q : Space 2) : ℂ :=
  𝓕 Γ ((2 * π)⁻¹ • q)

/-- The amplitude of a profile is Mathlib's Fourier transform at `(2π)⁻¹ q`. -/
theorem profileAmplitude_def (Γ : Space 2 → ℂ) (q : Space 2) :
    profileAmplitude Γ q = 𝓕 Γ ((2 * π)⁻¹ • q) := (rfl)

/-- The amplitude of a profile in terms of the physical momentum transfer,
`∫ exp(-i b · q) Γ(b) d²b`. -/
theorem profileAmplitude_eq_integral (Γ : Space 2 → ℂ) (q : Space 2) :
    profileAmplitude Γ q = ∫ b, Complex.exp (-(⟪b, q⟫_ℝ * Complex.I)) * Γ b := by
  rw [profileAmplitude_def, Real.fourier_eq']
  congr 1 with b
  rw [real_inner_smul_right, smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-- The amplitude is bounded at every momentum transfer by the integral of the norm of the
profile. -/
theorem norm_profileAmplitude_le (Γ : Space 2 → ℂ) (q : Space 2) :
    ‖profileAmplitude Γ q‖ ≤ ∫ b, ‖Γ b‖ :=
  Real.norm_fourier_le_integral_norm _ _

/-- The amplitude of a difference of integrable profiles is the difference of the amplitudes. -/
theorem profileAmplitude_sub {Γ Γ' : Space 2 → ℂ} (h : Integrable Γ) (h' : Integrable Γ')
    (q : Space 2) :
    profileAmplitude (fun b ↦ Γ b - Γ' b) q = profileAmplitude Γ q - profileAmplitude Γ' q := by
  simp only [profileAmplitude_eq_integral, mul_sub]
  refine integral_sub ?_ ?_ <;>
  · refine Integrable.bdd_mul (c := 1) ‹_› (by fun_prop) (.of_forall fun b ↦ ?_)
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- Scaling the profile by a constant scales the amplitude by that constant. -/
@[simp]
theorem profileAmplitude_const_mul (c : ℂ) (Γ : Space 2 → ℂ) (q : Space 2) :
    profileAmplitude (fun b ↦ c * Γ b) q = c * profileAmplitude Γ q := by
  simp only [profileAmplitude_eq_integral, mul_left_comm _ c, integral_const_mul]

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

/-- **The coherent cross section in the optical limit**: the squared modulus of the amplitude is the
nucleon one times the squared mass number times the squared form factor. -/
theorem norm_opticalAmplitude_sq (M : Space 2 → ℂ) (q : Space 2) :
    ‖opticalAmplitude ρ M q‖ ^ 2 =
      nuc.massNumber ^ 2 * ‖ρ.formFactor ((Space.slice 2).symm (0, q))‖ ^ 2 * ‖M q‖ ^ 2 := by
  simp [opticalAmplitude_def, mul_pow]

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

section Unitarity

/-- The unitarity bound holds almost surely for a nucleon at a random position. -/
private theorem ae_nucleon (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (b : Space 2) :
    ∀ᵐ s ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)),
      ‖1 - Γ (b - s)‖ ≤ 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((volume.measurePreserving_sub_left b).quasiMeasurePreserving.ae hΓ₁)

/-- The profile of a nucleon at a random position is integrable. -/
private theorem integrable_nucleon (hΓm : AEStronglyMeasurable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (b : Space 2) :
    Integrable (fun s ↦ Γ (b - s))
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber)) :=
  memLp_one_iff_integrable.1 (.of_bound_const_sub
    ((hΓm.comp_measurePreserving (volume.measurePreserving_sub_left b)).mono_ac
      (withDensity_absolutelyContinuous _ _)) 1 1 (ae_nucleon hΓ₁ b))

variable (hΓm : AEStronglyMeasurable Γ) (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1)
include hΓm hΓ₁

/-- **Closed form of the Glauber profile**, `1 - (1 - χ(b) / A) ^ A`, under the unitarity bound on
the nucleon profile. -/
theorem glauberProfile_eq_one_sub_pow (b : Space 2) :
    glauberProfile ρ Γ b =
      1 - (1 - impulseProfile ρ Γ b / nuc.massNumber) ^ nuc.massNumber := by
  have hint := integrable_nucleon (ρ := ρ) hΓm hΓ₁ b
  rw [glauberProfile_def, integral_const_sub_of_isProbabilityMeasure 1
      (Integrable.fintype_prod_dep (f := fun _ s ↦ 1 - Γ (b - s)) fun _ ↦
        (integrable_const 1).sub hint),
    integral_fintype_prod_eq_prod fun _ s ↦ 1 - Γ (b - s)]
  simp [integral_const_sub_of_isProbabilityMeasure 1 hint, integral_comp_sub_eq_impulseProfile_div]

/-- The mean nucleon S-matrix element `1 - χ(b) / A` obeys the unitarity bound of the nucleons. -/
theorem norm_one_sub_impulseProfile_div_le (b : Space 2) :
    ‖1 - impulseProfile ρ Γ b / nuc.massNumber‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (ae_nucleon (ρ := ρ) hΓ₁ b)
  rwa [integral_const_sub_of_isProbabilityMeasure 1 (integrable_nucleon hΓm hΓ₁ b),
    integral_comp_sub_eq_impulseProfile_div, probReal_univ, mul_one] at h

/-- The Glauber profile differs from the impulse profile by at most `((A - 1) / 2A) ‖χ(b)‖²`. -/
theorem norm_glauberProfile_sub_impulseProfile_le (b : Space 2) :
    ‖glauberProfile ρ Γ b - impulseProfile ρ Γ b‖ ≤
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * ‖impulseProfile ρ Γ b‖ ^ 2 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  have h := norm_one_sub_pow_sub_sum_le (norm_one_sub_impulseProfile_div_le (ρ := ρ) hΓm hΓ₁ b)
    nuc.massNumber 2
  rw [glauberProfile_eq_one_sub_pow hΓm hΓ₁, ← norm_neg]
  refine (congrArg norm ?_).trans_le (h.trans_eq ?_)
  · simp [sum_range_succ]
    field_simp
    ring
  · rw [norm_div, Complex.norm_natCast]
    ring

/-- With the double-scattering term `-((A - 1) / 2A) χ(b)²` included, the Glauber profile is
approximated up to `((A - 1) (A - 2) / 6A²) ‖χ(b)‖³`. -/
theorem norm_glauberProfile_sub_impulseProfile_sub_le (b : Space 2) :
    ‖glauberProfile ρ Γ b - (impulseProfile ρ Γ b -
        nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * impulseProfile ρ Γ b ^ 2)‖ ≤
      nuc.massNumber.choose 3 / nuc.massNumber ^ 3 * ‖impulseProfile ρ Γ b‖ ^ 3 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  have h := norm_one_sub_pow_sub_sum_le (norm_one_sub_impulseProfile_div_le (ρ := ρ) hΓm hΓ₁ b)
    nuc.massNumber 3
  rw [glauberProfile_eq_one_sub_pow hΓm hΓ₁, ← norm_neg]
  refine (congrArg norm ?_).trans_le (h.trans_eq ?_)
  · simp [sum_range_succ]
    field_simp
    ring
  · rw [norm_div, Complex.norm_natCast]
    ring

/-- Under the unitarity bound the impulse profile is at most `2A`. -/
theorem norm_impulseProfile_le (b : Space 2) :
    ‖impulseProfile ρ Γ b‖ ≤ 2 * nuc.massNumber := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have h := norm_le_norm_add_norm_sub (1 : ℂ) (impulseProfile ρ Γ b / nuc.massNumber)
  have h' := norm_one_sub_impulseProfile_div_le (ρ := ρ) hΓm hΓ₁ b
  rw [norm_div, Complex.norm_natCast, norm_one] at h
  exact (div_le_iff₀ hA).1 (by linarith)

end Unitarity

section Amplitude

/-- Under the unitarity bound every positive power of the impulse profile is integrable. -/
theorem integrable_impulseProfile_pow (hΓ : Integrable Γ) (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1)
    {n : ℕ} (hn : n ≠ 0) : Integrable fun b ↦ impulseProfile ρ Γ b ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [pow_succ]
  have hχ := integrable_impulseProfile (ρ := ρ) hΓ
  refine hχ.bdd_mul (c := (2 * nuc.massNumber) ^ n) (hχ.aestronglyMeasurable.pow n)
    (.of_forall fun b ↦ ?_)
  rw [norm_pow]
  gcongr
  exact norm_impulseProfile_le hΓ.aestronglyMeasurable hΓ₁ b

/-- The multiple-scattering profile is jointly integrable in the nucleon positions and the impact
parameter: it is at most the sum of the nucleon profiles. -/
private theorem integrable_eikonal (hΓ : Integrable Γ) (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1)
    {ι : Type*} [Fintype ι] (P : Measure (ι → Space 2)) [IsFiniteMeasure P] :
    Integrable (fun p : (ι → Space 2) × Space 2 ↦ 1 - ∏ i, (1 - Γ (p.2 - p.1 i)))
      (P.prod volume) := by
  have hshear (i : ι) : MeasurePreserving
      (fun p : (ι → Space 2) × Space 2 ↦ (p.1, p.2 - p.1 i)) (P.prod volume) (P.prod volume) :=
    (MeasurePreserving.id P).skew_product (g := fun s b ↦ b - s i) (by fun_prop)
      (.of_forall fun s ↦ (measurePreserving_sub_right volume (s i)).map_eq)
  have hint (i : ι) : Integrable (fun p : (ι → Space 2) × Space 2 ↦ Γ (p.2 - p.1 i))
      (P.prod volume) := (hshear i).integrable_comp_of_integrable (hΓ.comp_snd P)
  have hae (i : ι) : ∀ᵐ p ∂P.prod volume, ‖1 - Γ (p.2 - p.1 i)‖ ≤ 1 :=
    (hshear i).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hΓ₁)
  refine (integrable_finsetSum univ fun i _ ↦ (hint i).norm).mono' ?_ ?_
  · exact aestronglyMeasurable_const.sub (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
      aestronglyMeasurable_const.sub (hint i).aestronglyMeasurable)
  · filter_upwards [ae_all_iff.2 hae] with p hp
    simpa using TauCeti.norm_prod_sub_prod_le_sum_norm_sub univ
      (a := fun _ ↦ (1 : ℂ)) (b := fun i ↦ 1 - Γ (p.2 - p.1 i)) (by simp) fun i _ ↦ hp i

/-- The Glauber profile of an integrable nucleon profile that obeys the unitarity bound is
integrable. -/
theorem integrable_glauberProfile (hΓ : Integrable Γ) (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) :
    Integrable (glauberProfile ρ Γ) := by
  rw [funext (glauberProfile_def ρ Γ)]
  exact (integrable_eikonal hΓ hΓ₁ _).integral_prod_right

/-- **The Glauber amplitude is the coherent amplitude.** For `A` nucleons at independent transverse
positions with density `T_A / A`, the Good–Walker coherent cross section of the multiple-scattering
amplitude at momentum transfer `q` is the squared modulus of the amplitude of the Glauber
profile. -/
theorem coherentCrossSection_profileAmplitude (hΓ : Integrable Γ) (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1)
    (q : Space 2) :
    coherentCrossSection (Measure.pi fun _ : Fin nuc.massNumber ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (ρ.thickness x / nuc.massNumber))
      (fun s ↦ profileAmplitude (fun b ↦ 1 - ∏ i, (1 - Γ (b - s i))) q) =
      ‖profileAmplitude (glauberProfile ρ Γ) q‖ ^ 2 := by
  simp only [coherentCrossSection_def, profileAmplitude_eq_integral, glauberProfile_def]
  rw [integral_integral_swap]
  · simp only [integral_const_mul]
  · refine (integrable_eikonal hΓ hΓ₁ _).bdd_mul (c := 1) (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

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

/-- **The error of the optical limit.** The Glauber amplitude differs from the optical amplitude by
at most `((A - 1) / 2A) ∫ ‖χ(b)‖² d²b` at every momentum transfer. -/
theorem norm_profileAmplitude_glauberProfile_sub_le (hΓ : Integrable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (q : Space 2) :
    ‖profileAmplitude (glauberProfile ρ Γ) q - opticalAmplitude ρ (profileAmplitude Γ) q‖ ≤
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * ∫ b, ‖impulseProfile ρ Γ b‖ ^ 2 := by
  have hG := integrable_glauberProfile (ρ := ρ) hΓ hΓ₁
  have hχ := integrable_impulseProfile (ρ := ρ) hΓ
  have h2 := (integrable_impulseProfile_pow (ρ := ρ) hΓ hΓ₁ two_ne_zero).norm
  simp only [norm_pow] at h2
  rw [← profileAmplitude_impulseProfile hΓ, ← profileAmplitude_sub hG hχ, ← integral_const_mul]
  exact (norm_profileAmplitude_le _ q).trans (integral_mono (hG.sub hχ).norm (h2.const_mul _)
    (norm_glauberProfile_sub_impulseProfile_le hΓ.aestronglyMeasurable hΓ₁))

/-- **The error after double scattering.** The Glauber amplitude differs from the sum of the optical
and the double-scattering amplitude by at most `((A - 1) (A - 2) / 6A²) ∫ ‖χ(b)‖³ d²b` at every
momentum transfer. -/
theorem norm_profileAmplitude_glauberProfile_sub_add_le (hΓ : Integrable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (q : Space 2) :
    ‖profileAmplitude (glauberProfile ρ Γ) q -
        (opticalAmplitude ρ (profileAmplitude Γ) q + doubleScatteringAmplitude ρ Γ q)‖ ≤
      nuc.massNumber.choose 3 / nuc.massNumber ^ 3 * ∫ b, ‖impulseProfile ρ Γ b‖ ^ 3 := by
  have hG := integrable_glauberProfile (ρ := ρ) hΓ hΓ₁
  have hχ := integrable_impulseProfile (ρ := ρ) hΓ
  have h2 := (integrable_impulseProfile_pow (ρ := ρ) hΓ hΓ₁ two_ne_zero).const_mul
    (nuc.massNumber.choose 2 / nuc.massNumber ^ 2 : ℂ)
  have h12 : Integrable fun b ↦ impulseProfile ρ Γ b -
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 * impulseProfile ρ Γ b ^ 2 := hχ.sub h2
  have h3 := (integrable_impulseProfile_pow (ρ := ρ) hΓ hΓ₁ three_ne_zero).norm
  simp only [norm_pow] at h3
  rw [← profileAmplitude_impulseProfile hΓ, doubleScatteringAmplitude_def, neg_mul,
    ← sub_eq_add_neg, ← profileAmplitude_const_mul, ← profileAmplitude_sub hχ h2,
    ← profileAmplitude_sub hG h12, ← integral_const_mul]
  exact (norm_profileAmplitude_le _ q).trans (integral_mono (hG.sub h12).norm
    (h3.const_mul _)
    (norm_glauberProfile_sub_impulseProfile_sub_le hΓ.aestronglyMeasurable hΓ₁))

/-- **The optical limit is the leading term of the Glauber amplitude.** For the nucleon profiles
`r Γ` with `r → 0⁺`, the Glauber amplitude is `r` times the optical amplitude of `Γ`, plus `r²`
times its double-scattering amplitude, up to a remainder of order `r³`. -/
theorem isBigO_profileAmplitude_glauberProfile_sub (hΓ : Integrable Γ)
    (hΓ₁ : ∀ᵐ b, ‖1 - Γ b‖ ≤ 1) (q : Space 2) :
    (fun r : ℝ ↦ profileAmplitude (glauberProfile ρ fun b ↦ r * Γ b) q -
        (r * opticalAmplitude ρ (profileAmplitude Γ) q +
          r ^ 2 * doubleScatteringAmplitude ρ Γ q)) =O[𝓝[≥] 0] fun r ↦ r ^ 3 := by
  refine .of_bound (nuc.massNumber.choose 3 / nuc.massNumber ^ 3 *
    ∫ b, ‖impulseProfile ρ Γ b‖ ^ 3) ?_
  filter_upwards [Icc_mem_nhdsGE (zero_lt_one (α := ℝ))] with r hr
  have hr₁ : ∀ᵐ b, ‖1 - r * Γ b‖ ≤ 1 := hΓ₁.mono fun b hb ↦ calc
    ‖1 - r * Γ b‖ = ‖((1 - r : ℝ) : ℂ) + r * (1 - Γ b)‖ := by congr 1; push_cast; ring
    _ ≤ (1 - r) + r * ‖1 - Γ b‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 hr.2), Complex.norm_of_nonneg hr.1]
    _ ≤ 1 := by nlinarith [hr.1]
  have h := norm_profileAmplitude_glauberProfile_sub_add_le (ρ := ρ) (hΓ.const_mul (r : ℂ)) hr₁ q
  simp only [doubleScatteringAmplitude_def, opticalAmplitude_def, impulseProfile_const_mul,
    profileAmplitude_const_mul, mul_pow, norm_mul, Complex.norm_of_nonneg hr.1,
    integral_const_mul] at h
  rw [norm_pow, Real.norm_of_nonneg hr.1]
  refine (le_of_eq ?_).trans (h.trans_eq (by ring))
  simp only [doubleScatteringAmplitude_def, opticalAmplitude_def]
  congr 1
  ring

/-- **The error of the optical limit for a photoproduction amplitude.** Let the photon fluctuate
into hadronic states `x` with nucleon profiles `Γ x`, and let `w x` be the overlap of the photon and
final-state wave functions. The average of the Glauber amplitudes with weight `w` differs from the
optical amplitude of the averaged nucleon amplitude by at most the average of the error bounds. -/
theorem norm_integral_mul_profileAmplitude_glauberProfile_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℂ} {Γ : X → Space 2 → ℂ} (hΓ : ∀ᵐ x ∂μ, Integrable (Γ x))
    (hΓ₁ : ∀ᵐ x ∂μ, ∀ᵐ b, ‖1 - Γ x b‖ ≤ 1) (q : Space 2)
    (hG : Integrable (fun x ↦ w x * profileAmplitude (glauberProfile ρ (Γ x)) q) μ)
    (hM : Integrable (fun x ↦ w x * profileAmplitude (Γ x) q) μ)
    (hχ : Integrable (fun x ↦ ‖w x‖ * ∫ b, ‖impulseProfile ρ (Γ x) b‖ ^ 2) μ) :
    ‖∫ x, w x * profileAmplitude (glauberProfile ρ (Γ x)) q ∂μ -
        opticalAmplitude ρ (fun q ↦ ∫ x, w x * profileAmplitude (Γ x) q ∂μ) q‖ ≤
      nuc.massNumber.choose 2 / nuc.massNumber ^ 2 *
        ∫ x, ‖w x‖ * (∫ b, ‖impulseProfile ρ (Γ x) b‖ ^ 2) ∂μ := by
  have hO : Integrable (fun x ↦ w x * opticalAmplitude ρ (profileAmplitude (Γ x)) q) μ := by
    simpa only [opticalAmplitude_def, mul_left_comm (w _)] using hM.const_mul _
  rw [← integral_mul_opticalAmplitude, ← integral_sub hG hO, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hχ.const_mul _) ?_
  filter_upwards [hΓ, hΓ₁] with x hx hx₁
  rw [← mul_sub, norm_mul, mul_left_comm]
  gcongr
  exact norm_profileAmplitude_glauberProfile_sub_le hx hx₁ q

end Amplitude

end EpsilonEridani.QFT.Scattering.Photoproduction
