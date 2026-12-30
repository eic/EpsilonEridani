/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Convolution
public import EpsilonEridani.Particles.Parton.PDF.Positivity

/-!
# Spin-dependent nuclear parton densities

The spin-dependent parton densities of a polarised nucleus are written per nucleon, in the same
momentum fraction `x ∈ (0, A]` relative to `P_A / A` as the unpolarised ones of `NuclearPdf`. The
helicity density `Δf_i^A(x, Q²)` is the difference of the densities of partons with helicity
aligned and anti-aligned with the nuclear spin.

**Polarised positivity.** For a nucleus of spin one half, the forward parton-nucleus helicity
amplitudes at fixed flavour, momentum fraction and scale form the positive semidefinite matrix
`SpinDensity` of `EpsilonEridani.Particles.Parton.PDF.Positivity`, with the nucleon helicity
replaced by the nuclear one. Passing to the per-nucleon convention of `NuclearPdf` multiplies the
matrix at `x_A = x / A` by `A⁻²`, which keeps it positive semidefinite. A
`SpinHalfNuclearSpinDensity` is a family of such matrices whose unpolarised entry `f₁` vanishes
outside `(0, A]`. It induces the unpolarised and the helicity densities of the nucleus as
`NuclearPdf`s (`SpinHalfNuclearSpinDensity.unpolarized`, `SpinHalfNuclearSpinDensity.helicity`).
The helicity density inherits the support `(0, A]` from the unpolarised one, since `|g₁| ≤ f₁`,
and satisfies `|Δf_i^A(x, Q²)| ≤ f_i^A(x, Q²)` for every flavour, momentum fraction and scale
(`SpinHalfNuclearSpinDensity.abs_helicity_perNucleon_le`). As for a free nucleon, this is a
statement about densities that are number densities, as at leading order; beyond leading order it
is a statement in a scheme (see `EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`). `Nucleus`
records no spin, so the restriction to spin one half is carried by `SpinHalfNuclearSpinDensity`.
For a nucleus of spin one or more, such as the deuteron, the helicity amplitudes form a larger
matrix than `SpinDensity`; that case is not treated here.

**The effective-polarisation representation.** A model of the helicity densities of a polarised
nucleus with `Z` protons and `N` neutrons convolves the free proton and neutron helicity densities
`Δf^p`, `Δf^n` with spin-dependent nucleon light-cone distributions `φ_p`, `φ_n` and weights
each by an *effective polarisation* `P_p`, `P_n`:

`Δf_i^A = (Z P_p (φ_p ⊗ Δf_i^p) + N P_n (φ_n ⊗ Δf_i^n)) / A`,

the nucleon average (`nucleonAverage`) of `P_p (φ_p ⊗ Δf^p)` and `P_n (φ_n ⊗ Δf^n)`
(`NuclearPdf.effectivePolarizationConvolve`). The effective polarisation of a nucleon species is
the polarisation of a nucleon of that species in the polarised nucleus, a property of the nuclear
wave function that enters here as a real parameter; for helium-3, Friar et al. find about
`P_n ≈ 0.87` and `P_p ≈ -0.027`. The distributions `φ_p`, `φ_n` have support `(0, A]` and unit
integral, so that the polarisation of each species is carried by `P_p`, `P_n`, but they are not
required to be non-negative (`NucleonLightConeDistribution`): a spin-dependent light-cone
distribution can change sign. That a given nuclear density has this form is the hypothesis
`NuclearPdf.EffectivePolarizationRepresentation`.

Under it, the first moment of the nuclear helicity density is the nucleon average of the free
first moments weighted by the effective polarisations,
`∫_0^A Δf_i^A = (Z P_p ∫_0^1 Δf_i^p + N P_n ∫_0^1 Δf_i^n) / A`
(`NuclearPdf.EffectivePolarizationRepresentation.integral_perNucleon`): the nuclear spin
structure is the nucleons', weighted by the effective polarisations. The light-cone
distributions enter only through their normalisation. Unless `Z ∫_0^1 Δf_i^p` and
`N ∫_0^1 Δf_i^n` both vanish, the free first moments do not determine the nuclear one: as the
effective polarisations `(P_p, P_n)` vary, the nuclear first moment takes every real value
exactly when one of `Z ∫_0^1 Δf_i^p` and `N ∫_0^1 Δf_i^n` is nonzero
(`NuclearPdf.integral_effectivePolarizationConvolve_perNucleon_surjective_iff`). With a common
effective polarisation `P` the nuclear first moment is `P` times the nucleon average of the free
first moments
(`NuclearPdf.EffectivePolarizationRepresentation.integral_perNucleon_eq_mul_nucleonAverage`), so
as `P` varies it takes every real value exactly when that average is nonzero
(`NuclearPdf.integral_effectivePolarizationConvolve_self_perNucleon_surjective_iff`). Whatever
spin sum rules the free nucleons satisfy, the nuclear first moment then needs the effective
polarisations as additional input.

## Main definitions

* `SpinHalfNuclearSpinDensity`: the per-nucleon parton spin-density matrices of a nucleus of spin
  one half.
* `SpinHalfNuclearSpinDensity.unpolarized`, `SpinHalfNuclearSpinDensity.helicity`: the
  unpolarised and the helicity densities they induce.
* `NuclearPdf.effectivePolarizationConvolve`: the effective-polarisation model of the nuclear
  helicity densities.
* `NuclearPdf.EffectivePolarizationRepresentation`: the hypothesis that a nuclear density has
  this form.

## Main statements

* `SpinHalfNuclearSpinDensity.abs_helicity_perNucleon_le`: polarised positivity `|Δf_i^A| ≤ f_i^A`.
* `NuclearPdf.EffectivePolarizationRepresentation.integral_perNucleon`: the first moment under
  the effective-polarisation representation.
* `NuclearPdf.integral_effectivePolarizationConvolve_perNucleon_surjective_iff`: unless
  `Z ∫_0^1 Δf_i^p` and `N ∫_0^1 Δf_i^n` both vanish, the free first moments leave the nuclear
  first moment undetermined.
* `NuclearPdf.integral_effectivePolarizationConvolve_self_perNucleon_surjective_iff`: the same
  with a common effective polarisation, unless the nucleon average of the free first moments
  vanishes.

## References

* J. L. Friar, B. F. Gibson, G. L. Payne, A. M. Bernstein and T. E. Chupp, *Neutron
  polarization in polarized ³He targets*, Phys. Rev. C **42** (1990) 2310.
* C. Ciofi degli Atti, S. Scopetta, E. Pace and G. Salmè, *Nuclear effects in deep inelastic
  scattering of polarized electrons off polarized ³He and the neutron spin structure functions*,
  Phys. Rev. C **48** (1993) R968.
* J. Soffer, *Positivity constraints for spin-dependent parton distributions*,
  Phys. Rev. Lett. **74** (1995) 1292.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Nuclei Set
open QFT.Factorization.Convolution

/-! ### Polarised positivity for a nucleus of spin one half -/

/-- The leading-twist parton spin-density matrices of a nucleus of spin one half, per nucleon:
for each flavour `i`, momentum fraction `x` relative to `P_A / A` and scale `Q²`, the positive
semidefinite matrix of forward parton-nucleus helicity amplitudes (`SpinDensity`, with the nucleon
helicity read as the nuclear helicity) in the per-nucleon convention of `NuclearPdf`. Its
unpolarised entry vanishes outside the per-nucleon support `(0, A]`, and then so does the whole
matrix. `Nucleus` records no spin, so the restriction to spin one half is carried by this
structure: an instance for a nucleus whose spin is not one half, such as the deuteron, is not a
model of its parton densities. -/
@[ext]
structure SpinHalfNuclearSpinDensity (nuc : Nucleus) (Flavor : Type) where
  /-- The per-nucleon parton-nucleus spin-density matrix. -/
  spinDensity : Flavor → ℝ → ℝ → SpinDensity
  /-- The unpolarised density vanishes outside the momentum-fraction interval `(0, A]`. -/
  f1_eq_zero_of_notMem :
    ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → f1 (spinDensity i x Q2) = 0

namespace SpinHalfNuclearSpinDensity

variable {nuc : Nucleus} {Flavor : Type} (ρ : SpinHalfNuclearSpinDensity nuc Flavor)

/-- The unpolarised per-nucleon densities `f_i^A` of the nucleus, the nuclear-helicity averages
`f₁` of its spin-density matrices. -/
def unpolarized : NuclearPdf nuc Flavor where
  perNucleon := pdfOfSpinDensity ρ.spinDensity
  perNucleon_eq_zero_of_notMem := ρ.f1_eq_zero_of_notMem

@[simp]
lemma unpolarized_perNucleon (i : Flavor) (x Q2 : ℝ) :
    ρ.unpolarized.perNucleon i x Q2 = f1 (ρ.spinDensity i x Q2) :=
  (rfl)

/-- The per-nucleon helicity densities `Δf_i^A` of the nucleus, the helicity distributions `g₁`
of its spin-density matrices. They vanish outside `(0, A]` because `|g₁| ≤ f₁`. -/
def helicity : NuclearPdf nuc Flavor where
  perNucleon := helicityPdfOfSpinDensity ρ.spinDensity
  perNucleon_eq_zero_of_notMem i x Q2 hx :=
    g1_eq_zero_of_f1_eq_zero _ (ρ.f1_eq_zero_of_notMem i x Q2 hx)

@[simp]
lemma helicity_perNucleon (i : Flavor) (x Q2 : ℝ) :
    ρ.helicity.perNucleon i x Q2 = g1 (ρ.spinDensity i x Q2) :=
  (rfl)

/-- The unpolarised nuclear densities induced by spin-density matrices are non-negative. -/
theorem unpolarized_perNucleon_nonneg (i : Flavor) (x Q2 : ℝ) :
    0 ≤ ρ.unpolarized.perNucleon i x Q2 :=
  f1_nonneg _

/-- **Polarised positivity**: the per-nucleon helicity density of a nucleus of spin one half is
bounded in absolute value by its unpolarised density, `|Δf_i^A(x, Q²)| ≤ f_i^A(x, Q²)`, for every
flavour, momentum fraction and scale. The spin-one-half hypothesis is the use of
`SpinHalfNuclearSpinDensity`; this bound is not claimed for nuclei of other spin. -/
theorem abs_helicity_perNucleon_le (i : Flavor) (x Q2 : ℝ) :
    |ρ.helicity.perNucleon i x Q2| ≤ ρ.unpolarized.perNucleon i x Q2 :=
  abs_g1_le_f1 _

/-- Polarised positivity for a nucleus of spin one half, in the per-nucleus convention. -/
theorem abs_helicity_perNucleus_le (i : Flavor) (xA Q2 : ℝ) :
    |ρ.helicity.perNucleus i xA Q2| ≤ ρ.unpolarized.perNucleus i xA Q2 := by
  rw [NuclearPdf.perNucleus_apply, NuclearPdf.perNucleus_apply, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (ρ.abs_helicity_perNucleon_le _ _ _) (by positivity)

end SpinHalfNuclearSpinDensity

/-! ### The effective-polarisation representation -/

namespace NuclearPdf

variable {nuc : Nucleus} {Flavor : Type}

/-- The effective-polarisation model of the per-nucleon helicity densities of a nucleus,
`(Z P_p (φ_p ⊗ Δf^p) + N P_n (φ_n ⊗ Δf^n)) / A`: the nucleon average of the free proton and
neutron helicity densities `Δp`, `Δn`, each convolved with a spin-dependent nucleon light-cone
distribution (support `(0, A]` and unit integral, of either sign: `NucleonLightConeDistribution`)
and weighted by the effective polarisation `Pp`, `Pn` of that nucleon species in the polarised
nucleus. -/
def effectivePolarizationConvolve (Pp Pn : ℝ) (φp φn : NucleonLightConeDistribution nuc)
    (Δp Δn : Pdf Flavor) : NuclearPdf nuc Flavor where
  perNucleon :=
    nucleonAverage nuc (Pp • (φp.convolve Δp).perNucleon) (Pn • (φn.convolve Δn).perNucleon)
  perNucleon_eq_zero_of_notMem i x Q2 hx := by
    simp only [nucleonAverage_apply, Pi.smul_apply, smul_eq_mul,
      (φp.convolve Δp).perNucleon_eq_zero_of_notMem i x Q2 hx,
      (φn.convolve Δn).perNucleon_eq_zero_of_notMem i x Q2 hx, mul_zero, add_zero, zero_div]

/-- The effective-polarisation model at each parton, momentum fraction and scale. -/
@[simp]
lemma effectivePolarizationConvolve_perNucleon (Pp Pn : ℝ)
    (φp φn : NucleonLightConeDistribution nuc) (Δp Δn : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    (effectivePolarizationConvolve Pp Pn φp φn Δp Δn).perNucleon i x Q2 =
      (nuc.protonNumber * (Pp * (φp.convolve Δp).perNucleon i x Q2) +
        nuc.neutronNumber * (Pn * (φn.convolve Δn).perNucleon i x Q2)) / nuc.massNumber := by
  simp only [effectivePolarizationConvolve, nucleonAverage_apply, Pi.smul_apply, smul_eq_mul]

/-- The effective-polarisation representation of the helicity densities `Δf` of a polarised
nucleus, with effective polarisations `Pp`, `Pn`, spin-dependent nucleon light-cone distributions
`φp`, `φn` and free proton and neutron helicity densities `Δp`, `Δn`. This is a model assumption
on the nuclear densities. -/
def EffectivePolarizationRepresentation (Δf : NuclearPdf nuc Flavor) (Pp Pn : ℝ)
    (φp φn : NucleonLightConeDistribution nuc) (Δp Δn : Pdf Flavor) : Prop :=
  Δf = effectivePolarizationConvolve Pp Pn φp φn Δp Δn

lemma effectivePolarizationRepresentation_iff (Δf : NuclearPdf nuc Flavor) (Pp Pn : ℝ)
    (φp φn : NucleonLightConeDistribution nuc) (Δp Δn : Pdf Flavor) :
    Δf.EffectivePolarizationRepresentation Pp Pn φp φn Δp Δn ↔
      Δf = effectivePolarizationConvolve Pp Pn φp φn Δp Δn :=
  Iff.rfl

@[simp]
theorem effectivePolarizationRepresentation_effectivePolarizationConvolve (Pp Pn : ℝ)
    (φp φn : NucleonLightConeDistribution nuc) (Δp Δn : Pdf Flavor) :
    (effectivePolarizationConvolve Pp Pn φp φn Δp Δn).EffectivePolarizationRepresentation
      Pp Pn φp φn Δp Δn :=
  (effectivePolarizationRepresentation_iff _ _ _ _ _ _ _).2 rfl

/-- **The first moment under the effective-polarisation representation**: the first moment of
the per-nucleon nuclear helicity density is the nucleon average of the free first moments, each
weighted by its effective polarisation, `(Z P_p ∫_0^1 Δf_i^p + N P_n ∫_0^1 Δf_i^n) / A`. Only
the normalisation of the light-cone distributions enters. -/
theorem EffectivePolarizationRepresentation.integral_perNucleon {Δf : NuclearPdf nuc Flavor}
    {Pp Pn : ℝ} {φp φn : NucleonLightConeDistribution nuc} {Δp Δn : Pdf Flavor}
    (h : Δf.EffectivePolarizationRepresentation Pp Pn φp φn Δp Δn) (i : Flavor) (Q2 : ℝ)
    (hp : MellinDisConvergent (fun z => Δp i z Q2) 1)
    (hn : MellinDisConvergent (fun z => Δn i z Q2) 1) :
    ∫ x in (0 : ℝ)..nuc.massNumber, Δf.perNucleon i x Q2 =
      nucleonAverage nuc (Pp * mellinMoment Δp 0 i Q2) (Pn * mellinMoment Δn 0 i Q2) := by
  obtain rfl := (Δf.effectivePolarizationRepresentation_iff Pp Pn φp φn Δp Δn).1 h
  have ip := ((φp.intervalIntegrable_convolve_perNucleon Δp i Q2 hp).const_mul Pp).const_mul
    (nuc.protonNumber : ℝ)
  have in' := ((φn.intervalIntegrable_convolve_perNucleon Δn i Q2 hn).const_mul Pn).const_mul
    (nuc.neutronNumber : ℝ)
  simp only [effectivePolarizationConvolve_perNucleon]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ip in']
  simp only [intervalIntegral.integral_const_mul, nucleonAverage_eq_div,
    φp.integral_convolve_perNucleon Δp i Q2 hp, φn.integral_convolve_perNucleon Δn i Q2 hn]

/-- With a common effective polarisation `P` for protons and neutrons, the first moment of the
per-nucleon nuclear helicity density is `P` times the nucleon average of the free first moments:
the nuclear spin structure is the nucleons', scaled by the effective polarisation `P`. -/
theorem EffectivePolarizationRepresentation.integral_perNucleon_eq_mul_nucleonAverage
    {Δf : NuclearPdf nuc Flavor} {P : ℝ} {φp φn : NucleonLightConeDistribution nuc}
    {Δp Δn : Pdf Flavor} (h : Δf.EffectivePolarizationRepresentation P P φp φn Δp Δn)
    (i : Flavor) (Q2 : ℝ) (hp : MellinDisConvergent (fun z => Δp i z Q2) 1)
    (hn : MellinDisConvergent (fun z => Δn i z Q2) 1) :
    ∫ x in (0 : ℝ)..nuc.massNumber, Δf.perNucleon i x Q2 =
      P * nucleonAverage nuc (mellinMoment Δp 0 i Q2) (mellinMoment Δn 0 i Q2) := by
  rw [h.integral_perNucleon i Q2 hp hn, nucleonAverage_eq_div, nucleonAverage_eq_div]
  ring

/-- **Unless `Z ∫_0^1 Δf_i^p` and `N ∫_0^1 Δf_i^n` both vanish, the free first moments do not
determine the nuclear one.** For fixed
free proton and neutron helicity densities and light-cone distributions, the first moment of the
effective-polarisation model takes every real value as the effective polarisations `(Pp, Pn)`
vary, exactly when `Z ∫_0^1 Δf_i^p` or `N ∫_0^1 Δf_i^n` is nonzero. -/
theorem integral_effectivePolarizationConvolve_perNucleon_surjective_iff
    (φp φn : NucleonLightConeDistribution nuc) {Δp Δn : Pdf Flavor} (i : Flavor) (Q2 : ℝ)
    (hp : MellinDisConvergent (fun z => Δp i z Q2) 1)
    (hn : MellinDisConvergent (fun z => Δn i z Q2) 1) :
    Function.Surjective (fun P : ℝ × ℝ => ∫ x in (0 : ℝ)..nuc.massNumber,
        (effectivePolarizationConvolve P.1 P.2 φp φn Δp Δn).perNucleon i x Q2) ↔
      (nuc.protonNumber : ℝ) * mellinMoment Δp 0 i Q2 ≠ 0 ∨
        (nuc.neutronNumber : ℝ) * mellinMoment Δn 0 i Q2 ≠ 0 := by
  have hmom (P : ℝ × ℝ) := (effectivePolarizationRepresentation_effectivePolarizationConvolve
    P.1 P.2 φp φn Δp Δn).integral_perNucleon i Q2 hp hn
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  simp only [hmom, nucleonAverage_eq_div]
  constructor
  · intro hs
    by_contra! h0
    obtain ⟨P, hP⟩ := hs 1
    have h1 : (nuc.protonNumber : ℝ) * (P.1 * mellinMoment Δp 0 i Q2) +
        nuc.neutronNumber * (P.2 * mellinMoment Δn 0 i Q2) = 0 := by
      linear_combination P.1 * h0.1 + P.2 * h0.2
    simp only [h1, zero_div] at hP
    exact zero_ne_one hP
  · rintro (h | h) c
    · obtain ⟨hZ, hΓ⟩ := mul_ne_zero_iff.1 h
      refine ⟨(c * nuc.massNumber / (nuc.protonNumber * mellinMoment Δp 0 i Q2), 0), ?_⟩
      simp only [zero_mul, mul_zero, add_zero]
      field_simp
    · obtain ⟨hN, hΓ⟩ := mul_ne_zero_iff.1 h
      refine ⟨(0, c * nuc.massNumber / (nuc.neutronNumber * mellinMoment Δn 0 i Q2)), ?_⟩
      simp only [zero_mul, mul_zero, zero_add]
      field_simp

/-- **With a common effective polarisation**, unless their nucleon average vanishes, the free
first moments do not determine the nuclear one. For fixed free proton and neutron helicity
densities and light-cone distributions, the first moment of the
effective-polarisation model with a common effective polarisation `P` takes every real value as
`P` varies, exactly when the nucleon average of the free first moments is nonzero. -/
theorem integral_effectivePolarizationConvolve_self_perNucleon_surjective_iff
    (φp φn : NucleonLightConeDistribution nuc) {Δp Δn : Pdf Flavor} (i : Flavor) (Q2 : ℝ)
    (hp : MellinDisConvergent (fun z => Δp i z Q2) 1)
    (hn : MellinDisConvergent (fun z => Δn i z Q2) 1) :
    Function.Surjective (fun P => ∫ x in (0 : ℝ)..nuc.massNumber,
        (effectivePolarizationConvolve P P φp φn Δp Δn).perNucleon i x Q2) ↔
      nucleonAverage nuc (mellinMoment Δp 0 i Q2) (mellinMoment Δn 0 i Q2) ≠ 0 := by
  have hmom (P : ℝ) := (effectivePolarizationRepresentation_effectivePolarizationConvolve
    P P φp φn Δp Δn).integral_perNucleon_eq_mul_nucleonAverage i Q2 hp hn
  simp only [hmom]
  constructor
  · intro hs h0
    obtain ⟨P, hP⟩ := hs 1
    simp [h0] at hP
  · intro h0 c
    exact ⟨c / _, div_mul_cancel₀ c h0⟩

end NuclearPdf

end EpsilonEridani.Particles.Parton.PDF
