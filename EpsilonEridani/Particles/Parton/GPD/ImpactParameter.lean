/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Basic
public import EpsilonEridani.Particles.Parton.GTMD.Transverse
public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Analysis.Bochner.Fourier.Nonneg
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Fourier.Continuous

/-!
# The impact-parameter transform of a GPD

At zero skewness a generalized parton distribution `H(x, 0, t)` depends on the momentum transfer
only through `t = -Δ⊥²`, where `Δ⊥` is the transverse momentum transfer
(`GTMD.Kinematics.tMom_eq_neg_norm_deltaT_sq_of_mem_zeroSkewness`). Its two-dimensional
Fourier transform in `Δ⊥` is a function of the transverse position `b⊥` of the struck parton
relative to the transverse centre of momentum of the hadron, at fixed momentum fraction `x`
(Burkardt). Under a positivity hypothesis it is a non-negative density in `b⊥`: this transform is
what is meant by *imaging* a hadron with generalized parton distributions.

This module defines the transform for an arbitrary GPD function `H : Gpd Flavor`, so it applies
equally to the components `M.H` and `M.E` of a `GPD.Model`, and proves its basic properties.

## Convention

The transform is Mathlib's Fourier transform `𝓕` on the transverse plane `GTMD.Transverse`,

```text
impactParameterTransform H i x b = ∫ d²Δ exp(-2πi ⟪Δ, b⟫) H(x, 0, -‖Δ‖²),
```

so the position variable `b` here is the physical impact parameter divided by `2π`, and the
transform is `(2π)²` times the density in the physical impact parameter. In this convention
Fourier inversion carries no prefactor: the transform integrates to `H(x, 0, 0)`, the forward
value (`integral_impactParameterTransform`).

## Main definitions

* `GPD.zeroSkewnessProfile H i x`: the function `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` on the transverse plane.
* `GPD.impactParameterTransform H i x`: its Fourier transform, a real function of `b⊥`.

## Main results

* `fourier_zeroSkewnessProfile_apply`: reality — the complex Fourier transform of the profile is the
  real function `impactParameterTransform H i x`, because the profile is real and even in `Δ⊥`.
* `impactParameterTransform_congr_of_zeroSkewnessProfile_eq`: the transform depends on `H` only
  through its zero-skewness profile.
* `impactParameterTransform_sub`: linearity — the transform of a difference of two GPDs with
  integrable profiles is the difference of their transforms.
* `isRadial_impactParameterTransform`, `impactParameterTransform_comp_linearIsometryEquiv`: the
  transform is radial, so invariant under every linear isometry of the transverse plane, in
  particular under rotations and under `b ↦ -b`.
* `impactParameterTransform_nonneg`: non-negativity — if the profile is continuous and positive
  definite on the additive group of the transverse plane, the transform is non-negative, by the
  analytic half of Bochner's theorem (`TauCeti.fourier_re_nonneg_of_posSemidef`). Positive
  definiteness in `Δ⊥` is carried as an explicit hypothesis on the distribution.
* `continuous_impactParameterTransform`, `tendsto_impactParameterTransform_cocompact`:
  regularity — for an integrable profile the transform is continuous, and it vanishes at infinity
  by the Riemann–Lebesgue lemma.
* `fourierInv_impactParameterTransform_apply`, `integral_impactParameterTransform`: Fourier
  inversion recovers the profile from the transform, and the transform integrates to the forward
  value `H(x, 0, 0)`; `integral_cos_mul_impactParameterTransform` is the real cosine form of the
  inversion and `integral_one_sub_cos_mul_impactParameterTransform` its difference from the
  forward value, `∫ d²b (1 - cos(2π ⟪b, Δ⊥⟫)) q(x, b) = H(x, 0, 0) - H(x, 0, -‖Δ⊥‖²)`;
  `integrable_impactParameterTransform` supplies the integrability of the
  transform under the positive-definiteness hypothesis.
* `impactParameterTransform_eq_of_exp`, `posSemidef_zeroSkewnessProfile_of_exp`: for an
  exponential `t`-profile `H(x, 0, t) = q e^{B t}` the transform is the Gaussian
  `q (π / B) exp(-π² ‖b‖² / B)`, and the profile satisfies the positive-definiteness hypothesis;
  `impactParameterTransform_nonneg_of_exp` and `integral_impactParameterTransform_of_exp` apply
  the general non-negativity and normalisation theorems to it.

## References

* M. Burkardt, *Impact parameter dependent parton distributions and off-forward parton
  distributions for ζ → 0*, Phys. Rev. D **62** (2000) 071503 (arXiv:hep-ph/0005108).
* M. Burkardt, *Impact parameter space interpretation for generalized parton distributions*,
  Int. J. Mod. Phys. A **18** (2003) 173 (arXiv:hep-ph/0207047).
* M. Diehl, *Generalized parton distributions in impact parameter space*, Eur. Phys. J. C **25**
  (2002) 223 (arXiv:hep-ph/0205208).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped FourierTransform Topology ComplexConjugate ComplexOrder Real InnerProductSpace

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GPD

open GTMD (Transverse)

variable {Flavor : Type}

/-! ### The zero-skewness profile -/

/-- The zero-skewness profile of a GPD in the transverse momentum transfer: the complex-valued
function `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` on the transverse plane, for flavour `i` at momentum fraction
`x`. -/
def zeroSkewnessProfile (H : Gpd Flavor) (i : Flavor) (x : ℝ) (Δ : Transverse) : ℂ :=
  (H i x 0 (-‖Δ‖ ^ 2) : ℂ)

@[simp]
lemma zeroSkewnessProfile_apply (H : Gpd Flavor) (i : Flavor) (x : ℝ) (Δ : Transverse) :
    zeroSkewnessProfile H i x Δ = (H i x 0 (-‖Δ‖ ^ 2) : ℂ) :=
  (rfl)

/-- The profile of a difference of GPDs is the difference of their profiles, as functions. -/
lemma zeroSkewnessProfile_sub (H₁ H₂ : Gpd Flavor) (i : Flavor) (x : ℝ) :
    zeroSkewnessProfile (H₁ - H₂) i x = zeroSkewnessProfile H₁ i x - zeroSkewnessProfile H₂ i x :=
  funext fun Δ => by simp

/-- At vanishing transverse momentum transfer the profile is the forward value `H(x, 0, 0)`. -/
lemma zeroSkewnessProfile_zero (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    zeroSkewnessProfile H i x 0 = (H i x 0 0 : ℂ) := by
  simp

/-- The profile is radial: it depends on `Δ⊥` only through `‖Δ⊥‖`, so it is invariant under every
linear isometry of the transverse plane (`Function.isRadial_iff_comp_linearIsometryEquiv`). -/
@[fun_prop]
lemma isRadial_zeroSkewnessProfile (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    (zeroSkewnessProfile H i x).IsRadial :=
  Function.IsRadial.comp_norm fun r => (H i x 0 (-r ^ 2) : ℂ)

/-- The profile is even in the transverse momentum transfer. -/
lemma zeroSkewnessProfile_neg (H : Gpd Flavor) (i : Flavor) (x : ℝ) (Δ : Transverse) :
    zeroSkewnessProfile H i x (-Δ) = zeroSkewnessProfile H i x Δ := by
  simp

/-- The profile is continuous as soon as `t ↦ H(x, 0, t)` is continuous on the spacelike
half-line `t ≤ 0`, the only values of `t` it samples. -/
lemma continuous_zeroSkewnessProfile {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hH : ContinuousOn (H i x 0) (Set.Iic 0)) :
    Continuous (zeroSkewnessProfile H i x) := by
  have hcomp : Continuous fun Δ : Transverse => H i x 0 (-‖Δ‖ ^ 2) :=
    hH.comp_continuous (by fun_prop) fun _ => neg_nonpos.2 (sq_nonneg _)
  exact continuous_ofReal.comp hcomp

/-- The profile is integrable exactly when the real function `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` is. -/
lemma integrable_zeroSkewnessProfile_iff {H : Gpd Flavor} {i : Flavor} {x : ℝ} :
    Integrable (zeroSkewnessProfile H i x) ↔ Integrable fun Δ : Transverse => H i x 0 (-‖Δ‖ ^ 2) :=
  ⟨fun h => by simpa using h.re, fun h => h.ofReal⟩

/-! ### The impact-parameter transform -/

/-- The impact-parameter transform of a GPD at zero skewness: the real part of the Fourier
transform `𝓕` of the profile `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)`, evaluated at the transverse position `b`.

The Fourier transform of the profile is real (`fourier_zeroSkewnessProfile_apply`), so taking
the real part loses nothing. See the module docstring for the `2π` normalisation of `b`. -/
def impactParameterTransform (H : Gpd Flavor) (i : Flavor) (x : ℝ) (b : Transverse) : ℝ :=
  (𝓕 (zeroSkewnessProfile H i x) b).re

lemma impactParameterTransform_def (H : Gpd Flavor) (i : Flavor) (x : ℝ) (b : Transverse) :
    impactParameterTransform H i x b = (𝓕 (zeroSkewnessProfile H i x) b).re :=
  (rfl)

/-- **Reality.** The Fourier transform of the zero-skewness profile is real: it is the coercion
of `impactParameterTransform H i x`. The profile is real and even in `Δ⊥`, hence
conjugate-symmetric. No integrability is needed. -/
@[simp]
theorem fourier_zeroSkewnessProfile_apply (H : Gpd Flavor) (i : Flavor) (x : ℝ) (b : Transverse) :
    𝓕 (zeroSkewnessProfile H i x) b = (impactParameterTransform H i x b : ℂ) :=
  TauCeti.fourier_eq_re_of_map_neg_eq_conj _ (fun Δ => by simp) b

/-- The Fourier transform of the profile is the transform, as a complex-valued function. -/
lemma fourier_zeroSkewnessProfile (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    𝓕 (zeroSkewnessProfile H i x) = fun b => (impactParameterTransform H i x b : ℂ) :=
  funext (fourier_zeroSkewnessProfile_apply H i x)

/-- The transform depends on the distribution only through its zero-skewness profile. -/
lemma impactParameterTransform_congr_of_zeroSkewnessProfile_eq {H H' : Gpd Flavor} {i : Flavor}
    {x : ℝ} (h : zeroSkewnessProfile H i x = zeroSkewnessProfile H' i x) :
    impactParameterTransform H i x = impactParameterTransform H' i x :=
  funext fun b => by simp only [impactParameterTransform_def, h]

/-- **Linearity.** The transform of a difference of two GPDs with integrable zero-skewness
profiles is the difference of their transforms. -/
theorem impactParameterTransform_sub {H₁ H₂ : Gpd Flavor} {i : Flavor} {x : ℝ}
    (h₁ : Integrable (zeroSkewnessProfile H₁ i x)) (h₂ : Integrable (zeroSkewnessProfile H₂ i x))
    (b : Transverse) :
    impactParameterTransform (H₁ - H₂) i x b =
      impactParameterTransform H₁ i x b - impactParameterTransform H₂ i x b := by
  rw [impactParameterTransform_def, zeroSkewnessProfile_sub, h₁.fourier_sub h₂]
  simp

/-- **Transverse isotropy.** The transform is invariant under every linear isometry of the
transverse plane: it depends on `b` only through `‖b‖`. -/
@[simp]
theorem impactParameterTransform_comp_linearIsometryEquiv (H : Gpd Flavor) (i : Flavor) (x : ℝ)
    (R : Transverse ≃ₗᵢ[ℝ] Transverse) :
    impactParameterTransform H i x ∘ R = impactParameterTransform H i x := by
  funext b
  rw [Function.comp_apply, impactParameterTransform_def, impactParameterTransform_def,
    ← Real.fourier_comp_linearIsometry,
    (Function.isRadial_iff_comp_linearIsometryEquiv _).1 (isRadial_zeroSkewnessProfile H i x) R]

/-- The transform is even in the transverse position. -/
@[simp]
lemma impactParameterTransform_neg (H : Gpd Flavor) (i : Flavor) (x : ℝ) (b : Transverse) :
    impactParameterTransform H i x (-b) = impactParameterTransform H i x b :=
  congrFun (impactParameterTransform_comp_linearIsometryEquiv H i x (.neg ℝ)) b

/-- The transform is radial: it depends on the transverse position only through its length, so
two positions of equal length carry the same value (`Function.isRadial_def`). -/
@[fun_prop]
theorem isRadial_impactParameterTransform (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    (impactParameterTransform H i x).IsRadial :=
  (Function.isRadial_iff_comp_linearIsometryEquiv _).2
    (impactParameterTransform_comp_linearIsometryEquiv H i x)

/-- **Non-negativity.** If the zero-skewness profile is continuous and positive definite on the
additive group of the transverse plane, its impact-parameter transform is non-negative, so it is a
density in the transverse position. This is the analytic half of Bochner's theorem; the positive
definiteness of `Δ⊥ ↦ H(x, 0, -‖Δ⊥‖²)` is a hypothesis on the distribution. -/
theorem impactParameterTransform_nonneg {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile H i x (a - b))
    (hcont : Continuous (zeroSkewnessProfile H i x)) (b : Transverse) :
    0 ≤ impactParameterTransform H i x b :=
  TauCeti.fourier_re_nonneg_of_posSemidef _ hpd hcont b

/-- **Regularity.** For an integrable profile the impact-parameter transform is continuous. -/
theorem continuous_impactParameterTransform {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hint : Integrable (zeroSkewnessProfile H i x)) :
    Continuous (impactParameterTransform H i x) :=
  continuous_re.comp hint.continuous_fourier

/-- **Decay.** The impact-parameter transform vanishes at large transverse distance, by the
Riemann–Lebesgue lemma. No hypothesis is needed: the transform of a non-integrable profile is
identically zero by Mathlib's convention for divergent integrals. -/
theorem tendsto_impactParameterTransform_cocompact (H : Gpd Flavor) (i : Flavor) (x : ℝ) :
    Tendsto (impactParameterTransform H i x) (cocompact Transverse) (𝓝 0) := by
  have hF : Tendsto (𝓕 (zeroSkewnessProfile H i x)) (cocompact Transverse) (𝓝 0) := by
    simpa only [← Real.fourier_eq] using
      tendsto_integral_exp_inner_smul_cocompact (zeroSkewnessProfile H i x)
  have h := (continuous_re.tendsto 0).comp hF
  rwa [zero_re] at h

/-- Under the positive-definiteness hypothesis an integrable, continuous profile has an
integrable impact-parameter transform, so Fourier inversion applies. -/
theorem integrable_impactParameterTransform {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hpd : Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile H i x (a - b))
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hcont : Continuous (zeroSkewnessProfile H i x)) :
    Integrable (impactParameterTransform H i x) :=
  (TauCeti.integrable_fourier_of_posSemidef _ hpd hint hcont).re

/-- **Inversion.** For an integrable profile with integrable impact-parameter transform, the
inverse Fourier transform of the transform recovers the profile at every point of continuity:
`∫ d²b exp(2πi ⟪b, Δ⟫) q(b) = H(x, 0, -‖Δ‖²)`. -/
theorem fourierInv_impactParameterTransform_apply {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x)) {Δ : Transverse}
    (hΔ : ContinuousAt (zeroSkewnessProfile H i x) Δ) :
    𝓕⁻ (fun b => (impactParameterTransform H i x b : ℂ)) Δ = (H i x 0 (-‖Δ‖ ^ 2) : ℂ) := by
  have hFint' : Integrable fun b => (impactParameterTransform H i x b : ℂ) := hFint.ofReal
  rw [← fourier_zeroSkewnessProfile] at hFint' ⊢
  exact hint.fourierInv_fourier_eq hFint' hΔ

/-- **Inversion, real form.** Under the hypotheses of `fourierInv_impactParameterTransform_apply`,
the zero-skewness distribution is the cosine transform of the impact-parameter transform:
`∫ d²b cos(2π ⟪b, Δ⟫) q(b) = H(x, 0, -‖Δ‖²)`. -/
theorem integral_cos_mul_impactParameterTransform {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x)) {Δ : Transverse}
    (hΔ : ContinuousAt (zeroSkewnessProfile H i x) Δ) :
    ∫ b, Real.cos (2 * π * ⟪b, Δ⟫_ℝ) * impactParameterTransform H i x b = H i x 0 (-‖Δ‖ ^ 2) := by
  have h := congrArg re (fourierInv_impactParameterTransform_apply hint hFint hΔ)
  rw [Real.fourierInv_eq', ← RCLike.re_to_complex, ← integral_re] at h
  · simpa only [RCLike.re_to_complex, smul_eq_mul, re_mul_ofReal, exp_ofReal_mul_I_re, ofReal_re]
      using h
  · -- The integrand is the integrable transform times a unimodular phase.
    exact hFint.ofReal.bdd_smul 1 (by fun_prop)
      (ae_of_all _ fun b => (norm_exp_ofReal_mul_I _).le)

/-- **Normalisation.** The impact-parameter transform integrates over the transverse plane to the
forward value `H(x, 0, 0)`, under the hypotheses of Fourier inversion at `Δ⊥ = 0`. -/
theorem integral_impactParameterTransform {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x))
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    ∫ b, impactParameterTransform H i x b = H i x 0 0 := by
  -- Fourier inversion at `Δ⊥ = 0`, where the Fourier character is identically `1`.
  simpa [Real.fourierInv_eq, integral_complex_ofReal] using
    fourierInv_impactParameterTransform_apply hint hFint h0

/-- **Inversion relative to the forward value.** If the zero-skewness profile is integrable and
continuous at `0` and at `Δ⊥`, and its impact-parameter transform is integrable, then
`∫ d²b (1 - cos(2π ⟪b, Δ⊥⟫)) q(x, b) = H(x, 0, 0) - H(x, 0, -‖Δ⊥‖²)`. -/
theorem integral_one_sub_cos_mul_impactParameterTransform {H : Gpd Flavor} {i : Flavor} {x : ℝ}
    (hint : Integrable (zeroSkewnessProfile H i x))
    (hFint : Integrable (impactParameterTransform H i x)) {Δ : Transverse}
    (hΔ : ContinuousAt (zeroSkewnessProfile H i x) Δ)
    (h0 : ContinuousAt (zeroSkewnessProfile H i x) 0) :
    ∫ b, (1 - Real.cos (2 * π * ⟪b, Δ⟫_ℝ)) * impactParameterTransform H i x b =
      H i x 0 0 - H i x 0 (-‖Δ‖ ^ 2) := by
  -- The cosine-weighted transform is integrable since `|cos| ≤ 1`.
  have hcos : Integrable fun b => Real.cos (2 * π * ⟪b, Δ⟫_ℝ) * impactParameterTransform H i x b :=
    hFint.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun b => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  simp only [one_sub_mul]
  rw [integral_sub hFint hcos, integral_cos_mul_impactParameterTransform hint hFint hΔ,
    integral_impactParameterTransform hint hFint h0]

/-! ### The exponential `t`-profile -/

/-- For an exponential `t`-profile `H(x, 0, t) = q e^{B t}` on `t ≤ 0`, the zero-skewness profile
is the Gaussian `Δ⊥ ↦ q exp(-B ‖Δ⊥‖²)`. -/
lemma zeroSkewnessProfile_eq_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) :
    zeroSkewnessProfile H i x = (q : ℂ) • fun Δ => Complex.exp (-(B * ‖Δ‖ ^ 2 : ℝ)) := by
  funext Δ
  rw [zeroSkewnessProfile_apply, hH _ (neg_nonpos.2 (sq_nonneg _))]
  simp

/-- An exponential `t`-profile gives a continuous zero-skewness profile. -/
lemma continuous_zeroSkewnessProfile_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) :
    Continuous (zeroSkewnessProfile H i x) := by
  rw [zeroSkewnessProfile_eq_of_exp hH]
  exact (TauCeti.continuous_cexp_neg_mul_sq_norm B).const_smul _

/-- An exponential `t`-profile with slope `B > 0` gives an integrable zero-skewness profile. -/
lemma integrable_zeroSkewnessProfile_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hB : 0 < B) (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) :
    Integrable (zeroSkewnessProfile H i x) := by
  rw [zeroSkewnessProfile_eq_of_exp hH]
  exact (TauCeti.integrable_cexp_neg_mul_sq_norm hB).smul _

/-- For an exponential `t`-profile `H(x, 0, t) = q e^{B t}` with slope `B > 0`, the
impact-parameter transform is the Gaussian `q (π / B) exp(-π² ‖b‖² / B)`. -/
theorem impactParameterTransform_eq_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hB : 0 < B) (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) (b : Transverse) :
    impactParameterTransform H i x b = q * (π / B) * Real.exp (-(π ^ 2 * ‖b‖ ^ 2 / B)) := by
  -- The Fourier transform of the Gaussian `Δ ↦ exp(-B ‖Δ‖²)` on the transverse plane.
  have hF : 𝓕 (fun Δ : Transverse => Complex.exp (-(B * ‖Δ‖ ^ 2 : ℝ))) b =
      ((π / B * Real.exp (-(π ^ 2 * ‖b‖ ^ 2 / B)) : ℝ) : ℂ) := by
    have h := fourier_gaussian_innerProductSpace (V := Transverse) (b := B) (by simpa using hB) b
    norm_num [finrank_euclideanSpace_fin] at h
    push_cast
    rw [h, neg_div]
  rw [impactParameterTransform_def, zeroSkewnessProfile_eq_of_exp hH, Real.fourier_const_smul]
  simp only [Pi.smul_apply, hF, smul_eq_mul, re_ofReal_mul, ofReal_re, mul_assoc]

/-- For an exponential `t`-profile with non-negative forward value `q` and slope `B ≥ 0`, the
zero-skewness profile is positive definite: the hypothesis of `impactParameterTransform_nonneg`
is satisfied. -/
theorem posSemidef_zeroSkewnessProfile_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) :
    Matrix.PosSemidef fun a b : Transverse => zeroSkewnessProfile H i x (a - b) := by
  rw [zeroSkewnessProfile_eq_of_exp hH]
  exact (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := Transverse) hB).smul hq

/-- For an exponential `t`-profile with non-negative forward value `q` and slope `B ≥ 0`, the
impact-parameter transform is non-negative, by `impactParameterTransform_nonneg`. -/
theorem impactParameterTransform_nonneg_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) (b : Transverse) :
    0 ≤ impactParameterTransform H i x b :=
  impactParameterTransform_nonneg (posSemidef_zeroSkewnessProfile_of_exp hq hB hH)
    (continuous_zeroSkewnessProfile_of_exp hH) b

/-- For an exponential `t`-profile with slope `B > 0`, the impact-parameter transform is
integrable. -/
theorem integrable_impactParameterTransform_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hB : 0 < B) (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) :
    Integrable (impactParameterTransform H i x) := by
  -- The norm of the complex Gaussian `exp(-(π²/B) ‖b‖²)` is the real Gaussian.
  have hG := (TauCeti.integrable_cexp_neg_mul_sq_norm (V := Transverse)
    (c := π ^ 2 / B) (by positivity)).norm
  refine (hG.const_mul (q * (π / B))).congr (ae_of_all _ fun b => ?_)
  simp only [impactParameterTransform_eq_of_exp hB hH, Complex.norm_exp, neg_re, ofReal_re,
    div_mul_eq_mul_div]

/-- **Normalisation.** For an exponential `t`-profile `H(x, 0, t) = q e^{B t}` with slope `B > 0`,
the impact-parameter transform integrates to the forward value `q`. -/
theorem integral_impactParameterTransform_of_exp {H : Gpd Flavor} {i : Flavor} {x q B : ℝ}
    (hB : 0 < B) (hH : ∀ t ≤ 0, H i x 0 t = q * Real.exp (B * t)) :
    ∫ b, impactParameterTransform H i x b = q := by
  rw [integral_impactParameterTransform (integrable_zeroSkewnessProfile_of_exp hB hH)
    (integrable_impactParameterTransform_of_exp hB hH)
    (continuous_zeroSkewnessProfile_of_exp hH).continuousAt]
  simp [hH 0 le_rfl]

end GPD
end Parton
end Particles
end EpsilonEridani
