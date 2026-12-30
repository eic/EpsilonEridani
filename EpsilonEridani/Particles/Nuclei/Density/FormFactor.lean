/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Basic
public import EpsilonEridani.Particles.Nuclei.Density.Thickness
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import EpsilonEridani.Mathematics.Analysis.Fourier.ProjectionSlice
import EpsilonEridani.Mathematics.Analysis.Fourier.Radial
import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Integral
import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Zeros
import TauCeti.Analysis.Fourier.Continuous

/-!
# The nuclear form factor and its diffractive minima

The *form factor* of a nuclear density profile `ρ_A` is its three-dimensional Fourier transform at
the momentum transfer `q`, divided by the mass number,
`F(q) = A⁻¹ ∫ ρ_A(x) exp(-i q · x) d³x`,
so that `F(0) = 1`. It is the factor by which the finite size of the nucleus suppresses scattering
that leaves the nucleus in its ground state.

The transform is Mathlib's `𝓕`, whose kernel is `exp(-2πi ⟪x, ξ⟫)`. The physical momentum transfer
`q`, conjugate to `x` without the `2π`, is therefore `2π` times the Fourier variable `ξ`; the
definition evaluates `𝓕` at `(2π)⁻¹ q`, and `formFactor_eq_integral` is the resulting integral.

For a spherically symmetric density `ρ_A(x) = f(‖x‖)` the angular integral is elementary and
`F(q) = (4π / A) ∫₀^∞ j_0(‖q‖ r) f(r) r² dr`, with `j_0 = sinc` the spherical Bessel function of
order zero. Two profiles show what a zero of the form factor, a *diffractive minimum* of the
coherent cross section, tests:

* The uniform sphere of radius `R` has `F(q) = 3 (sin x - x cos x) / x³` with `x = ‖q‖ R`. It
  vanishes exactly at the non-zero solutions of `tan x = x`. These zeros are simple, there is one in
  each interval `n π < x < (n + 1) π` with `n ≥ 1`, and the first lies in `π < x < 3 π / 2`. Its
  value `x₁` does not depend on the nucleus, so the position `‖q‖ = x₁ / R` of the first minimum
  determines the radius.
* The Gaussian density of range `R` has `F(q) = exp(-‖q‖² R² / 4)`, which has no zero.

## Main definitions

* `Nucleus.DensityProfile.formFactor`: the form factor of a density profile, as a function of the
  momentum transfer.

## Main statements

* `formFactor_eq_integral`: the form factor in terms of the physical momentum transfer.
* `formFactor_zero`, `norm_formFactor_le_one`, `continuous_formFactor`, `formFactor_neg`: general
  properties.
* `formFactor_eq_integral_sinc`: the radial reduction for a spherically symmetric density.
* `fourier_thickness`: at a momentum transfer transverse to the third axis, the form factor is the
  two-dimensional Fourier transform of the thickness function, divided by the mass number.
* `hardSphere_formFactor`, `hardSphere_formFactor_of_ne_zero`: the closed form for the uniform
  sphere.
* `hardSphere_formFactor_eq_zero_iff`, `lineDeriv_hardSphere_formFactor_ne_zero_of_eq_zero`,
  `norm_mul_mem_Ioo_of_hardSphere_formFactor_eq_zero`,
  `existsUnique_hardSphere_formFactor_eq_zero`: the zeros for the uniform sphere, their simplicity,
  their location and their interlacing with the zeros of `sin (‖q‖ R)`.
* `exists_isLeast_norm_hardSphere_formFactor_eq_zero`: the first diffractive minimum.
* `gaussian_formFactor`, `gaussian_formFactor_ne_zero`: the Gaussian density has no minimum.

## References

* S. R. Klein and J. Nystrand, *Exclusive vector meson production in relativistic heavy ion
  collisions*, Phys. Rev. C **60** (1999) 014903.
* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.9.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Nuclei

open MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace Nucleus.DensityProfile

variable {nuc : Nucleus} (ρ : DensityProfile nuc)

/-- The nuclear form factor `F(q) = A⁻¹ ∫ ρ_A(x) exp(-i q · x) d³x` at the momentum transfer `q`:
the Fourier transform of the density, normalised to one at `q = 0`. The factor `(2π)⁻¹` converts `q`
to the variable of Mathlib's `𝓕`; see `formFactor_eq_integral`. -/
def formFactor (q : Space) : ℂ :=
  (nuc.massNumber : ℂ)⁻¹ * 𝓕 (fun x => (ρ.density x : ℂ)) ((2 * π)⁻¹ • q)

lemma formFactor_def (q : Space) :
    ρ.formFactor q = (nuc.massNumber : ℂ)⁻¹ * 𝓕 (fun x => (ρ.density x : ℂ)) ((2 * π)⁻¹ • q) :=
  (rfl)

/-- The form factor in terms of the physical momentum transfer,
`F(q) = A⁻¹ ∫ exp(-i x · q) ρ_A(x) d³x`. -/
theorem formFactor_eq_integral (q : Space) :
    ρ.formFactor q =
      (nuc.massNumber : ℂ)⁻¹ * ∫ x, Complex.exp (-(⟪x, q⟫_ℝ * Complex.I)) * ρ.density x := by
  simp only [formFactor_def, Real.fourier_inv_two_pi_smul, smul_eq_mul]

/-- The form factor is one at zero momentum transfer. -/
@[simp]
theorem formFactor_zero : ρ.formFactor 0 = 1 := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  simp [formFactor_eq_integral, integral_complex_ofReal, hA]

/-- The form factor is at most one in absolute value: a nucleus of finite size scatters coherently
no more strongly than a point. -/
theorem norm_formFactor_le_one (q : Space) : ‖ρ.formFactor q‖ ≤ 1 := by
  have h := Real.norm_fourier_le_integral_norm (fun x => (ρ.density x : ℂ)) ((2 * π)⁻¹ • q)
  simp only [Complex.norm_real, Real.norm_of_nonneg (ρ.density_nonneg _), integral_density] at h
  rw [formFactor_def, norm_mul, norm_inv, Complex.norm_natCast]
  exact inv_mul_le_one_of_le₀ h (Nat.cast_nonneg _)

/-- The form factor is continuous in the momentum transfer. -/
@[fun_prop]
theorem continuous_formFactor : Continuous ρ.formFactor := by
  have hint : Integrable fun x => (ρ.density x : ℂ) := ρ.integrable.ofReal
  have h := hint.continuous_fourier
  rw [funext ρ.formFactor_def]
  fun_prop

/-- Reversing the momentum transfer conjugates the form factor, because the density is real. -/
@[simp]
theorem formFactor_neg (q : Space) : ρ.formFactor (-q) = conj (ρ.formFactor q) := by
  simp [formFactor_eq_integral, ← integral_conj, ← Complex.exp_conj]

variable {ρ} in
/-- **The radial reduction of the form factor**: for a spherically symmetric density
`ρ_A(x) = f(‖x‖)`, `F(q) = (4π / A) ∫₀^∞ j_0(‖q‖ r) f(r) r² dr`, with `j_0 = sinc`. In particular
the form factor is real and depends on `q` only through `‖q‖`. -/
theorem formFactor_eq_integral_sinc {f : ℝ → ℝ} (hf : ∀ x, ρ.density x = f ‖x‖) (q : Space) :
    ρ.formFactor q =
      ((4 * π / nuc.massNumber * ∫ r in Ioi (0 : ℝ), sinc (‖q‖ * r) * (f r * r ^ 2) : ℝ) : ℂ) := by
  have hint : IntegrableOn (fun r : ℝ => (f r : ℂ) * r ^ 2) (Ioi 0) := by
    have h : Integrable fun x => (ρ.density x : ℂ) := ρ.integrable.ofReal
    simp only [hf] at h
    rw [integrable_fun_norm_addHaar volume (f := fun r => (f r : ℂ))] at h
    simpa [Space.finrank_eq_dim, mul_comm] using h
  have hq (r : ℝ) : 2 * π * ‖(2 * π)⁻¹ • q‖ * r = ‖q‖ * r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg two_pi_pos.le]
    field_simp
  simp only [formFactor_def, hf]
  rw [fourier_radial_of_finrank_eq_three (φ := fun r => (f r : ℂ)) (Space.finrank_eq_dim) hint]
  simp only [hq]
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast
  ring

/-- **The transverse form factor is the transform of the thickness function.** At a momentum
transfer `q` in the plane transverse to the third axis, `∫ T_A(b) exp(-i b · q) d²b = A F(q)`. The
factor `(2π)⁻¹` converts `q` to the variable of Mathlib's `𝓕`, as in `formFactor`. -/
theorem fourier_thickness (q : Space 2) :
    𝓕 (fun b ↦ (ρ.thickness b : ℂ)) ((2 * π)⁻¹ • q) =
      nuc.massNumber * ρ.formFactor ((Space.slice 2).symm (0, q)) := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  have h := Space.fourier_integral_slice_symm (f := fun x ↦ (ρ.density x : ℂ)) ρ.integrable.ofReal 2
    ((2 * π)⁻¹ • q)
  simp only [integral_complex_ofReal, ← thickness_def] at h
  rw [h, formFactor_def, mul_inv_cancel_left₀ hA, ← map_smul]
  simp

/-! ### The uniform sphere -/

variable (nuc) in
/-- **The form factor of the uniform sphere** of radius `R` is `3 j_1(x) / x` at `x = ‖q‖ R`,
written with `sphericalBesselJDivPow 1`, which includes the value `1` at `q = 0`. -/
theorem hardSphere_formFactor {R : ℝ} (hR : 0 < R) (q : Space) :
    (hardSphere nuc R hR).formFactor q = (3 * sphericalBesselJDivPow 1 (‖q‖ * R) : ℝ) := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hint : ∫ r in Ioi (0 : ℝ),
      sinc (‖q‖ * r) * (hardSphereDensity nuc.massNumber R r * r ^ 2) =
        3 * nuc.massNumber / (4 * π * R ^ 3) * (R ^ 3 * sphericalBesselJDivPow 1 (‖q‖ * R)) := by
    have h := integral_pow_mul_sphericalBesselJDivPow 0 ‖q‖ R
    simp only [mul_zero, zero_add, sphericalBesselJDivPow_zero] at h
    rw [← h, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR.le]
    -- The density vanishes beyond `R` and is constant below.
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) R ⊆ Ioi 0)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [hardSphereDensity_of_le hr.2]
      ring
    · rintro r ⟨hr, hrR⟩
      have : R < r := not_le.1 fun h => hrR ⟨hr, h⟩
      simp [this]
  rw [formFactor_eq_integral_sinc (hardSphere_density_apply nuc R hR), hint]
  congr 1
  field_simp

variable (nuc) in
/-- The elementary form of the uniform-sphere form factor away from zero momentum transfer,
`F(q) = 3 (sin x - x cos x) / x³` with `x = ‖q‖ R`. -/
theorem hardSphere_formFactor_of_ne_zero {R : ℝ} (hR : 0 < R) {q : Space} (hq : q ≠ 0) :
    (hardSphere nuc R hR).formFactor q =
      (3 * (sin (‖q‖ * R) - ‖q‖ * R * cos (‖q‖ * R)) / (‖q‖ * R) ^ 3 : ℝ) := by
  rw [hardSphere_formFactor, sphericalBesselJDivPow_one_of_ne_zero (by positivity), mul_div_assoc]

/-- The form factor of the uniform sphere vanishes exactly where `sphericalBesselJDivPow 1` does. -/
private lemma hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow {R : ℝ} (hR : 0 < R)
    {q : Space} : (hardSphere nuc R hR).formFactor q = 0 ↔
      sphericalBesselJDivPow 1 (‖q‖ * R) = 0 := by
  rw [hardSphere_formFactor, Complex.ofReal_eq_zero]
  simp

/-- **The diffractive minima of the uniform sphere**: its form factor vanishes exactly at the
non-zero solutions of `tan (‖q‖ R) = ‖q‖ R`. -/
theorem hardSphere_formFactor_eq_zero_iff {R : ℝ} (hR : 0 < R) {q : Space} :
    (hardSphere nuc R hR).formFactor q = 0 ↔ q ≠ 0 ∧ tan (‖q‖ * R) = ‖q‖ * R := by
  rw [hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow,
    sphericalBesselJDivPow_one_eq_zero_iff]
  simp [hR.ne']

/-- **The diffractive minima of the uniform sphere are simple zeros**: at a zero `q` of the form
factor, its derivative in the radial direction `q` is non-zero. -/
theorem lineDeriv_hardSphere_formFactor_ne_zero_of_eq_zero {R : ℝ} (hR : 0 < R) {q : Space}
    (h : (hardSphere nuc R hR).formFactor q = 0) :
    lineDeriv ℝ (hardSphere nuc R hR).formFactor q q ≠ 0 := by
  have hq := ((hardSphere_formFactor_eq_zero_iff hR).1 h).1
  rw [hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow] at h
  set x := ‖q‖ * R with hx
  have hx0 : x ≠ 0 := by positivity
  -- Along the ray, `F((1 + t) q) = 3 G((1 + t) x)` with the even function `G`.
  have hray (t : ℝ) : (hardSphere nuc R hR).formFactor (q + t • q) =
      ((3 * sphericalBesselJDivPow 1 ((1 + t) * x) : ℝ) : ℂ) := by
    have hnorm : ‖q + t • q‖ * R = |(1 + t) * x| := by
      have hsmul : q + t • q = (1 + t) • q := by rw [add_smul, one_smul]
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x), hx,
        mul_assoc]
    rw [hardSphere_formFactor, hnorm, sphericalBesselJDivPow_abs]
  have hd : HasDerivAt (fun t : ℝ => 3 * sphericalBesselJDivPow 1 ((1 + t) * x))
      (3 * (deriv (sphericalBesselJDivPow 1) x * x)) 0 := by
    have hin : HasDerivAt (fun t : ℝ => (1 + t) * x) x 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const x
    refine HasDerivAt.const_mul 3 (HasDerivAt.comp 0 ?_ hin)
    simpa using (differentiable_sphericalBesselJDivPow 1 x).hasDerivAt
  rw [lineDeriv, funext hray, hd.ofReal_comp.deriv, Complex.ofReal_ne_zero]
  exact mul_ne_zero three_ne_zero
    (mul_ne_zero (deriv_sphericalBesselJDivPow_ne_zero_of_eq_zero h) hx0)

/-- **Location of the diffractive minima of the uniform sphere**: a zero `q` of the form factor with
`n π ≤ ‖q‖ R ≤ (n + 1) π` satisfies `n π < ‖q‖ R < n π + π / 2`. In particular no zero of the form
factor has `‖q‖ R = n π`. -/
theorem norm_mul_mem_Ioo_of_hardSphere_formFactor_eq_zero {R : ℝ} (hR : 0 < R) {n : ℕ} {q : Space}
    (hq : ‖q‖ * R ∈ Icc (n * π) ((n + 1) * π)) (h : (hardSphere nuc R hR).formFactor q = 0) :
    ‖q‖ * R ∈ Ioo (n * π) (n * π + π / 2) :=
  mem_Ioo_of_sphericalBesselJDivPow_one_eq_zero hq
    ((hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow hR).1 h)

variable (nuc) in
/-- **The diffractive minima of the uniform sphere interlace the zeros of `sin (‖q‖ R)`**: for each
`n ≥ 1` the form factor vanishes on exactly one sphere `‖q‖ = k` with `n π ≤ k R ≤ (n + 1) π`. -/
theorem existsUnique_hardSphere_formFactor_eq_zero {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) :
    ∃! k, k * R ∈ Icc (n * π) ((n + 1) * π) ∧
      ∀ q, ‖q‖ = k → (hardSphere nuc R hR).formFactor q = 0 := by
  obtain ⟨x, ⟨hx, hx0⟩, huniq⟩ := existsUnique_sphericalBesselJDivPow_one_eq_zero hn
  refine ⟨x / R, ⟨by rwa [div_mul_cancel₀ _ hR.ne'], fun q hq => ?_⟩, ?_⟩
  · rwa [hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow, hq, div_mul_cancel₀ _ hR.ne']
  · rintro k ⟨hk, hk0⟩
    have hk' : 0 ≤ k := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ n * π).trans hk.1) hR
    obtain ⟨q, rfl⟩ := exists_norm_eq Space hk'
    rw [eq_div_iff hR.ne']
    exact huniq _ ⟨hk, (hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow hR).1 (hk0 q rfl)⟩

/-- **The first diffractive minimum of the uniform sphere** is at `‖q‖ = x₁ / R`, where `x₁` is a
solution of `tan x₁ = x₁` in `(π, 3 π / 2)` that is the same for every nucleus and every radius. In
particular it lies strictly between `π / R` and `3 π / (2 R)`, and its position determines `R`. -/
theorem exists_isLeast_norm_hardSphere_formFactor_eq_zero :
    ∃ x₁ ∈ Ioo π (3 * π / 2), tan x₁ = x₁ ∧ ∀ (nuc : Nucleus) (R : ℝ) (hR : 0 < R),
      IsLeast (norm '' {q | (hardSphere nuc R hR).formFactor q = 0}) (x₁ / R) := by
  obtain ⟨x₁, hx₁, ⟨hpos, h₁⟩, hleast⟩ := exists_isLeast_sphericalBesselJDivPow_one_eq_zero
  refine ⟨x₁, hx₁, (sphericalBesselJDivPow_one_eq_zero_iff.1 h₁).2, fun nuc R hR => ⟨?_, ?_⟩⟩
  · obtain ⟨q, hq⟩ := exists_norm_eq Space (div_pos hpos hR).le
    refine ⟨q, ?_, hq⟩
    rwa [mem_ofPred_eq, hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow, hq,
      div_mul_cancel₀ _ hR.ne']
  · rintro _ ⟨q, hq, rfl⟩
    have hq0 := ((hardSphere_formFactor_eq_zero_iff hR).1 hq).1
    rw [div_le_iff₀ hR]
    exact hleast ⟨by positivity, (hardSphere_formFactor_eq_zero_iff_sphericalBesselJDivPow hR).1 hq⟩

/-! ### The Gaussian density -/

variable (nuc) in
/-- **The form factor of the Gaussian density** of range `R` is the Gaussian
`F(q) = exp(-‖q‖² R² / 4)`. -/
theorem gaussian_formFactor {R : ℝ} (hR : R ≠ 0) (q : Space) :
    (gaussian nuc R hR).formFactor q = (exp (-(‖q‖ ^ 2 * R ^ 2 / 4)) : ℝ) := by
  have hA : (nuc.massNumber : ℂ) ≠ 0 := by exact_mod_cast nuc.cast_massNumber_pos.ne'
  have hfun : (fun x => ((gaussian nuc R hR).density x : ℂ)) =
      (nuc.massNumber : ℂ) • fun x : Space => (TauCeti.heatKernel (R ^ 2 / 4) x : ℂ) := by
    ext x
    simp [gaussian_density_apply, Gaussian.isotropicDensity_def]
  rw [formFactor_def, hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ hA, TauCeti.fourier_heatKernel (by positivity), norm_smul, norm_inv,
    Real.norm_of_nonneg two_pi_pos.le]
  congr 2
  field_simp
  ring

/-- **A Gaussian density has no diffractive minimum**: its form factor vanishes nowhere. -/
theorem gaussian_formFactor_ne_zero {R : ℝ} (hR : R ≠ 0) (q : Space) :
    (gaussian nuc R hR).formFactor q ≠ 0 := by
  rw [gaussian_formFactor, Complex.ofReal_ne_zero]
  exact (exp_pos _).ne'

end Nucleus.DensityProfile

end Nuclei
end Particles
end EpsilonEridani
