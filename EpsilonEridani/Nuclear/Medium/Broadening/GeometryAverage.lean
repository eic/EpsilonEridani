/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Broadening.Basic
public import EpsilonEridani.Nuclear.Medium.Geometry.PathLength.Distribution
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Path-length averaging destroys the semigroup property

The transverse-momentum broadening observed in a nucleus is not the broadening kernel at one path
length: partons produced at different points and moving in different directions traverse different
path lengths. The measured kernel is the *geometry average* of the kernel at path length `ℓ` against
the path-length distribution `ρ` of the medium (such as
`EpsilonEridani.Nuclear.Medium.Geometry.pathLengthDistribution`), that is, the mixture
`ρ.bind (harmonicOscillatorKernel qhat)` in the harmonic-oscillator approximation.

The geometry-averaged kernel is a probability measure. Its dipole S-matrix is the Laplace transform
`∫ exp (-qhat ℓ ‖r‖² / 4) dρ(ℓ)` of the path-length distribution, its second moment is
`qhat ⟨ℓ⟩`, and its fourth moment is `2 qhat² ⟨ℓ²⟩`. A Gaussian kernel on the transverse plane, and
in particular every member of the harmonic-oscillator semigroup, has fourth moment exactly twice
the square of its second moment. For the geometry-averaged kernel the excess
`⟨p⊥⁴⟩ - 2 ⟨p⊥²⟩²` is `2 qhat²` times the variance `⟨ℓ²⟩ - ⟨ℓ⟩²` of the path length: the
geometry variance is the obstruction to treating the averaged kernel as a harmonic-oscillator
kernel at the mean path length.

The averaged kernels do not form a convolution semigroup in the size of the medium. Dilating the
medium and its production points by `t > 0` dilates its path-length distribution to
`ρ.map (t * ·)`
(`EpsilonEridani.Nuclear.Medium.Geometry.pathLengthDistribution_smul`). For `qhat > 0` and a
path-length distribution on `[0, ∞)`, the family `t ↦ (ρ.map (t * ·)).bind
(harmonicOscillatorKernel qhat)` is a convolution semigroup exactly when `ρ` is a point mass, that
is, when there is no geometry to average over. The reason is the Cauchy–Schwarz inequality: at
transverse size `r`, the dipole S-matrix of the medium of twice the size is the mean of `Z²`, with
`Z = exp (-qhat ℓ ‖r‖² / 4)`, while the semigroup property would make it the square of the mean
of `Z`. The two agree only when `Z`, and hence the path length, does not fluctuate. Composing the
measured broadening of two media as if it were an element of a semigroup is therefore wrong
whenever the path length fluctuates.

## Main results

* `charFun_bind_harmonicOscillatorKernel`: the dipole S-matrix of the geometry-averaged kernel is
  the Laplace transform of the path-length distribution at `qhat ‖r‖² / 4`.
* `integral_norm_sq_bind_harmonicOscillatorKernel`: its second moment is `qhat ⟨ℓ⟩`.
* `integral_norm_pow_four_bind_harmonicOscillatorKernel`: its fourth moment is `2 qhat² ⟨ℓ²⟩`.
* `integral_norm_pow_four_sub_two_mul_sq_integral_norm_sq_bind_harmonicOscillatorKernel`: the
  excess `⟨p⊥⁴⟩ - 2 ⟨p⊥²⟩²` of the fourth moment over its Gaussian value is
  `2 qhat² Var[ℓ]`.
* `isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_iff`: the geometry-averaged kernels
  of the dilated media form a convolution semigroup exactly when the path-length distribution is a
  point mass.
* `not_isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_Icc_uniformMeasure_dirac_one`:
  for the uniform slab at normal incidence, whose geometry variance is `L² / 12`, they do not.

## References

* A. Accardi, F. Arleo, W. K. Brooks, D. D'Enterria, V. Muccifora, *Parton propagation and
  fragmentation in QCD matter*, Riv. Nuovo Cim. 32 (2009) 439, §2.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, chapters 1–2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace EpsilonEridani.Nuclear.Medium

variable {qhat : ℝ} {ρ : Measure ℝ}

/-- The geometry average of the harmonic-oscillator kernel against a probability distribution of
path lengths is a probability measure. -/
instance [IsProbabilityMeasure ρ] (qhat : ℝ) :
    IsProbabilityMeasure (ρ.bind (harmonicOscillatorKernel qhat)) :=
  isProbabilityMeasure_bind (measurable_harmonicOscillatorKernel qhat).aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- The dipole S-matrix of the geometry-averaged harmonic-oscillator kernel: for `qhat ≥ 0` and a
path-length distribution `ρ` on `[0, ∞)`, its characteristic function at transverse size `r` is the
geometry average `∫ exp (-qhat ℓ ‖r‖² / 4) dρ(ℓ)` of the dipole S-matrix at path length `ℓ`. -/
theorem charFun_bind_harmonicOscillatorKernel [IsProbabilityMeasure ρ] (hq : 0 ≤ qhat)
    (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) (r : EuclideanSpace ℝ (Fin 2)) :
    charFun (ρ.bind (harmonicOscillatorKernel qhat)) r =
      ((∫ ℓ, Real.exp (-(qhat * ℓ * ‖r‖ ^ 2 / 4)) ∂ρ : ℝ) : ℂ) := by
  rw [Measure.charFun_bind ρ (measurable_harmonicOscillatorKernel qhat).aemeasurable r,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hρ] with ℓ hℓ
  exact charFun_harmonicOscillatorKernel (mul_nonneg hq hℓ) r

/-- The `n`-th moment of the geometry-averaged harmonic-oscillator kernel, for `n ≠ 0`, is the
geometry average of the `n`-th moment at path length `ℓ`, provided the latter is integrable. -/
private lemma integral_norm_pow_bind_harmonicOscillatorKernel_of_ae_eq {n : ℕ} (hn : n ≠ 0)
    {g : ℝ → ℝ} (hg : ∀ᵐ ℓ ∂ρ, ∫ p, ‖p‖ ^ n ∂harmonicOscillatorKernel qhat ℓ = g ℓ)
    (hgi : Integrable g ρ) :
    ∫ p, ‖p‖ ^ n ∂ρ.bind (harmonicOscillatorKernel qhat) = ∫ ℓ, g ℓ ∂ρ := by
  have hK := (measurable_harmonicOscillatorKernel qhat).aemeasurable (μ := ρ)
  have hcongr : (fun ℓ ↦ ∫ p, ‖‖p‖ ^ n‖ ∂harmonicOscillatorKernel qhat ℓ) =ᵐ[ρ] g := by
    filter_upwards [hg] with ℓ hℓ
    simpa only [norm_pow, norm_norm] using hℓ
  have hint : ∀ ℓ, Integrable (fun p ↦ ‖p‖ ^ n) (harmonicOscillatorKernel qhat ℓ) := fun ℓ ↦
    (IsGaussian.memLp_id (harmonicOscillatorKernel qhat ℓ) n (by simp)).integrable_norm_pow hn
  rw [Measure.integral_bind hK ((Measure.integrable_bind_iff hK (by fun_prop)).2
    ⟨ae_of_all _ hint, hgi.congr hcongr.symm⟩)]
  exact integral_congr_ae hg

/-- The second moment of the geometry-averaged harmonic-oscillator kernel is `qhat ⟨ℓ⟩`, for
`qhat ≥ 0` and a path-length distribution on `[0, ∞)` with a finite mean. -/
theorem integral_norm_sq_bind_harmonicOscillatorKernel (hq : 0 ≤ qhat) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ)
    (hρ₁ : Integrable (fun ℓ ↦ ℓ) ρ) :
    ∫ p, ‖p‖ ^ 2 ∂ρ.bind (harmonicOscillatorKernel qhat) = qhat * ∫ ℓ, ℓ ∂ρ := by
  rw [← integral_const_mul]
  refine integral_norm_pow_bind_harmonicOscillatorKernel_of_ae_eq two_ne_zero ?_
    (hρ₁.const_mul qhat)
  filter_upwards [hρ] with ℓ hℓ
  exact integral_norm_sq_harmonicOscillatorKernel (mul_nonneg hq hℓ)

/-- The fourth moment of the geometry-averaged harmonic-oscillator kernel is `2 qhat² ⟨ℓ²⟩`, for
`qhat ≥ 0` and a path-length distribution on `[0, ∞)` with a finite second moment. -/
theorem integral_norm_pow_four_bind_harmonicOscillatorKernel (hq : 0 ≤ qhat)
    (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) (hρ₂ : Integrable (fun ℓ ↦ ℓ ^ 2) ρ) :
    ∫ p, ‖p‖ ^ 4 ∂ρ.bind (harmonicOscillatorKernel qhat) = 2 * qhat ^ 2 * ∫ ℓ, ℓ ^ 2 ∂ρ := by
  rw [← integral_const_mul]
  refine integral_norm_pow_bind_harmonicOscillatorKernel_of_ae_eq four_ne_zero ?_
    (hρ₂.const_mul _)
  filter_upwards [hρ] with ℓ hℓ
  rw [integral_norm_pow_four_harmonicOscillatorKernel (mul_nonneg hq hℓ)]
  ring

/-- The excess of the fourth moment of the geometry-averaged harmonic-oscillator kernel over its
Gaussian value, `⟨p⊥⁴⟩ - 2 ⟨p⊥²⟩²`, is `2 qhat²` times the variance of the path length, for
`qhat ≥ 0` and a probability distribution of path lengths on `[0, ∞)` with a finite second moment.
For a kernel of the harmonic-oscillator semigroup the excess vanishes
(`integral_norm_pow_four_harmonicOscillatorKernel_eq_two_mul_sq_integral_norm_sq`). -/
theorem integral_norm_pow_four_sub_two_mul_sq_integral_norm_sq_bind_harmonicOscillatorKernel
    [IsProbabilityMeasure ρ] (hq : 0 ≤ qhat) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) (hρ₂ : MemLp id 2 ρ) :
    ∫ p, ‖p‖ ^ 4 ∂ρ.bind (harmonicOscillatorKernel qhat) -
        2 * (∫ p, ‖p‖ ^ 2 ∂ρ.bind (harmonicOscillatorKernel qhat)) ^ 2 =
      2 * qhat ^ 2 * Var[id; ρ] := by
  rw [integral_norm_pow_four_bind_harmonicOscillatorKernel hq hρ hρ₂.integrable_sq,
    integral_norm_sq_bind_harmonicOscillatorKernel hq hρ (hρ₂.integrable one_le_two),
    variance_eq_sub hρ₂]
  simp only [Pi.pow_apply, id_eq]
  ring

/-- The dipole S-matrix of the geometry-averaged harmonic-oscillator kernel of the medium dilated
by `t ≥ 0`, whose path-length distribution is `ρ.map (t * ·)`. -/
private lemma charFun_bind_map_mul_harmonicOscillatorKernel [IsProbabilityMeasure ρ]
    (hq : 0 ≤ qhat) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) {t : ℝ} (ht : 0 ≤ t) (r : EuclideanSpace ℝ (Fin 2)) :
    charFun ((ρ.map (t * ·)).bind (harmonicOscillatorKernel qhat)) r =
      ((∫ ℓ, Real.exp (-(qhat * (t * ℓ) * ‖r‖ ^ 2 / 4)) ∂ρ : ℝ) : ℂ) := by
  have hmul : AEMeasurable (t * ·) ρ := (measurable_const_mul t).aemeasurable
  have hρt : ∀ᵐ ℓ ∂ρ.map (t * ·), 0 ≤ ℓ :=
    (ae_map_iff hmul measurableSet_Ici).2 (hρ.mono fun ℓ hℓ ↦ mul_nonneg ht hℓ)
  rw [charFun_bind_harmonicOscillatorKernel hq hρt, integral_map hmul (by fun_prop)]

/-- **Path-length averaging destroys the semigroup property.** For `qhat > 0` and a probability
distribution `ρ` of path lengths on `[0, ∞)`, the geometry-averaged harmonic-oscillator kernels of
the media dilated by `t`, whose path-length distributions are `ρ.map (t * ·)`, form a convolution
semigroup in `t` if and only if `ρ` is a point mass. -/
theorem isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_iff [IsProbabilityMeasure ρ]
    (hq : 0 < qhat) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) :
    IsPathLengthSemigroup (fun t ↦ (ρ.map (t * ·)).bind (harmonicOscillatorKernel qhat)) ↔
      ∃ ℓ₀, ρ = Measure.dirac ℓ₀ := by
  constructor
  · intro h
    -- Compare the dipole S-matrices at a transverse size `r` with `‖r‖ = 2` of the media of sizes
    -- `2 = 1 + 1` and `1`: with `Z ℓ = exp (-qhat ℓ)`, the semigroup property gives
    -- `∫ Z² dρ = (∫ Z dρ)²`, so `Z` has zero variance.
    obtain ⟨r, hr⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (zero_le_two : (0 : ℝ) ≤ 2)
    have h2 := congrArg (charFun · r) (h.apply_add zero_le_one zero_le_one)
    simp only [one_add_one_eq_two] at h2
    rw [charFun_conv, charFun_bind_map_mul_harmonicOscillatorKernel hq.le hρ zero_le_two,
      charFun_bind_map_mul_harmonicOscillatorKernel hq.le hρ zero_le_one, ← Complex.ofReal_mul,
      Complex.ofReal_inj, hr] at h2
    have hZ2 : ∀ ℓ, Real.exp (-(qhat * (2 * ℓ) * 2 ^ 2 / 4)) = Real.exp (-(qhat * ℓ)) ^ 2 :=
      fun ℓ ↦ by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hZ1 : ∀ ℓ, Real.exp (-(qhat * (1 * ℓ) * 2 ^ 2 / 4)) = Real.exp (-(qhat * ℓ)) :=
      fun ℓ ↦ by congr 1; ring
    simp only [hZ2, hZ1] at h2
    -- `Z` is bounded by one on `[0, ∞)`, so it is square integrable.
    have hZ : MemLp (fun ℓ ↦ Real.exp (-(qhat * ℓ))) 2 ρ := by
      refine MemLp.of_bound (by fun_prop) 1 ?_
      filter_upwards [hρ] with ℓ hℓ
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hq.le hℓ
    have hvar : Var[fun ℓ ↦ Real.exp (-(qhat * ℓ)); ρ] = 0 := by
      rw [variance_eq_sub hZ]
      simp only [Pi.pow_apply]
      rw [h2]
      ring
    -- `Z` is almost surely constant, hence so is the path length.
    have hℓ : id =ᵐ[ρ] fun _ ↦ -Real.log (∫ ℓ, Real.exp (-(qhat * ℓ)) ∂ρ) / qhat := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hZ hvar] with ℓ hℓ
      rw [id_eq, ← hℓ, Real.log_exp]
      field_simp
    exact ⟨_, by simpa only [Measure.map_id] using (hasLaw_dirac_of_ae_eq hℓ).map_eq⟩
  · rintro ⟨ℓ₀, rfl⟩
    -- A point mass gives the harmonic-oscillator semigroup with transport coefficient `qhat ℓ₀`.
    convert isPathLengthSemigroup_harmonicOscillatorKernel (qhat * ℓ₀) using 1
    funext t
    rw [Measure.map_dirac' (measurable_const_mul t),
      Measure.dirac_bind (measurable_harmonicOscillatorKernel qhat), harmonicOscillatorKernel_def,
      harmonicOscillatorKernel_def]
    ring_nf

/-- For the uniform slab `[0, L]` of thickness `L > 0` at normal incidence, with production points
uniform in the slab, and for `qhat > 0`, the geometry-averaged harmonic-oscillator kernels of the
dilated slabs do not form a convolution semigroup: the path-length distribution of the slab is
uniform on `[0, L]`, with geometry variance `L² / 12 ≠ 0`, so it is not a point mass. -/
theorem not_isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_Icc_uniformMeasure_dirac_one
    (hq : 0 < qhat) {L : ℝ} (hL : 0 < L) :
    ¬IsPathLengthSemigroup fun t ↦
      ((Geometry.pathLengthDistribution (Set.Icc 0 L) (uniformMeasure 0 L) (Measure.dirac 1)).map
        (t * ·)).bind (harmonicOscillatorKernel qhat) := by
  have := isProbabilityMeasure_uniformMeasure hL
  rw [Geometry.pathLengthDistribution_Icc_uniformMeasure_dirac_one,
    isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_iff hq
      (ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hx.1.le)]
  rintro ⟨ℓ₀, h⟩
  have hvar := variance_id_uniformMeasure hL.le
  rw [h, variance_dirac] at hvar
  nlinarith

end EpsilonEridani.Nuclear.Medium
