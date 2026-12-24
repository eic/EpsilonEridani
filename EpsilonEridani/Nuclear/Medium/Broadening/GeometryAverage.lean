/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Broadening.Admissibility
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
`qhat ⟨ℓ⟩`, and its fourth moment is `2 qhat² ⟨ℓ²⟩`. A centred isotropic Gaussian kernel on the
transverse plane, and in particular every member of the harmonic-oscillator semigroup, has fourth
moment exactly twice the square of its second moment. For the geometry-averaged kernel the excess
`⟨p⊥⁴⟩ - 2 ⟨p⊥²⟩²` is `2 qhat²` times the variance `⟨ℓ²⟩ - ⟨ℓ⟩²` of the path length: the
geometry variance is the obstruction to treating the averaged kernel as a harmonic-oscillator
kernel at the mean path length.

The averaged kernels do not form a convolution semigroup in the size of the medium. Dilating the
medium and its production points by `t > 0` dilates its path-length distribution to
`ρ.map (t * ·)`
(`EpsilonEridani.Nuclear.Medium.Geometry.pathLengthDistribution_smul`). For `qhat > 0` and a
path-length distribution on `[0, ∞)`, the family `t ↦ (ρ.map (t * ·)).bind
(harmonicOscillatorKernel qhat)` is a convolution semigroup exactly when `ρ` is a point mass, that
is, when there is no geometry to average over. This holds for every broadening kernel `law` whose
dipole S-matrix at path length `ℓ ≥ 0` is `exp (-ℓ σDip)` for a dipole cross section `σDip` that
is positive somewhere. The reason is the Cauchy–Schwarz inequality: at a transverse size `r` with
`σDip r > 0`, the dipole S-matrix of the medium of twice the size is the mean of `Z²`, with
`Z = exp (-ℓ σDip r)`, while the semigroup property would make it the square of the mean of `Z`.
The two agree only when `Z`, and hence the path length, does not fluctuate. Composing the
measured broadening of dilated media as if it were an element of a semigroup is therefore wrong
whenever the path length fluctuates.

These results concern the family of averaged kernels indexed by the size of the medium. They do
not exclude that a single averaged kernel is the value at some path length of an unrelated
convolution semigroup, that is, that it is infinitely divisible.

## Main results

* `charFun_bind_of_forall_charFun_eq`: for a broadening kernel with dipole S-matrix
  `exp (-ℓ σDip)`, the dipole S-matrix of the geometry-averaged kernel is the Laplace transform of
  the path-length distribution at `σDip r`.
* `charFun_bind_harmonicOscillatorKernel`: the dipole S-matrix of the geometry-averaged kernel is
  the Laplace transform of the path-length distribution at `qhat ‖r‖² / 4`.
* `integral_norm_sq_bind_harmonicOscillatorKernel`: its second moment is `qhat ⟨ℓ⟩`.
* `integral_norm_pow_four_bind_harmonicOscillatorKernel`: its fourth moment is `2 qhat² ⟨ℓ²⟩`.
* `integral_norm_pow_four_sub_two_mul_sq_integral_norm_sq_bind_harmonicOscillatorKernel`: the
  excess `⟨p⊥⁴⟩ - 2 ⟨p⊥²⟩²` of the fourth moment over its value for a centred isotropic Gaussian
  is `2 qhat² Var[ℓ]`.
* `isPathLengthSemigroup_bind_map_mul_iff`: for a broadening kernel with dipole S-matrix
  `exp (-ℓ σDip)` and `σDip` positive somewhere, the geometry-averaged kernels of the dilated media
  form a convolution semigroup exactly when the path-length distribution is a point mass.
* `isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_iff`: the same for the
  harmonic-oscillator kernel with `qhat > 0`.
* `not_isPathLengthSemigroup_bind_map_mul_pathLengthDistribution_Icc_uniformMeasure_dirac_one`:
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

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] {law : ℝ → Measure V} {σDip : V → ℝ}

/-- The dipole S-matrix of a geometry-averaged broadening kernel: if the kernel `law ℓ` is a
probability measure with dipole S-matrix `exp (-ℓ σDip)` at every path length `ℓ ≥ 0`, then for a
path-length distribution `ρ` on `[0, ∞)` the characteristic function of the average `ρ.bind law`
at transverse size `r` is the geometry average `∫ exp (-ℓ σDip r) dρ(ℓ)`. -/
theorem charFun_bind_of_forall_charFun_eq [IsProbabilityMeasure ρ] (hmeas : Measurable law)
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t) ∧
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ))
    (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) (r : V) :
    charFun (ρ.bind law) r = ((∫ ℓ, Real.exp (-ℓ * σDip r) ∂ρ : ℝ) : ℂ) := by
  have := isProbabilityMeasure_bind hmeas.aemeasurable (hρ.mono fun ℓ hℓ ↦ (hlaw ℓ hℓ).1)
  rw [Measure.charFun_bind ρ hmeas.aemeasurable r, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hρ] with ℓ hℓ
  rw [(hlaw ℓ hℓ).2]

/-- Dilating a path-length distribution on `[0, ∞)` by `t ≥ 0` keeps it on `[0, ∞)`. -/
private lemma ae_map_mul_nonneg (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ℓ ∂ρ.map (t * ·), 0 ≤ ℓ :=
  (ae_map_iff (measurable_const_mul t).aemeasurable measurableSet_Ici).2
    (hρ.mono fun _ hℓ ↦ mul_nonneg ht hℓ)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] in
/-- The geometry-averaged broadening kernel of the medium dilated by `t ≥ 0` is a probability
measure. -/
private lemma isProbabilityMeasure_bind_map_mul [IsProbabilityMeasure ρ] (hmeas : Measurable law)
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t)) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) {t : ℝ}
    (ht : 0 ≤ t) : IsProbabilityMeasure ((ρ.map (t * ·)).bind law) :=
  isProbabilityMeasure_bind hmeas.aemeasurable ((ae_map_mul_nonneg hρ ht).mono hlaw)

/-- The dipole S-matrix of the geometry-averaged broadening kernel of the medium dilated by
`t ≥ 0`, whose path-length distribution is `ρ.map (t * ·)`. -/
private lemma charFun_bind_map_mul_of_forall_charFun_eq [IsProbabilityMeasure ρ]
    (hmeas : Measurable law)
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t) ∧
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ))
    (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) {t : ℝ} (ht : 0 ≤ t) (r : V) :
    charFun ((ρ.map (t * ·)).bind law) r =
      ((∫ ℓ, Real.exp (-(t * ℓ) * σDip r) ∂ρ : ℝ) : ℂ) := by
  rw [charFun_bind_of_forall_charFun_eq hmeas hlaw (ae_map_mul_nonneg hρ ht),
    integral_map (measurable_const_mul t).aemeasurable (by fun_prop)]

variable [CompleteSpace V] [SecondCountableTopology V]

/-- **Path-length averaging destroys the semigroup property.** Let `law ℓ` be a probability
measure with dipole S-matrix `exp (-ℓ σDip)` at every path length `ℓ ≥ 0`, for a dipole cross
section `σDip` that is positive at some transverse size `r₀`. For a probability distribution `ρ` of
path lengths on `[0, ∞)`, the geometry-averaged kernels of the media dilated by `t`, whose
path-length distributions are `ρ.map (t * ·)`, form a convolution semigroup in `t` if and only if
`ρ` is a point mass. -/
theorem isPathLengthSemigroup_bind_map_mul_iff [IsProbabilityMeasure ρ] (hmeas : Measurable law)
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t) ∧
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ))
    {r₀ : V} (hr₀ : 0 < σDip r₀) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) :
    IsPathLengthSemigroup (fun t ↦ (ρ.map (t * ·)).bind law) ↔ ∃ ℓ₀, ρ = Measure.dirac ℓ₀ := by
  constructor
  · intro h
    -- Compare the dipole S-matrices at `r₀` of the media of sizes `2 = 1 + 1` and `1`: with
    -- `Z ℓ = exp (-ℓ σDip r₀)`, the semigroup property gives `∫ Z² dρ = (∫ Z dρ)²`, so `Z` has
    -- zero variance.
    have := isProbabilityMeasure_bind_map_mul hmeas (fun t ht ↦ (hlaw t ht).1) hρ zero_le_one
    have h2 := congrArg (charFun · r₀) (h.apply_add zero_le_one zero_le_one)
    simp only [one_add_one_eq_two] at h2
    rw [charFun_conv, charFun_bind_map_mul_of_forall_charFun_eq hmeas hlaw hρ zero_le_two,
      charFun_bind_map_mul_of_forall_charFun_eq hmeas hlaw hρ zero_le_one, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at h2
    have hZ2 : ∀ ℓ, Real.exp (-(2 * ℓ) * σDip r₀) = Real.exp (-(ℓ * σDip r₀)) ^ 2 :=
      fun ℓ ↦ by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hZ1 : ∀ ℓ, Real.exp (-(1 * ℓ) * σDip r₀) = Real.exp (-(ℓ * σDip r₀)) :=
      fun ℓ ↦ by congr 1; ring
    simp only [hZ2, hZ1] at h2
    -- `Z` is bounded by one on `[0, ∞)`, so it is square integrable.
    have hZ : MemLp (fun ℓ ↦ Real.exp (-(ℓ * σDip r₀))) 2 ρ := by
      refine MemLp.of_bound (by fun_prop) 1 ?_
      filter_upwards [hρ] with ℓ hℓ
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hℓ hr₀.le
    have hvar : Var[fun ℓ ↦ Real.exp (-(ℓ * σDip r₀)); ρ] = 0 := by
      rw [variance_eq_sub hZ]
      simp only [Pi.pow_apply]
      rw [h2]
      ring
    -- `Z` is almost surely constant, hence so is the path length.
    have hℓ : id =ᵐ[ρ] fun _ ↦ -Real.log (∫ ℓ, Real.exp (-(ℓ * σDip r₀)) ∂ρ) / σDip r₀ := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hZ hvar] with ℓ hℓ
      rw [id_eq, ← hℓ, Real.log_exp]
      field_simp
    exact ⟨_, by simpa only [Measure.map_id] using (hasLaw_dirac_of_ae_eq hℓ).map_eq⟩
  · rintro ⟨ℓ₀, rfl⟩
    -- A point mass gives the semigroup of the dipole cross section `ℓ₀ σDip`.
    have hℓ₀ : 0 ≤ ℓ₀ := (ae_dirac_iff measurableSet_Ici).1 hρ
    refine isPathLengthSemigroup_of_forall_charFun_eq (σDip := fun r ↦ ℓ₀ * σDip r)
      fun t ht ↦ ?_
    rw [Measure.map_dirac' (measurable_const_mul t), Measure.dirac_bind hmeas]
    refine ⟨(hlaw _ (mul_nonneg ht hℓ₀)).1, ?_⟩
    rw [(hlaw _ (mul_nonneg ht hℓ₀)).2]
    simp only [neg_mul, mul_assoc]

/-- For the uniform slab `[0, L]` of thickness `L > 0` at normal incidence, with production points
uniform in the slab, the geometry-averaged kernels of the dilated slabs do not form a convolution
semigroup, for any broadening kernel `law ℓ` with dipole S-matrix `exp (-ℓ σDip)` and `σDip`
positive somewhere: the path-length distribution of the slab is uniform on `[0, L]`, with geometry
variance `L² / 12 ≠ 0`, so it is not a point mass. -/
theorem not_isPathLengthSemigroup_bind_map_mul_pathLengthDistribution_Icc_uniformMeasure_dirac_one
    (hmeas : Measurable law)
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t) ∧
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ))
    {r₀ : V} (hr₀ : 0 < σDip r₀) {L : ℝ} (hL : 0 < L) :
    ¬IsPathLengthSemigroup fun t ↦
      ((Geometry.pathLengthDistribution (Set.Icc 0 L) (uniformMeasure 0 L) (Measure.dirac 1)).map
        (t * ·)).bind law := by
  have := isProbabilityMeasure_uniformMeasure hL
  rw [Geometry.pathLengthDistribution_Icc_uniformMeasure_dirac_one,
    isPathLengthSemigroup_bind_map_mul_iff hmeas hlaw hr₀
      (ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hx.1.le)]
  rintro ⟨ℓ₀, h⟩
  have hvar := variance_id_uniformMeasure hL.le
  rw [h, variance_dirac] at hvar
  nlinarith

end General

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
  rw [charFun_bind_of_forall_charFun_eq (measurable_harmonicOscillatorKernel qhat)
    (forall_charFun_harmonicOscillatorKernel hq) hρ r]
  congr 3 with ℓ
  ring_nf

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
value for a centred isotropic Gaussian, `⟨p⊥⁴⟩ - 2 ⟨p⊥²⟩²`, is `2 qhat²` times the variance of the
path length, for `qhat ≥ 0` and a probability distribution of path lengths on `[0, ∞)` with a finite
second moment. For a kernel of the harmonic-oscillator semigroup the excess vanishes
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

/-- **Path-length averaging destroys the semigroup property** for the harmonic-oscillator kernel.
For `qhat > 0` and a probability distribution `ρ` of path lengths on `[0, ∞)`, the geometry-averaged
harmonic-oscillator kernels of the media dilated by `t`, whose path-length distributions are
`ρ.map (t * ·)`, form a convolution semigroup in `t` if and only if `ρ` is a point mass. -/
theorem isPathLengthSemigroup_bind_map_mul_harmonicOscillatorKernel_iff [IsProbabilityMeasure ρ]
    (hq : 0 < qhat) (hρ : ∀ᵐ ℓ ∂ρ, 0 ≤ ℓ) :
    IsPathLengthSemigroup (fun t ↦ (ρ.map (t * ·)).bind (harmonicOscillatorKernel qhat)) ↔
      ∃ ℓ₀, ρ = Measure.dirac ℓ₀ := by
  obtain ⟨r₀, hr₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  exact isPathLengthSemigroup_bind_map_mul_iff (measurable_harmonicOscillatorKernel qhat)
    (forall_charFun_harmonicOscillatorKernel hq.le) (r₀ := r₀) (by rw [hr₀]; positivity) hρ

end EpsilonEridani.Nuclear.Medium
