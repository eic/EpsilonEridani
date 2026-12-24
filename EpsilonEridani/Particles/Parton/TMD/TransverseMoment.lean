/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Transverse
public import EpsilonEridani.Particles.Parton.TMD.Reduction
public import EpsilonEridani.Mathematics.Gaussian
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Transverse moments of a transverse-momentum-dependent distribution

The `n`-th transverse moment of a profile `F` on the transverse plane is

  `F⁽ⁿ⁾ = ∫ d²k_T (k_T² / (2 M²))ⁿ F(k_T)`,

with the target mass `M` supplying every power of dimension (`transverseMoment`). Its truncation to
the disc `|k_T| < Λ` is `truncatedTransverseMoment`. The weight is fixed in the definition
(`transverseMomentWeight`), so that no statement can silently use one of the other weights in
the literature, which differ by factors of `2` and by the use of `|k_T|` in place of `M`.

The zeroth moment of a distribution is formally its collinear counterpart, but it is not an
integral that converges. In perturbative QCD the unpolarised, helicity and transversity
distributions fall like `1 / k_T²` at large transverse momentum. For any profile whose large-`k_T`
behaviour is `c / k_T²` up to an integrable remainder (`inverseSquareTail`), the truncated zeroth
moment grows like `2π c log Λ`:

  `∫_{|k_T| < Λ} d²k_T F(k_T) = 2π c log Λ + C + o(1)`

(`tendsto_truncatedTransverseMoment_zero_sub_log`). For `c ≠ 0` the profile is therefore not
integrable (`not_integrable_of_integrable_sub_mul_inverseSquareTail`), and for `c > 0` the
truncated integral diverges to `+∞` (`tendsto_truncatedTransverseMoment_zero_atTop`). For an
azimuthally symmetric `Tmd` family the truncated zeroth moment is the collinear proxy
`collinearFromTmd` (`truncatedTransverseMoment_zero_eq_collinearFromTmd`), so that proxy diverges
as its cutoff is removed (`tendsto_collinearFromTmd_atTop`). The reduction of a distribution to a
collinear density is therefore a matching statement at a scale, not the limit of an integral.

Moments exist under power decay: if `|F(k_T)| ≤ C (1 + |k_T|)^(-r)` with `r > 2n + 2`, the
integrand of the `n`-th moment is integrable
(`integrable_transverseMomentWeight_mul_of_abs_le`).

The Gaussian ansatz `F(k_T) = exp(-k_T² / ⟨k_T²⟩) / (π ⟨k_T²⟩)`, which is
`Gaussian.gaussianProfile w` with `⟨k_T²⟩ = 2 w²`, has every moment
(`integrable_transverseMomentWeight_mul_gaussianProfile`), with
`F⁽ⁿ⁾ = n! (⟨k_T²⟩ / (2 M²))ⁿ` (`transverseMoment_gaussianProfile`); in particular its zeroth
moment is `1`. This does not contradict the divergence, because the Gaussian has no `1 / k_T²`
tail (`not_integrable_gaussianProfile_sub_mul_inverseSquareTail`): the divergence concerns the
true large-`k_T` behaviour, which the ansatz does not model.

## References

* A. Bacchetta, M. Diehl, K. Goeke, A. Metz, P. J. Mulders and M. Schlegel, *Semi-inclusive deep
  inelastic scattering at small transverse momentum*, JHEP 02 (2007) 093 (the weight
  `k_T² / (2 M²)` of the transverse moments).
* A. Bacchetta, D. Boer, M. Diehl and P. J. Mulders, *Matches and mismatches in the descriptions
  of semi-inclusive processes at low and high transverse momentum*, JHEP 08 (2008) 023 (the
  `1 / k_T²` large-transverse-momentum behaviour and the divergence of the `k_T`-integrated
  distributions).
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge (2011), ch. 13.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.TMD

open MeasureTheory Metric Set Filter Real Topology

/-! ### The weight and the moments -/

/-- The weight `(k_T² / (2 M²))ⁿ` of the `n`-th transverse moment, with the target mass `M`
supplying every power of dimension. -/
def transverseMomentWeight (M : ℝ) (n : ℕ) (kT : GTMD.Transverse) : ℝ :=
  (‖kT‖ ^ 2 / (2 * M ^ 2)) ^ n

/-- The `n`-th transverse moment `F⁽ⁿ⁾ = ∫ d²k_T (k_T² / (2 M²))ⁿ F(k_T)` of a profile `F` on the
transverse plane, for instance one distribution at fixed momentum fraction, gauge-link path and
scales. As a Bochner integral it is `0` when the integrand is not integrable. -/
def transverseMoment (M : ℝ) (n : ℕ) (F : GTMD.Transverse → ℝ) : ℝ :=
  ∫ kT, transverseMomentWeight M n kT * F kT

/-- The `n`-th transverse moment truncated to the disc `|k_T| < Λ`. -/
def truncatedTransverseMoment (M : ℝ) (n : ℕ) (Λ : ℝ) (F : GTMD.Transverse → ℝ) : ℝ :=
  ∫ kT in ball 0 Λ, transverseMomentWeight M n kT * F kT

theorem transverseMomentWeight_def (M : ℝ) (n : ℕ) (kT : GTMD.Transverse) :
    transverseMomentWeight M n kT = (‖kT‖ ^ 2 / (2 * M ^ 2)) ^ n :=
  (rfl)

theorem transverseMoment_def (M : ℝ) (n : ℕ) (F : GTMD.Transverse → ℝ) :
    transverseMoment M n F = ∫ kT, transverseMomentWeight M n kT * F kT :=
  (rfl)

theorem truncatedTransverseMoment_def (M : ℝ) (n : ℕ) (Λ : ℝ) (F : GTMD.Transverse → ℝ) :
    truncatedTransverseMoment M n Λ F = ∫ kT in ball 0 Λ, transverseMomentWeight M n kT * F kT :=
  (rfl)

@[simp]
theorem transverseMomentWeight_zero (M : ℝ) (kT : GTMD.Transverse) :
    transverseMomentWeight M 0 kT = 1 :=
  pow_zero _

theorem transverseMomentWeight_nonneg (M : ℝ) (n : ℕ) (kT : GTMD.Transverse) :
    0 ≤ transverseMomentWeight M n kT := by
  unfold transverseMomentWeight
  positivity

theorem continuous_transverseMomentWeight (M : ℝ) (n : ℕ) :
    Continuous (transverseMomentWeight M n) := by
  unfold transverseMomentWeight
  fun_prop

/-- The zeroth transverse moment is the plain integral over the transverse plane. -/
@[simp]
theorem transverseMoment_zero (M : ℝ) (F : GTMD.Transverse → ℝ) :
    transverseMoment M 0 F = ∫ kT, F kT := by
  simp [transverseMoment]

/-- The truncated zeroth transverse moment is the plain integral over the disc. -/
@[simp]
theorem truncatedTransverseMoment_zero (M Λ : ℝ) (F : GTMD.Transverse → ℝ) :
    truncatedTransverseMoment M 0 Λ F = ∫ kT in ball 0 Λ, F kT := by
  simp [truncatedTransverseMoment]

/-- When the integrand of the `n`-th moment is integrable, the truncated moments converge to it as
the cutoff is removed. -/
theorem tendsto_truncatedTransverseMoment {M : ℝ} {n : ℕ} {F : GTMD.Transverse → ℝ}
    (hF : Integrable fun kT => transverseMomentWeight M n kT * F kT) :
    Tendsto (fun Λ => truncatedTransverseMoment M n Λ F) atTop
      (𝓝 (transverseMoment M n F)) := by
  have hU : (⋃ Λ : ℝ, ball (0 : GTMD.Transverse) Λ) = univ :=
    eq_univ_of_forall fun kT => mem_iUnion.2 ⟨‖kT‖ + 1, by simp⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume)
    (fun Λ => measurableSet_ball) (fun _ _ h => ball_subset_ball h)
    (by rw [hU]; exact hF.integrableOn)
  rwa [hU, setIntegral_univ] at h

/-! ### Azimuthally symmetric profiles -/

/-- **Polar coordinates for a transverse moment.** The `n`-th moment of an azimuthally symmetric
profile `g |k_T|` is `2π ∫₀^∞ dr r (r² / (2 M²))ⁿ g(r)`. -/
theorem transverseMoment_fun_norm (M : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    transverseMoment M n (fun kT => g ‖kT‖) =
      2 * π * ∫ r in Ioi 0, r * ((r ^ 2 / (2 * M ^ 2)) ^ n * g r) := by
  have h := EuclideanSpace.setIntegral_preimage_norm_fun_norm_fin_two
    (fun r => (r ^ 2 / (2 * M ^ 2)) ^ n * g r) MeasurableSet.univ
  simpa [transverseMoment, transverseMomentWeight] using h

/-- **Polar coordinates for a truncated transverse moment.** The truncated `n`-th moment of an
azimuthally symmetric profile `g |k_T|` is `2π ∫₀^Λ dr r (r² / (2 M²))ⁿ g(r)`. -/
theorem truncatedTransverseMoment_fun_norm (M : ℝ) (n : ℕ) (Λ : ℝ) (g : ℝ → ℝ) :
    truncatedTransverseMoment M n Λ (fun kT => g ‖kT‖) =
      2 * π * ∫ r in Ioo 0 Λ, r * ((r ^ 2 / (2 * M ^ 2)) ^ n * g r) := by
  have h := EuclideanSpace.setIntegral_preimage_norm_fun_norm_fin_two
    (fun r => (r ^ 2 / (2 * M ^ 2)) ^ n * g r) (measurableSet_Iio (a := Λ))
  have hball : ((‖·‖) ⁻¹' Iio Λ : Set GTMD.Transverse) = ball 0 Λ := by
    ext kT
    simp
  rw [hball, Ioi_inter_Iio] at h
  simpa [truncatedTransverseMoment, transverseMomentWeight] using h

/-- For an azimuthally symmetric `Tmd` family, the truncated zeroth transverse moment of the
profile `f_i(x, |k_T|, Q², ζ)` is the collinear proxy `collinearFromTmd` at the same cutoff. -/
theorem truncatedTransverseMoment_zero_eq_collinearFromTmd {Flavor : Type} (f : Tmd Flavor)
    (M : ℝ) (i : Flavor) (x Q2 ζ Λ : ℝ) :
    truncatedTransverseMoment M 0 Λ (fun kT => f i x ‖kT‖ Q2 ζ) =
      collinearFromTmd f Λ ζ i x Q2 := by
  rw [truncatedTransverseMoment_fun_norm M 0 Λ (fun r => f i x r Q2 ζ), collinearFromTmd,
    integrateTransverse,
    integral_Icc_eq_integral_Ioo, ← integral_const_mul]
  simp only [pow_zero, one_mul, mul_assoc]

/-! ### The logarithmic divergence of the zeroth moment -/

/-- The profile `1 / k_T²` outside the disc `|k_T| < k₀`, and `0` inside it: the shape of the
leading large-transverse-momentum behaviour of the unpolarised, helicity and transversity
distributions in perturbative QCD. -/
def inverseSquareTail (k₀ : ℝ) (kT : GTMD.Transverse) : ℝ :=
  (Ici k₀).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖kT‖

theorem inverseSquareTail_def (k₀ : ℝ) (kT : GTMD.Transverse) :
    inverseSquareTail k₀ kT = (Ici k₀).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖kT‖ :=
  (rfl)

theorem inverseSquareTail_of_le {k₀ : ℝ} {kT : GTMD.Transverse} (h : k₀ ≤ ‖kT‖) :
    inverseSquareTail k₀ kT = (‖kT‖ ^ 2)⁻¹ :=
  indicator_of_mem (mem_Ici.2 h) _

theorem inverseSquareTail_of_lt {k₀ : ℝ} {kT : GTMD.Transverse} (h : ‖kT‖ < k₀) :
    inverseSquareTail k₀ kT = 0 :=
  indicator_of_notMem (fun h' => (not_le.2 h) (mem_Ici.1 h')) _

theorem inverseSquareTail_nonneg (k₀ : ℝ) (kT : GTMD.Transverse) : 0 ≤ inverseSquareTail k₀ kT :=
  indicator_nonneg (fun _ _ => by positivity) _

/-- The integral of `1 / k_T²` over the annulus `k₀ ≤ |k_T| < Λ` is `2π log(Λ / k₀)`. -/
theorem truncatedTransverseMoment_zero_inverseSquareTail (M : ℝ) {k₀ Λ : ℝ} (hk₀ : 0 < k₀)
    (hΛ : k₀ ≤ Λ) :
    truncatedTransverseMoment M 0 Λ (inverseSquareTail k₀) = 2 * π * log (Λ / k₀) := by
  have h := truncatedTransverseMoment_fun_norm M 0 Λ ((Ici k₀).indicator fun r : ℝ => (r ^ 2)⁻¹)
  have hmul : ∀ r : ℝ, r * (Ici k₀).indicator (fun r : ℝ => (r ^ 2)⁻¹) r =
      (Ici k₀).indicator (fun r : ℝ => r * (r ^ 2)⁻¹) r := fun r =>
    (indicator_mul_right (Ici k₀) (fun r : ℝ => r) _).symm
  simp only [pow_zero, one_mul, hmul] at h
  have hinv : ∀ r : ℝ, r * (r ^ 2)⁻¹ = r⁻¹ := fun r => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  rw [← funext (inverseSquareTail_def k₀)] at h
  have hset : Ioo 0 Λ ∩ Ici k₀ = Ico k₀ Λ := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hk₀.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [h, setIntegral_indicator measurableSet_Ici, hset, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ]
  simp only [hinv]
  rw [integral_inv (by simp [Set.uIcc_of_le hΛ, not_le.2 hk₀])]

/-- The tail `1 / k_T²` is integrable on every disc, where it is bounded by `1 / k₀²`. -/
theorem integrableOn_ball_inverseSquareTail {k₀ : ℝ} (hk₀ : 0 < k₀) (Λ : ℝ) :
    IntegrableOn (inverseSquareTail k₀) (ball 0 Λ) := by
  have hT : inverseSquareTail k₀ =
      fun kT : GTMD.Transverse => (Ici k₀).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖kT‖ :=
    funext (inverseSquareTail_def k₀)
  have hmeas : Measurable (inverseSquareTail k₀) := by
    rw [hT]
    exact ((measurable_id.pow_const 2).inv.indicator measurableSet_Ici).comp measurable_norm
  refine Measure.integrableOn_of_bounded (M := (k₀ ^ 2)⁻¹) measure_ball_lt_top.ne
    hmeas.aestronglyMeasurable (Eventually.of_forall fun kT => ?_)
  rw [Real.norm_of_nonneg (inverseSquareTail_nonneg _ _)]
  rcases lt_or_ge ‖kT‖ k₀ with h | h
  · rw [inverseSquareTail_of_lt h]
    positivity
  · rw [inverseSquareTail_of_le h]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hk₀.le h 2)

/-- The truncated zeroth moment of the tail `1 / k_T²` diverges like `2π log Λ`. -/
theorem tendsto_truncatedTransverseMoment_zero_inverseSquareTail_atTop (M : ℝ) {k₀ : ℝ}
    (hk₀ : 0 < k₀) :
    Tendsto (fun Λ => truncatedTransverseMoment M 0 Λ (inverseSquareTail k₀)) atTop atTop := by
  refine Tendsto.congr' ?_ ((tendsto_log_atTop.comp
    (tendsto_id.atTop_div_const hk₀)).const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
  filter_upwards [eventually_ge_atTop k₀] with Λ hΛ
  exact (truncatedTransverseMoment_zero_inverseSquareTail M hk₀ hΛ).symm

/-- The tail `1 / k_T²` is not integrable over the transverse plane. -/
theorem not_integrable_inverseSquareTail {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ¬ Integrable (inverseSquareTail k₀) := fun h =>
  not_tendsto_nhds_of_tendsto_atTop (tendsto_truncatedTransverseMoment_zero_inverseSquareTail_atTop
    0 hk₀) _ (tendsto_truncatedTransverseMoment (M := 0) (n := 0) (by simpa using h))

/-- **The zeroth moment diverges logarithmically.** If a profile `F` is `c / k_T²` at large
transverse momentum up to an integrable remainder, its integral over the disc `|k_T| < Λ` is
`2π c log Λ + C + o(1)` as `Λ → ∞`, with `C = ∫ (F - c · inverseSquareTail k₀) - 2π c log k₀`. -/
theorem tendsto_truncatedTransverseMoment_zero_sub_log (M : ℝ) {c k₀ : ℝ}
    {F : GTMD.Transverse → ℝ} (hk₀ : 0 < k₀)
    (hF : Integrable fun kT => F kT - c * inverseSquareTail k₀ kT) :
    Tendsto (fun Λ => truncatedTransverseMoment M 0 Λ F - 2 * π * c * log Λ) atTop
      (𝓝 ((∫ kT, F kT - c * inverseSquareTail k₀ kT) - 2 * π * c * log k₀)) := by
  have hR := tendsto_truncatedTransverseMoment (M := M) (n := 0) (by simpa using hF)
  rw [transverseMoment_zero] at hR
  refine Tendsto.congr' ?_ (hR.sub_const (2 * π * c * log k₀))
  filter_upwards [eventually_ge_atTop k₀] with Λ hΛ
  have hT := truncatedTransverseMoment_zero_inverseSquareTail M hk₀ hΛ
  simp only [truncatedTransverseMoment_zero] at hT ⊢
  have hsplit : ∫ kT in ball 0 Λ, F kT =
      (∫ kT in ball 0 Λ, F kT - c * inverseSquareTail k₀ kT) +
        c * ∫ kT in ball 0 Λ, inverseSquareTail k₀ kT := by
    rw [← integral_const_mul, ← integral_add hF.integrableOn
      ((integrableOn_ball_inverseSquareTail hk₀ Λ).const_mul c)]
    simp
  rw [hsplit, hT, log_div (hk₀.trans_le hΛ).ne' hk₀.ne']
  ring

/-- For `c > 0`, a profile that is `c / k_T²` at large transverse momentum up to an integrable
remainder has truncated zeroth moment diverging to `+∞`. -/
theorem tendsto_truncatedTransverseMoment_zero_atTop (M : ℝ) {c k₀ : ℝ} {F : GTMD.Transverse → ℝ}
    (hk₀ : 0 < k₀) (hc : 0 < c) (hF : Integrable fun kT => F kT - c * inverseSquareTail k₀ kT) :
    Tendsto (fun Λ => truncatedTransverseMoment M 0 Λ F) atTop atTop := by
  simpa only [sub_add_cancel] using
    (tendsto_truncatedTransverseMoment_zero_sub_log M hk₀ hF).add_atTop
      (tendsto_log_atTop.const_mul_atTop (by positivity : 0 < 2 * π * c))

/-- For `c ≠ 0`, a profile that is `c / k_T²` at large transverse momentum up to an integrable
remainder is not integrable over the transverse plane: its zeroth moment does not exist. -/
theorem not_integrable_of_integrable_sub_mul_inverseSquareTail {c k₀ : ℝ}
    {F : GTMD.Transverse → ℝ} (hk₀ : 0 < k₀) (hc : c ≠ 0)
    (hF : Integrable fun kT => F kT - c * inverseSquareTail k₀ kT) : ¬ Integrable F := fun h =>
  not_integrable_inverseSquareTail hk₀ <| ((h.sub hF).const_mul c⁻¹).congr <|
    Eventually.of_forall fun kT => by
      simp only [Pi.sub_apply]
      field_simp
      ring

/-- **The collinear proxy of a TMD diverges as its cutoff is removed.** If the profile
`f_i(x, |k_T|, Q², ζ)` of an azimuthally symmetric `Tmd` family is `c / k_T²` at large transverse
momentum with `c > 0`, up to an integrable remainder, then `collinearFromTmd f Λ ζ i x Q2 → ∞` as
`Λ → ∞`. -/
theorem tendsto_collinearFromTmd_atTop {Flavor : Type} (f : Tmd Flavor) (i : Flavor)
    (x Q2 ζ : ℝ) {c k₀ : ℝ} (hk₀ : 0 < k₀) (hc : 0 < c)
    (hf : Integrable fun kT : GTMD.Transverse => f i x ‖kT‖ Q2 ζ - c * inverseSquareTail k₀ kT) :
    Tendsto (fun Λ => collinearFromTmd f Λ ζ i x Q2) atTop atTop := by
  simpa only [truncatedTransverseMoment_zero_eq_collinearFromTmd] using
    tendsto_truncatedTransverseMoment_zero_atTop 1 hk₀ hc hf

/-! ### Existence of moments under power decay -/

/-- **Moments exist under power decay.** If `|F(k_T)| ≤ C (1 + |k_T|)^(-r)` with `r > 2n + 2`,
the integrand of the `n`-th transverse moment of `F` is integrable. -/
theorem integrable_transverseMomentWeight_mul_of_abs_le {M C r : ℝ} {n : ℕ}
    {F : GTMD.Transverse → ℝ} (hF : AEStronglyMeasurable F) (hr : 2 * n + 2 < r)
    (hle : ∀ kT, |F kT| ≤ C * (1 + ‖kT‖) ^ (-r)) :
    Integrable fun kT => transverseMomentWeight M n kT * F kT := by
  have hint : Integrable fun kT : GTMD.Transverse => (1 + ‖kT‖) ^ (-(r - 2 * n)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  refine (hint.const_mul (C * ((2 * M ^ 2)⁻¹) ^ n)).mono'
    ((continuous_transverseMomentWeight M n).aestronglyMeasurable.mul hF)
    (Eventually.of_forall fun kT => ?_)
  have h1 : 0 < 1 + ‖kT‖ := by positivity
  have hw : transverseMomentWeight M n kT ≤ ((2 * M ^ 2)⁻¹) ^ n * (1 + ‖kT‖) ^ (2 * n) := by
    rw [transverseMomentWeight_def, div_eq_mul_inv, mul_pow, mul_comm, pow_mul]
    gcongr
    linarith [norm_nonneg kT]
  have hsplit : (1 + ‖kT‖) ^ (-(r - 2 * n)) = (1 + ‖kT‖) ^ (2 * n) * (1 + ‖kT‖) ^ (-r) := by
    rw [← rpow_natCast, ← rpow_add h1]
    push_cast
    ring_nf
  rw [norm_mul, Real.norm_of_nonneg (transverseMomentWeight_nonneg _ _ _), Real.norm_eq_abs,
    hsplit]
  calc transverseMomentWeight M n kT * |F kT|
      ≤ ((2 * M ^ 2)⁻¹) ^ n * (1 + ‖kT‖) ^ (2 * n) * (C * (1 + ‖kT‖) ^ (-r)) :=
        mul_le_mul hw (hle kT) (abs_nonneg _) (by positivity)
    _ = C * ((2 * M ^ 2)⁻¹) ^ n * ((1 + ‖kT‖) ^ (2 * n) * (1 + ‖kT‖) ^ (-r)) := by ring

/-! ### The Gaussian ansatz -/

/-- **Moments of the Gaussian ansatz.** The Gaussian profile `Gaussian.gaussianProfile w` of
mean squared transverse momentum `⟨k_T²⟩ = 2 w²` has `n`-th transverse moment
`n! (w² / M²)ⁿ = n! (⟨k_T²⟩ / (2 M²))ⁿ`. -/
theorem transverseMoment_gaussianProfile (M : ℝ) (n : ℕ) {w : ℝ} (hw : w ≠ 0) :
    transverseMoment M n (Gaussian.gaussianProfile w) = n.factorial * (w ^ 2 / M ^ 2) ^ n := by
  set b := (2 * M ^ 2)⁻¹ with hb
  set g : ℝ → ℝ := fun u => (u / (2 * M ^ 2)) ^ n * ((2 * π * w ^ 2)⁻¹ * exp (-(u / (2 * w ^ 2))))
  have hG : Gaussian.gaussianProfile w = fun kT =>
      (2 * π * w ^ 2)⁻¹ * exp (-(‖kT‖ ^ 2 / (2 * w ^ 2))) :=
    funext fun kT => by rw [Gaussian.gaussianProfile_apply, neg_div]
  -- Polar coordinates, then the substitution `u = r²`.
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) two_pos
  have hpolar : ∫ r in Ioi 0, r * ((r ^ 2 / (2 * M ^ 2)) ^ n *
      ((2 * π * w ^ 2)⁻¹ * exp (-(r ^ 2 / (2 * w ^ 2))))) =
      2⁻¹ * ∫ r in Ioi (0 : ℝ), (2 * r ^ ((2 : ℝ) - 1)) • g (r ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [g, smul_eq_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two]
    ring
  have hexp : ∫ u in Ioi (0 : ℝ), g u =
      b ^ n * (2 * π * w ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ n * exp (-((2 * w ^ 2)⁻¹ * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [g, hb, div_eq_mul_inv, mul_pow]
    ring_nf
  rw [hG, transverseMoment_fun_norm M n
      (fun r => (2 * π * w ^ 2)⁻¹ * exp (-(r ^ 2 / (2 * w ^ 2)))), hpolar, hsub, hexp,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi n (by positivity), hb, inv_pow, inv_pow,
    div_inv_eq_mul, mul_pow, mul_inv, div_pow, div_eq_mul_inv ((w ^ 2) ^ n), ← inv_pow (M ^ 2)]
  -- The answer is linear in `(M²)⁻ⁿ`, which vanishes for `M = 0`; treat it as a variable.
  generalize ((M ^ 2)⁻¹) ^ n = B
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Every transverse moment of the Gaussian ansatz exists. -/
theorem integrable_transverseMomentWeight_mul_gaussianProfile (M : ℝ) (n : ℕ) (w : ℝ) :
    Integrable fun kT => transverseMomentWeight M n kT * Gaussian.gaussianProfile w kT := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  by_cases h : (n.factorial : ℝ) * (w ^ 2 / M ^ 2) ^ n = 0
  · -- The moment vanishes only for `M = 0` and `n ≠ 0`, where the weight vanishes identically.
    obtain ⟨rfl, hn⟩ : M = 0 ∧ n ≠ 0 := by simpa [Nat.factorial_ne_zero, hw] using h
    simp [transverseMomentWeight, hn]
  · exact Integrable.of_integral_ne_zero
      (by rwa [← transverseMoment_def, transverseMoment_gaussianProfile M n hw])

/-- The Gaussian ansatz has no `1 / k_T²` tail, so the logarithmic divergence of the zeroth
moment does not apply to it: its zeroth moment is finite
(`Gaussian.integral_gaussianProfile_eq_one`) without contradicting
`not_integrable_of_integrable_sub_mul_inverseSquareTail`. -/
theorem not_integrable_gaussianProfile_sub_mul_inverseSquareTail (w : ℝ) {c k₀ : ℝ}
    (hk₀ : 0 < k₀) (hc : c ≠ 0) :
    ¬ Integrable fun kT => Gaussian.gaussianProfile w kT - c * inverseSquareTail k₀ kT :=
  fun h => not_integrable_of_integrable_sub_mul_inverseSquareTail hk₀ hc h
    (Gaussian.integrable_gaussianProfile w)

end EpsilonEridani.Particles.Parton.TMD
