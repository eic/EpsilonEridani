/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Transverse
public import EpsilonEridani.Particles.Parton.TMD.Reduction
public import EpsilonEridani.Mathematics.Gaussian
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntegralEqImproperExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments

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
distributions have a power-law tail `∝ 1 / k_T²` at large transverse momentum. The theorems here
treat only a pure `c / k_T²` tail (`inverseSquareTail`) plus an integrable remainder. A
logarithmically enhanced term such as `log(ζ / k_T²) / k_T²`, which the perturbative tail also
contains, is not covered: it is not an integrable remainder, and its integral over the disc grows
like `log² Λ`. For a profile in the covered class the truncated zeroth moment, the integral over
the disc `|k_T| < Λ`, grows like `2π c log Λ`:

  `∫_{|k_T| < Λ} d²k_T F(k_T) = 2π c log Λ + C + o(1)`

(`tendsto_setIntegral_ball_sub_log_of_integrable_sub_mul_inverseSquareTail`). For `c ≠ 0` the
profile is therefore not integrable (`not_integrable_of_integrable_sub_mul_inverseSquareTail`), and
for `c > 0` the truncated integral diverges to `+∞`
(`tendsto_setIntegral_ball_atTop_of_integrable_sub_mul_inverseSquareTail`). For an azimuthally
symmetric `Tmd` family the truncated zeroth moment is the collinear proxy `collinearFromTmd`
(`setIntegral_ball_eq_collinearFromTmd`), so that proxy diverges as its cutoff is removed
(`tendsto_collinearFromTmd_atTop_of_integrable_sub_mul_inverseSquareTail`). The reduction of a
distribution to a collinear density is therefore a matching statement at a scale, not the limit
of an integral.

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

@[fun_prop]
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
  simpa only [truncatedTransverseMoment_def, transverseMoment_def] using
    tendsto_setIntegral_ball_of_integrable 0 hF

/-! ### Linearity in the profile -/

/-- The transverse moment of a sum of profiles is the sum of their moments, when both moments
exist. -/
theorem transverseMoment_add {M : ℝ} {n : ℕ} {F G : GTMD.Transverse → ℝ}
    (hF : Integrable fun kT => transverseMomentWeight M n kT * F kT)
    (hG : Integrable fun kT => transverseMomentWeight M n kT * G kT) :
    transverseMoment M n (F + G) = transverseMoment M n F + transverseMoment M n G := by
  simp only [transverseMoment_def, Pi.add_apply, mul_add]
  exact integral_add hF hG

/-- The transverse moment of a difference of profiles is the difference of their moments, when
both moments exist. -/
theorem transverseMoment_sub {M : ℝ} {n : ℕ} {F G : GTMD.Transverse → ℝ}
    (hF : Integrable fun kT => transverseMomentWeight M n kT * F kT)
    (hG : Integrable fun kT => transverseMomentWeight M n kT * G kT) :
    transverseMoment M n (F - G) = transverseMoment M n F - transverseMoment M n G := by
  simp only [transverseMoment_def, Pi.sub_apply, mul_sub]
  exact integral_sub hF hG

theorem transverseMoment_const_mul (M : ℝ) (n : ℕ) (c : ℝ) (F : GTMD.Transverse → ℝ) :
    transverseMoment M n (fun kT => c * F kT) = c * transverseMoment M n F := by
  simp only [transverseMoment_def, ← integral_const_mul, mul_left_comm c]

theorem transverseMoment_neg (M : ℝ) (n : ℕ) (F : GTMD.Transverse → ℝ) :
    transverseMoment M n (-F) = -transverseMoment M n F := by
  simp only [transverseMoment_def, Pi.neg_apply, mul_neg, integral_neg]

/-- The truncated transverse moment of a sum of profiles is the sum of their truncated moments,
when both integrands are integrable on the disc. -/
theorem truncatedTransverseMoment_add {M Λ : ℝ} {n : ℕ} {F G : GTMD.Transverse → ℝ}
    (hF : IntegrableOn (fun kT => transverseMomentWeight M n kT * F kT) (ball 0 Λ))
    (hG : IntegrableOn (fun kT => transverseMomentWeight M n kT * G kT) (ball 0 Λ)) :
    truncatedTransverseMoment M n Λ (F + G) =
      truncatedTransverseMoment M n Λ F + truncatedTransverseMoment M n Λ G := by
  simp only [truncatedTransverseMoment_def, Pi.add_apply, mul_add]
  exact integral_add hF hG

/-- The truncated transverse moment of a difference of profiles is the difference of their
truncated moments, when both integrands are integrable on the disc. -/
theorem truncatedTransverseMoment_sub {M Λ : ℝ} {n : ℕ} {F G : GTMD.Transverse → ℝ}
    (hF : IntegrableOn (fun kT => transverseMomentWeight M n kT * F kT) (ball 0 Λ))
    (hG : IntegrableOn (fun kT => transverseMomentWeight M n kT * G kT) (ball 0 Λ)) :
    truncatedTransverseMoment M n Λ (F - G) =
      truncatedTransverseMoment M n Λ F - truncatedTransverseMoment M n Λ G := by
  simp only [truncatedTransverseMoment_def, Pi.sub_apply, mul_sub]
  exact integral_sub hF hG

theorem truncatedTransverseMoment_const_mul (M : ℝ) (n : ℕ) (Λ c : ℝ)
    (F : GTMD.Transverse → ℝ) :
    truncatedTransverseMoment M n Λ (fun kT => c * F kT) =
      c * truncatedTransverseMoment M n Λ F := by
  simp only [truncatedTransverseMoment_def, ← integral_const_mul, mul_left_comm c]

theorem truncatedTransverseMoment_neg (M : ℝ) (n : ℕ) (Λ : ℝ) (F : GTMD.Transverse → ℝ) :
    truncatedTransverseMoment M n Λ (-F) = -truncatedTransverseMoment M n Λ F := by
  simp only [truncatedTransverseMoment_def, Pi.neg_apply, mul_neg, integral_neg]

/-! ### Azimuthally symmetric profiles -/

/-- **Polar coordinates for a transverse moment.** The `n`-th moment of an azimuthally symmetric
profile `g |k_T|` is `2π ∫₀^∞ dr r (r² / (2 M²))ⁿ g(r)`. -/
theorem transverseMoment_fun_norm (M : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    transverseMoment M n (fun kT => g ‖kT‖) =
      2 * π * ∫ r in Ioi 0, r * ((r ^ 2 / (2 * M ^ 2)) ^ n * g r) := by
  have h := EuclideanSpace.setIntegral_preimage_norm_fun_norm_fin_two
    (fun r => (r ^ 2 / (2 * M ^ 2)) ^ n * g r) MeasurableSet.univ
  simp only [transverseMoment_def, transverseMomentWeight_def, preimage_univ,
    Measure.restrict_univ, inter_univ, smul_eq_mul] at h ⊢
  exact h

/-- **Polar coordinates for a truncated transverse moment.** The truncated `n`-th moment of an
azimuthally symmetric profile `g |k_T|` is `2π ∫₀^Λ dr r (r² / (2 M²))ⁿ g(r)`. -/
theorem truncatedTransverseMoment_fun_norm (M : ℝ) (n : ℕ) (Λ : ℝ) (g : ℝ → ℝ) :
    truncatedTransverseMoment M n Λ (fun kT => g ‖kT‖) =
      2 * π * ∫ r in Ioo 0 Λ, r * ((r ^ 2 / (2 * M ^ 2)) ^ n * g r) := by
  simp only [truncatedTransverseMoment_def, transverseMomentWeight_def]
  rw [EuclideanSpace.setIntegral_ball_fun_norm_fin_two (fun r => (r ^ 2 / (2 * M ^ 2)) ^ n * g r),
    smul_eq_mul]
  simp only [smul_eq_mul]

/-- For an azimuthally symmetric `Tmd` family, the truncated zeroth transverse moment of the
profile `f_i(x, |k_T|, Q², ζ)`, its integral over the disc `|k_T| < Λ`, is the collinear proxy
`collinearFromTmd` at the same cutoff. -/
theorem setIntegral_ball_eq_collinearFromTmd {Flavor : Type} (f : Tmd Flavor)
    (i : Flavor) (x Q2 ζ Λ : ℝ) :
    ∫ kT : GTMD.Transverse in ball 0 Λ, f i x ‖kT‖ Q2 ζ = collinearFromTmd f Λ ζ i x Q2 := by
  rw [EuclideanSpace.setIntegral_ball_fun_norm_fin_two (fun r => f i x r Q2 ζ), smul_eq_mul,
    collinearFromTmd, integrateTransverse_eq_integral, integral_Icc_eq_integral_Ioo,
    ← integral_const_mul]
  simp only [smul_eq_mul, mul_assoc]

/-! ### The logarithmic divergence of the zeroth moment -/

/-- The profile `1 / k_T²` outside the disc `|k_T| < k₀`, and `0` inside it: the pure `c / k_T²`
part of the large-transverse-momentum tail of the unpolarised, helicity and transversity
distributions in perturbative QCD. The theorems below that subtract `c · inverseSquareTail k₀` from
a profile apply only when the remainder is integrable; logarithmically enhanced terms such as
`log(ζ / k_T²) / k_T²` lie outside that hypothesis. -/
def inverseSquareTail (k₀ : ℝ) (kT : GTMD.Transverse) : ℝ :=
  (Ici k₀).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖kT‖

theorem inverseSquareTail_def (k₀ : ℝ) (kT : GTMD.Transverse) :
    inverseSquareTail k₀ kT = (Ici k₀).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖kT‖ :=
  (rfl)

@[fun_prop]
theorem measurable_inverseSquareTail (k₀ : ℝ) : Measurable (inverseSquareTail k₀) :=
  ((measurable_id.pow_const 2).inv.indicator measurableSet_Ici).comp measurable_norm

theorem inverseSquareTail_of_le {k₀ : ℝ} {kT : GTMD.Transverse} (h : k₀ ≤ ‖kT‖) :
    inverseSquareTail k₀ kT = (‖kT‖ ^ 2)⁻¹ :=
  indicator_of_mem (mem_Ici.2 h) _

theorem inverseSquareTail_of_lt {k₀ : ℝ} {kT : GTMD.Transverse} (h : ‖kT‖ < k₀) :
    inverseSquareTail k₀ kT = 0 :=
  indicator_of_notMem (fun h' => (not_le.2 h) (mem_Ici.1 h')) _

theorem inverseSquareTail_nonneg (k₀ : ℝ) (kT : GTMD.Transverse) : 0 ≤ inverseSquareTail k₀ kT :=
  indicator_nonneg (fun _ _ => by positivity) _

/-- The radial integral of the tail `1 / k_T²`: `∫_{k₀}^{Λ} dr r · r⁻² = log(Λ / k₀)`. -/
private theorem integral_Ico_mul_inv_sq {k₀ Λ : ℝ} (hk₀ : 0 < k₀) (hΛ : k₀ ≤ Λ) :
    ∫ r in Ico k₀ Λ, r * (r ^ 2)⁻¹ = log (Λ / k₀) := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hΛ, ← integral_inv_of_pos hk₀ (hk₀.trans_le hΛ)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr0 : r ≠ 0 := (hk₀.trans_le (uIcc_of_le hΛ ▸ hr).1).ne'
  field_simp

/-- The integral of `1 / k_T²` over the annulus `k₀ ≤ |k_T| < Λ` is `2π log(Λ / k₀)`. -/
theorem setIntegral_ball_inverseSquareTail {k₀ Λ : ℝ} (hk₀ : 0 < k₀) (hΛ : k₀ ≤ Λ) :
    ∫ kT in ball 0 Λ, inverseSquareTail k₀ kT = 2 * π * log (Λ / k₀) := by
  have hset : Ioo 0 Λ ∩ Ici k₀ = Ico k₀ Λ := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hk₀.trans_le h.1, h.2⟩, h.1⟩⟩
  simp_rw [inverseSquareTail_def]
  rw [EuclideanSpace.setIntegral_ball_fun_norm_fin_two, smul_eq_mul]
  simp_rw [smul_eq_mul, ← indicator_mul_right _ (fun r : ℝ => r)]
  rw [setIntegral_indicator measurableSet_Ici, hset, integral_Ico_mul_inv_sq hk₀ hΛ]

/-- The tail `1 / k_T²` is integrable on every disc, where it is bounded by `1 / k₀²`. -/
theorem integrableOn_ball_inverseSquareTail {k₀ : ℝ} (hk₀ : 0 < k₀) (Λ : ℝ) :
    IntegrableOn (inverseSquareTail k₀) (ball 0 Λ) := by
  refine Measure.integrableOn_of_bounded (M := (k₀ ^ 2)⁻¹) measure_ball_lt_top.ne
    (measurable_inverseSquareTail k₀).aestronglyMeasurable (Eventually.of_forall fun kT => ?_)
  rw [Real.norm_of_nonneg (inverseSquareTail_nonneg _ _)]
  rcases lt_or_ge ‖kT‖ k₀ with h | h
  · rw [inverseSquareTail_of_lt h]
    positivity
  · rw [inverseSquareTail_of_le h]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hk₀.le h 2)

/-- The integral of the tail `1 / k_T²` over the disc `|k_T| < Λ` tends to `+∞` as `Λ → ∞`; its
exact value is `2π log(Λ / k₀)` (`setIntegral_ball_inverseSquareTail`). -/
theorem tendsto_setIntegral_ball_inverseSquareTail_atTop {k₀ : ℝ} (hk₀ : 0 < k₀) :
    Tendsto (fun Λ => ∫ kT in ball 0 Λ, inverseSquareTail k₀ kT) atTop atTop := by
  refine Tendsto.congr' ?_
    ((tendsto_log_div_const_atTop hk₀.ne').const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
  filter_upwards [eventually_ge_atTop k₀] with Λ hΛ
  exact (setIntegral_ball_inverseSquareTail hk₀ hΛ).symm

/-- The tail `1 / k_T²` is not integrable over the transverse plane. -/
theorem not_integrable_inverseSquareTail {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ¬ Integrable (inverseSquareTail k₀) := fun h =>
  not_tendsto_nhds_of_tendsto_atTop (tendsto_setIntegral_ball_inverseSquareTail_atTop hk₀) _
    (tendsto_setIntegral_ball_of_integrable 0 h)

/-- **The zeroth moment diverges logarithmically.** If a profile `F` is `c / k_T²` at large
transverse momentum up to an integrable remainder, its integral over the disc `|k_T| < Λ` is
`2π c log Λ + C + o(1)` as `Λ → ∞`, with `C = ∫ (F - c · inverseSquareTail k₀) - 2π c log k₀`. -/
theorem tendsto_setIntegral_ball_sub_log_of_integrable_sub_mul_inverseSquareTail {c k₀ : ℝ}
    {F : GTMD.Transverse → ℝ} (hk₀ : 0 < k₀)
    (hF : Integrable fun kT => F kT - c * inverseSquareTail k₀ kT) :
    Tendsto (fun Λ => (∫ kT in ball 0 Λ, F kT) - 2 * π * c * log Λ) atTop
      (𝓝 ((∫ kT, F kT - c * inverseSquareTail k₀ kT) - 2 * π * c * log k₀)) := by
  refine Tendsto.congr' ?_
    ((tendsto_setIntegral_ball_of_integrable 0 hF).sub_const (2 * π * c * log k₀))
  filter_upwards [eventually_ge_atTop k₀] with Λ hΛ
  have hsplit : ∫ kT in ball 0 Λ, F kT =
      (∫ kT in ball 0 Λ, F kT - c * inverseSquareTail k₀ kT) +
        c * ∫ kT in ball 0 Λ, inverseSquareTail k₀ kT := by
    rw [← integral_const_mul, ← integral_add hF.integrableOn
      ((integrableOn_ball_inverseSquareTail hk₀ Λ).const_mul c)]
    simp
  rw [hsplit, setIntegral_ball_inverseSquareTail hk₀ hΛ, log_div (hk₀.trans_le hΛ).ne' hk₀.ne']
  ring

/-- For `c > 0`, a profile that is `c / k_T²` at large transverse momentum up to an integrable
remainder has integral over the disc `|k_T| < Λ` diverging to `+∞` as `Λ → ∞`. -/
theorem tendsto_setIntegral_ball_atTop_of_integrable_sub_mul_inverseSquareTail {c k₀ : ℝ}
    {F : GTMD.Transverse → ℝ} (hk₀ : 0 < k₀)
    (hc : 0 < c) (hF : Integrable fun kT => F kT - c * inverseSquareTail k₀ kT) :
    Tendsto (fun Λ => ∫ kT in ball 0 Λ, F kT) atTop atTop := by
  simpa only [sub_add_cancel] using
    (tendsto_setIntegral_ball_sub_log_of_integrable_sub_mul_inverseSquareTail hk₀ hF).add_atTop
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
theorem tendsto_collinearFromTmd_atTop_of_integrable_sub_mul_inverseSquareTail {Flavor : Type}
    (f : Tmd Flavor) (i : Flavor) (x Q2 ζ : ℝ) {c k₀ : ℝ} (hk₀ : 0 < k₀) (hc : 0 < c)
    (hf : Integrable fun kT : GTMD.Transverse => f i x ‖kT‖ Q2 ζ - c * inverseSquareTail k₀ kT) :
    Tendsto (fun Λ => collinearFromTmd f Λ ζ i x Q2) atTop atTop := by
  simpa only [setIntegral_ball_eq_collinearFromTmd] using
    tendsto_setIntegral_ball_atTop_of_integrable_sub_mul_inverseSquareTail hk₀ hc hf

/-! ### Existence of moments under power decay -/

/-- **Moments exist under power decay.** If `|F(k_T)| ≤ C (1 + |k_T|)^(-r)` with `r > 2n + 2`,
the integrand of the `n`-th transverse moment of `F` is integrable. -/
theorem integrable_transverseMomentWeight_mul_of_abs_le {M C r : ℝ} {n : ℕ}
    {F : GTMD.Transverse → ℝ} (hF : AEStronglyMeasurable F) (hr : 2 * n + 2 < r)
    (hle : ∀ᵐ kT, |F kT| ≤ C * (1 + ‖kT‖) ^ (-r)) :
    Integrable fun kT => transverseMomentWeight M n kT * F kT := by
  have hint : Integrable fun kT : GTMD.Transverse => ‖kT‖ ^ ((2 * n : ℕ) : ℝ) * (1 + ‖kT‖) ^ (-r) :=
    TauCeti.integrable_norm_rpow_mul_one_add_norm_rpow_neg volume
      (by rw [finrank_euclideanSpace_fin]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  refine (hint.const_mul (C * ((2 * M ^ 2)⁻¹) ^ n)).mono'
    ((continuous_transverseMomentWeight M n).aestronglyMeasurable.mul hF)
    (hle.mono fun kT hkT => ?_)
  rw [norm_mul, Real.norm_of_nonneg (transverseMomentWeight_nonneg _ _ _)]
  simp only [Real.norm_eq_abs, transverseMomentWeight_def, div_eq_inv_mul, mul_pow, ← pow_mul,
    rpow_natCast]
  calc ((2 * M ^ 2)⁻¹) ^ n * ‖kT‖ ^ (2 * n) * |F kT|
      ≤ ((2 * M ^ 2)⁻¹) ^ n * ‖kT‖ ^ (2 * n) * (C * (1 + ‖kT‖) ^ (-r)) := by gcongr
    _ = C * ((2 * M ^ 2)⁻¹) ^ n * (‖kT‖ ^ (2 * n) * (1 + ‖kT‖) ^ (-r)) := by ring

/-! ### The Gaussian ansatz -/

/-- The integrand of the `n`-th transverse moment of the Gaussian ansatz is a constant multiple of
the radial Gaussian moment `|k_T|^{2n} exp(-|k_T|² / (2 w²))`. -/
private theorem transverseMomentWeight_mul_gaussianProfile (M : ℝ) (n : ℕ) (w : ℝ) :
    (fun kT => transverseMomentWeight M n kT * Gaussian.gaussianProfile w kT) = fun kT =>
      ((2 * M ^ 2)⁻¹) ^ n * (2 * π * w ^ 2)⁻¹ *
        (‖kT‖ ^ (2 * n) * exp (-(2 * w ^ 2)⁻¹ * ‖kT‖ ^ 2)) := by
  ext kT
  simp only [transverseMomentWeight_def, Gaussian.gaussianProfile_apply, div_eq_inv_mul,
    mul_neg, neg_mul]
  ring

/-- **Moments of the Gaussian ansatz.** The Gaussian profile `Gaussian.gaussianProfile w` of
mean squared transverse momentum `⟨k_T²⟩ = 2 w²` has `n`-th transverse moment
`n! (w² / M²)ⁿ = n! (⟨k_T²⟩ / (2 M²))ⁿ`. -/
theorem transverseMoment_gaussianProfile (M : ℝ) (n : ℕ) {w : ℝ} (hw : w ≠ 0) :
    transverseMoment M n (Gaussian.gaussianProfile w) = n.factorial * (w ^ 2 / M ^ 2) ^ n := by
  have hdim : (Module.finrank ℝ GTMD.Transverse : ℝ) / 2 = 1 := by simp
  -- Both sides are linear in `((2 M²)⁻¹)ⁿ`, which vanishes for `M = 0`; this expresses it through
  -- the Gaussian's own scale `((2 w²)⁻¹)ⁿ`.
  have hratio : ((2 * w ^ 2)⁻¹) ^ n * ((M ^ 2)⁻¹ ^ n * w ^ (2 * n)) = ((2 * M ^ 2)⁻¹) ^ n := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have hπ : π ≠ 0 := pi_ne_zero
  -- Pull the normalisation `(2π w²)⁻¹` of the profile out of the moment, then the constant
  -- `((2 M²)⁻¹)ⁿ` of the weight out of the integral, leaving a radial Gaussian moment.
  have hG : Gaussian.gaussianProfile w =
      fun kT => (2 * π * w ^ 2)⁻¹ * exp (-(2 * w ^ 2)⁻¹ * ‖kT‖ ^ 2) := by
    ext kT
    rw [Gaussian.gaussianProfile_apply, neg_div, div_eq_inv_mul, neg_mul]
  rw [hG, transverseMoment_const_mul, transverseMoment_def]
  simp only [transverseMomentWeight_def, div_eq_inv_mul, mul_pow, ← pow_mul, mul_assoc,
    integral_const_mul]
  rw [TauCeti.integral_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (by positivity) n]
  simp only [hdim, rpow_one, ascPochhammer_eval_one, ← hratio]
  field_simp

/-- Every transverse moment of the Gaussian ansatz exists. -/
theorem integrable_transverseMomentWeight_mul_gaussianProfile (M : ℝ) (n : ℕ) (w : ℝ) :
    Integrable fun kT => transverseMomentWeight M n kT * Gaussian.gaussianProfile w kT := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Gaussian.gaussianProfile_zero]
  rw [transverseMomentWeight_mul_gaussianProfile]
  exact (TauCeti.integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (by positivity) n).const_mul _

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
