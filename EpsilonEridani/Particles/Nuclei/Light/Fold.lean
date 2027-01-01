/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Convolution
import EpsilonEridani.Mathematics.MeasureTheory.Integral.ParameterIntegral

/-!
# The light-cone fold of a nucleon structure function

In the convolution picture a nucleus scatters a hard probe through one of its nucleons. The struck
nucleon carries the light-cone fraction `α`, relative to an equal share `1 / A` of the light-cone
momentum of the nucleus, so that `0 < α < A`. It is bound and hence off its mass shell, with an
invariant mass squared `v = p²` that differs from `m²`. The contribution of a nucleon species to the
structure function `F₂` of the nucleus, at a fixed hard scale, is the *light-cone fold*

`F₂^A(x) = ∫ F(x / α, v) dρ(α, v)`

(`lightConeFold`), where `ρ` is the joint distribution of `α` and `v` for that species and
`F z v` is the structure function of a nucleon of invariant mass squared `v` at its own Bjorken
variable `z`. The variable `x = A x_A` is the Bjorken variable `x_A = Q² / (2 P_A·q)` of the nucleus
times the mass number; it ranges up to `A`, and `x / α` is the Bjorken variable of the struck
nucleon. The dependence of `F` on `v` is an argument of the fold: nothing is assumed about the
continuation of the nucleon structure function off the mass shell.

The distribution is a measure, not a density, so that a nucleon at rest without binding, the point
mass at `α = 1` and `v = m²`, is an instance (`weightedLightConeFold_dirac`).

* If the nucleon structure function vanishes outside `(0, 1]` and the light-cone fractions lie in
  `(0, A)`, the fold vanishes outside `(0, A)` (`weightedLightConeFold_eq_zero_of_notMem`) and only
  the nucleons with `α ≥ x` contribute to it (`weightedLightConeFold_eq_setIntegral`).
* For a nonnegative structure function that is positive exactly on `(0, 1)`, and provided the fold
  converges, it is positive at `x > 0` exactly when the distribution charges `α > x`
  (`weightedLightConeFold_pos_iff`), and it is positive somewhere above `a ≥ 0` exactly when the
  distribution charges `α > a` (`exists_lt_weightedLightConeFold_pos_iff`): the reach of the nuclear
  structure function in `x` is that of the momentum distribution in `α`. A sufficient condition for
  convergence is `integrable_lightConeFold_integrand`.
* Without off-shell dependence, the fold is an integral over the light-cone momentum distribution
  alone (`weightedLightConeFold_eq_integral_fst`). When that has a density, and `F₂ = z f(z)` for a
  parton density `f` that vanishes above `z = 1`, the fold at `0 < x ≤ A` is `x` times the
  per-nucleon parton density of the nucleon convolution
  `EpsilonEridani.Particles.Parton.PDF.NucleonLightConeDistribution.convolve`
  (`lightConeFold_eq_mul_convolve_perNucleon`).

The transverse structure function `F₁` of the nucleus is a fold with a different weight,

`F₁^A(x) = ∫ (A / α) F₁(x / α, v) dρ(α, v)`

(`lightConeFoldF1`). The hadronic tensor of a target is defined with states normalised in proportion
to the momentum, so that of the nucleus is the average of those of its nucleons with the weight
`A / α`, the ratio of the light-cone momenta of the nucleus and of the struck nucleon. For the
components transverse to the momenta this is the only factor, while in `F₂` the momenta that
multiply it in the hadronic tensor absorb the factor. If the nucleons satisfy the Callan–Gross
relation `F₂(z) = 2 z F₁(z)`, so does the nucleus, at its own Bjorken variable `x / A`
(`two_mul_div_mul_lightConeFoldF1`). For a finite distribution carried by light-cone fractions in
`(0, B)` the fold converges at `x > 0` under a uniform bound on `z F₁(z, v)`
(`integrable_lightConeFoldF1_integrand`). The integral of the fold over `x > 0` is `A` times the
average over the distribution of the integral of `F₁` (`setIntegral_Ioi_lightConeFoldF1`).

Both are cases of the fold `∫ w(α) F(x / α, v) dρ(α, v)` with a weight `w`
(`weightedLightConeFold`), with `w = 1` for `F₂` and `w(α) = A / α` for `F₁`. The properties that do
not depend on the form of the weight are stated for it: linearity in the distribution and in the
structure function, a sufficient condition for convergence
(`integrable_weightedLightConeFold_integrand`), the support, the sign
(`weightedLightConeFold_nonneg`), the reach for a positive weight, the reduction to the
light-cone momentum distribution without off-shell dependence, and the integral over `x > 0`, which
is the average over the distribution of `α w(α)` times the integral of `F`
(`setIntegral_Ioi_weightedLightConeFold`).

## References

* L. L. Frankfurt and M. I. Strikman, *High-energy phenomena, short-range nuclear structure and
  QCD*, Phys. Rept. **76** (1981) 215.
* W. Melnitchouk, A. W. Schreiber and A. W. Thomas, *Relativistic deuteron structure function*,
  Phys. Lett. B **335** (1994) 11 (the off-shell dependence).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei

open MeasureTheory Set
open scoped ENNReal

variable {w : ℝ → ℝ} {ρ ρ' : Measure (ℝ × ℝ)} {F G : ℝ → ℝ → ℝ} {x A : ℝ}

/-! ### The weighted fold -/

/-- The light-cone fold of the nucleon structure function `F z v` with the weight `w`, a function of
the light-cone fraction: `∫ w α * F (x / α) v dρ(α, v)`, for the joint distribution `ρ` of the
light-cone fraction `α` and the invariant mass squared `v` of the struck nucleon. The structure
functions `F₂` (`lightConeFold`) and `F₁` (`lightConeFoldF1`) of a nucleus are the cases `w = 1` and
`w α = A / α`. The integral is the Bochner integral, which is `0` when the integrand is not
integrable; see `integrable_weightedLightConeFold_integrand` for a sufficient condition. -/
def weightedLightConeFold (w : ℝ → ℝ) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p, w p.1 * F (x / p.1) p.2 ∂ρ

theorem weightedLightConeFold_def (w : ℝ → ℝ) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    weightedLightConeFold w ρ F x = ∫ p, w p.1 * F (x / p.1) p.2 ∂ρ := (rfl)

@[simp]
theorem weightedLightConeFold_zero_measure (w : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    weightedLightConeFold w 0 F x = 0 := by
  simp [weightedLightConeFold_def]

/-- The weighted fold is homogeneous in the distribution. -/
@[simp]
theorem weightedLightConeFold_smul_measure (w : ℝ → ℝ) (c : ℝ≥0∞) (ρ : Measure (ℝ × ℝ))
    (F : ℝ → ℝ → ℝ) (x : ℝ) :
    weightedLightConeFold w (c • ρ) F x = c.toReal * weightedLightConeFold w ρ F x := by
  simp [weightedLightConeFold_def, integral_smul_measure]

/-- The weighted fold is additive in the distribution. -/
theorem weightedLightConeFold_add_measure
    (hρ : Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ)
    (hρ' : Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ') :
    weightedLightConeFold w (ρ + ρ') F x =
      weightedLightConeFold w ρ F x + weightedLightConeFold w ρ' F x :=
  integral_add_measure hρ hρ'

/-- The weighted fold of the zero structure function vanishes. -/
@[simp]
theorem weightedLightConeFold_zero_right (w : ℝ → ℝ) (ρ : Measure (ℝ × ℝ)) (x : ℝ) :
    weightedLightConeFold w ρ 0 x = 0 := by
  simp [weightedLightConeFold_def]

/-- The weighted fold is homogeneous in the nucleon structure function. -/
@[simp]
theorem weightedLightConeFold_smul_right (w : ℝ → ℝ) (ρ : Measure (ℝ × ℝ)) (c : ℝ)
    (F : ℝ → ℝ → ℝ) (x : ℝ) :
    weightedLightConeFold w ρ (c • F) x = c * weightedLightConeFold w ρ F x := by
  simp only [weightedLightConeFold_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

/-- The weighted fold is additive in the nucleon structure function. -/
theorem weightedLightConeFold_add_right
    (hF : Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ)
    (hG : Integrable (fun p : ℝ × ℝ ↦ w p.1 * G (x / p.1) p.2) ρ) :
    weightedLightConeFold w ρ (F + G) x =
      weightedLightConeFold w ρ F x + weightedLightConeFold w ρ G x := by
  simp only [weightedLightConeFold_def, Pi.add_apply, mul_add]
  exact integral_add hF hG

/-- With a point mass the weighted fold evaluates the nucleon structure function. In particular a
nucleon at rest without binding, `α = 1` and `v = m²`, contributes `w 1` times its free structure
function. -/
@[simp]
theorem weightedLightConeFold_dirac (w : ℝ → ℝ) (α v : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    weightedLightConeFold w (Measure.dirac (α, v)) F x = w α * F (x / α) v := by
  simp [weightedLightConeFold_def]

/-- **The support of the fold.** If the light-cone fractions lie in `(0, B)` and the nucleon
structure function vanishes outside `(0, 1]`, the weighted fold vanishes outside `(0, B)`. -/
theorem weightedLightConeFold_eq_zero_of_notMem {B : ℝ} (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 B)
    (hF : ∀ᵐ p ∂ρ, ∀ z ∉ Ioc (0 : ℝ) 1, F z p.2 = 0) (hx : x ∉ Ioo 0 B) :
    weightedLightConeFold w ρ F x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hα, hF] with p hp hFp
  refine mul_eq_zero_of_right _ (hFp _ fun hz ↦ hx ⟨(div_pos_iff_of_pos_right hp.1).1 hz.1, ?_⟩)
  exact ((div_le_one hp.1).1 hz.2).trans_lt hp.2

/-- **Convergence of the fold.** For a finite distribution carried by light-cone fractions in
`(0, B)` and a measurable weight and nucleon structure function, the weighted fold converges at
`x > 0` if its integrand, as a function of the Bjorken variable `z = x / α` of the nucleon, is
bounded on `[x / B, ∞)`, uniformly in the invariant masses that occur. No bound is needed at small
Bjorken variable. -/
theorem integrable_weightedLightConeFold_integrand {B : ℝ} [IsFiniteMeasure ρ] (hx : 0 < x)
    (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 B) (hw : Measurable w) (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : ∀ᵐ p ∂ρ, ∀ z, x / B ≤ z → |w (x / z) * F z p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ := by
  refine .of_bound ((hw.comp measurable_fst).mul (hF.comp (f := fun p : ℝ × ℝ ↦ (x / p.1, p.2))
    (by fun_prop))).aestronglyMeasurable C ?_
  filter_upwards [hα, hC] with p hp hCp
  simpa only [Real.norm_eq_abs, div_div_cancel₀ hx.ne'] using
    hCp _ (div_le_div_of_nonneg_left hx.le hp.1 hp.2.le)

/-- The fold of a nonnegative nucleon structure function with a nonnegative weight is
nonnegative. -/
theorem weightedLightConeFold_nonneg (hw : ∀ᵐ p ∂ρ, 0 ≤ w p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) : 0 ≤ weightedLightConeFold w ρ F x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hw, hF] with p hwp hFp using mul_nonneg hwp (hFp _)

/-- If the nucleon structure function vanishes outside `(0, 1]` and the light-cone fractions are
positive, only the nucleons with a light-cone fraction `α ≥ x` contribute to the weighted fold. -/
theorem weightedLightConeFold_eq_setIntegral (hα : ∀ᵐ p ∂ρ, 0 < p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z ∉ Ioc (0 : ℝ) 1, F z p.2 = 0) :
    weightedLightConeFold w ρ F x = ∫ p in {p | x ≤ p.1}, w p.1 * F (x / p.1) p.2 ∂ρ := by
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [hα, hF] with p hp hFp hxp
  exact mul_eq_zero_of_right _ (hFp _ fun hz ↦ hxp ((div_le_one hp).1 hz.2))

/-- For a positive weight and a nonnegative nucleon structure function that is positive on `(0, 1)`,
the weighted fold is positive at `x > 0` if it converges there and the distribution charges the
light-cone fractions `α > x`. -/
theorem weightedLightConeFold_pos (hx : 0 < x) (hw : ∀ᵐ p ∂ρ, 0 < w p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) (hpos : ∀ᵐ p ∂ρ, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < F z p.2)
    (hint : Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ) (h : ρ.fst (Ioi x) ≠ 0) :
    0 < weightedLightConeFold w ρ F x := by
  refine (weightedLightConeFold_nonneg (hw.mono fun _ h ↦ h.le) hF).lt_of_ne' fun h0 ↦ h ?_
  rw [weightedLightConeFold_def, integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [hw, hF] with p hwp hp using mul_nonneg hwp.le (hp _)) hint] at h0
  rw [Measure.fst_apply measurableSet_Ioi, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hw, hpos, h0] with p hwp hposp h0p hxp
  have hp : 0 < p.1 := hx.trans hxp
  exact (mul_pos hwp (hposp _ ⟨div_pos hx hp, (div_lt_one hp).2 hxp⟩)).ne' h0p

/-- **The reach of the fold.** For a positive weight and a nonnegative nucleon structure function
that is positive exactly on `(0, 1)`, and provided the weighted fold converges at `x > 0`, it is
positive there exactly when the distribution charges the light-cone fractions `α > x`. A sufficient
condition for convergence is `integrable_weightedLightConeFold_integrand`. -/
theorem weightedLightConeFold_pos_iff (hx : 0 < x) (hw : ∀ᵐ p ∂ρ, 0 < w p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) (hpos : ∀ᵐ p ∂ρ, ∀ z, 0 < F z p.2 ↔ z ∈ Ioo 0 1)
    (hint : Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ) :
    0 < weightedLightConeFold w ρ F x ↔ ρ.fst (Ioi x) ≠ 0 := by
  refine ⟨fun h h0 ↦ h.ne' (integral_eq_zero_of_ae ?_),
    weightedLightConeFold_pos hx hw hF (hpos.mono fun _ hp z ↦ (hp z).2) hint⟩
  rw [Measure.fst_apply measurableSet_Ioi, measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [hF, hpos, h0] with p hFp hposp hxp
  refine mul_eq_zero_of_right _ ((hFp _).antisymm' (not_lt.1 fun hlt ↦ hxp ?_))
  obtain ⟨hz0, hz1⟩ := (hposp _).1 hlt
  exact (div_lt_one ((div_pos_iff_of_pos_left hx).1 hz0)).1 hz1

/-- For a positive weight and a nonnegative nucleon structure function that is positive on `(0, 1)`,
the weighted fold is positive at some `x > a` if it converges at every `x > a` and the distribution
charges the light-cone fractions `α > a`. -/
theorem exists_lt_weightedLightConeFold_pos {a : ℝ} (ha : 0 ≤ a) (hw : ∀ᵐ p ∂ρ, 0 < w p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) (hpos : ∀ᵐ p ∂ρ, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < F z p.2)
    (hint : ∀ x, a < x → Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ)
    (h : ρ.fst (Ioi a) ≠ 0) : ∃ x, a < x ∧ 0 < weightedLightConeFold w ρ F x := by
  -- `(a, ∞)` is the increasing union of the half-lines `(u i, ∞)` with `u i` decreasing to `a`.
  obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto a
  rw [← (isGLB_of_tendsto_atTop hanti.antitone hlim).iUnion_Ioi_eq, ne_eq,
    measure_iUnion_null_iff, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨u i, hu i, weightedLightConeFold_pos (ha.trans_lt (hu i)) hw hF hpos (hint _ (hu i)) hi⟩

/-- **The threshold of the fold.** For a positive weight and a nonnegative nucleon structure
function that is positive exactly on `(0, 1)`, and provided the weighted fold converges at every
`x > a`, it is positive at some `x > a` exactly when the distribution charges the light-cone
fractions `α > a`. -/
theorem exists_lt_weightedLightConeFold_pos_iff {a : ℝ} (ha : 0 ≤ a) (hw : ∀ᵐ p ∂ρ, 0 < w p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) (hpos : ∀ᵐ p ∂ρ, ∀ z, 0 < F z p.2 ↔ z ∈ Ioo 0 1)
    (hint : ∀ x, a < x → Integrable (fun p : ℝ × ℝ ↦ w p.1 * F (x / p.1) p.2) ρ) :
    (∃ x, a < x ∧ 0 < weightedLightConeFold w ρ F x) ↔ ρ.fst (Ioi a) ≠ 0 := by
  refine ⟨?_, exists_lt_weightedLightConeFold_pos ha hw hF
    (hpos.mono fun _ hp z ↦ (hp z).2) hint⟩
  rintro ⟨x, hax, hx⟩ h
  exact (weightedLightConeFold_pos_iff (ha.trans_lt hax) hw hF hpos (hint x hax)).1 hx
    (measure_mono_null (Ioi_subset_Ioi hax.le) h)

/-- For a nucleon structure function that does not depend on the invariant mass, the weighted fold
is an integral over the light-cone momentum distribution alone. -/
theorem weightedLightConeFold_eq_integral_fst {f : ℝ → ℝ} (hF : ∀ᵐ p ∂ρ, ∀ z, F z p.2 = f z)
    (hf : AEStronglyMeasurable (fun α ↦ w α * f (x / α)) ρ.fst) :
    weightedLightConeFold w ρ F x = ∫ α, w α * f (x / α) ∂ρ.fst := by
  rw [Measure.fst, integral_map measurable_fst.aemeasurable hf, weightedLightConeFold_def]
  refine integral_congr_ae ?_
  filter_upwards [hF] with p hp
  rw [hp]

section Moment

variable [SFinite ρ] (hα : ∀ᵐ p ∂ρ, 0 < p.1) (hw : Measurable w)
  (hF : Measurable (Function.uncurry F)) (hint : ∀ᵐ p ∂ρ, IntegrableOn (F · p.2) (Ioi 0))
  (hnorm : Integrable (fun p ↦ |p.1 * w p.1| * ∫ z in Ioi 0, |F z p.2|) ρ)

include hα hw hF hint hnorm

/-- The integrand of the weighted fold is integrable jointly in `x > 0` and in the light-cone
fraction and invariant mass of the nucleon. -/
theorem integrable_prod_weightedLightConeFold_integrand :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ w q.2.1 * F (q.1 / q.2.1) q.2.2)
      ((volume.restrict (Ioi 0)).prod ρ) := by
  have hmeas : Measurable fun q : ℝ × ℝ × ℝ ↦ w q.2.1 * F (q.1 / q.2.1) q.2.2 :=
    (hw.comp (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ q.2.1)).mul
      (hF.comp (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.1 / q.2.1, q.2.2)))
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_, hnorm.congr ?_⟩
  · filter_upwards [hα, hint] with p hp hFp
    simp only [div_eq_mul_inv _ p.1]
    exact ((integrableOn_Ioi_comp_mul_right_iff (F · p.2) 0 (inv_pos.2 hp)).2
      (by rwa [zero_mul])).const_mul _
  · filter_upwards [hα] with p hp
    simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, div_eq_mul_inv _ p.1, abs_of_pos hp]
    rw [integral_comp_mul_right_Ioi (fun z ↦ |F z p.2|) 0 (inv_pos.2 hp)]
    simp only [zero_mul, inv_inv, smul_eq_mul]
    ring

/-- The weighted fold is integrable over `x > 0`. -/
theorem integrableOn_weightedLightConeFold : IntegrableOn (weightedLightConeFold w ρ F) (Ioi 0) :=
  (integrable_prod_weightedLightConeFold_integrand hα hw hF hint hnorm).integral_prod_left

/-- **The integral of the fold.** The integral of the weighted fold over `x > 0` is the average over
the distribution of `α w(α)` times the integral of the nucleon structure function over `z > 0`. -/
theorem setIntegral_Ioi_weightedLightConeFold :
    ∫ x in Ioi 0, weightedLightConeFold w ρ F x =
      ∫ p, p.1 * w p.1 * (∫ z in Ioi 0, F z p.2) ∂ρ := by
  simp only [weightedLightConeFold_def]
  rw [integral_integral_swap (integrable_prod_weightedLightConeFold_integrand hα hw hF hint hnorm)]
  refine integral_congr_ae ?_
  filter_upwards [hα] with p hp
  simp only [integral_const_mul, div_eq_mul_inv _ p.1]
  rw [integral_comp_mul_right_Ioi (F · p.2) 0 (inv_pos.2 hp)]
  simp only [zero_mul, inv_inv, smul_eq_mul]
  ring

end Moment

/-! ### The fold of the structure function `F₂` -/

/-- The light-cone fold of the structure function `F z v` of a nucleon of invariant mass squared
`v`, at its Bjorken variable `z`, with the joint distribution `ρ` of the light-cone fraction `α`
and the invariant mass squared of the struck nucleon: `∫ F (x / α) v dρ(α, v)`. The variable `x` is
the mass number times the Bjorken variable of the nucleus. The integral is the Bochner integral,
which is `0` when the integrand is not integrable; see `integrable_lightConeFold_integrand` for a
sufficient condition. The linearity, support, sign and reach of the fold are those
of `weightedLightConeFold`. -/
abbrev lightConeFold (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  weightedLightConeFold (fun _ ↦ 1) ρ F x

theorem lightConeFold_def (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFold ρ F x = ∫ p, F (x / p.1) p.2 ∂ρ := by
  simp only [weightedLightConeFold_def, one_mul]

/-- For a finite distribution carried by light-cone fractions in `(0, A)`, the fold converges at
`x > 0` if the nucleon structure function is measurable and bounded on `[x / A, ∞)`, uniformly in
the invariant masses that occur. No bound is needed at small Bjorken variable. -/
theorem integrable_lightConeFold_integrand [IsFiniteMeasure ρ] (hx : 0 < x)
    (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 A)
    (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ᵐ p ∂ρ, ∀ z, x / A ≤ z → |F z p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ := by
  simpa only [one_mul] using integrable_weightedLightConeFold_integrand (w := fun _ ↦ 1) hx hα
    measurable_const hF (by simpa only [one_mul] using hC)

/-! ### Comparison with the nucleon convolution -/

/-- **The fold is the nucleon convolution.** When the light-cone momentum distribution has the
density `φ` and the nucleon structure function is `F₂ = z f(z)`, for a parton density `f` that
vanishes above `z = 1` and has no off-shell dependence, the fold at `0 < x ≤ A` is `x` times the
nuclear parton density of the nucleon convolution model, per nucleon. -/
theorem lightConeFold_eq_mul_convolve_perNucleon {nuc : Nucleus} {Flavor : Type}
    (φ : Parton.PDF.NucleonMomentumDistribution nuc)
    (hρ : ρ.fst = volume.withDensity fun α ↦ ENNReal.ofReal (φ.density α))
    (fN : Parton.PDF.Pdf Flavor) (i : Flavor) (Q2 : ℝ) (hf : Measurable (fN i · Q2))
    (hsupp : ∀ z, 1 < z → fN i z Q2 = 0) (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) :
    lightConeFold ρ (fun z _ ↦ z * fN i z Q2) x = x * (φ.convolve fN).perNucleon i x Q2 := by
  have hm : Measurable fun α ↦ x / α * fN i (x / α) Q2 :=
    (measurable_const.div measurable_id).mul (hf.comp (measurable_const.div measurable_id))
  rw [lightConeFold, weightedLightConeFold_eq_integral_fst (f := fun z ↦ z * fN i z Q2)
    (.of_forall fun _ _ ↦ rfl) (by simpa only [one_mul] using hm.aestronglyMeasurable)]
  simp only [one_mul]
  rw [hρ, integral_withDensity_eq_integral_toReal_smul₀
      φ.integrable_density.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    φ.convolve_perNucleon_eq_integral fN i Q2 hx, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hx.2, ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun α hα ↦ ?_).symm.trans
    (setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_)
  · by_cases h : α ∈ Ioc (0 : ℝ) nuc.massNumber
    · have hαx : α < x := not_le.1 fun hxα ↦ hα ⟨hxα, h.2⟩
      rw [hsupp _ ((one_lt_div h.1).2 hαx), mul_zero, smul_zero]
    · rw [φ.density_eq_zero_of_notMem α h, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
  · simp only [ENNReal.toReal_ofReal (φ.density_nonneg α), smul_eq_mul]
    ring

/-! ### The fold of the transverse structure function -/

/-- The contribution of a nucleon species to the transverse structure function `F₁` of a nucleus of
mass number `A`, as a function of the mass number times the Bjorken variable of the nucleus:
`∫ (A / α) F (x / α) v dρ(α, v)`, for the transverse structure function `F z v` of a nucleon of
invariant mass squared `v`, at its Bjorken variable `z`. The weight `A / α` is the ratio of the
light-cone momenta of the nucleus and of the struck nucleon, in proportion to which their states are
normalised. The integral is the Bochner integral, which is `0` when the integrand is not
integrable; `integrable_lightConeFoldF1_integrand` is a sufficient condition for convergence at
`x > 0`. The linearity, support, sign and reach of the fold are those of
`weightedLightConeFold`. -/
abbrev lightConeFoldF1 (A : ℝ) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  weightedLightConeFold (fun α ↦ A / α) ρ F x

theorem lightConeFoldF1_def (A : ℝ) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFoldF1 A ρ F x = ∫ p, A / p.1 * F (x / p.1) p.2 ∂ρ :=
  weightedLightConeFold_def _ _ _ _

/-- **The fold preserves the Callan–Gross relation.** If the nucleon structure functions are related
by `F₂ = 2 z F₁`, so are those of the nucleus at its Bjorken variable `x / A`. -/
theorem two_mul_div_mul_lightConeFoldF1 (hA : A ≠ 0) :
    2 * (x / A) * lightConeFoldF1 A ρ F x = lightConeFold ρ (fun z v ↦ 2 * z * F z v) x := by
  rw [lightConeFoldF1_def, lightConeFold_def, ← integral_const_mul]
  congr with p
  field_simp

/-- For a finite distribution carried by light-cone fractions in `(0, B)`, the fold of `F₁`
converges at `x > 0` if the nucleon structure function is measurable and `z * F z v` is bounded on
`[x / B, ∞)`, uniformly in the invariant masses that occur. No bound is needed at small Bjorken
variable. The weight `A / α` of the fold is the ratio `A / x` times the Bjorken variable `z`, so
the bound is on `z F₁(z, v)`. -/
theorem integrable_lightConeFoldF1_integrand {B : ℝ} [IsFiniteMeasure ρ] (hx : 0 < x)
    (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 B)
    (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ᵐ p ∂ρ, ∀ z, x / B ≤ z → |z * F z p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ A / p.1 * F (x / p.1) p.2) ρ := by
  refine integrable_weightedLightConeFold_integrand (w := fun α ↦ A / α) (C := |A / x| * C) hx hα
    (measurable_const.div measurable_id) hF ?_
  filter_upwards [hC] with p hCp z hz
  have h : A / (x / z) * F z p.2 = A / x * (z * F z p.2) := by rw [div_div_eq_mul_div]; ring
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_left (hCp z hz) (abs_nonneg _)

/-- For a finite distribution, the integral of the absolute value of the nucleon structure function
over `z > 0` is integrable over the distribution if it is bounded uniformly in the invariant masses
that occur. -/
theorem integrable_setIntegral_Ioi_abs [IsFiniteMeasure ρ] (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : ∀ᵐ p ∂ρ, ∫ z in Ioi 0, |F z p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ ∫ z in Ioi 0, |F z p.2|) ρ :=
  AEStronglyMeasurable.integrable_integral_norm (g := fun q : (ℝ × ℝ) × ℝ ↦ F q.2 q.1.2)
    (hF.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2)) (by fun_prop)).aestronglyMeasurable hC

section Moment

variable [SFinite ρ] (hα : ∀ᵐ p ∂ρ, 0 < p.1) (hF : Measurable (Function.uncurry F))
  (hint : ∀ᵐ p ∂ρ, IntegrableOn (F · p.2) (Ioi 0))
  (hnorm : Integrable (fun p ↦ ∫ z in Ioi 0, |F z p.2|) ρ)

include hα hF hint hnorm

/-- The fold of `F₁` is integrable over `x > 0`. -/
theorem integrableOn_lightConeFoldF1 (A : ℝ) : IntegrableOn (lightConeFoldF1 A ρ F) (Ioi 0) := by
  refine integrableOn_weightedLightConeFold hα (measurable_const.div measurable_id) hF hint
    ((hnorm.const_mul |A|).congr ?_)
  filter_upwards [hα] with p hp
  rw [mul_div_cancel₀ _ hp.ne']

/-- **The first moment of the fold of `F₁`.** The integral over `x > 0` is the mass number times the
average over the distribution of the integral of the nucleon structure function. -/
theorem setIntegral_Ioi_lightConeFoldF1 (A : ℝ) :
    ∫ x in Ioi 0, lightConeFoldF1 A ρ F x = A * ∫ p, (∫ z in Ioi 0, F z p.2) ∂ρ := by
  have hA : ∀ᵐ p ∂ρ, p.1 * (A / p.1) = A := hα.mono fun p hp ↦ mul_div_cancel₀ _ hp.ne'
  rw [setIntegral_Ioi_weightedLightConeFold (w := fun α ↦ A / α) hα
    (measurable_const.div measurable_id) hF hint
    ((hnorm.const_mul |A|).congr (hA.mono fun p hp ↦ by simp only [hp])), ← integral_const_mul]
  exact integral_congr_ae (hA.mono fun p hp ↦ by simp only [hp])

end Moment

end EpsilonEridani.Particles.Nuclei
