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
mass at `α = 1` and `v = m²`, is an instance (`lightConeFold_dirac`).

* If the nucleon structure function vanishes outside `(0, 1]` and the light-cone fractions lie in
  `(0, A)`, the fold vanishes outside `(0, A)` (`lightConeFold_eq_zero_of_notMem`) and only the
  nucleons with `α ≥ x` contribute to it (`lightConeFold_eq_setIntegral`).
* For a nonnegative structure function that is positive exactly on `(0, 1)`, and provided the fold
  converges, it is positive at `x > 0` exactly when the distribution charges `α > x`
  (`lightConeFold_pos_iff`), and it is positive somewhere above `a ≥ 0` exactly when the
  distribution charges `α > a` (`exists_lt_lightConeFold_pos_iff`): the reach of the nuclear
  structure function in `x` is that of the momentum distribution in `α`. A sufficient condition for
  convergence is `integrable_lightConeFold_integrand`.
* Without off-shell dependence, the fold is an integral over the light-cone momentum distribution
  alone (`lightConeFold_eq_integral_fst`). When that has a density, and `F₂ = z f(z)` for a parton
  density `f` that vanishes above `z = 1`, the fold at `0 < x ≤ A` is `x` times the per-nucleon
  parton density of the nucleon convolution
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
(`two_mul_div_mul_lightConeFoldF1`). The fold of a nonnegative structure function is nonnegative
(`lightConeFoldF1_nonneg`). For a finite distribution carried by light-cone fractions in `(0, B)`
it converges at `x > 0` under a uniform bound on `z F₁(z, v)`
(`integrable_lightConeFoldF1_integrand`), and for a structure function without off-shell
dependence it is an integral over the light-cone momentum distribution alone
(`lightConeFoldF1_eq_integral_fst`). The integral of the fold over `x > 0` is `A` times the average
over the distribution of the integral of `F₁` (`setIntegral_Ioi_lightConeFoldF1`).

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

variable {ρ ρ' : Measure (ℝ × ℝ)} {F G : ℝ → ℝ → ℝ} {x A : ℝ}

/-- The light-cone fold of the structure function `F z v` of a nucleon of invariant mass squared
`v`, at its Bjorken variable `z`, with the joint distribution `ρ` of the light-cone fraction `α`
and the invariant mass squared of the struck nucleon: `∫ F (x / α) v dρ(α, v)`. The variable `x` is
the mass number times the Bjorken variable of the nucleus. The integral is the Bochner integral,
which is `0` when the integrand is not integrable; see `integrable_lightConeFold_integrand` for a
sufficient condition. -/
def lightConeFold (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p, F (x / p.1) p.2 ∂ρ

theorem lightConeFold_def (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFold ρ F x = ∫ p, F (x / p.1) p.2 ∂ρ := (rfl)

/-! ### Linearity -/

@[simp]
theorem lightConeFold_zero_measure (F : ℝ → ℝ → ℝ) (x : ℝ) : lightConeFold 0 F x = 0 := by
  simp [lightConeFold_def]

/-- The fold is homogeneous in the distribution. -/
@[simp]
theorem lightConeFold_smul_measure (c : ℝ≥0∞) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFold (c • ρ) F x = c.toReal * lightConeFold ρ F x := by
  simp [lightConeFold_def, integral_smul_measure]

/-- The fold is additive in the distribution. -/
theorem lightConeFold_add_measure (hρ : Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ)
    (hρ' : Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ') :
    lightConeFold (ρ + ρ') F x = lightConeFold ρ F x + lightConeFold ρ' F x :=
  integral_add_measure hρ hρ'

/-- The fold of the zero structure function vanishes. -/
@[simp]
theorem lightConeFold_zero_right (ρ : Measure (ℝ × ℝ)) (x : ℝ) : lightConeFold ρ 0 x = 0 := by
  simp [lightConeFold_def]

/-- The fold is homogeneous in the nucleon structure function. -/
@[simp]
theorem lightConeFold_smul_right (ρ : Measure (ℝ × ℝ)) (c : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFold ρ (c • F) x = c * lightConeFold ρ F x := by
  simp [lightConeFold_def, integral_const_mul]

/-- The fold is additive in the nucleon structure function. -/
theorem lightConeFold_add_right (hF : Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ)
    (hG : Integrable (fun p : ℝ × ℝ ↦ G (x / p.1) p.2) ρ) :
    lightConeFold ρ (F + G) x = lightConeFold ρ F x + lightConeFold ρ G x :=
  integral_add hF hG

/-- The fold with a point mass evaluates the nucleon structure function. In particular a nucleon
at rest without binding, `α = 1` and `v = m²`, contributes its free structure function. -/
@[simp]
theorem lightConeFold_dirac (α v : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFold (Measure.dirac (α, v)) F x = F (x / α) v := by
  simp [lightConeFold_def]

/-! ### Support and positivity -/

/-- **The support of the fold.** If the light-cone fractions lie in `(0, A)` and the nucleon
structure function vanishes outside `(0, 1]`, the fold vanishes outside `(0, A)`. -/
theorem lightConeFold_eq_zero_of_notMem (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 A)
    (hF : ∀ᵐ p ∂ρ, ∀ z ∉ Ioc (0 : ℝ) 1, F z p.2 = 0) (hx : x ∉ Ioo 0 A) :
    lightConeFold ρ F x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hα, hF] with p hp hFp
  refine hFp _ fun hz ↦ hx ⟨(div_pos_iff_of_pos_right hp.1).1 hz.1, ?_⟩
  exact ((div_le_one hp.1).1 hz.2).trans_lt hp.2

/-- If the nucleon structure function vanishes outside `(0, 1]` and the light-cone fractions are
positive, only the nucleons with a light-cone fraction `α ≥ x` contribute to the fold. -/
theorem lightConeFold_eq_setIntegral (hα : ∀ᵐ p ∂ρ, 0 < p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z ∉ Ioc (0 : ℝ) 1, F z p.2 = 0) :
    lightConeFold ρ F x = ∫ p in {p | x ≤ p.1}, F (x / p.1) p.2 ∂ρ := by
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [hα, hF] with p hp hFp hxp
  exact hFp _ fun hz ↦ hxp ((div_le_one hp).1 hz.2)

/-- For a finite distribution carried by light-cone fractions in `(0, A)`, the fold converges at
`x > 0` if the nucleon structure function is measurable and bounded on `[x / A, ∞)`, uniformly in
the invariant masses that occur. No bound is needed at small Bjorken variable. -/
theorem integrable_lightConeFold_integrand [IsFiniteMeasure ρ] (hx : 0 < x)
    (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 A)
    (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ᵐ p ∂ρ, ∀ z, x / A ≤ z → |F z p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ := by
  refine .of_bound (hF.comp (f := fun p : ℝ × ℝ ↦ (x / p.1, p.2))
    (by fun_prop)).aestronglyMeasurable C ?_
  filter_upwards [hα, hC] with p hp hCp
  exact hCp _ (div_le_div_of_nonneg_left hx.le hp.1 hp.2.le)

/-- The fold of a nonnegative nucleon structure function is nonnegative. -/
theorem lightConeFold_nonneg (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) : 0 ≤ lightConeFold ρ F x :=
  integral_nonneg_of_ae (by filter_upwards [hF] with p hp using hp _)

/-- For a nonnegative nucleon structure function that is positive on `(0, 1)`, the fold is positive
at `x > 0` if it converges there and the distribution charges the light-cone fractions `α > x`. -/
theorem lightConeFold_pos (hx : 0 < x) (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2)
    (hpos : ∀ᵐ p ∂ρ, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < F z p.2)
    (hint : Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ) (h : ρ.fst (Ioi x) ≠ 0) :
    0 < lightConeFold ρ F x := by
  refine (lightConeFold_nonneg hF).lt_of_ne' fun h0 ↦ h ?_
  rw [lightConeFold_def,
    integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [hF] with p hp using hp _) hint] at h0
  rw [Measure.fst_apply measurableSet_Ioi, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hpos, h0] with p hposp h0p hxp
  have hp : 0 < p.1 := hx.trans hxp
  exact (hposp _ ⟨div_pos hx hp, (div_lt_one hp).2 hxp⟩).ne' h0p

/-- **The reach of the fold.** For a nonnegative nucleon structure function that is positive
exactly on `(0, 1)`, and provided the fold converges at `x > 0`, it is positive there exactly when
the distribution charges the light-cone fractions `α > x`. A sufficient condition for convergence
is `integrable_lightConeFold_integrand`. -/
theorem lightConeFold_pos_iff (hx : 0 < x) (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2)
    (hpos : ∀ᵐ p ∂ρ, ∀ z, 0 < F z p.2 ↔ z ∈ Ioo 0 1)
    (hint : Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ) :
    0 < lightConeFold ρ F x ↔ ρ.fst (Ioi x) ≠ 0 := by
  refine ⟨fun h h0 ↦ h.ne' (integral_eq_zero_of_ae ?_),
    lightConeFold_pos hx hF (hpos.mono fun _ hp z ↦ (hp z).2) hint⟩
  rw [Measure.fst_apply measurableSet_Ioi, measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [hF, hpos, h0] with p hFp hposp hxp
  refine (hFp _).antisymm' (not_lt.1 fun hlt ↦ hxp ?_)
  obtain ⟨hz0, hz1⟩ := (hposp _).1 hlt
  exact (div_lt_one ((div_pos_iff_of_pos_left hx).1 hz0)).1 hz1

/-- For a nonnegative nucleon structure function that is positive on `(0, 1)`, the fold is positive
at some `x > a` if it converges at every `x > a` and the distribution charges the light-cone
fractions `α > a`. -/
theorem exists_lt_lightConeFold_pos {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) (hpos : ∀ᵐ p ∂ρ, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < F z p.2)
    (hint : ∀ x, a < x → Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ)
    (h : ρ.fst (Ioi a) ≠ 0) : ∃ x, a < x ∧ 0 < lightConeFold ρ F x := by
  -- `(a, ∞)` is the increasing union of the half-lines `(u i, ∞)` with `u i` decreasing to `a`.
  obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto a
  rw [← (isGLB_of_tendsto_atTop hanti.antitone hlim).iUnion_Ioi_eq, ne_eq,
    measure_iUnion_null_iff, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨u i, hu i, lightConeFold_pos (ha.trans_lt (hu i)) hF hpos (hint _ (hu i)) hi⟩

/-- **The threshold of the fold.** For a nonnegative nucleon structure function that is positive
exactly on `(0, 1)`, and provided the fold converges at every `x > a`, it is positive at some
`x > a` exactly when the distribution charges the light-cone fractions `α > a`. -/
theorem exists_lt_lightConeFold_pos_iff {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) (hpos : ∀ᵐ p ∂ρ, ∀ z, 0 < F z p.2 ↔ z ∈ Ioo 0 1)
    (hint : ∀ x, a < x → Integrable (fun p : ℝ × ℝ ↦ F (x / p.1) p.2) ρ) :
    (∃ x, a < x ∧ 0 < lightConeFold ρ F x) ↔ ρ.fst (Ioi a) ≠ 0 := by
  refine ⟨?_, exists_lt_lightConeFold_pos ha hF (hpos.mono fun _ hp z ↦ (hp z).2) hint⟩
  rintro ⟨x, hax, hx⟩ h
  exact (lightConeFold_pos_iff (ha.trans_lt hax) hF hpos (hint x hax)).1 hx
    (measure_mono_null (Ioi_subset_Ioi hax.le) h)

/-! ### Folds without off-shell dependence -/

/-- For a nucleon structure function that does not depend on the invariant mass, the fold is an
integral over the light-cone momentum distribution alone. -/
theorem lightConeFold_eq_integral_fst {f : ℝ → ℝ} (hF : ∀ᵐ p ∂ρ, ∀ z, F z p.2 = f z)
    (hf : AEStronglyMeasurable (fun α ↦ f (x / α)) ρ.fst) :
    lightConeFold ρ F x = ∫ α, f (x / α) ∂ρ.fst := by
  rw [Measure.fst, integral_map measurable_fst.aemeasurable hf, lightConeFold_def]
  refine integral_congr_ae ?_
  filter_upwards [hF] with p hp using hp _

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
  rw [lightConeFold_eq_integral_fst (f := fun z ↦ z * fN i z Q2) (.of_forall fun _ _ ↦ rfl)
    hm.aestronglyMeasurable, hρ, integral_withDensity_eq_integral_toReal_smul₀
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
`x > 0`. -/
def lightConeFoldF1 (A : ℝ) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p, A / p.1 * F (x / p.1) p.2 ∂ρ

theorem lightConeFoldF1_def (A : ℝ) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFoldF1 A ρ F x = ∫ p, A / p.1 * F (x / p.1) p.2 ∂ρ := (rfl)

@[simp]
theorem lightConeFoldF1_zero_measure (A : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFoldF1 A 0 F x = 0 := by
  simp [lightConeFoldF1_def]

/-- The fold of `F₁` is homogeneous in the distribution. -/
@[simp]
theorem lightConeFoldF1_smul_measure (A : ℝ) (c : ℝ≥0∞) (ρ : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ)
    (x : ℝ) : lightConeFoldF1 A (c • ρ) F x = c.toReal * lightConeFoldF1 A ρ F x := by
  simp [lightConeFoldF1_def, integral_smul_measure]

/-- The fold of `F₁` is additive in the distribution. -/
theorem lightConeFoldF1_add_measure (hρ : Integrable (fun p : ℝ × ℝ ↦ A / p.1 * F (x / p.1) p.2) ρ)
    (hρ' : Integrable (fun p : ℝ × ℝ ↦ A / p.1 * F (x / p.1) p.2) ρ') :
    lightConeFoldF1 A (ρ + ρ') F x = lightConeFoldF1 A ρ F x + lightConeFoldF1 A ρ' F x :=
  integral_add_measure hρ hρ'

/-- The fold of the zero structure function vanishes. -/
@[simp]
theorem lightConeFoldF1_zero_right (A : ℝ) (ρ : Measure (ℝ × ℝ)) (x : ℝ) :
    lightConeFoldF1 A ρ 0 x = 0 := by
  simp [lightConeFoldF1_def]

/-- The fold of `F₁` is homogeneous in the nucleon structure function. -/
@[simp]
theorem lightConeFoldF1_smul_right (A : ℝ) (ρ : Measure (ℝ × ℝ)) (c : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFoldF1 A ρ (c • F) x = c * lightConeFoldF1 A ρ F x := by
  simp only [lightConeFoldF1_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The fold of `F₁` is additive in the nucleon structure function. -/
theorem lightConeFoldF1_add_right (hF : Integrable (fun p : ℝ × ℝ ↦ A / p.1 * F (x / p.1) p.2) ρ)
    (hG : Integrable (fun p : ℝ × ℝ ↦ A / p.1 * G (x / p.1) p.2) ρ) :
    lightConeFoldF1 A ρ (F + G) x = lightConeFoldF1 A ρ F x + lightConeFoldF1 A ρ G x := by
  simp only [lightConeFoldF1_def, Pi.add_apply, mul_add]
  exact integral_add hF hG

/-- With a point mass the fold of `F₁` evaluates the nucleon structure function. In particular a
nucleon at rest without binding, `α = 1` and `v = m²`, contributes `A` times its free structure
function. -/
@[simp]
theorem lightConeFoldF1_dirac (A α v : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeFoldF1 A (Measure.dirac (α, v)) F x = A / α * F (x / α) v := by
  simp [lightConeFoldF1_def]

/-- **The fold preserves the Callan–Gross relation.** If the nucleon structure functions are related
by `F₂ = 2 z F₁`, so are those of the nucleus at its Bjorken variable `x / A`. -/
theorem two_mul_div_mul_lightConeFoldF1 (hA : A ≠ 0) :
    2 * (x / A) * lightConeFoldF1 A ρ F x = lightConeFold ρ (fun z v ↦ 2 * z * F z v) x := by
  rw [lightConeFoldF1_def, lightConeFold_def, ← integral_const_mul]
  congr with p
  field_simp

/-- If the light-cone fractions lie in `(0, B)` and the nucleon structure function vanishes outside
`(0, 1]`, the fold of `F₁` vanishes outside `(0, B)`. -/
theorem lightConeFoldF1_eq_zero_of_notMem {B : ℝ} (hα : ∀ᵐ p ∂ρ, p.1 ∈ Ioo 0 B)
    (hF : ∀ᵐ p ∂ρ, ∀ z ∉ Ioc (0 : ℝ) 1, F z p.2 = 0) (hx : x ∉ Ioo 0 B) :
    lightConeFoldF1 A ρ F x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hα, hF] with p hp hFp
  refine mul_eq_zero_of_right _ (hFp _ fun hz ↦ hx ⟨(div_pos_iff_of_pos_right hp.1).1 hz.1, ?_⟩)
  exact ((div_le_one hp.1).1 hz.2).trans_lt hp.2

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
  have hm : Measurable fun q : ℝ × ℝ ↦ q.1 * F q.1 q.2 := measurable_fst.mul hF
  have hint : Integrable (fun p : ℝ × ℝ ↦ x / p.1 * F (x / p.1) p.2) ρ :=
    integrable_lightConeFold_integrand (F := fun z v ↦ z * F z v) hx hα hm hC
  refine (hint.const_mul (A / x)).congr ?_
  filter_upwards with p
  rw [← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hx.ne']

/-- The fold of `F₁` of a nonnegative nucleon structure function is nonnegative. -/
theorem lightConeFoldF1_nonneg (hA : 0 ≤ A) (hα : ∀ᵐ p ∂ρ, 0 < p.1)
    (hF : ∀ᵐ p ∂ρ, ∀ z, 0 ≤ F z p.2) : 0 ≤ lightConeFoldF1 A ρ F x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hα, hF] with p hp hFp
  exact mul_nonneg (div_nonneg hA hp.le) (hFp _)

/-- For a finite distribution, the integral of the absolute value of the nucleon structure function
over `z > 0` is integrable over the distribution if it is bounded uniformly in the invariant masses
that occur. -/
theorem integrable_setIntegral_Ioi_abs [IsFiniteMeasure ρ] (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : ∀ᵐ p ∂ρ, ∫ z in Ioi 0, |F z p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ ∫ z in Ioi 0, |F z p.2|) ρ :=
  integrable_integral_abs (g := fun q : (ℝ × ℝ) × ℝ ↦ F q.2 q.1.2)
    (hF.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2)) (by fun_prop)) hC

/-! ### Folds without off-shell dependence -/

/-- For a nucleon structure function that does not depend on the invariant mass, the fold of `F₁`
is an integral over the light-cone momentum distribution alone. -/
theorem lightConeFoldF1_eq_integral_fst {f : ℝ → ℝ} (hF : ∀ᵐ p ∂ρ, ∀ z, F z p.2 = f z)
    (hf : AEStronglyMeasurable (fun α ↦ A / α * f (x / α)) ρ.fst) :
    lightConeFoldF1 A ρ F x = ∫ α, A / α * f (x / α) ∂ρ.fst := by
  rw [Measure.fst, integral_map measurable_fst.aemeasurable hf, lightConeFoldF1_def]
  refine integral_congr_ae ?_
  filter_upwards [hF] with p hp
  rw [hp]

section Moment

variable [SFinite ρ] (hα : ∀ᵐ p ∂ρ, 0 < p.1) (hF : Measurable (Function.uncurry F))
  (hint : ∀ᵐ p ∂ρ, IntegrableOn (F · p.2) (Ioi 0))
  (hnorm : Integrable (fun p ↦ ∫ z in Ioi 0, |F z p.2|) ρ)

include hα hF hint hnorm

/-- The integrand of the fold of `F₁` is integrable jointly in `x > 0` and in the light-cone
fraction and invariant mass of the nucleon. -/
theorem integrable_prod_lightConeFoldF1_integrand (A : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ A / q.2.1 * F (q.1 / q.2.1) q.2.2)
      ((volume.restrict (Ioi 0)).prod ρ) := by
  have hmeas : Measurable fun q : ℝ × ℝ × ℝ ↦ A / q.2.1 * F (q.1 / q.2.1) q.2.2 :=
    (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ A / q.2.1).mul
      (hF.comp (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ (q.1 / q.2.1, q.2.2)))
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_, (hnorm.const_mul |A|).congr ?_⟩
  · filter_upwards [hα, hint] with p hp hFp
    simp only [div_eq_mul_inv _ p.1]
    exact ((integrableOn_Ioi_comp_mul_right_iff (F · p.2) 0 (inv_pos.2 hp)).2
      (by rwa [zero_mul])).const_mul _
  · filter_upwards [hα] with p hp
    simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, div_eq_mul_inv _ p.1,
      abs_of_pos (inv_pos.2 hp)]
    rw [integral_comp_mul_right_Ioi (fun z ↦ |F z p.2|) 0 (inv_pos.2 hp)]
    simp only [zero_mul, inv_inv, smul_eq_mul]
    field_simp

/-- The fold of `F₁` is integrable over `x > 0`. -/
theorem integrableOn_lightConeFoldF1 (A : ℝ) : IntegrableOn (lightConeFoldF1 A ρ F) (Ioi 0) :=
  (integrable_prod_lightConeFoldF1_integrand hα hF hint hnorm A).integral_prod_left

/-- **The first moment of the fold of `F₁`.** The integral over `x > 0` is the mass number times the
average over the distribution of the integral of the nucleon structure function. -/
theorem setIntegral_Ioi_lightConeFoldF1 (A : ℝ) :
    ∫ x in Ioi 0, lightConeFoldF1 A ρ F x = A * ∫ p, (∫ z in Ioi 0, F z p.2) ∂ρ := by
  simp only [lightConeFoldF1_def]
  rw [integral_integral_swap (integrable_prod_lightConeFoldF1_integrand hα hF hint hnorm A),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hα] with p hp
  simp only [integral_const_mul, div_eq_mul_inv _ p.1]
  rw [integral_comp_mul_right_Ioi (F · p.2) 0 (inv_pos.2 hp)]
  simp only [zero_mul, inv_inv, smul_eq_mul]
  field_simp

end Moment

end EpsilonEridani.Particles.Nuclei
