/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
public import TauCeti.MeasureTheory.Integral.OddSymmetric
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The transverse-momentum diffusion coefficient `qhat`

A parton crossing a medium of nucleon density `n` scatters off it with a single-scattering
differential cross section `σ q = dσ / d²q` in the transverse momentum transfer `q`, a point of the
Euclidean plane. The *transverse-momentum diffusion coefficient* is the density times the second
transverse moment of that cross section: the mean squared transverse momentum transferred per unit
path length. For the cross sections of interest this moment diverges logarithmically at large
momentum transfer, so it is defined here with an explicit upper cutoff `Λ` on `‖q‖`:

  `qhat n σ Λ = n * ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q`.

The cutoff is an argument of the definition rather than an implicit constant, and this file
proves when it can be removed and when it cannot.

* For an integrable second moment the cutoff can be removed: `qhat n σ Λ` tends to
  `n * ∫ q, ‖q‖ ^ 2 * σ q` as `Λ → ∞` (`tendsto_qhat_atTop`).
* A cross section whose tail is bounded by `C ‖q‖ ^ (-p)` with `p > 4` has an integrable second
  moment (`integrable_sq_norm_mul_of_abs_le_rpow`), whereas a nonnegative cross section bounded
  below on its tail by `c ‖q‖ ^ (-p)` with `c > 0` and `p ≤ 4` makes `qhat` diverge as the cutoff
  is removed (`tendsto_qhat_atTop_atTop_of_rpow_le`). The unscreened Coulomb tail `‖q‖ ^ (-4)` is
  the borderline case, and diverges.
* The screened (Yukawa) Coulomb cross section `a / (‖q‖ ^ 2 + μ ^ 2) ^ 2` has
  `qhat = n a π (log (1 + Λ ^ 2 / μ ^ 2) - Λ ^ 2 / (Λ ^ 2 + μ ^ 2))` (`qhat_yukawa`). Its
  logarithm is the *Coulomb logarithm* of the cutoff over the screening mass: `qhat` differs from
  `n a π (2 log (Λ / |μ|) - 1)` by a term tending to `0` as `Λ → ∞`
  (`tendsto_qhat_yukawa_sub_coulombLog`). It diverges both as the cutoff is removed
  (`tendsto_qhat_yukawa_atTop`) and as the screening mass goes to zero at fixed cutoff
  (`tendsto_qhat_yukawa_nhdsGT_zero`).
* For a cross section even under `q ↦ -q`, in particular an azimuthally symmetric one, the
  integral `∫ q in closedBall 0 Λ, σ q • q` is zero (`setIntegral_closedBall_smul_eq_zero`). This
  needs no integrability hypothesis; it reads as the vanishing of the first transverse moment, so
  diffusive broadening with no transverse drag, whenever that moment exists, i.e. whenever
  `σ q • q` is integrable on the ball. Without integrability the moment does not exist and the
  identity only records Lean's convention that a non-integrable Bochner integral is `0`.

## Main definitions

* `qhat n σ Λ`: the transverse-momentum diffusion coefficient of a medium of density `n` with
  single-scattering cross section `σ`, with upper momentum-transfer cutoff `Λ`.

## Main results

* `qhat_nonneg`, `monotone_qhat`: `qhat` is nonnegative, and nondecreasing in the cutoff, for a
  nonnegative density and cross section.
* `tendsto_qhat_atTop`: removal of the cutoff for an integrable second moment.
* `integrable_sq_norm_mul_of_abs_le_rpow`, `tendsto_qhat_atTop_atTop_of_rpow_le`: the power-law
  dichotomy at exponent `4`.
* `qhat_yukawa`, `tendsto_qhat_yukawa_sub_coulombLog`, `tendsto_qhat_yukawa_atTop`,
  `tendsto_qhat_yukawa_nhdsGT_zero`: the screened Coulomb cross section and its Coulomb logarithm.
* `setIntegral_closedBall_smul_eq_zero`: the first transverse moment of an even cross section
  vanishes whenever it exists.

## References

* R. Baier, Yu. L. Dokshitzer, A. H. Mueller, S. Peigné, D. Schiff, *Radiative energy loss of
  high energy quarks and gluons in a finite volume quark-gluon plasma*, Nucl. Phys. B 483 (1997)
  291.
* A. Accardi, F. Arleo, W. K. Brooks, D. D'Enterria, V. Muccifora, *Parton propagation and
  fragmentation in QCD matter*, Riv. Nuovo Cim. 32 (2009) 439, §3.
-/

public section

open MeasureTheory Metric Set Filter Real Topology

namespace EpsilonEridani
namespace Nuclear
namespace Medium
namespace Transport

/-- The **transverse-momentum diffusion coefficient** `qhat` of a medium of nucleon density `n`
whose single-scattering differential cross section in the transverse momentum transfer `q` is
`σ q`, with upper momentum-transfer cutoff `Λ`: the density times the second transverse moment
`∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q` of the cross section, that is, the mean squared transverse
momentum transferred per unit path length by transfers of size at most `Λ`. -/
noncomputable def qhat (n : ℝ) (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (Λ : ℝ) : ℝ :=
  n * ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q

variable {n : ℝ} {σ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Unfold `qhat` into the density times the truncated second transverse moment. -/
theorem qhat_def (n : ℝ) (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (Λ : ℝ) :
    qhat n σ Λ = n * ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q := (rfl)

/-- The empty medium transfers no transverse momentum. -/
@[simp]
theorem qhat_zero_left (σ : EuclideanSpace ℝ (Fin 2) → ℝ) (Λ : ℝ) : qhat 0 σ Λ = 0 := by
  simp [qhat_def]

/-- For a nonnegative density and cross section, `qhat` is nonnegative at every cutoff. -/
theorem qhat_nonneg (hn : 0 ≤ n) (hσ : 0 ≤ σ) (Λ : ℝ) : 0 ≤ qhat n σ Λ :=
  mul_nonneg hn <| setIntegral_nonneg measurableSet_closedBall fun q _ ↦
    mul_nonneg (sq_nonneg _) (hσ q)

/-- For a nonnegative density and cross section with locally integrable second moment, `qhat` is
nondecreasing in the cutoff. -/
theorem monotone_qhat (hn : 0 ≤ n) (hσ : 0 ≤ σ)
    (hloc : LocallyIntegrable fun q ↦ ‖q‖ ^ 2 * σ q) : Monotone (qhat n σ) := fun _ _ h ↦
  mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (hloc.integrableOn_isCompact (isCompact_closedBall _ _))
    (.of_forall fun q ↦ mul_nonneg (sq_nonneg _) (hσ q))
    (.of_forall fun _ hq ↦ closedBall_subset_closedBall h hq)) hn

/-- **Removing the cutoff.** When the second transverse moment of the cross section is integrable,
`qhat` converges, as the cutoff is removed, to the density times the full second moment. -/
theorem tendsto_qhat_atTop (n : ℝ) (hint : Integrable fun q ↦ ‖q‖ ^ 2 * σ q) :
    Tendsto (qhat n σ) atTop (𝓝 (n * ∫ q, ‖q‖ ^ 2 * σ q)) := by
  have hfun : qhat n σ = fun Λ ↦
      n * ∫ q, (closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ).indicator (fun q ↦ ‖q‖ ^ 2 * σ q) q :=
    funext fun Λ ↦ by rw [qhat_def, integral_indicator measurableSet_closedBall]
  rw [hfun]
  refine (tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖‖q‖ ^ 2 * σ q‖)
    (.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_closedBall)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) hint.norm
    (.of_forall fun q ↦ tendsto_const_nhds.congr' ?_)).const_mul n
  filter_upwards [eventually_ge_atTop ‖q‖] with Λ hΛ
  exact (indicator_of_mem (mem_closedBall_zero_iff.2 hΛ) (fun q ↦ ‖q‖ ^ 2 * σ q)).symm

/-- **Finite second moment for a tail faster than `‖q‖ ^ (-4)`.** A cross section whose second
moment is integrable on a disc of radius `R > 0`, and which is bounded by `C ‖q‖ ^ (-p)` with
`p > 4` beyond it, has an integrable second transverse moment; by `tendsto_qhat_atTop` the cutoff
of `qhat` can then be removed. -/
theorem integrable_sq_norm_mul_of_abs_le_rpow (hσ : AEStronglyMeasurable σ) {R C p : ℝ}
    (hR : 0 < R) (hp : 4 < p) (hball : IntegrableOn (fun q ↦ ‖q‖ ^ 2 * σ q) (closedBall 0 R))
    (hdecay : ∀ q, R < ‖q‖ → |σ q| ≤ C * ‖q‖ ^ (-p)) :
    Integrable fun q ↦ ‖q‖ ^ 2 * σ q := by
  -- Split the plane into the disc of radius `R` and its complement, where the integrand is
  -- dominated by `C ‖q‖ ^ (2 - p)`, integrable there since `2 - p < -2`.
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)]
  refine hball.union ?_
  have hbound : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 2) ↦ C * ‖q‖ ^ (2 - p))
      (closedBall 0 R)ᶜ :=
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).2
      (by simp only [finrank_euclideanSpace_fin]; push_cast; linarith)).const_mul C
  refine hbound.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hσ).restrict
    ((ae_restrict_iff' measurableSet_closedBall.compl).2 (.of_forall fun q hq ↦ ?_))
  have hq : R < ‖q‖ := by simpa using hq
  have hq0 : 0 < ‖q‖ := hR.trans hq
  rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
  calc ‖q‖ ^ 2 * |σ q| ≤ ‖q‖ ^ 2 * (C * ‖q‖ ^ (-p)) := by gcongr; exact hdecay q hq
    _ = C * ‖q‖ ^ (2 - p) := by
      rw [sub_eq_add_neg, rpow_add hq0, ← rpow_natCast]
      push_cast
      ring

/-- The radial lower bound used for the divergence: on the annulus `R < ‖q‖`, a tail
`c ‖q‖ ^ (-p)` with `p ≤ 4` contributes at least `c R ^ (4 - p) / ‖q‖ ^ 2` to the second
moment. -/
private theorem rpow_mul_le_sq_mul_rpow {R c p r : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hp : p ≤ 4)
    (hr : R < r) : c * R ^ (4 - p) * (r ^ 2)⁻¹ ≤ r ^ 2 * (c * r ^ (-p)) := by
  have hr0 : 0 < r := hR.trans hr
  have hpow : r ^ 2 * r ^ (-p) = r ^ (4 - p) * (r ^ 2)⁻¹ := by
    rw [← rpow_natCast, ← rpow_neg hr0.le, ← rpow_add hr0, ← rpow_add hr0]
    norm_num
    ring_nf
  rw [mul_left_comm, hpow, ← mul_assoc]
  gcongr

/-- **Divergence for a tail no faster than `‖q‖ ^ (-4)`.** For a positive density and a
nonnegative cross section with locally integrable second moment that is bounded below by
`c ‖q‖ ^ (-p)`, with `c > 0` and `p ≤ 4`, beyond some radius `R > 0`, `qhat` grows without bound as
the cutoff is removed. The borderline `p = 4` is the unscreened Coulomb tail; this divergence is
why the cutoff is an argument of `qhat`. -/
theorem tendsto_qhat_atTop_atTop_of_rpow_le (hn : 0 < n) (hσ : 0 ≤ σ)
    (hloc : LocallyIntegrable fun q ↦ ‖q‖ ^ 2 * σ q) {R c p : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hp : p ≤ 4) (hlow : ∀ q, R < ‖q‖ → c * ‖q‖ ^ (-p) ≤ σ q) :
    Tendsto (qhat n σ) atTop atTop := by
  set k := c * R ^ (4 - p)
  have hk0 : 0 < k := mul_pos hc (rpow_pos_of_pos hR _)
  -- For `Λ > R`, `qhat` dominates the contribution `2π n k log (Λ / R)` of the annulus
  -- `R < ‖q‖ ≤ Λ`, which grows without bound.
  have hlog : Tendsto (fun Λ ↦ n * ((2 * π) * (k * log (Λ / R)))) atTop atTop :=
    ((tendsto_log_atTop.comp (tendsto_id.atTop_div_const hR)).const_mul_atTop hk0
      |>.const_mul_atTop (by positivity)).const_mul_atTop hn
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_gt_atTop R] with Λ hΛ
  have hann : MeasurableSet (Ioc R Λ) := measurableSet_Ioc
  have hsub : ((‖·‖) ⁻¹' Ioc R Λ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 Λ :=
    fun q hq ↦ mem_closedBall_zero_iff.2 hq.2
  have hint := hloc.integrableOn_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ)
  have hradial : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 2) ↦ k * (‖q‖ ^ 2)⁻¹)
      ((‖·‖) ⁻¹' Ioc R Λ) := by
    refine (EuclideanSpace.integrableOn_preimage_norm_fun_norm_fin_two
      (f := fun r ↦ k * (r ^ 2)⁻¹) hann).2 ?_
    refine (ContinuousOn.integrableOn_Icc (a := R) (b := Λ) ?_).mono_set
      (inter_subset_right.trans Ioc_subset_Icc_self)
    exact continuousOn_id.smul (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
      fun r hr ↦ pow_ne_zero _ (hR.trans_le hr.1).ne'))
  rw [qhat_def]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  calc (2 * π) * (k * log (Λ / R))
      = ∫ q in (‖·‖) ⁻¹' Ioc R Λ, k * (‖q‖ ^ 2)⁻¹ := by
        rw [EuclideanSpace.setIntegral_preimage_norm_fun_norm_fin_two (fun r ↦ k * (r ^ 2)⁻¹) hann,
          inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR.le)), smul_eq_mul,
          ← intervalIntegral.integral_of_le hΛ.le, ← integral_inv_of_pos hR (hR.trans hΛ),
          ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hΛ.le] at hr
        have hr0 : r ≠ 0 := (hR.trans_le hr.1).ne'
        simp only [smul_eq_mul]
        field_simp
    _ ≤ ∫ q in (‖·‖) ⁻¹' Ioc R Λ, ‖q‖ ^ 2 * σ q :=
        setIntegral_mono_on hradial (hint.mono_set hsub) (measurable_norm hann) fun q hq ↦
          (rpow_mul_le_sq_mul_rpow hR hc.le hp hq.1).trans <| by
            gcongr; exact hlow q hq.1
    _ ≤ ∫ q in closedBall 0 Λ, ‖q‖ ^ 2 * σ q :=
        setIntegral_mono_set hint (.of_forall fun q ↦ mul_nonneg (sq_nonneg _) (hσ q))
          (.of_forall fun _ hq ↦ hsub hq)

/-! ### The screened Coulomb cross section -/

/-- An antiderivative of the radial second-moment integrand `a r ^ 3 / (r ^ 2 + μ ^ 2) ^ 2` of the
screened Coulomb cross section. -/
private theorem hasDerivAt_yukawa_antideriv (a : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (r : ℝ) :
    HasDerivAt (fun r ↦ a / 2 * (log (r ^ 2 + μ ^ 2) + μ ^ 2 / (r ^ 2 + μ ^ 2)))
      (r * (r ^ 2 * (a / (r ^ 2 + μ ^ 2) ^ 2))) r := by
  have hpos : 0 < r ^ 2 + μ ^ 2 := by positivity
  have hd : HasDerivAt (fun r ↦ r ^ 2 + μ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (μ ^ 2)
  convert ((hd.log hpos.ne').add ((hasDerivAt_const r (μ ^ 2)).div hd hpos.ne')).const_mul
    (a / 2) using 1
  field_simp
  ring

/-- **`qhat` of the screened Coulomb cross section.** For the cross section
`a / (‖q‖ ^ 2 + μ ^ 2) ^ 2` with screening mass `μ ≠ 0` and a cutoff `Λ ≥ 0`, `qhat` is
`n a π (log (1 + Λ ^ 2 / μ ^ 2) - Λ ^ 2 / (Λ ^ 2 + μ ^ 2))`. -/
theorem qhat_yukawa (n a : ℝ) {μ Λ : ℝ} (hμ : μ ≠ 0) (hΛ : 0 ≤ Λ) :
    qhat n (fun q ↦ a / (‖q‖ ^ 2 + μ ^ 2) ^ 2) Λ =
      n * a * π * (log (1 + Λ ^ 2 / μ ^ 2) - Λ ^ 2 / (Λ ^ 2 + μ ^ 2)) := by
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ = (‖·‖) ⁻¹' Iic Λ := by
    ext q; simp
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [qhat_def, hball, EuclideanSpace.setIntegral_preimage_norm_fun_norm_fin_two
    (fun r ↦ r ^ 2 * (a / (r ^ 2 + μ ^ 2) ^ 2)) measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hΛ, smul_eq_mul]
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_yukawa_antideriv a hμ r)
      (Continuous.intervalIntegrable (continuous_id.mul ((continuous_pow 2).mul
        (continuous_const.div ((continuous_pow 2).add continuous_const |>.pow 2)
          fun r ↦ pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg r) hμ2).ne'))) _ _),
    one_add_div hμ2.ne', log_div (by positivity) hμ2.ne']
  have hΛμ : Λ ^ 2 + μ ^ 2 ≠ 0 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, div_self hμ2.ne']
  field_simp
  rw [add_comm (μ ^ 2) (Λ ^ 2)]
  ring

/-- **The Coulomb logarithm.** As the cutoff is removed, `qhat` of the screened Coulomb cross
section differs from `n a π (2 log (Λ / |μ|) - 1)` by a term tending to `0`: the logarithm of
the ratio of the cutoff to the screening mass carries the whole divergence. -/
theorem tendsto_qhat_yukawa_sub_coulombLog (n a : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun Λ ↦ qhat n (fun q ↦ a / (‖q‖ ^ 2 + μ ^ 2) ^ 2) Λ -
      n * a * π * (2 * log (Λ / |μ|) - 1)) atTop (𝓝 0) := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  -- For `Λ > 0` the difference is `n a π (log (1 + μ ^ 2 / Λ ^ 2) + μ ^ 2 / (Λ ^ 2 + μ ^ 2))`.
  have hsq : Tendsto (fun Λ : ℝ ↦ Λ ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h₁ : Tendsto (fun Λ : ℝ ↦ μ ^ 2 / Λ ^ 2) atTop (𝓝 0) := hsq.const_div_atTop _
  have h₂ : Tendsto (fun Λ : ℝ ↦ μ ^ 2 / (Λ ^ 2 + μ ^ 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ hsq).const_div_atTop _
  have hlim : Tendsto (fun Λ : ℝ ↦ n * a * π * (log (1 + μ ^ 2 / Λ ^ 2) + μ ^ 2 / (Λ ^ 2 + μ ^ 2)))
      atTop (𝓝 0) := by
    have hlog := ((continuousAt_const.add continuousAt_id).log (by norm_num) :
      ContinuousAt (fun x : ℝ ↦ log (1 + x)) 0).tendsto.comp h₁
    simpa using (hlog.add h₂).const_mul (n * a * π)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have hsplit : 1 + Λ ^ 2 / μ ^ 2 = (Λ / |μ|) ^ 2 * (1 + μ ^ 2 / Λ ^ 2) := by
    rw [div_pow, sq_abs]
    field_simp
    ring
  have hlog : log (1 + Λ ^ 2 / μ ^ 2) = 2 * log (Λ / |μ|) + log (1 + μ ^ 2 / Λ ^ 2) := by
    rw [hsplit, log_mul (by positivity) (by positivity), log_pow]
    push_cast
    ring
  have hfrac : Λ ^ 2 / (Λ ^ 2 + μ ^ 2) = 1 - μ ^ 2 / (Λ ^ 2 + μ ^ 2) := by
    field_simp
    ring
  rw [qhat_yukawa n a hμ hΛ.le, hlog, hfrac]
  ring

/-- The screened Coulomb `qhat` diverges as the cutoff is removed, for a positive density and
normalisation. This is the borderline case `p = 4` of `tendsto_qhat_atTop_atTop_of_rpow_le`. -/
theorem tendsto_qhat_yukawa_atTop (hn : 0 < n) {a μ : ℝ} (ha : 0 < a) (hμ : μ ≠ 0) :
    Tendsto (qhat n fun q ↦ a / (‖q‖ ^ 2 + μ ^ 2) ^ 2) atTop atTop := by
  refine tendsto_qhat_atTop_atTop_of_rpow_le hn (fun q ↦ by positivity)
    (Continuous.locallyIntegrable ((continuous_norm.pow 2).mul (continuous_const.div
      ((continuous_norm.pow 2).add continuous_const |>.pow 2) fun q ↦ by positivity)))
    (abs_pos.2 hμ)
    (by positivity : (0 : ℝ) < a / 4) le_rfl fun q hq ↦ ?_
  -- Beyond `|μ|`, `‖q‖ ^ 2 + μ ^ 2 ≤ 2 ‖q‖ ^ 2`.
  have hq0 : 0 < ‖q‖ := (abs_pos.2 hμ).trans hq
  have hμq : μ ^ 2 ≤ ‖q‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg μ) hq.le 2
  have h2 : (‖q‖ ^ 2 + μ ^ 2) ^ 2 ≤ (2 * ‖q‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [rpow_neg hq0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast, ← div_eq_mul_inv]
  rw [div_div, div_le_div_iff_of_pos_left ha (by positivity) (by positivity)]
  push_cast
  linarith

/-- At a fixed positive cutoff, the screened Coulomb `qhat` diverges as the screening mass goes to
zero, for a positive density and normalisation: the unscreened cross section is also divergent at
small momentum transfer. -/
theorem tendsto_qhat_yukawa_nhdsGT_zero (hn : 0 < n) {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) :
    Tendsto (fun μ ↦ qhat n (fun q ↦ a / (‖q‖ ^ 2 + μ ^ 2) ^ 2) Λ) (𝓝[>] 0) atTop := by
  have hsq : Tendsto (fun μ : ℝ ↦ μ ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun μ (hμ : 0 < μ) ↦ pow_pos hμ 2)
  -- `log (1 + Λ ^ 2 / μ ^ 2) → ∞`, while the subtracted ratio stays at most `1`.
  have hdiv : Tendsto (fun μ : ℝ ↦ Λ ^ 2 / μ ^ 2) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (pow_pos hΛ 2)
  have hlog : Tendsto (fun μ : ℝ ↦ log (1 + Λ ^ 2 / μ ^ 2)) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 hdiv)
  have hmain : Tendsto (fun μ : ℝ ↦ n * a * π * (log (1 + Λ ^ 2 / μ ^ 2) - 1)) (𝓝[>] 0) atTop :=
    (tendsto_atTop_add_const_right _ (-1) hlog).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hmain
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  rw [qhat_yukawa n a hμ.ne' hΛ.le]
  gcongr
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg μ]

/-! ### The first transverse moment -/

/-- **No transverse drag.** For a cross section even under `q ↦ -q`, in particular an
azimuthally symmetric one, the integral `∫ q in closedBall 0 Λ, σ q • q` is zero at every cutoff.

No integrability hypothesis is needed, as for `MeasureTheory.integral_eq_zero_of_odd`. When
`σ q • q` is integrable on the ball this says the first transverse moment exists and vanishes, so
the leading effect of the medium on the transverse momentum is diffusive. When it is not
integrable the first moment does not exist, and the equation holds only because Lean assigns the
value `0` to a non-integrable Bochner integral; it then carries no physical content. -/
theorem setIntegral_closedBall_smul_eq_zero (hσ : ∀ q, σ (-q) = σ q) (Λ : ℝ) :
    ∫ q in closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ, σ q • q = 0 := by
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_eq_zero_of_odd fun q ↦ ?_
  by_cases hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ
  · have hq' : -q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ := by
      simpa [mem_closedBall_zero_iff] using hq
    simp [indicator_of_mem hq, indicator_of_mem hq', hσ]
  · have hq' : -q ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ := by
      simpa [mem_closedBall_zero_iff] using hq
    simp [indicator_of_notMem hq, indicator_of_notMem hq']

end Transport
end Medium
end Nuclear
end EpsilonEridani
