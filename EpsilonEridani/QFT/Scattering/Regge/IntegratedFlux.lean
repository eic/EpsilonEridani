/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.TIntegration
public import EpsilonEridani.QFT.Scattering.Regge.Flux
public import Mathlib.Analysis.Calculus.ParametricIntegral
import EpsilonEridani.Mathematics.MeasureTheory.Integral.WeightedMoments

/-!
# The Regge flux integrated over the momentum transfer

The flux `f(ξ, t) = N R(t) ξ ^ (1 - 2 α(t))` of a trajectory `α` is, at fixed `t`, the power
`2 α(t) - 1` of `1/ξ`. Its integral over a range `[tLo, tHi]` of momentum transfer superposes powers
with different exponents. This file computes the resulting dependence on `ξ`.

* The effective exponent of the integrated flux is the average of `2 α(t) - 1` over `t`, weighted by
  the flux at that `ξ` (`effectiveExponent_tIntegrate_reggeFlux`). For a linear trajectory, where
  the integrated flux does not vanish, it is `2 α₀ - 1 + 2 α' ⟨t⟩`, with `⟨t⟩` the flux-weighted
  mean momentum transfer (`effectiveExponent_tIntegrate_reggeFlux_linearTrajectory`).
* For a positive flux and an increasing trajectory it lies strictly between the values of
  `2 α(t) - 1` at the ends of the range (`effectiveExponent_tIntegrate_reggeFlux_mem_Ioo`). In
  particular a positive flux of a linear trajectory with `α' > 0`, integrated over a range in
  `t ≤ 0`, has an effective exponent strictly below `2 α₀ - 1`
  (`effectiveExponent_tIntegrate_reggeFlux_linearTrajectory_lt`): the intercept cannot be read off
  the exponent of the integrated flux without a correction for `α'`.
* The integrated flux is not itself a power: for a positive flux and a continuous trajectory that is
  not constant on the range, it is not a multiple of a single power of `ξ` on any interval of
  positive `ξ` (`not_exists_tIntegrate_reggeFlux_eq_const_mul_rpow`).
* For the exponential residue `e^{-B_R |t|}`, a linear trajectory and a range in `t ≤ 0`, the
  integrated flux and its effective exponent are computed in closed form where the slope
  `B_R + 2 α' log (1/ξ)` does not vanish (`tIntegrate_reggeFlux_expProfile`,
  `effectiveExponent_tIntegrate_reggeFlux_expProfile`).

These are statements about the flux alone. That a `t`-integrated diffractive structure function has
the `ξ`-dependence of the integrated flux requires collinear factorisation and the Regge
factorisation of the diffractive parton distributions, and is not claimed here.

## References

* G. Ingelman and P. E. Schlein, *Jet structure in high mass diffractive scattering*, Phys. Lett. B
  **152** (1985) 256.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, for the exponential residue and the
  integration of the flux over `t`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Regge

open Filter MeasureTheory Set Topology
open EpsilonEridani.QFT.Scattering.DIS.Diffractive

variable {N : ℝ} {R α : ℝ → ℝ} {ξ tLo tHi : ℝ}

/-! ## The integrated flux and its derivative -/

/-- For `ξ > 0` and a trajectory continuous on the range of `t`, the flux is integrable there when
the residue is. -/
theorem integrableOn_reggeFlux (hR : IntegrableOn R (Icc tLo tHi))
    (hα : ContinuousOn α (Icc tLo tHi)) (hξ : 0 < ξ) :
    IntegrableOn (reggeFlux N R α ξ) (Icc tLo tHi) := by
  have hpow : ContinuousOn (fun t => ξ ^ (1 - 2 * α t)) (Icc tLo tHi) :=
    continuousOn_const.rpow (continuousOn_const.sub (continuousOn_const.mul hα))
      fun _ _ => Or.inl hξ.ne'
  have hNR : IntegrableOn (fun t => N * R t) (Icc tLo tHi) := hR.const_mul N
  exact (hNR.mul_continuousOn hpow isCompact_Icc).congr_fun
    (fun t _ => (reggeFlux_def N R α ξ t).symm) measurableSet_Icc

/-- The `ξ`-derivative of the integrated flux, taken under the integral. -/
theorem hasDerivAt_tIntegrate_reggeFlux (hR : IntegrableOn R (Icc tLo tHi))
    (hα : ContinuousOn α (Icc tLo tHi)) (hξ : 0 < ξ) :
    HasDerivAt (fun ξ => tIntegrate tLo tHi (reggeFlux N R α ξ))
      (-(ξ⁻¹ * tIntegrate tLo tHi fun t => (2 * α t - 1) * reggeFlux N R α ξ t)) ξ := by
  have hpos : ∀ x ∈ Icc (ξ / 2) (2 * ξ), 0 < x := fun x hx => by linarith [hx.1]
  -- on a compact neighbourhood of `ξ` the derivative is at most a constant times the residue
  have hcont : ContinuousOn (fun z : ℝ × ℝ => z.1⁻¹ * ((2 * α z.2 - 1) * z.1 ^ (1 - 2 * α z.2)))
      (Icc (ξ / 2) (2 * ξ) ×ˢ Icc tLo tHi) := by
    have hα' : ContinuousOn (fun z : ℝ × ℝ => α z.2) (Icc (ξ / 2) (2 * ξ) ×ˢ Icc tLo tHi) :=
      hα.comp continuousOn_snd fun z hz => hz.2
    have hne : ∀ z ∈ Icc (ξ / 2) (2 * ξ) ×ˢ Icc tLo tHi, z.1 ≠ 0 := fun z hz => (hpos _ hz.1).ne'
    exact (continuousOn_fst.inv₀ hne).mul (((continuousOn_const.mul hα').sub continuousOn_const).mul
      (continuousOn_fst.rpow (continuousOn_const.sub (continuousOn_const.mul hα'))
        fun z hz => Or.inl (hne z hz)))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc tLo tHi)) (F := fun x t => reggeFlux N R α x t)
    (F' := fun x t => -(x⁻¹ * ((2 * α t - 1) * reggeFlux N R α x t)))
    (bound := fun t => ‖N * R t‖ * C) (Icc_mem_nhds (by linarith) (by linarith))
    ((lt_mem_nhds hξ).mono fun x hx => (integrableOn_reggeFlux hR hα hx).aestronglyMeasurable)
    (integrableOn_reggeFlux hR hα hξ)
    (((integrableOn_reggeFlux hR hα hξ).continuousOn_mul
      ((continuousOn_const.mul hα).sub continuousOn_const) isCompact_Icc).const_mul
        ξ⁻¹).neg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => ?_)
    ((hR.const_mul N).norm.mul_const C)
    (.of_forall fun t x hx => hasDerivAt_reggeFlux (hpos x hx))).2
  · simpa only [tIntegrate_def, integral_neg, integral_const_mul] using hderiv
  · calc ‖-(x⁻¹ * ((2 * α t - 1) * reggeFlux N R α x t))‖
        = ‖N * R t‖ * ‖x⁻¹ * ((2 * α t - 1) * x ^ (1 - 2 * α t))‖ := by
          rw [← norm_mul, norm_neg, reggeFlux_def]
          congr 1
          ring
      _ ≤ ‖N * R t‖ * C := by
          gcongr
          exact hC (x, t) ⟨hx, ht⟩

/-! ## The effective exponent -/

/-- The effective exponent of the integrated flux is the flux-weighted average over `t` of the
exponent `2 α(t) - 1` at fixed `t`. -/
theorem effectiveExponent_tIntegrate_reggeFlux (hR : IntegrableOn R (Icc tLo tHi))
    (hα : ContinuousOn α (Icc tLo tHi)) (hξ : 0 < ξ) :
    effectiveExponent (fun ξ => tIntegrate tLo tHi (reggeFlux N R α ξ)) ξ =
      tIntegrate tLo tHi
        fun t => (2 * α t - 1) * tNormalize tLo tHi (reggeFlux N R α ξ) t := by
  rw [(hasDerivAt_tIntegrate_reggeFlux hR hα hξ).effectiveExponent_eq]
  simp only [tNormalize_apply, ← mul_div_assoc, tIntegrate_div_const]
  field_simp

/-- For a linear trajectory, where the integrated flux does not vanish, its effective exponent is
`2 α₀ - 1 + 2 α' ⟨t⟩`, where `⟨t⟩` is the flux-weighted mean momentum transfer over the range. -/
theorem effectiveExponent_tIntegrate_reggeFlux_linearTrajectory {α₀ α' : ℝ}
    (hR : IntegrableOn R (Icc tLo tHi)) (hξ : 0 < ξ)
    (h₀ : tIntegrate tLo tHi (reggeFlux N R (linearTrajectory α₀ α') ξ) ≠ 0) :
    effectiveExponent
        (fun ξ => tIntegrate tLo tHi (reggeFlux N R (linearTrajectory α₀ α') ξ)) ξ =
      2 * α₀ - 1 + 2 * α' * tIntegrate tLo tHi
        fun t => t * tNormalize tLo tHi (reggeFlux N R (linearTrajectory α₀ α') ξ) t := by
  have hα := (continuous_linearTrajectory α₀ α').continuousOn (s := Icc tLo tHi)
  have hψ : IntegrableOn (tNormalize tLo tHi (reggeFlux N R (linearTrajectory α₀ α') ξ))
      (Icc tLo tHi) := integrableOn_tNormalize (integrableOn_reggeFlux hR hα hξ)
  have hone := tIntegrate_tNormalize_eq_one _ _ _ h₀
  rw [effectiveExponent_tIntegrate_reggeFlux hR hα hξ]
  set ψ := tNormalize tLo tHi (reggeFlux N R (linearTrajectory α₀ α') ξ)
  have htψ : IntegrableOn (fun t => t * ψ t) (Icc tLo tHi) :=
    hψ.continuousOn_mul continuousOn_id isCompact_Icc
  have hsplit : ∀ t, (2 * linearTrajectory α₀ α' t - 1) * ψ t =
      (2 * α₀ - 1) * ψ t + 2 * α' * (t * ψ t) := fun t => by
    rw [linearTrajectory_apply]
    ring
  simp only [hsplit]
  rw [tIntegrate_add (hψ.const_mul _) (htψ.const_mul _), tIntegrate_const_mul,
    tIntegrate_const_mul, hone, mul_one]

/-- For a strictly increasing trajectory and a positive flux, the effective exponent of the
integrated flux lies strictly between the fixed-`t` exponents at the two ends of the range. -/
theorem effectiveExponent_tIntegrate_reggeFlux_mem_Ioo (hN : 0 < N)
    (hR : IntegrableOn R (Icc tLo tHi)) (hR₀ : ∀ t ∈ Ioo tLo tHi, 0 < R t)
    (hα : ContinuousOn α (Icc tLo tHi)) (hα' : StrictMonoOn α (Icc tLo tHi)) (h : tLo < tHi)
    (hξ : 0 < ξ) :
    effectiveExponent (fun ξ => tIntegrate tLo tHi (reggeFlux N R α ξ)) ξ ∈
      Ioo (2 * α tLo - 1) (2 * α tHi - 1) := by
  have hφ := integrableOn_reggeFlux (N := N) hR hα hξ
  have hφ₀ : ∀ t ∈ Ioo tLo tHi, 0 < reggeFlux N R α ξ t := fun t ht =>
    reggeFlux_pos hN (hR₀ t ht) hξ
  have hI := tIntegrate_pos hφ hφ₀ h
  have hψ : IntegrableOn (tNormalize tLo tHi (reggeFlux N R α ξ)) (Icc tLo tHi) :=
    integrableOn_tNormalize hφ
  have hψ₀ : ∀ t ∈ Ioo tLo tHi, 0 < tNormalize tLo tHi (reggeFlux N R α ξ) t := fun t ht => by
    rw [tNormalize_apply]
    exact div_pos (hφ₀ t ht) hI
  have hαψ : IntegrableOn
      (fun t => (2 * α t - 1) * tNormalize tLo tHi (reggeFlux N R α ξ) t) (Icc tLo tHi) :=
    hψ.continuousOn_mul ((continuousOn_const.mul hα).sub continuousOn_const) isCompact_Icc
  -- a constant is its own average, so both bounds compare averages of ordered functions
  have havg : ∀ c : ℝ, tIntegrate tLo tHi
      (fun t => c * tNormalize tLo tHi (reggeFlux N R α ξ) t) = c := fun c => by
    rw [tIntegrate_const_mul, tIntegrate_tNormalize_eq_one _ _ _ hI.ne', mul_one]
  rw [effectiveExponent_tIntegrate_reggeFlux hR hα hξ]
  constructor
  · rw [← havg (2 * α tLo - 1)]
    refine tIntegrate_lt_tIntegrate (hψ.const_mul _) hαψ (fun t ht => ?_) h
    have := hα' (left_mem_Icc.2 h.le) (Ioo_subset_Icc_self ht) ht.1
    exact mul_lt_mul_of_pos_right (by linarith) (hψ₀ t ht)
  · rw [← havg (2 * α tHi - 1)]
    refine tIntegrate_lt_tIntegrate hαψ (hψ.const_mul _) (fun t ht => ?_) h
    have := hα' (Ioo_subset_Icc_self ht) (right_mem_Icc.2 h.le) ht.2
    exact mul_lt_mul_of_pos_right (by linarith) (hψ₀ t ht)

/-- **The effective exponent of the `t`-integrated flux is not `2 α₀ - 1`.** For a linear
trajectory with `α' > 0` and a positive flux, integrated over a range in `t ≤ 0`, it is strictly
smaller, at every `ξ`. -/
theorem effectiveExponent_tIntegrate_reggeFlux_linearTrajectory_lt {α₀ α' : ℝ} (hN : 0 < N)
    (hR : IntegrableOn R (Icc tLo tHi)) (hR₀ : ∀ t ∈ Ioo tLo tHi, 0 < R t) (hα' : 0 < α')
    (h : tLo < tHi) (hHi : tHi ≤ 0) (hξ : 0 < ξ) :
    effectiveExponent
        (fun ξ => tIntegrate tLo tHi (reggeFlux N R (linearTrajectory α₀ α') ξ)) ξ <
      2 * α₀ - 1 := by
  have hmono := strictMono_linearTrajectory α₀ hα'
  refine (effectiveExponent_tIntegrate_reggeFlux_mem_Ioo hN hR hR₀
    (continuous_linearTrajectory α₀ α').continuousOn (hmono.strictMonoOn _) h hξ).2.trans_le ?_
  have := hmono.monotone hHi
  rw [linearTrajectory_apply_zero] at this
  linarith

/-- For a positive flux (`N > 0`, and `R > 0` on the interior of the range of `t`) and a continuous
trajectory that is not constant on the range of `t`, the integrated flux is not a multiple of a
single power of `ξ` on any interval `a < ξ < b` with `0 ≤ a < b`. -/
theorem not_exists_tIntegrate_reggeFlux_eq_const_mul_rpow {a b : ℝ} (hN : 0 < N)
    (hR : IntegrableOn R (Icc tLo tHi)) (hR₀ : ∀ t ∈ Ioo tLo tHi, 0 < R t)
    (hα : ContinuousOn α (Icc tLo tHi)) (hα' : ∃ s ∈ Icc tLo tHi, ∃ t ∈ Icc tLo tHi, α s ≠ α t)
    (ha : 0 ≤ a) (hab : a < b) :
    ¬∃ C p : ℝ, ∀ ξ ∈ Ioo a b, tIntegrate tLo tHi (reggeFlux N R α ξ) = C * ξ ^ p := by
  rintro ⟨C, p, hCp⟩
  -- choose `ξ₀` and `r < 1` such that `ξ₀`, `ξ₀ r` and `ξ₀ r²` lie in the interval
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_Ioo.2 hab
  have hξ₀' : 0 < ξ₀ := ha.trans_lt hξ₀.1
  obtain ⟨c, hc, hc₁⟩ := exists_between ((div_lt_one hξ₀').2 hξ₀.1)
  have hc₀ : 0 < c := (div_nonneg ha hξ₀'.le).trans_lt hc
  obtain ⟨r, hr₀, hr₁, hr₂⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ a < ξ₀ * r ^ 2 := by
    refine ⟨√c, Real.sqrt_pos.2 hc₀, (Real.sqrt_lt' one_pos).2 (by simpa using hc₁), ?_⟩
    rwa [Real.sq_sqrt hc₀.le, ← div_lt_iff₀' hξ₀']
  have hrange : ∀ n ≤ 2, ξ₀ * r ^ n ∈ Ioo a b := fun n hn =>
    ⟨hr₂.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀.le hr₁.le hn) hξ₀'.le),
      (mul_le_of_le_one_right hξ₀'.le (pow_le_one₀ hr₀.le hr₁.le)).trans_lt hξ₀.2⟩
  -- a pure power makes the first three moments of `g = r ^ (1 - 2 α - p)` against the flux at `ξ₀`
  -- coincide
  have hmom : ∀ n ≤ 2, ∫ t in Icc tLo tHi,
      reggeFlux N R α ξ₀ t * (r ^ (1 - 2 * α t - p)) ^ n = C * ξ₀ ^ p := by
    intro n hn
    have hrn : 0 < r ^ n := pow_pos hr₀ n
    have hrp : (r ^ n) ^ p ≠ 0 := (Real.rpow_pos_of_pos hrn p).ne'
    have hflux : (fun t => reggeFlux N R α ξ₀ t * (r ^ (1 - 2 * α t - p)) ^ n) =
        fun t => ((r ^ n) ^ p)⁻¹ * reggeFlux N R α (ξ₀ * r ^ n) t := by
      funext t
      rw [reggeFlux_def, reggeFlux_def, Real.rpow_pow_comm hr₀.le, Real.rpow_sub hrn,
        Real.mul_rpow hξ₀'.le hrn.le]
      ring
    rw [← tIntegrate_def, hflux, tIntegrate_const_mul, hCp _ (hrange n hn),
      Real.mul_rpow hξ₀'.le hrn.le]
    field_simp
  have hg : ContinuousOn (fun t => r ^ (1 - 2 * α t - p)) (Icc tLo tHi) :=
    continuousOn_const.rpow (by fun_prop) fun _ _ => Or.inl hr₀.ne'
  have hφ := integrableOn_reggeFlux (N := N) hR hα hξ₀'
  have hint : ∀ n : ℕ, Integrable (fun t => reggeFlux N R α ξ₀ t * (r ^ (1 - 2 * α t - p)) ^ n)
      (volume.restrict (Icc tLo tHi)) := fun n => hφ.mul_continuousOn (hg.pow n) isCompact_Icc
  have hmem : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), t ∈ Ioo tLo tHi := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have h₀ : ∫ t in Icc tLo tHi, reggeFlux N R α ξ₀ t = C * ξ₀ ^ p := by
    simpa only [pow_zero, mul_one] using hmom 0 zero_le_two
  have hae : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), r ^ (1 - 2 * α t - p) = 1 :=
    ae_eq_one_of_integral_mul_eq (hmem.mono fun t ht => reggeFlux_pos hN (hR₀ t ht) hξ₀') hφ
      (by simpa only [pow_one] using hint 1) (hint 2)
      (by simpa only [pow_one, h₀] using hmom 1 one_le_two) (by rw [hmom 2 le_rfl, h₀])
  obtain ⟨s, hs, t, ht, hst⟩ := hα'
  have hne : tLo ≠ tHi := by
    rintro rfl
    exact hst (by rw [Icc_self] at hs ht; rw [hs, ht])
  -- by continuity `g = 1` on the whole range, so the trajectory is constant there
  have hexp : ∀ u ∈ Icc tLo tHi, 1 - 2 * α u - p = 0 := fun u hu => by
    have hone := congrArg Real.log
      (Measure.eqOn_Icc_of_ae_eq volume hne hae hg continuousOn_const hu)
    simp only [Real.log_rpow hr₀, Real.log_one] at hone
    exact (mul_eq_zero.1 hone).resolve_right (Real.log_neg hr₀ hr₁).ne
  exact hst (by linarith [hexp s hs, hexp t ht])

/-! ## The exponential residue -/

section Exponential

variable {α₀ α' B : ℝ}

/-- With the exponential residue `e^{-B |t|}` and a linear trajectory, the flux at fixed `ξ` is an
exponential in `t ≤ 0` with the `ξ`-dependent slope `B + 2 α' log (1/ξ)`. -/
theorem reggeFlux_expProfile_linearTrajectory {t : ℝ} (ht : t ≤ 0) (hξ : 0 < ξ) :
    reggeFlux N (expProfile B) (linearTrajectory α₀ α') ξ t =
      N * ξ ^ (1 - 2 * α₀) * expProfile (B + 2 * α' * Real.log ξ⁻¹) t := by
  rw [reggeFlux_def, expProfile_of_nonpos ht, expProfile_of_nonpos ht, linearTrajectory_apply,
    Real.rpow_def_of_pos hξ, Real.rpow_def_of_pos hξ, mul_assoc, mul_assoc, ← Real.exp_add,
    ← Real.exp_add, Real.log_inv]
  congr 2
  ring

/-- The integrated flux of the exponential residue in closed form, for a linear trajectory and a
range in `t ≤ 0`, where the slope `B + 2 α' log (1/ξ)` does not vanish. -/
theorem tIntegrate_reggeFlux_expProfile (h : tLo ≤ tHi) (hHi : tHi ≤ 0) (hξ : 0 < ξ)
    (hB : B + 2 * α' * Real.log ξ⁻¹ ≠ 0) :
    tIntegrate tLo tHi (reggeFlux N (expProfile B) (linearTrajectory α₀ α') ξ) =
      N * ξ ^ (1 - 2 * α₀) * ((Real.exp ((B + 2 * α' * Real.log ξ⁻¹) * tHi) -
        Real.exp ((B + 2 * α' * Real.log ξ⁻¹) * tLo)) / (B + 2 * α' * Real.log ξ⁻¹)) := by
  rw [← tIntegrate_expProfile hB h hHi]
  exact tIntegrate_eq_const_mul_of_eqOn fun t ht =>
    reggeFlux_expProfile_linearTrajectory (ht.2.trans hHi) hξ

/-- The effective exponent of the integrated flux of the exponential residue, for a linear
trajectory and a range of positive length in `t ≤ 0`, in closed form in terms of the `ξ`-dependent
slope `b = B + 2 α' log (1/ξ)`, where `b` does not vanish. The bracket is the mean momentum transfer
of the profile `e^{b t}` over the range. -/
theorem effectiveExponent_tIntegrate_reggeFlux_expProfile {b : ℝ} (hN : N ≠ 0) (h : tLo < tHi)
    (hHi : tHi ≤ 0) (hξ : 0 < ξ) (hb : b = B + 2 * α' * Real.log ξ⁻¹) (hb₀ : b ≠ 0) :
    effectiveExponent
        (fun ξ => tIntegrate tLo tHi (reggeFlux N (expProfile B) (linearTrajectory α₀ α') ξ)) ξ =
      2 * α₀ - 1 + 2 * α' * ((tHi * Real.exp (b * tHi) - tLo * Real.exp (b * tLo)) /
        (Real.exp (b * tHi) - Real.exp (b * tLo)) - 1 / b) := by
  have hbξ : HasDerivAt (fun ξ => B + 2 * α' * Real.log ξ⁻¹) (-(2 * α' * ξ⁻¹)) ξ := by
    simpa only [Real.log_inv, mul_neg, neg_mul] using
      ((Real.hasDerivAt_log hξ.ne').const_mul (-(2 * α'))).const_add B
  have hclosed : (fun ξ => tIntegrate tLo tHi
      (reggeFlux N (expProfile B) (linearTrajectory α₀ α') ξ)) =ᶠ[𝓝 ξ] fun ξ =>
        N * ξ ^ (1 - 2 * α₀) * ((Real.exp ((B + 2 * α' * Real.log ξ⁻¹) * tHi) -
          Real.exp ((B + 2 * α' * Real.log ξ⁻¹) * tLo)) / (B + 2 * α' * Real.log ξ⁻¹)) := by
    filter_upwards [lt_mem_nhds hξ, hbξ.continuousAt.eventually_ne (hb ▸ hb₀)] with x hx hbx
    exact tIntegrate_reggeFlux_expProfile h.le hHi hx hbx
  have hden : Real.exp (b * tHi) - Real.exp (b * tLo) ≠ 0 := by
    rw [sub_ne_zero, Ne, Real.exp_eq_exp, mul_right_inj' hb₀]
    exact h.ne'
  have hquot := ((hbξ.mul_const tHi).exp.fun_sub (hbξ.mul_const tLo).exp).fun_div hbξ (hb ▸ hb₀)
  have hpow := (Real.hasDerivAt_rpow_const (p := 1 - 2 * α₀) (Or.inl hξ.ne')).const_mul N
  have hpow₀ : N * ξ ^ (1 - 2 * α₀) ≠ 0 := mul_ne_zero hN (Real.rpow_pos_of_pos hξ _).ne'
  rw [effectiveExponent_congr hclosed, effectiveExponent_mul (f := fun ξ => N * ξ ^ (1 - 2 * α₀))
    hpow₀ (hb ▸ div_ne_zero hden hb₀) hpow.differentiableAt hquot.differentiableAt,
    effectiveExponent_const_mul hN,
    effectiveExponent_rpow hξ, hquot.effectiveExponent_eq, ← hb]
  field_simp
  ring

end Exponential

end EpsilonEridani.QFT.Scattering.Regge
