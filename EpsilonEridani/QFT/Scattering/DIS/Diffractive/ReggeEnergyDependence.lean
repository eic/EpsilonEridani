/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.ReggeFactorization
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.IntegratedStructureFunctions
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Basic
public import EpsilonEridani.QFT.Scattering.Regge.Flux
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The energy dependence of `t`-integrated diffraction in the Regge form

If the diffractive parton distributions are Regge-factorised with the flux
`f(ξ, t) = N R(t) ξ ^ (1 - 2 α(t))` of a trajectory `α`, then at fixed `β` and `Q²` the
`ξ`-dependence of `F₂^{D(3)}`, the integral of `F₂^{D(4)}` over a range `[tLo, tHi]` of momentum
transfer, is that of the integrated flux. This file proves this and computes the dependence.

At fixed `t` the flux is the power `2 α(t) - 1` of `1/ξ`. The integral over `t` superposes powers
with different exponents.

* The effective exponent of the integrated flux is the average of `2 α(t) - 1` over `t`, weighted by
  the flux at that `ξ` (`effectiveExponent_tIntegrate_reggeFlux`). For a linear trajectory it is
  `2 α₀ - 1 + 2 α' ⟨t⟩`, with `⟨t⟩` the flux-weighted mean momentum transfer
  (`effectiveExponent_tIntegrate_reggeFlux_linearTrajectory`).
* For an increasing trajectory it lies strictly between the values of `2 α(t) - 1` at the ends of
  the range (`effectiveExponent_tIntegrate_reggeFlux_mem_Ioo`). In particular a linear trajectory
  with `α' > 0`, integrated over a range in `t ≤ 0`, has an effective exponent strictly below
  `2 α₀ - 1` (`effectiveExponent_tIntegrate_reggeFlux_linearTrajectory_lt`): the intercept cannot be
  read off a `t`-integrated measurement without a correction for `α'`.
* The integrated flux is not itself a power: when the trajectory is injective on the range, it is
  not a multiple of any single power of `ξ` on `0 < ξ < 1`
  (`not_exists_tIntegrate_reggeFlux_eq_const_mul_rpow`).
* For the exponential residue `e^{-B_R |t|}` the integrated flux and its effective exponent are
  computed in closed form (`tIntegrate_reggeFlux_expProfile`,
  `effectiveExponent_tIntegrate_reggeFlux_expProfile`).

`effectiveExponent_F2D3_eq` transfers these statements to `F₂^{D(3)}` along a family of events with
varying `ξ` at fixed `β` and `Q²`. It has two physical hypotheses, neither of which is proved here.
One is the collinear factorisation formula for `F₂^{D(4)}`, with coefficient functions that do not
depend on `ξ` and `t`. The other is the Regge factorisation of the diffractive parton distributions,
`Particles.Parton.Diffractive.IsReggeFactorized`, which does not follow from the first. That
`F₂^{D(4)}` is the flux times a function of `β` and `Q²` is a consequence of the two.

## References

* G. Ingelman and P. E. Schlein, *Jet structure in high mass diffractive scattering*, Phys. Lett. B
  **152** (1985) 256.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, for the exponential residue and the
  integration of the flux over `t`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Diffractive

open Filter MeasureTheory Set Topology
open Regge

variable {N : ℝ} {R α : ℝ → ℝ} {ξ tLo tHi : ℝ}

/-! ## The integrated flux and its derivative -/

/-- The flux is integrable over the range of `t` when the residue is. -/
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

/-- For a linear trajectory the effective exponent of the integrated flux is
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
  · rw [← sub_pos, ← havg (2 * α tLo - 1), ← tIntegrate_sub hαψ (hψ.const_mul _)]
    refine tIntegrate_pos (hαψ.sub (hψ.const_mul _)) (fun t ht => ?_) h
    rw [← sub_mul]
    have := hα' (left_mem_Icc.2 h.le) (Ioo_subset_Icc_self ht) ht.1
    exact mul_pos (by linarith) (hψ₀ t ht)
  · rw [← sub_pos, ← havg (2 * α tHi - 1), ← tIntegrate_sub (hψ.const_mul _) hαψ]
    refine tIntegrate_pos ((hψ.const_mul _).sub hαψ) (fun t ht => ?_) h
    rw [← sub_mul]
    have := hα' (Ioo_subset_Icc_self ht) (right_mem_Icc.2 h.le) ht.2
    exact mul_pos (by linarith) (hψ₀ t ht)

/-- **The effective exponent of a `t`-integrated quantity is not `2 α₀ - 1`.** For a linear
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

/-- A positive function whose first three moments against a positive weight coincide is almost
everywhere equal to one. -/
private theorem ae_eq_one_of_tIntegrate_mul_pow_eq {w g : ℝ → ℝ} {C : ℝ}
    (hw : IntegrableOn w (Icc tLo tHi)) (hw₀ : ∀ t ∈ Ioo tLo tHi, 0 < w t)
    (hg : ContinuousOn g (Icc tLo tHi)) (hg₀ : ∀ t, 0 < g t)
    (hmom : ∀ n ∈ ({1, 2, 3} : Set ℕ), tIntegrate tLo tHi (fun t => w t * g t ^ n) = C) :
    ∀ᵐ t ∂volume.restrict (Icc tLo tHi), g t = 1 := by
  have hint : ∀ n : ℕ, IntegrableOn (fun t => w t * g t ^ n) (Icc tLo tHi) := fun n =>
    hw.mul_continuousOn (hg.pow n) isCompact_Icc
  -- the three moments combine to say that `g (g - 1)²` integrates to zero against `w`
  have hexpand : (fun t => w t * g t * (g t - 1) ^ 2) = fun t =>
      (w t * g t ^ 3 + w t * g t ^ 1) - 2 * (w t * g t ^ 2) := by
    funext t
    ring
  have h31 : IntegrableOn (fun t => w t * g t ^ 3 + w t * g t ^ 1) (Icc tLo tHi) :=
    (hint 3).add (hint 1)
  have hzero : ∫ t in Icc tLo tHi, w t * g t * (g t - 1) ^ 2 = 0 := by
    rw [← tIntegrate_def, hexpand, tIntegrate_sub h31 ((hint 2).const_mul 2),
      tIntegrate_add (hint 3) (hint 1), tIntegrate_const_mul, hmom 3 (by simp), hmom 2 (by simp),
      hmom 1 (by simp)]
    ring
  have hint' : IntegrableOn (fun t => w t * g t * (g t - 1) ^ 2) (Icc tLo tHi) := by
    rw [hexpand]
    exact h31.sub ((hint 2).const_mul 2)
  have hmem : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), t ∈ Ioo tLo tHi := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (hmem.mono fun t ht =>
    mul_nonneg (mul_pos (hw₀ t ht) (hg₀ t)).le (sq_nonneg _)) hint').1 hzero
  filter_upwards [hae, hmem] with t ht ht'
  have := (mul_eq_zero.1 ht).resolve_left (mul_pos (hw₀ t ht') (hg₀ t)).ne'
  linarith [(pow_eq_zero_iff two_ne_zero).1 this]

/-- The integrated flux of a trajectory that is injective on the range of `t` is not a multiple of a
single power of `ξ` on `0 < ξ < 1`. -/
theorem not_exists_tIntegrate_reggeFlux_eq_const_mul_rpow (hN : 0 < N)
    (hR : IntegrableOn R (Icc tLo tHi)) (hR₀ : ∀ t ∈ Ioo tLo tHi, 0 < R t)
    (hα : ContinuousOn α (Icc tLo tHi)) (hα' : InjOn α (Icc tLo tHi)) (h : tLo < tHi) :
    ¬∃ C p : ℝ, ∀ ξ ∈ Ioo (0 : ℝ) 1, tIntegrate tLo tHi (reggeFlux N R α ξ) = C * ξ ^ p := by
  rintro ⟨C, p, hCp⟩
  -- at `ξ = e⁻ⁿ` a pure power makes the moments of `g = e^{2 α - 1 + p}` against `N R` equal to `C`
  have hmom : ∀ n ∈ ({1, 2, 3} : Set ℕ), tIntegrate tLo tHi
      (fun t => N * R t * Real.exp (2 * α t - 1 + p) ^ n) = C := by
    intro n hn
    have hflux : (fun t => N * R t * Real.exp (2 * α t - 1 + p) ^ n) =
        fun t => Real.exp (n * p) * reggeFlux N R α (Real.exp (-n)) t := by
      funext t
      rw [reggeFlux_def, ← Real.exp_mul, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by rcases hn with rfl | rfl | rfl <;> norm_num)
    rw [hflux, tIntegrate_const_mul, hCp _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩,
      ← Real.exp_mul, mul_left_comm, ← Real.exp_add]
    simp
  have hae := ae_eq_one_of_tIntegrate_mul_pow_eq (hR.const_mul N)
    (fun t ht => mul_pos hN (hR₀ t ht)) (by fun_prop) (fun t => Real.exp_pos _) hmom
  -- the trajectory is injective, so `g = 1` at no more than one point of the range
  have hsub : ({t ∈ Icc tLo tHi | 2 * α t - 1 + p = 0}).Subsingleton := fun a ha b hb =>
    hα' ha.1 hb.1 (by linarith [ha.2, hb.2])
  have hnull := measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero volume)
  have hfalse : ∀ᵐ t ∂volume.restrict (Icc tLo tHi), False := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull]
      with t ht hmem hnot
    exact hnot ⟨hmem, (Real.exp_eq_one_iff _).1 ht⟩
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Icc,
    ENNReal.ofReal_eq_zero] at hfalse
  linarith

/-! ## The integrated structure function -/

section StructureFunction

open _root_.EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Tensors (HadronicTensorDensity)

open EpsilonEridani.Particles.Parton (Diffractive.IsReggeFactorized PDF.Pdf)
open EpsilonEridani.QFT.Factorization (CoefficientFunctional CoefficientFunctional.convolve)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {ν : ℝ → ℝ → Measure Ω} {Flavor : Type} [Fintype Flavor]

/-- **The energy dependence of `F₂^{D(3)}` under Regge factorisation.** The events `K x` have
momentum loss `x` and fixed `β` and `Q²` (`hK`). Their four-fold structure function is given by the
collinear factorisation formula at the scale `μ²`, with coefficient functions `C a β Q² μ²` that do
not depend on `ξ` and `t` (`hfac`), and the diffractive distributions `D` are Regge-factorised with
the flux of the trajectory `α` and distributions `d` in the exchange (`hD`). Then `F₂^{D(3)}` has
the effective exponent of the flux integrated over the same range of `t`, provided that the
convolution of `d` does not vanish (`h₀`). -/
theorem effectiveExponent_F2D3_eq {g : Bilin V} {K : ℝ → DisKinematics V} {e : ℝ → V}
    {w : ∀ x t, HadronicTensorDensity V (ν x t)} {mY : ℝ → ℝ → Ω → ℝ} {MYmax β Q2 μ2 : ℝ}
    {C : Flavor → ℝ → ℝ → ℝ → CoefficientFunctional} {D : Flavor → ℝ → ℝ → ℝ → ℝ → ℝ}
    {d : PDF.Pdf Flavor}
    (hK : ∀ᶠ x in 𝓝 ξ, Kinematics.xi g (K x) = x ∧ Kinematics.beta g (K x) = β ∧ (K x).Q2 g = Q2)
    (hfac : ∀ᶠ x in 𝓝 ξ, ∀ t ∈ Icc tLo tHi, F2D4 g (K x) (e x) (w x t) (mY x t) MYmax =
      ∑ a, (C a (Kinematics.beta g (K x)) ((K x).Q2 g) μ2).convolve
        (fun z => D a z μ2 (Kinematics.xi g (K x)) t) (Kinematics.beta g (K x)))
    (hC : ∀ a (c : ℝ) φ, C a β Q2 μ2 (c • φ) = c * C a β Q2 μ2 φ)
    (hD : Diffractive.IsReggeFactorized D ⟨reggeFlux N R α, d⟩)
    (hβ : 0 < β) (hμ : 0 < μ2) (hξ : ξ ∈ Ioo 0 1) (hHi : tHi ≤ 0)
    (h₀ : ∑ a, (C a β Q2 μ2).convolve (fun z => d a z μ2) β ≠ 0) :
    effectiveExponent (fun x => F2D3 g (K x) (e x) (w x) (mY x) MYmax tLo tHi) ξ =
      effectiveExponent (fun x => tIntegrate tLo tHi (reggeFlux N R α x)) ξ := by
  have hD3 : (fun x => F2D3 g (K x) (e x) (w x) (mY x) MYmax tLo tHi) =ᶠ[𝓝 ξ] fun x =>
      (∑ a, (C a β Q2 μ2).convolve (fun z => d a z μ2) β) *
        tIntegrate tLo tHi (reggeFlux N R α x) := by
    filter_upwards [hK, hfac, Ioo_mem_nhds hξ.1 hξ.2] with x ⟨hxi, hbeta, hQ2⟩ hx hx₁
    rw [F2D3_def]
    refine tIntegrate_eq_const_mul_of_eqOn fun t ht => (hx t ht).trans ?_
    rw [hxi, hbeta, hQ2, hD.sum_convolve_eq hC hβ hμ (Ioo_subset_Ioc_self hx₁) (ht.2.trans hHi),
      mul_comm]
  rw [effectiveExponent_congr hD3, effectiveExponent_const_mul h₀]

end StructureFunction

/-! ## The exponential residue -/

section Exponential

variable {α₀ α' B : ℝ}

/-- With the exponential residue `e^{-B |t|}` and a linear trajectory, the flux at fixed `ξ` is an
exponential in `t ≤ 0` with the shrinking slope `B + 2 α' log (1/ξ)`. -/
theorem reggeFlux_expProfile_linearTrajectory {t : ℝ} (ht : t ≤ 0) (hξ : 0 < ξ) :
    reggeFlux N (expProfile B) (linearTrajectory α₀ α') ξ t =
      N * ξ ^ (1 - 2 * α₀) * expProfile (B + 2 * α' * Real.log ξ⁻¹) t := by
  rw [reggeFlux_def, expProfile_of_nonpos ht, expProfile_of_nonpos ht, linearTrajectory_apply,
    Real.rpow_def_of_pos hξ, Real.rpow_def_of_pos hξ, mul_assoc, mul_assoc, ← Real.exp_add,
    ← Real.exp_add, Real.log_inv]
  congr 2
  ring

/-- The integrated flux of the exponential residue in closed form. -/
theorem tIntegrate_reggeFlux_expProfile (h : tLo ≤ tHi) (hHi : tHi ≤ 0) (hξ : 0 < ξ)
    (hB : B + 2 * α' * Real.log ξ⁻¹ ≠ 0) :
    tIntegrate tLo tHi (reggeFlux N (expProfile B) (linearTrajectory α₀ α') ξ) =
      N * ξ ^ (1 - 2 * α₀) * ((Real.exp ((B + 2 * α' * Real.log ξ⁻¹) * tHi) -
        Real.exp ((B + 2 * α' * Real.log ξ⁻¹) * tLo)) / (B + 2 * α' * Real.log ξ⁻¹)) := by
  rw [← tIntegrate_expProfile hB h hHi]
  exact tIntegrate_eq_const_mul_of_eqOn fun t ht =>
    reggeFlux_expProfile_linearTrajectory (ht.2.trans hHi) hξ

/-- The effective exponent of the integrated flux of the exponential residue, in closed form in
terms of the shrinking slope `b = B + 2 α' log (1/ξ)`. The bracket is the mean momentum transfer of
the profile `e^{b t}` over the range. -/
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

end EpsilonEridani.QFT.Scattering.DIS.Diffractive
