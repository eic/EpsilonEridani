/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Algebra.Order.Ring.AbsExtensions
public import EpsilonEridani.Mathematics.Topology.Algebra.Order.Field
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Eikonal
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.RelativeSpeed
import TauCeti.Analysis.Holder.Integral
import TauCeti.Analysis.Real.Sqrt

/-!
# Angular integration of soft radiation from a charged line

In the rest frame of the incoming massive particle, let `β` be the velocity of the outgoing
particle along the third axis, and let `w` be the ratio of the photon's longitudinal momentum
to its energy `ω`. For charge `Q` in units of the positron charge, the negative Minkowski
square of the charged-line eikonal current is `Q²/ω² * β² (1 - w²)/(1 - β w)²`. For a photon
of speed `v`, `w = v cos θ`, so the normalized solid-angle integral in this axially symmetric
frame reduces to half the integral over
`-1 ≤ cos θ ≤ 1`. The photon can have a nonzero mass: in that case `v < 1`.

We evaluate this integral at arbitrary photon speed and at the null endpoint `v = 1`, keeping
the charged particle massive (`|β| < 1`). The endpoint coefficient is the angular factor of
the logarithmic soft-real divergence; we express it through the invariant products of the
charged momenta for matching to the virtual correction.
We also integrate over the regulated photon energy, with a positive mass and soft energy cutoff,
and prove that subtracting the logarithm leaves a finite limit with an inverse-square error
in the ratio of cutoff to photon mass.

For elastic lepton–hadron scattering, `eikonalCurrent_sumElim` splits the current into the two
charged-line currents. Squaring this sum gives two self terms and an interference term. The
integral evaluated here supplies either self term of the real Yennie–Frautschi–Suura exponent,
with the momenta and charge of the corresponding line as input.

## References

* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13 (1961) 379, for the squared eikonal current in soft emission.
* L. W. Mo and Y. S. Tsai, *Radiative corrections to elastic and inelastic ep and μp scattering*,
  Rev. Mod. Phys. 41 (1969) 205, for soft radiative corrections at finite lepton mass.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Kinematics Lorentz.Vector LightFront Set MeasureTheory intervalIntegral Filter
open scoped NNReal Topology Lorentz.Vector

/-- The angular weight of a unit-charge eikonal line in the incoming particle's rest frame.
`β` is the outgoing velocity along the third axis and `w` is the photon's longitudinal
momentum divided by its energy. -/
def chargedLineAngularWeight (β w : ℝ) : ℝ :=
  β ^ 2 * (1 - w ^ 2) / (1 - β * w) ^ 2

lemma chargedLineAngularWeight_def (β w : ℝ) :
    chargedLineAngularWeight β w = β ^ 2 * (1 - w ^ 2) / (1 - β * w) ^ 2 := (rfl)

/-- The weight is nonnegative for a causal photon direction. -/
lemma chargedLineAngularWeight_nonneg (β w : ℝ) (hw : |w| ≤ 1) :
    0 ≤ chargedLineAngularWeight β w := by
  rw [chargedLineAngularWeight_def]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hw
  exact div_nonneg (mul_nonneg (sq_nonneg β) (by nlinarith)) (sq_nonneg _)

@[simp] lemma chargedLineAngularWeight_zero_left (w : ℝ) : chargedLineAngularWeight 0 w = 0 := by
  simp [chargedLineAngularWeight_def]

@[simp] lemma chargedLineAngularWeight_zero_right (β : ℝ) :
    chargedLineAngularWeight β 0 = β ^ 2 := by
  simp [chargedLineAngularWeight_def]

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- The negative Minkowski square of the charged-line eikonal
current is the angular weight times `Q²/ω²`. The incoming particle is
at rest, and the outgoing particle travels along the third axis with velocity `β`. The photon
has longitudinal momentum `w` times its energy (its transverse momentum is unrestricted). -/
theorem neg_apply_eikonalCurrent_eikonalCurrent_chargedLine_eq_chargedLineAngularWeight
    (p p' l : Lorentz.Vector 3) (Q β w : ℝ)
    (hpT : p.transversePart = 0) (hpz : p (Sum.inr 2) = 0)
    (hp'T : p'.transversePart = 0) (hp'z : p' (Sum.inr 2) = β * p'.timeComponent)
    (hlz : l (Sum.inr 2) = w * l.timeComponent)
    (hp : p.timeComponent ≠ 0) (hp' : p'.timeComponent ≠ 0)
    (hl : l.timeComponent ≠ 0) (hd : 1 - β * w ≠ 0) :
    -η (eikonalCurrent η (chargedLine p p' Q) l)
      (eikonalCurrent η (chargedLine p p' Q) l) =
      Q ^ 2 / l.timeComponent ^ 2 * chargedLineAngularWeight β w := by
  have hpp : η p p = p.timeComponent ^ 2 := by
    simp [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_self_eq_timeComponent_inr_two_transversePart, hpT, hpz]
  have hpp' : η p p' = p.timeComponent * p'.timeComponent := by
    simp [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_eq_timeComponent_inr_two_transversePart, hpT, hpz]
  have hp'p : η p' p = p.timeComponent * p'.timeComponent := by
    rwa [ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_symm,
      ← ContinuousLinearMap.toBilinForm_apply]
  have hp'p' : η p' p' = p'.timeComponent ^ 2 * (1 - β ^ 2) := by
    simp [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_self_eq_timeComponent_inr_two_transversePart, hp'T, hp'z]
    ring
  have hpl : η p l = p.timeComponent * l.timeComponent := by
    simp [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_eq_timeComponent_inr_two_transversePart, hpT, hpz]
  have hp'l : η p' l = p'.timeComponent * l.timeComponent * (1 - β * w) := by
    simp [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_eq_timeComponent_inr_two_transversePart, hp'T, hp'z, hlz]
    ring
  simp only [apply_eikonalCurrent_eikonalCurrent, Fin.sum_univ_two, chargedLine_zero,
    chargedLine_one, ChargedLeg.signedCharge_mk, LegDirection.sign_incoming,
    LegDirection.sign_outgoing, hpp, hpp', hp'p, hp'p', hpl, hp'l, chargedLineAngularWeight_def]
  field_simp
  ring

/-- The normalized angular average of the eikonal weight at photon speed `v`.
The measure `dt/2`, with `t = cos θ`, is the axially symmetric solid-angle measure divided
by `4π`. -/
def chargedLineAngularAverage (β v : ℝ) : ℝ :=
  (∫ t in (-1 : ℝ)..1, chargedLineAngularWeight β (v * t)) / 2

lemma chargedLineAngularAverage_def (β v : ℝ) :
    chargedLineAngularAverage β v =
      (∫ t in (-1 : ℝ)..1, chargedLineAngularWeight β (v * t)) / 2 := (rfl)

@[simp] lemma chargedLineAngularAverage_zero_left (v : ℝ) :
    chargedLineAngularAverage 0 v = 0 := by
  simp [chargedLineAngularAverage_def]

@[simp] lemma chargedLineAngularAverage_zero_right (β : ℝ) :
    chargedLineAngularAverage β 0 = β ^ 2 := by
  simp [chargedLineAngularAverage_def]
  ring

/-- For nonzero `β v` of magnitude less than one, the normalized angular average is a logarithm
and a rational term. This includes the finite-photon-mass angular integral. -/
theorem chargedLineAngularAverage_eq_log {β v : ℝ} (hs : |β * v| < 1)
    (hn : β * v ≠ 0) :
    chargedLineAngularAverage β v =
      Real.log ((1 + β * v) / (1 - β * v)) / (β * v) - 1 -
        (1 - β ^ 2) / (1 - (β * v) ^ 2) := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hn
  have hv : v ≠ 0 := right_ne_zero_of_mul hn
  set s := β * v with hsv
  have hs₁ : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  have hs₂ : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < 1 - s * t := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    exact one_sub_mul_pos_of_abs_lt_of_abs_le hs (abs_le.mpr ht)
  let F : ℝ → ℝ := fun t =>
    -(2 / s) * Real.log (1 - s * t) - t - ((1 - β ^ 2) / s) / (1 - s * t)
  have hF : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt F (chargedLineAngularWeight β (v * t)) t := by
    intro t ht
    have ht' := (hd t ht).ne'
    have hlin : HasDerivAt (fun x : ℝ => 1 - s * x) (-s) t := by
      simpa only [Pi.sub_def, id_eq, mul_one, zero_sub] using
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul s)
    have hlog := hlin.log ht'
    have hfrac := (hasDerivAt_const t ((1 - β ^ 2) / s)).div hlin ht'
    convert ((hlog.const_mul (-(2 / s))).sub (hasDerivAt_id t)).sub hfrac using 1
    · simp [F, Pi.sub_def, Pi.div_def]
    · rw [chargedLineAngularWeight_def]
      rw [hsv] at ht' ⊢
      field_simp [hβ, hv, ht']
      ring
  have hi : IntervalIntegrable (fun t => chargedLineAngularWeight β (v * t)) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    simp only [chargedLineAngularWeight_def, ← mul_assoc, ← hsv]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => pow_ne_zero 2 (hd t ht).ne'
  rw [chargedLineAngularAverage_def, integral_eq_sub_of_hasDerivAt hF hi]
  dsimp only [F]
  simp only [mul_one, mul_neg_one, sub_neg_eq_add]
  rw [Real.log_div hs₂.ne' hs₁.ne']
  have hs₃ := (one_sub_sq_pos hs).ne'
  field_simp [hn, hs₁.ne', hs₂.ne', hs₃]
  ring

/-- For a null photon and a massive charged line with nonzero speed, the angular coefficient
of the soft logarithm is `log ((1+β)/(1-β)) / β - 2`. -/
theorem chargedLineAngularAverage_one {β : ℝ} (hβ : |β| < 1) (hn : β ≠ 0) :
    chargedLineAngularAverage β 1 = Real.log ((1 + β) / (1 - β)) / β - 2 := by
  rw [chargedLineAngularAverage_eq_log (by simpa using hβ) (by simpa using hn)]
  have hd := (one_sub_sq_pos hβ).ne'
  simp only [mul_one, div_self hd]
  ring

/-- At fixed massive charged-line velocity, the angular weight is smooth on all causal
longitudinal photon directions. -/
theorem contDiffOn_chargedLineAngularWeight {β : ℝ} (hβ : |β| < 1) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (chargedLineAngularWeight β) (Icc (-1 : ℝ) 1) := by
  unfold chargedLineAngularWeight
  refine ContDiffOn.div (by fun_prop) (by fun_prop) fun w hw => pow_ne_zero 2 ?_
  exact (one_sub_mul_pos_of_abs_lt_of_abs_le hβ (abs_le.mpr hw)).ne'

/-- The angular average is nonnegative for a causal photon speed. -/
theorem chargedLineAngularAverage_nonneg (β : ℝ) {v : ℝ} (hv : |v| ≤ 1) :
    0 ≤ chargedLineAngularAverage β v := by
  rw [chargedLineAngularAverage_def]
  refine div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_) (by norm_num)
  exact chargedLineAngularWeight_nonneg β _
    (abs_le.mpr (mul_mem_Icc_neg_one_one (abs_le.mp hv) ht))

/-- The null angular coefficient is strictly positive whenever a massive charged particle
changes velocity in the incoming rest frame. -/
theorem chargedLineAngularAverage_one_pos {β : ℝ} (hβ : |β| < 1) (hn : β ≠ 0) :
    0 < chargedLineAngularAverage β 1 := by
  rw [chargedLineAngularAverage_def]
  simp only [one_mul]
  refine div_pos (intervalIntegral_pos_of_pos_on ?_ ?_ (by norm_num)) (by norm_num)
  · exact (contDiffOn_chargedLineAngularWeight hβ 1).continuousOn.intervalIntegrable_of_Icc
      (by norm_num)
  · intro t ht
    have ht' := abs_lt.mpr ht
    rw [chargedLineAngularWeight_def]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hn) (by nlinarith [abs_lt.mp ht']))
      (sq_pos_of_ne_zero (one_sub_mul_pos_of_abs_lt_of_abs_le hβ ht'.le).ne')

/-- Reversing the velocity of the charged line leaves the angular average unchanged. -/
@[simp] theorem chargedLineAngularAverage_neg_left (β v : ℝ) :
    chargedLineAngularAverage (-β) v = chargedLineAngularAverage β v := by
  rw [chargedLineAngularAverage_def, chargedLineAngularAverage_def]
  congr 1
  calc
    _ = ∫ t in (-1 : ℝ)..1, chargedLineAngularWeight β (v * -t) := by
      apply integral_congr
      intro t _
      simp only [chargedLineAngularWeight_def, neg_sq, neg_mul, mul_neg]
    _ = _ := by
      simpa only [neg_neg] using
        (integral_comp_neg (f := fun t => chargedLineAngularWeight β (v * t))
          (a := -1) (b := 1))

/-- The null angular coefficient of the soft-real logarithm for two massive charged momenta
in three spatial dimensions, where the normalized solid-angle measure for the axisymmetric
integrand is `dt / 2` with `t = cos θ`.
The speed entering the angular average is the magnitude of the relative velocity, expressed
through Minkowski products as `√(1 - p² p'² / (p · p')²)`. -/
def chargedLineNullCoefficient (p p' : Lorentz.Vector 3) : ℝ :=
  chargedLineAngularAverage (invariantRelativeSpeed p p') 1

lemma chargedLineNullCoefficient_def (p p' : Lorentz.Vector 3) :
    chargedLineNullCoefficient p p' =
      chargedLineAngularAverage (invariantRelativeSpeed p p') 1 := (rfl)

/-- Exchanging the charged momenta preserves the null coefficient. -/
theorem chargedLineNullCoefficient_comm (p p' : Lorentz.Vector 3) :
    chargedLineNullCoefficient p p' = chargedLineNullCoefficient p' p := by
  rw [chargedLineNullCoefficient_def, chargedLineNullCoefficient_def, invariantRelativeSpeed_comm]

/-- The null coefficient is unchanged by a simultaneous Lorentz transformation of the momenta. -/
@[simp] theorem chargedLineNullCoefficient_invariant (p p' : Lorentz.Vector 3)
    (Λ : LorentzGroup 3) : chargedLineNullCoefficient (Λ • p) (Λ • p') =
      chargedLineNullCoefficient p p' := by
  simp only [chargedLineNullCoefficient_def, invariantRelativeSpeed_invariant]

/-- The null coefficient has the logarithmic closed form in the invariant relative speed `β`.
The strict invariant inequality excludes vanishing relative velocity for massive momenta. -/
theorem chargedLineNullCoefficient_eq_log {p p' : Lorentz.Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ)
    (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) :
    let β := invariantRelativeSpeed p p'
    chargedLineNullCoefficient p p' = Real.log ((1 + β) / (1 - β)) / β - 2 := by
  have hβ := invariantRelativeSpeed_mem_Ioo hp hp' hrel
  rw [chargedLineNullCoefficient_def]
  exact chargedLineAngularAverage_one (by rw [abs_of_pos hβ.1]; exact hβ.2) hβ.1.ne'

/-- The invariant null coefficient is positive for massive momenta with nonzero relative speed. -/
theorem chargedLineNullCoefficient_pos {p p' : Lorentz.Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ)
    (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) :
    0 < chargedLineNullCoefficient p p' := by
  have hβ := invariantRelativeSpeed_mem_Ioo hp hp' hrel
  rw [chargedLineNullCoefficient_def]
  exact chargedLineAngularAverage_one_pos (by rw [abs_of_pos hβ.1]; exact hβ.2) hβ.1.ne'

/-- The null coefficient vanishes at zero invariant relative speed. -/
theorem chargedLineNullCoefficient_eq_zero {p p' : Lorentz.Vector 3}
    (hcross : ⟪p, p'⟫ₘ ≠ 0) (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ = ⟪p, p'⟫ₘ ^ 2) :
    chargedLineNullCoefficient p p' = 0 := by
  rw [chargedLineNullCoefficient_def, invariantRelativeSpeed_eq_zero hcross hrel,
    chargedLineAngularAverage_zero_left]

/-- The invariant null coefficient agrees with the angular coefficient computed in the incoming
rest frame, with outgoing velocity `β` along the third axis. -/
theorem chargedLineNullCoefficient_eq_chargedLineAngularAverage
    (p p' : Lorentz.Vector 3) (β : ℝ)
    (hpT : p.transversePart = 0) (hpz : p (Sum.inr 2) = 0)
    (hp'T : p'.transversePart = 0) (hp'z : p' (Sum.inr 2) = β * p'.timeComponent)
    (hp : p.timeComponent ≠ 0) (hp' : p'.timeComponent ≠ 0) :
    chargedLineNullCoefficient p p' = chargedLineAngularAverage β 1 := by
  have hsq : 1 - ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ / ⟪p, p'⟫ₘ ^ 2 = β ^ 2 := by
    simp [minkowskiProduct_self_eq_timeComponent_inr_two_transversePart,
      minkowskiProduct_eq_timeComponent_inr_two_transversePart, hpT, hpz, hp'T, hp'z]
    field_simp
    ring
  rw [chargedLineNullCoefficient_def, invariantRelativeSpeed_def, hsq, Real.sqrt_sq_eq_abs]
  rcases le_total 0 β with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, chargedLineAngularAverage_neg_left]

/-- The angular average is Lipschitz in the photon speed, uniformly up to the null endpoint
at fixed massive charged-line velocity. -/
theorem exists_lipschitzOnWith_chargedLineAngularAverage {β : ℝ} (hβ : |β| < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K (chargedLineAngularAverage β) (Icc (-1 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := (contDiffOn_chargedLineAngularWeight hβ 1).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hi (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) :
      IntervalIntegrable (fun t => chargedLineAngularWeight β (v * t)) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact hK.continuousOn.comp (by fun_prop) fun _ ht => mul_mem_Icc_neg_one_one hv ht
  have hh (t : ℝ) (ht : t ∈ uIoc (-1 : ℝ) 1) :
      HolderWith K 1 (fun v : Icc (-1 : ℝ) 1 => chargedLineAngularWeight β ((v : ℝ) * t)) := by
    have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    have hnorm : ‖t‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
      exact abs_le.mpr ht'
    have hmul : LipschitzWith 1 (fun v : ℝ => v * t) := by
      simpa only [smul_eq_mul, mul_comm t] using (lipschitzWith_smul (β := ℝ) t).weaken hnorm
    have hcomp := hK.comp hmul.lipschitzOnWith fun _ hv => mul_mem_Icc_neg_one_one hv ht'
    have hrestrict : (Icc (-1 : ℝ) 1).domRestrict
        (chargedLineAngularWeight β ∘ fun v : ℝ => v * t) =
          (fun v : Icc (-1 : ℝ) 1 => chargedLineAngularWeight β ((v : ℝ) * t)) := by
      funext v
      rw [Set.domRestrict_apply, Function.comp_apply]
    exact holderWith_one.mpr (by simpa only [mul_one, hrestrict] using hcomp.to_restrict)
  have h := holderWith_one.mp (TauCeti.holderWith_intervalIntegral
    (fun t (v : Icc (-1 : ℝ) 1) => chargedLineAngularWeight β ((v : ℝ) * t)) K 1
    (fun v => hi v v.property) hh)
  refine ⟨‖(2 : ℝ)⁻¹‖₊ * (‖(1 : ℝ) - -1‖₊ * K), lipschitzOnWith_iff_restrict.mpr ?_⟩
  convert (lipschitzWith_smul (β := ℝ) (2 : ℝ)⁻¹).comp h using 1
  funext v
  rw [Set.domRestrict_apply, chargedLineAngularAverage_def, Function.comp_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- The speed of a photon of mass `λ` at energy ratio `r = ω/λ ≥ 1`. -/
def massivePhotonSpeed (r : ℝ) : ℝ :=
  Real.sqrt (1 - r⁻¹ ^ 2)

lemma massivePhotonSpeed_def (r : ℝ) :
    massivePhotonSpeed r = Real.sqrt (1 - r⁻¹ ^ 2) := (rfl)

lemma massivePhotonSpeed_nonneg (r : ℝ) : 0 ≤ massivePhotonSpeed r :=
  Real.sqrt_nonneg _

/-- At and above the photon mass threshold, the squared speed is one minus the squared
mass-to-energy ratio. -/
lemma massivePhotonSpeed_sq {r : ℝ} (hr : 1 ≤ r) :
    massivePhotonSpeed r ^ 2 = 1 - r⁻¹ ^ 2 := by
  rw [massivePhotonSpeed_def]
  apply Real.sq_sqrt_one_sub_sq
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ (hr.trans (le_abs_self r))

@[simp] lemma massivePhotonSpeed_one : massivePhotonSpeed 1 = 0 := by
  simp [massivePhotonSpeed_def]

/-- The regulated photon speed lies in the causal interval of the angular average. -/
lemma massivePhotonSpeed_mem_Icc (r : ℝ) :
    massivePhotonSpeed r ∈ Icc (-1 : ℝ) 1 :=
  ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (massivePhotonSpeed_nonneg r),
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))⟩

/-- The soft-real phase-space weight in the energy ratio `r = ω/λ` for a photon of mass `λ`.
The speed `√(1 - r⁻²)` multiplies the angular average because the radial phase-space measure
`|ℓ| dω` is `ω v dω`. -/
def chargedLineSoftWeight (β r : ℝ) : ℝ :=
  massivePhotonSpeed r * chargedLineAngularAverage β (massivePhotonSpeed r)

lemma chargedLineSoftWeight_def (β r : ℝ) : chargedLineSoftWeight β r =
    massivePhotonSpeed r * chargedLineAngularAverage β (massivePhotonSpeed r) := (rfl)

@[simp] lemma chargedLineSoftWeight_zero_left (r : ℝ) : chargedLineSoftWeight 0 r = 0 := by
  simp [chargedLineSoftWeight_def]

@[simp] lemma chargedLineSoftWeight_one (β : ℝ) : chargedLineSoftWeight β 1 = 0 := by
  simp [chargedLineSoftWeight_def]

/-- The soft weight is continuous from the massive-photon threshold to arbitrarily high energy
ratios. -/
theorem continuousOn_chargedLineSoftWeight {β : ℝ} (hβ : |β| < 1) :
    ContinuousOn (chargedLineSoftWeight β) (Ici 1) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_chargedLineAngularAverage hβ
  have hv : ContinuousOn massivePhotonSpeed (Ici 1) := by
    unfold massivePhotonSpeed
    apply ContinuousOn.sqrt
    refine continuousOn_const.sub ((continuousOn_id.inv₀ fun r hr => ?_).pow 2)
    exact ne_of_gt (zero_lt_one.trans_le (mem_Ici.mp hr))
  unfold chargedLineSoftWeight
  exact hv.mul (hK.continuousOn.comp hv fun r _ => massivePhotonSpeed_mem_Icc r)

/-- The radial soft-emission integrand is continuous above and at the photon threshold. -/
theorem continuousOn_chargedLineSoftWeight_div {β : ℝ} (hβ : |β| < 1) :
    ContinuousOn (fun r => chargedLineSoftWeight β r / r) (Ici 1) :=
  (continuousOn_chargedLineSoftWeight hβ).div continuousOn_id
    fun _ hr => ne_of_gt (zero_lt_one.trans_le (mem_Ici.mp hr))

/-- The difference between the massive-photon weight and its null limit is bounded by an
inverse-square power of the energy ratio, at fixed massive charged-line velocity. -/
theorem exists_abs_chargedLineSoftWeight_sub_le {β : ℝ} (hβ : |β| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1,
      |chargedLineSoftWeight β r - chargedLineAngularAverage β 1| ≤ C * r⁻¹ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_chargedLineAngularAverage hβ
  refine ⟨K + |chargedLineAngularAverage β 1|, by positivity, fun r hr => ?_⟩
  let v := massivePhotonSpeed r
  have hv₀ : 0 ≤ v := massivePhotonSpeed_nonneg r
  have hv₁ : v ≤ 1 := (massivePhotonSpeed_mem_Icc r).2
  have hvsq : v ^ 2 = 1 - r⁻¹ ^ 2 := massivePhotonSpeed_sq hr
  have hvsub : 1 - v ≤ r⁻¹ ^ 2 := by nlinarith [mul_nonneg hv₀ (sub_nonneg.mpr hv₁)]
  have hdist := hK.dist_le_mul v (massivePhotonSpeed_mem_Icc r) 1 (by norm_num)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv₁), neg_sub] at hdist
  rw [chargedLineSoftWeight_def]
  -- Split the error into the change in angular weight and the radial phase-space factor.
  calc
    |v * chargedLineAngularAverage β v - chargedLineAngularAverage β 1| =
        |v * (chargedLineAngularAverage β v - chargedLineAngularAverage β 1) +
          (v - 1) * chargedLineAngularAverage β 1| := by
      congr 1
      ring
    _ ≤ |v * (chargedLineAngularAverage β v - chargedLineAngularAverage β 1)| +
          |(v - 1) * chargedLineAngularAverage β 1| := abs_add_le ..
    _ ≤ (K + |chargedLineAngularAverage β 1|) * (1 - v) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv₀, abs_of_nonpos (sub_nonpos.mpr hv₁), neg_sub]
      calc
        _ ≤ |chargedLineAngularAverage β v - chargedLineAngularAverage β 1| +
            (1 - v) * |chargedLineAngularAverage β 1| := by
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg _) hv₁
        _ ≤ _ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hvsub (by positivity)

/-- The reduced soft-real integral for a single charged line, with photon mass `λ` and soft
energy cutoff `ω₀`. Multiplication by `α Q²/π` gives the relative cross-section correction
in the eikonal approximation with fine-structure constant `α` and charge `Q`. The integral
uses energy in units of the regulator mass, in the physical region `0 < λ ≤ ω₀`. -/
def chargedLineSoftIntegral (β lam ω₀ : ℝ) : ℝ :=
  ∫ r in 1..ω₀ / lam, chargedLineSoftWeight β r / r

lemma chargedLineSoftIntegral_def (β lam ω₀ : ℝ) :
    chargedLineSoftIntegral β lam ω₀ = ∫ r in 1..ω₀ / lam, chargedLineSoftWeight β r / r := (rfl)

@[simp] lemma chargedLineSoftIntegral_zero_left (lam ω₀ : ℝ) :
    chargedLineSoftIntegral 0 lam ω₀ = 0 := by
  simp [chargedLineSoftIntegral_def]

@[simp] lemma chargedLineSoftIntegral_self (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    chargedLineSoftIntegral β lam lam = 0 := by
  simp [chargedLineSoftIntegral_def, hlam]

/-- The same integral in photon energy rather than energy in units of the regulator mass. -/
theorem chargedLineSoftIntegral_eq_integral_energy (β : ℝ) {lam ω₀ : ℝ} (hlam : lam ≠ 0) :
    chargedLineSoftIntegral β lam ω₀ = ∫ ω in lam..ω₀, chargedLineSoftWeight β (ω / lam) / ω := by
  rw [chargedLineSoftIntegral_def]
  symm
  calc
    _ = ∫ ω in lam..ω₀, lam⁻¹ * (chargedLineSoftWeight β (ω / lam) / (ω / lam)) := by
      apply integral_congr
      intro ω _
      by_cases hω : ω = 0
      · simp [hω]
      · field_simp
    _ = lam⁻¹ * ∫ ω in lam..ω₀, (fun r => chargedLineSoftWeight β r / r) (ω / lam) :=
      intervalIntegral.integral_const_mul ..
    _ = _ := by
      simpa only [smul_eq_mul, div_self hlam] using
        inv_smul_integral_comp_div (f := fun r => chargedLineSoftWeight β r / r)
          (a := lam) (b := ω₀) lam

private lemma norm_chargedLineSoftWeight_sub_div_le {β C r : ℝ} (hr : 0 < r)
    (h : |chargedLineSoftWeight β r - chargedLineAngularAverage β 1| ≤ C * r⁻¹ ^ 2) :
    ‖(chargedLineSoftWeight β r - chargedLineAngularAverage β 1) / r‖ ≤ C * r ^ (-3 : ℝ) := by
  have hpow : r ^ (-3 : ℝ) = r⁻¹ ^ 3 := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, hpow]
  calc
    |chargedLineSoftWeight β r - chargedLineAngularAverage β 1| / r ≤
        C * r⁻¹ ^ 2 / r := div_le_div_of_nonneg_right h hr.le
    _ = C * r⁻¹ ^ 3 := by ring

/-- After subtracting the null angular coefficient, the radial integrand is absolutely
integrable even up to infinite energy ratio. -/
theorem integrableOn_chargedLineSoftWeight_sub_div {β : ℝ} (hβ : |β| < 1) :
    IntegrableOn (fun r => (chargedLineSoftWeight β r - chargedLineAngularAverage β 1) / r)
      (Ioi 1) := by
  obtain ⟨C, -, hbound⟩ := exists_abs_chargedLineSoftWeight_sub_le hβ
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -3) (c := 1)
    (by norm_num) (by norm_num)).const_mul C
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (s := Ioi 1) ?_ measurableSet_Ioi
    simp only [sub_div]
    exact ((continuousOn_chargedLineSoftWeight_div hβ).mono Ioi_subset_Ici_self).sub
      (continuousOn_const.div continuousOn_id fun r hr =>
        ne_of_gt (zero_lt_one.trans (mem_Ioi.mp hr)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_chargedLineSoftWeight_sub_div_le (zero_lt_one.trans (mem_Ioi.mp hr))
      (hbound r (mem_Ioi.mp hr).le)

/-- Subtracting the logarithm from the regulated soft-real integral amounts to subtracting
the null angular average inside the radial integration. -/
theorem chargedLineSoftIntegral_sub_log_eq_integral {β lam ω₀ : ℝ} (hβ : |β| < 1)
    (hlam : 1 ≤ ω₀ / lam) :
    chargedLineSoftIntegral β lam ω₀ - chargedLineAngularAverage β 1 * Real.log (ω₀ / lam) =
      ∫ r in 1..ω₀ / lam, (chargedLineSoftWeight β r - chargedLineAngularAverage β 1) / r := by
  have hi : IntervalIntegrable (fun r => chargedLineSoftWeight β r / r) volume 1 (ω₀ / lam) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlam
    have hsub : Icc (1 : ℝ) (ω₀ / lam) ⊆ Ici 1 := fun _ hr => hr.1
    exact (continuousOn_chargedLineSoftWeight_div hβ).mono hsub
  have hj : IntervalIntegrable (fun r : ℝ => chargedLineAngularAverage β 1 * r⁻¹)
      volume 1 (ω₀ / lam) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlam
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr =>
      ne_of_gt (zero_lt_one.trans_le hr.1))
  have hlog : (∫ r in 1..ω₀ / lam, r⁻¹) = Real.log (ω₀ / lam) := by
    simpa using integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hlam)
  rw [chargedLineSoftIntegral_def, ← hlog, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi hj]
  apply integral_congr
  intro r _
  ring

/-- The finite remainder of the reduced soft-real integral after subtracting the infrared
logarithm, at fixed massive charged-line velocity `β`. -/
def chargedLineSoftRemainder (β : ℝ) : ℝ :=
  ∫ r in Ioi 1, (chargedLineSoftWeight β r - chargedLineAngularAverage β 1) / r

lemma chargedLineSoftRemainder_def (β : ℝ) :
    chargedLineSoftRemainder β =
      ∫ r in Ioi 1, (chargedLineSoftWeight β r - chargedLineAngularAverage β 1) / r := (rfl)

/-- The soft-real integral at fixed positive cutoff has a finite remainder after subtracting
its infrared logarithm, whose coefficient is the null angular average. The remainder is the
integral of the subtracted radial weight over energy ratios greater than one. -/
theorem tendsto_chargedLineSoftIntegral_sub_log {β ω₀ : ℝ} (hβ : |β| < 1) (hω : 0 < ω₀) :
    Tendsto (fun lam => chargedLineSoftIntegral β lam ω₀ -
      chargedLineAngularAverage β 1 * Real.log (ω₀ / lam)) (𝓝[>] 0)
      (𝓝 (chargedLineSoftRemainder β)) := by
  have ht := tendsto_const_div_nhdsGT_zero_atTop hω
  refine (intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_chargedLineSoftWeight_sub_div hβ) ht).congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with lam hlam
  exact (chargedLineSoftIntegral_sub_log_eq_integral hβ hlam).symm

/-- A nonzero change of velocity of a massive charged particle produces a divergent soft-real
integral as the photon mass is removed. -/
theorem tendsto_chargedLineSoftIntegral_nhdsGT_zero_atTop {β ω₀ : ℝ} (hβ : |β| < 1)
    (hn : β ≠ 0) (hω : 0 < ω₀) :
    Tendsto (fun lam => chargedLineSoftIntegral β lam ω₀) (𝓝[>] 0) atTop := by
  have ht := tendsto_const_div_nhdsGT_zero_atTop hω
  have hlog := (Real.tendsto_log_atTop.comp ht).const_mul_atTop
    (chargedLineAngularAverage_one_pos hβ hn)
  exact (hlog.atTop_add (tendsto_chargedLineSoftIntegral_sub_log hβ hω)).congr
    (fun _ => by
      simp only [Function.comp_apply]
      ring)

/-- The error in the logarithm-plus-finite-remainder formula is of order `(λ/ω₀)²`, with a
constant depending only on the charged particle's velocity. -/
theorem exists_abs_chargedLineSoftIntegral_sub_log_sub_le {β : ℝ} (hβ : |β| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam ω₀ : ℝ}, 0 < lam → lam ≤ ω₀ →
      |chargedLineSoftIntegral β lam ω₀ - chargedLineAngularAverage β 1 * Real.log (ω₀ / lam) -
        chargedLineSoftRemainder β| ≤
        C * (lam / ω₀) ^ 2 / 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_chargedLineSoftWeight_sub_le hβ
  refine ⟨C, hC, fun {lam ω₀} hlam hcut => ?_⟩
  have hcut' : 1 ≤ ω₀ / lam := (le_div_iff₀ hlam).2 (by simpa using hcut)
  have hpos : 0 < ω₀ / lam := zero_lt_one.trans_le hcut'
  have hi := integrableOn_chargedLineSoftWeight_sub_div hβ
  rw [chargedLineSoftIntegral_sub_log_eq_integral hβ hcut', chargedLineSoftRemainder_def,
    ← integral_Ioi_sub_Ioi hi hcut']
  rw [sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
  have hdom := (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hpos).const_mul C
  calc
    _ ≤ ∫ r in Ioi (ω₀ / lam), C * r ^ (-3 : ℝ) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hdom
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact norm_chargedLineSoftWeight_sub_div_le (hpos.trans (mem_Ioi.mp hr))
        (hbound r (hcut'.trans (mem_Ioi.mp hr).le))
    _ = C * (lam / ω₀) ^ 2 / 2 := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hpos]
      have hpow : (ω₀ / lam) ^ ((-3 : ℝ) + 1) = (lam / ω₀) ^ 2 := by
        have hexp : (-3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg hpos.le,
          Real.rpow_ofNat, ← inv_pow, inv_div]
      rw [hpow]
      ring

/-- The soft-real relative cross-section correction from a single charged line in the eikonal
approximation, with fine-structure constant `α`, charge `Q` in units of the positron charge,
photon mass `λ` and soft energy cutoff `ω₀`. The physical domain is `0 < λ ≤ ω₀` and `|β| < 1`. -/
def chargedLineSoftRelativeCorrection (α Q β lam ω₀ : ℝ) : ℝ :=
  α * Q ^ 2 / Real.pi * chargedLineSoftIntegral β lam ω₀

lemma chargedLineSoftRelativeCorrection_def (α Q β lam ω₀ : ℝ) :
    chargedLineSoftRelativeCorrection α Q β lam ω₀ =
      α * Q ^ 2 / Real.pi * chargedLineSoftIntegral β lam ω₀ := (rfl)

/-- At fixed positive cutoff, subtracting the infrared logarithm from the relative correction
leaves the finite remainder with the same physical normalization. -/
theorem tendsto_chargedLineSoftRelativeCorrection_sub_log (α Q : ℝ) {β ω₀ : ℝ}
    (hβ : |β| < 1) (hω : 0 < ω₀) :
    Tendsto (fun lam => chargedLineSoftRelativeCorrection α Q β lam ω₀ -
      α * Q ^ 2 / Real.pi * (chargedLineAngularAverage β 1 * Real.log (ω₀ / lam)))
      (𝓝[>] 0) (𝓝 (α * Q ^ 2 / Real.pi * chargedLineSoftRemainder β)) := by
  simpa only [chargedLineSoftRelativeCorrection_def, mul_sub] using
    (tendsto_chargedLineSoftIntegral_sub_log hβ hω).const_mul (α * Q ^ 2 / Real.pi)

/-- The normalized error after subtracting the infrared logarithm and finite remainder is
bounded by the inverse-square cutoff-to-mass ratio times the absolute normalization and a
constant depending only on the charged particle's velocity. -/
theorem exists_abs_chargedLineSoftRelativeCorrection_sub_log_sub_le {β : ℝ} (hβ : |β| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α Q : ℝ) {lam ω₀ : ℝ}, 0 < lam → lam ≤ ω₀ →
      |chargedLineSoftRelativeCorrection α Q β lam ω₀ -
        α * Q ^ 2 / Real.pi * (chargedLineAngularAverage β 1 * Real.log (ω₀ / lam)) -
        α * Q ^ 2 / Real.pi * chargedLineSoftRemainder β| ≤
        |α * Q ^ 2 / Real.pi| * (C * (lam / ω₀) ^ 2 / 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_chargedLineSoftIntegral_sub_log_sub_le hβ
  refine ⟨C, hC, fun α Q {lam ω₀} hlam hcut => ?_⟩
  rw [chargedLineSoftRelativeCorrection_def, ← mul_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hbound hlam hcut) (abs_nonneg _)

end EpsilonEridani.QFT.Scattering.DIS.Corrections
