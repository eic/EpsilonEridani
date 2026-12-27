/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Domain
public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.MasslessPair
import EpsilonEridani.Mathematics.MeasureTheory.Integral.LebesgueSubstitution
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.ContinuousAction
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Phase space of leading-order deep-inelastic scattering

At leading order a massless lepton `k` scatters off a massless parton `x P` of a massless hadron,
and the final state is the scattered lepton `k'` and the struck parton `p'`, both massless. In a
frame where the beams are collinear, `P = (a, 0, 0)` and `k = (0, b, 0)` in light-front components,
with `S = 2 P·k = 2 a b`. The final state is given by the Bjorken variable `x`, the virtuality `Q²`
and the azimuth `φ` of the scattered lepton: with `y = Q² / (x S)`,

  `k' = (y x a, (1 - y) b, k_T)`, `p' = ((1 - y) x a, y b, -k_T)`, `‖k_T‖² = (1 - y) Q²`.

The integral over `x` of the two-body phase space at total momentum `x P + k` is the measure

  `dx dQ² dφ / (16π² x S)`

on `0 < x ≤ 1`, `0 < Q² ≤ x S`, `-π < φ ≤ π`. The Jacobian `1 / (x S)` belongs to the density of a
cross section in the variables `(x, Q², φ)`: a sampler that omits it draws events from a different
distribution, although each event is kinematically allowed.

## Main definitions

* `bornMomenta a b z`: the pair `(k', p')` at `z = ((x, Q²), φ)`.
* `bornKinematics a b z`: the same event as a `DisKinematics`.

## Main results

* `minkowskiProduct_bornMomenta_fst_self`, `minkowskiProduct_bornMomenta_snd_self` and
  `timeComponent_bornMomenta_nonneg`: on the kinematic domain both momenta are massless with
  nonnegative energy.
* `norm_transversePart_bornMomenta_fst_sq`: the squared transverse momentum is `(1 - y) Q²`.
* `Q2_bornKinematics`, `xBj_bornKinematics`, `yInel_bornKinematics`: the invariants of the event are
  the parameters `Q²` and `x`, and `y = Q² / (x S)`.
* `bijOn_bornMomenta`: the parameters with `y < 1` correspond one to one to the massless final
  states of nonnegative energy whose total momentum is `x P + k` for some `x ∈ (0, 1]` and whose
  lepton is not collinear with the beams.
* `lintegral_twoBodyMeasure_smul_add`: the two-body phase space at fixed `x` is
  `dQ² dφ / (16π² x S)`.
* `lintegral_lintegral_twoBodyMeasure_smul_add` and `bind_twoBodyMeasure_smul_add_eq_map`: the phase
  space of all `x` is `dx dQ² dφ / (16π² x S)`, as an integral and as an equality of measures.
* `lintegral_lintegral_twoBodyMeasure_smul_smul_add`: the same integral in any frame reached from
  the collinear one by an orthochronous Lorentz transformation.

## References

* E. Byckling and K. Kajantie, *Particle Kinematics* (1973), for two-body phase space in terms of
  the invariant momentum transfer.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics* (1996), Chapter 4, for
  the kinematics of the quark-parton model.
-/

public section

noncomputable section

open MeasureTheory Set Real Lorentz.Vector EpsilonEridani.LightFront
open EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace
open scoped ENNReal Lorentz.Vector

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics

local notation "V" => Lorentz.Vector 3
local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-- The scattered lepton and the struck parton of a leading-order deep-inelastic event with
`z = ((x, Q²), φ)`, for a hadron beam with light-front components `(a, 0, 0)` and a lepton beam
`(0, b, 0)`. The lepton carries the fraction `y = Q² / (x S)` of the plus component `x a` of the
incoming parton, with `S = 2 a b`. -/
def bornMomenta (a b : ℝ) (z : (ℝ × ℝ) × ℝ) : Lorentz.Vector 3 × Lorentz.Vector 3 :=
  masslessPairMomenta (z.1.1 * a) b (z.1.2 / (z.1.1 * (2 * a * b))) z.2

/-- The final state as a massless pair with plus fraction `y = Q² / (x S)`. -/
theorem bornMomenta_def (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    bornMomenta a b z =
      masslessPairMomenta (z.1.1 * a) b (z.1.2 / (z.1.1 * (2 * a * b))) z.2 := (rfl)

/-- The final state depends measurably on `x`, `Q²` and the azimuth. -/
@[fun_prop]
theorem measurable_bornMomenta (a b : ℝ) : Measurable (bornMomenta a b) := by
  unfold bornMomenta
  fun_prop

/-- The final state carries the momentum `x P + k` of the incoming parton and lepton. -/
@[simp]
theorem bornMomenta_fst_add_snd (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (bornMomenta a b z).1 + (bornMomenta a b z).2 =
      z.1.1 • ofLightFront a 0 0 + ofLightFront 0 b 0 := by
  rw [bornMomenta_def, masslessPairMomenta_fst_add_snd, smul_ofLightFront_add_ofLightFront]

section Components

variable {a b : ℝ} {z : (ℝ × ℝ) × ℝ}

/-- The scattered lepton carries the fraction `y = Q² / (x S)` of the plus component `x a`. -/
@[simp]
theorem plusComponent_bornMomenta_fst (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    plusComponent (bornMomenta a b z).1 = z.1.2 / (z.1.1 * (2 * a * b)) * (z.1.1 * a) := by
  rw [bornMomenta_def, plusComponent_masslessPairMomenta_fst]

/-- The struck parton carries the fraction `1 - y` of the plus component `x a`. -/
@[simp]
theorem plusComponent_bornMomenta_snd (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    plusComponent (bornMomenta a b z).2 = (1 - z.1.2 / (z.1.1 * (2 * a * b))) * (z.1.1 * a) := by
  rw [bornMomenta_def, plusComponent_masslessPairMomenta_snd]

/-- The scattered lepton carries the fraction `1 - y` of the minus component `b`. -/
@[simp]
theorem minusComponent_bornMomenta_fst (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    minusComponent (bornMomenta a b z).1 = (1 - z.1.2 / (z.1.1 * (2 * a * b))) * b := by
  rw [bornMomenta_def, minusComponent_masslessPairMomenta_fst]

/-- The struck parton carries the fraction `y` of the minus component `b`. -/
@[simp]
theorem minusComponent_bornMomenta_snd (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    minusComponent (bornMomenta a b z).2 = z.1.2 / (z.1.1 * (2 * a * b)) * b := by
  rw [bornMomenta_def, minusComponent_masslessPairMomenta_snd]

/-- The transverse momentum of the struck parton balances that of the scattered lepton. -/
@[simp]
theorem transversePart_bornMomenta_snd (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    transversePart (bornMomenta a b z).2 = -transversePart (bornMomenta a b z).1 := by
  rw [bornMomenta_def, transversePart_masslessPairMomenta_snd,
    transversePart_masslessPairMomenta_fst]

/-- On the kinematic domain the product of the total light-front components is nonnegative. -/
private theorem mul_mul_nonneg_of_mem_kinematicDomain {z : ℝ × ℝ}
    (hz : z ∈ kinematicDomain (2 * a * b)) : 0 ≤ z.1 * a * b := by
  have h := mul_pos (mem_kinematicDomain.1 hz).1 (pos_of_mem_kinematicDomain hz)
  linarith

/-- On the kinematic domain `y (1 - y) x S = (1 - y) Q²`. -/
private theorem div_mul_one_sub_mul_eq (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    z.1.2 / (z.1.1 * (2 * a * b)) * (1 - z.1.2 / (z.1.1 * (2 * a * b))) * (2 * (z.1.1 * a) * b) =
      (1 - z.1.2 / (z.1.1 * (2 * a * b))) * z.1.2 := by
  have h := (mul_pos (mem_kinematicDomain.1 hz).1 (pos_of_mem_kinematicDomain hz)).ne'
  linear_combination (1 - z.1.2 / (z.1.1 * (2 * a * b))) * div_mul_cancel₀ z.1.2 h

/-- The transverse momentum of the scattered lepton has magnitude `√((1 - y) Q²)` and azimuth
`φ`. -/
theorem transversePart_bornMomenta_fst (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    transversePart (bornMomenta a b z).1 =
      √((1 - z.1.2 / (z.1.1 * (2 * a * b))) * z.1.2) • !₂[cos z.2, sin z.2] := by
  rw [bornMomenta_def, transversePart_masslessPairMomenta_fst, div_mul_one_sub_mul_eq hz]

/-- The squared transverse momentum of the scattered lepton is `(1 - y) Q²`. -/
theorem norm_transversePart_bornMomenta_fst_sq (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    ‖transversePart (bornMomenta a b z).1‖ ^ 2 =
      (1 - z.1.2 / (z.1.1 * (2 * a * b))) * z.1.2 := by
  rw [bornMomenta_def, norm_transversePart_masslessPairMomenta_fst_sq
    (mul_mul_nonneg_of_mem_kinematicDomain hz)
    (Ioc_subset_Icc_self (div_mem_Ioc_of_mem_kinematicDomain hz)),
    div_mul_one_sub_mul_eq hz]

/-- The scattered lepton is light-like. -/
theorem minkowskiProduct_bornMomenta_fst_self (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    ⟪(bornMomenta a b z).1, (bornMomenta a b z).1⟫ₘ = 0 :=
  minkowskiProduct_masslessPairMomenta_fst_self (mul_mul_nonneg_of_mem_kinematicDomain hz)
    (Ioc_subset_Icc_self (div_mem_Ioc_of_mem_kinematicDomain hz)) z.2

/-- The struck parton is light-like. -/
theorem minkowskiProduct_bornMomenta_snd_self (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    ⟪(bornMomenta a b z).2, (bornMomenta a b z).2⟫ₘ = 0 :=
  minkowskiProduct_masslessPairMomenta_snd_self (mul_mul_nonneg_of_mem_kinematicDomain hz)
    (Ioc_subset_Icc_self (div_mem_Ioc_of_mem_kinematicDomain hz)) z.2

/-- The scattered lepton and the struck parton have nonnegative energies. -/
theorem timeComponent_bornMomenta_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    0 ≤ (bornMomenta a b z).1.timeComponent ∧ 0 ≤ (bornMomenta a b z).2.timeComponent :=
  timeComponent_masslessPairMomenta_nonneg (mul_nonneg (mem_kinematicDomain.1 hz).1.le ha) hb
    (Ioc_subset_Icc_self (div_mem_Ioc_of_mem_kinematicDomain hz)) z.2

end Components

/-- The leading-order event as a `DisKinematics`, with the struck parton as the outgoing hadronic
momentum. -/
def bornKinematics (a b : ℝ) (z : (ℝ × ℝ) × ℝ) : DisKinematics (Lorentz.Vector 3) where
  p := ofLightFront a 0 0
  pPrime := (bornMomenta a b z).2
  k := ofLightFront 0 b 0
  kPrime := (bornMomenta a b z).1
  q := ofLightFront 0 b 0 - (bornMomenta a b z).1
  hq := rfl

/-- The incoming hadron is the beam `(a, 0, 0)`. -/
@[simp]
theorem bornKinematics_p (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (bornKinematics a b z).p = ofLightFront a 0 0 := (rfl)

/-- The outgoing hadronic momentum is the struck parton. -/
@[simp]
theorem bornKinematics_pPrime (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (bornKinematics a b z).pPrime = (bornMomenta a b z).2 := (rfl)

/-- The incoming lepton is the beam `(0, b, 0)`. -/
@[simp]
theorem bornKinematics_k (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (bornKinematics a b z).k = ofLightFront 0 b 0 := (rfl)

/-- The outgoing lepton is the first momentum of the final state. -/
@[simp]
theorem bornKinematics_kPrime (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (bornKinematics a b z).kPrime = (bornMomenta a b z).1 := (rfl)

/-- The momentum transfer is `k - k'`. -/
@[simp]
theorem bornKinematics_q (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (bornKinematics a b z).q = ofLightFront 0 b 0 - (bornMomenta a b z).1 := (rfl)

section Invariants

variable {a b : ℝ} {z : (ℝ × ℝ) × ℝ}

/-- The momentum transfer from the lepton to the hadron: `P·q = y P·k`. -/
private theorem minkowskiProduct_p_q_bornKinematics (a b : ℝ) (z : (ℝ × ℝ) × ℝ) :
    ⟪(bornKinematics a b z).p, (bornKinematics a b z).q⟫ₘ =
      z.1.2 / (z.1.1 * (2 * a * b)) * (a * b) := by
  simp only [bornKinematics_p, bornKinematics_q, minkowskiProduct_ofLightFront_left,
    minusComponent_sub, minusComponent_ofLightFront, minusComponent_bornMomenta_fst,
    inner_zero_left]
  ring

/-- The virtuality of the event is the parameter `Q²`. -/
theorem Q2_bornKinematics (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    (bornKinematics a b z).Q2 η = z.1.2 := by
  have hnull := minkowskiProduct_bornMomenta_fst_self hz
  have h0 := (mul_pos (mem_kinematicDomain.1 hz).1 (pos_of_mem_kinematicDomain hz)).ne'
  have hk : ⟪(ofLightFront 0 b 0 : V), (bornMomenta a b z).1⟫ₘ = z.1.2 / 2 := by
    simp only [minkowskiProduct_ofLightFront_left, plusComponent_bornMomenta_fst, inner_zero_left]
    linear_combination div_mul_cancel₀ z.1.2 h0 / 2
  rw [DisKinematics.Q2_def, ContinuousLinearMap.toBilinForm_apply, bornKinematics_q]
  simp only [map_sub, sub_apply, hnull, hk, minkowskiProduct_symm (bornMomenta a b z).1,
    minkowskiProduct_ofLightFront_self, norm_zero]
  ring

/-- The Bjorken variable of the event is the parameter `x`. -/
theorem xBj_bornKinematics (hz : z.1 ∈ kinematicDomain (2 * a * b)) :
    (bornKinematics a b z).xBj η = z.1.1 := by
  obtain ⟨hx, -, hQ, -⟩ := mem_kinematicDomain.1 hz
  have hS := pos_of_mem_kinematicDomain hz
  have ha : a ≠ 0 := by rintro rfl; simp at hS
  have hb : b ≠ 0 := by rintro rfl; simp at hS
  rw [DisKinematics.xBj_def, Q2_bornKinematics hz, ContinuousLinearMap.toBilinForm_apply,
    minkowskiProduct_p_q_bornKinematics]
  field_simp

/-- The inelasticity of the event is `Q² / (x S)`. -/
theorem yInel_bornKinematics (ha : a ≠ 0) (hb : b ≠ 0) (z : (ℝ × ℝ) × ℝ) :
    (bornKinematics a b z).yInel η = z.1.2 / (z.1.1 * (2 * a * b)) := by
  have hpk : ⟪(bornKinematics a b z).p, (bornKinematics a b z).k⟫ₘ = a * b := by
    simp
  rw [DisKinematics.yInel_def, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_p_q_bornKinematics, hpk,
    mul_div_cancel_right₀ _ (mul_ne_zero ha hb)]

end Invariants

/-- The parameters `(x, Q², φ)` with `y < 1` correspond one to one to the final states of two
massless momenta of nonnegative energy that carry the momentum `x P + k` for some `x ∈ (0, 1]` and
whose lepton is not collinear with the beams. -/
theorem bijOn_bornMomenta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BijOn (bornMomenta a b)
      ({z | z ∈ kinematicDomain (2 * a * b) ∧ z.2 < z.1 * (2 * a * b)} ×ˢ Ioc (-π) π)
      {q | (∃ x ∈ Ioc (0 : ℝ) 1, q.1 + q.2 = x • ofLightFront a 0 0 + ofLightFront 0 b 0) ∧
        ⟪q.1, q.1⟫ₘ = 0 ∧ 0 ≤ q.1.timeComponent ∧ ⟪q.2, q.2⟫ₘ = 0 ∧ 0 ≤ q.2.timeComponent ∧
        transversePart q.1 ≠ 0} := by
  have hS : 0 < 2 * a * b := by positivity
  have hy {z : ℝ × ℝ} (hz : z ∈ kinematicDomain (2 * a * b)) (hlt : z.2 < z.1 * (2 * a * b)) :
      z.2 / (z.1 * (2 * a * b)) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hx, -, hQ, -⟩ := mem_kinematicDomain.1 hz
    have h0 := mul_pos hx hS
    exact ⟨div_pos hQ h0, (div_lt_one h0).2 hlt⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨⟨hz, hlt⟩, hφ⟩
    obtain ⟨hx, hx1, -⟩ := mem_kinematicDomain.1 hz
    have h := (bijOn_masslessPairMomenta (mul_pos hx ha) hb).mapsTo (mk_mem_prod (hy hz hlt) hφ)
    exact ⟨⟨z.1.1, ⟨hx, hx1⟩, bornMomenta_fst_add_snd a b z⟩, h.2⟩
  · rintro z ⟨⟨hz, hlt⟩, hφ⟩ z' ⟨⟨hz', hlt'⟩, hφ'⟩ h
    have hx : z.1.1 = z'.1.1 := by
      have hsum := congrArg (fun q : V × V => plusComponent (q.1 + q.2)) h
      simpa [ha.ne'] using hsum
    have hx' := (mem_kinematicDomain.1 hz').1
    rw [bornMomenta_def, bornMomenta_def, hx] at h
    have hinj := (bijOn_masslessPairMomenta (mul_pos hx' ha) hb).injOn
      (mk_mem_prod (by simpa only [hx] using hy hz hlt) hφ) (mk_mem_prod (hy hz' hlt') hφ') h
    rw [Prod.mk.injEq, div_left_inj₀ (mul_pos hx' hS).ne'] at hinj
    exact Prod.ext (Prod.ext hx hinj.1) hinj.2
  · rintro q ⟨⟨x, hx, hsum⟩, hq⟩
    rw [smul_ofLightFront_add_ofLightFront] at hsum
    obtain ⟨⟨y, φ⟩, ⟨hy', hφ⟩, rfl⟩ :=
      (bijOn_masslessPairMomenta (mul_pos hx.1 ha) hb).surjOn ⟨hsum, hq⟩
    have h0 := mul_pos hx.1 hS
    refine ⟨((x, y * (x * (2 * a * b))), φ), ⟨⟨mem_kinematicDomain.2
      ⟨hx.1, hx.2, mul_pos hy'.1 h0, mul_le_of_le_one_left h0.le hy'.2.le⟩,
      mul_lt_of_lt_one_left h0 hy'.2⟩, hφ⟩, ?_⟩
    simp only [bornMomenta_def, mul_div_cancel_right₀ _ h0.ne']

/-! ### The phase-space measure -/

/-- The two-body phase space of the leading-order final state at fixed `x` is
`dQ² dφ / (16π² x S)`. -/
theorem lintegral_twoBodyMeasure_smul_add {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoBodyMeasure (x • ofLightFront a 0 0 + ofLightFront 0 b 0) 0 0 =
      ∫⁻ p in Ioc 0 (x * (2 * a * b)) ×ˢ Ioc (-π) π,
        ENNReal.ofReal (1 / (16 * π ^ 2 * (x * (2 * a * b)))) *
          F (bornMomenta a b ((x, p.1), p.2)) := by
  have hc : 0 < x * (2 * a * b) := by positivity
  rw [smul_ofLightFront_add_ofLightFront,
    lintegral_twoBodyMeasure_ofLightFront_zero (mul_pos hx ha) hb hF, Measure.volume_eq_prod,
    setLIntegral_prod _ (by fun_prop), setLIntegral_prod _ (by fun_prop),
    setLIntegral_Ioo_zero_one_eq_setLIntegral_Ioc hc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
  simp only [bornMomenta_def]

/-- The phase space of the leading-order final state is `dx dQ² dφ / (16π² x S)`: the integral of
an observable over the two-body phase space at total momentum `x P + k`, and then over
`x ∈ (0, 1]`, is its integral over the kinematic domain and the azimuth with that weight. -/
theorem lintegral_lintegral_twoBodyMeasure_smul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ioc (0 : ℝ) 1,
        ∫⁻ q, F q ∂twoBodyMeasure (x • ofLightFront a 0 0 + ofLightFront 0 b 0) 0 0 =
      ∫⁻ z in kinematicDomain (2 * a * b) ×ˢ Ioc (-π) π,
        ENNReal.ofReal (1 / (16 * π ^ 2 * (z.1.1 * (2 * a * b)))) * F (bornMomenta a b z) := by
  have hG : Measurable fun z : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (1 / (16 * π ^ 2 * (z.1.1 * (2 * a * b)))) * F (bornMomenta a b z) := by
    fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hG.aemeasurable,
    setLIntegral_kinematicDomain hG.lintegral_prod_right'.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [lintegral_twoBodyMeasure_smul_add ha hb hx.1 hF]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]

/-- The phase space of the leading-order final state, as an equality of measures: the two-body
measures at total momentum `x P + k`, integrated over `x ∈ (0, 1]`, are the measure
`dx dQ² dφ / (16π² x S)` transported by `bornMomenta`. -/
theorem bind_twoBodyMeasure_smul_add_eq_map {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((volume.restrict (Ioc (0 : ℝ) 1)).bind fun x =>
        twoBodyMeasure (x • ofLightFront a 0 0 + ofLightFront 0 b 0) 0 0) =
      ((volume.restrict (kinematicDomain (2 * a * b) ×ˢ Ioc (-π) π)).withDensity fun z =>
        ENNReal.ofReal (1 / (16 * π ^ 2 * (z.1.1 * (2 * a * b))))).map (bornMomenta a b) := by
  have hm : Measurable fun x : ℝ =>
      twoBodyMeasure (x • ofLightFront a 0 0 + ofLightFront 0 b 0) 0 0 := by
    simp only [smul_ofLightFront_add_ofLightFront]
    fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [Measure.lintegral_bind hm.aemeasurable hF.aemeasurable,
    lintegral_lintegral_twoBodyMeasure_smul_add ha hb hF, lintegral_map hF (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply]

/-- The phase space of the leading-order final state in the frame reached from the collinear one by
an orthochronous Lorentz transformation `Λ`: the weight `1 / (16π² x S)` is the same, and the final
state is transformed by `Λ`. -/
theorem lintegral_lintegral_twoBodyMeasure_smul_smul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Λ : LorentzGroup 3} (hΛ : LorentzGroup.IsOrthochronous Λ)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ioc (0 : ℝ) 1,
        ∫⁻ q, F q ∂twoBodyMeasure (Λ • (x • ofLightFront a 0 0 + ofLightFront 0 b 0)) 0 0 =
      ∫⁻ z in kinematicDomain (2 * a * b) ×ˢ Ioc (-π) π,
        ENNReal.ofReal (1 / (16 * π ^ 2 * (z.1.1 * (2 * a * b)))) *
          F (Λ • bornMomenta a b z) := by
  simp_rw [← (measurePreserving_smul_twoBodyMeasure_of_isOrthochronous hΛ _ 0 0).lintegral_comp hF]
  exact lintegral_lintegral_twoBodyMeasure_smul_add ha hb (hF.comp (measurable_const_smul Λ))

end EpsilonEridani.QFT.Scattering.DIS.Kinematics
