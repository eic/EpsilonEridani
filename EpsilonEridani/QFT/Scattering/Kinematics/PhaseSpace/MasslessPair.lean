/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.TwoBody
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
import EpsilonEridani.Mathematics.Geometry.Sphere.SphericalCoordinates
import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.ContinuousAction
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Two-body phase space of a massless pair in light-front variables

A total momentum without transverse part has light-front components `(a, b, 0)`, and is time-like of
positive energy when `a, b > 0`; its invariant mass squared is `s = 2 a b`. A pair of massless
momenta adding up to it is given by the fraction `y ∈ (0, 1)` of the plus component carried by the
first momentum, and by an azimuth `φ`: the first is `(y a, (1 - y) b, k_T)` and the second is
`((1 - y) a, y b, -k_T)`, with `‖k_T‖² = y (1 - y) s`. In these variables the two-body phase-space
measure is `dy dφ / (16π²)`: it is flat, and depends on neither `a` nor `b`.

For a `2 → 2` collision of massless beams along the axis, `y s` and `(1 - y) s` are minus the two
invariant momentum transfers.

## Main definitions

* `masslessPairMomenta a b y φ`: the pair with plus fraction `y` and azimuth `φ`.

## Main results

* `masslessPairMomenta_fst_add_snd`, `minkowskiProduct_masslessPairMomenta_fst_self` and
  `minkowskiProduct_masslessPairMomenta_snd_self`: the pair adds up to `(a, b, 0)` and is massless.
* `bijOn_masslessPairMomenta`: every such pair of nonnegative energies, not collinear with the axis,
  comes from exactly one `(y, φ) ∈ (0, 1) × (-π, π]`.
* `lintegral_twoBodyMeasure_ofLightFront_zero` and `twoBodyMeasure_ofLightFront_zero_eq_smul_map`:
  the two-body measure is `dy dφ / (16π²)`, as an integral and as an equality of measures.

## References

* E. Byckling and K. Kajantie, *Particle Kinematics* (1973), for two-body phase space in terms of
  the invariant momentum transfer.
-/

public section

noncomputable section

open MeasureTheory Set Real Lorentz.Vector EpsilonEridani.LightFront
open scoped ENNReal Lorentz.Vector

namespace EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace

/-- The pair of massless momenta with total light-front components `(a, b, 0)` in which the first
momentum carries the fraction `y` of the plus component and has azimuth `φ`. The magnitude of the
transverse momentum is `√(y (1 - y) s)`, with `s = 2 a b`. -/
def masslessPairMomenta (a b y φ : ℝ) : Lorentz.Vector 3 × Lorentz.Vector 3 :=
  (ofLightFront (y * a) ((1 - y) * b) (√(y * (1 - y) * (2 * a * b)) • !₂[cos φ, sin φ]),
    ofLightFront ((1 - y) * a) (y * b) (-(√(y * (1 - y) * (2 * a * b)) • !₂[cos φ, sin φ])))

/-- The pair in terms of its light-front components. -/
theorem masslessPairMomenta_def (a b y φ : ℝ) :
    masslessPairMomenta a b y φ =
      (ofLightFront (y * a) ((1 - y) * b) (√(y * (1 - y) * (2 * a * b)) • !₂[cos φ, sin φ]),
        ofLightFront ((1 - y) * a) (y * b)
          (-(√(y * (1 - y) * (2 * a * b)) • !₂[cos φ, sin φ]))) := (rfl)

/-- The pair depends measurably on the light-front components of the total momentum, the plus
fraction and the azimuth. -/
@[fun_prop]
theorem _root_.Measurable.masslessPairMomenta {α : Type*} [MeasurableSpace α] {a b y φ : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hy : Measurable y) (hφ : Measurable φ) :
    Measurable fun x => masslessPairMomenta (a x) (b x) (y x) (φ x) := by
  unfold PhaseSpace.masslessPairMomenta
  fun_prop

/-- The two momenta add up to the total momentum. -/
@[simp]
theorem masslessPairMomenta_fst_add_snd (a b y φ : ℝ) :
    (masslessPairMomenta a b y φ).1 + (masslessPairMomenta a b y φ).2 = ofLightFront a b 0 := by
  rw [masslessPairMomenta_def, ← ofLightFront_add, add_neg_cancel]
  congr 1 <;> ring

/-- The vector `√c (cos φ, sin φ)` has squared norm `c`. -/
private theorem norm_sq_smul_azimuth {c : ℝ} (hc : 0 ≤ c) (φ : ℝ) :
    ‖√c • !₂[cos φ, sin φ]‖ ^ 2 = c := by
  rw [norm_smul, mul_pow, EuclideanSpace.norm_sq_eq]
  simp [sq_sqrt hc]

/-- The first momentum is light-like. -/
theorem minkowskiProduct_masslessPairMomenta_fst_self {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ∈ Icc 0 1) (φ : ℝ) :
    ⟪(masslessPairMomenta a b y φ).1, (masslessPairMomenta a b y φ).1⟫ₘ = 0 := by
  have := sub_nonneg.2 hy.2
  have := hy.1
  rw [masslessPairMomenta_def, minkowskiProduct_ofLightFront_self,
    norm_sq_smul_azimuth (by positivity)]
  ring

/-- The second momentum is light-like. -/
theorem minkowskiProduct_masslessPairMomenta_snd_self {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ∈ Icc 0 1) (φ : ℝ) :
    ⟪(masslessPairMomenta a b y φ).2, (masslessPairMomenta a b y φ).2⟫ₘ = 0 := by
  have := sub_nonneg.2 hy.2
  have := hy.1
  rw [masslessPairMomenta_def, minkowskiProduct_ofLightFront_self, norm_neg,
    norm_sq_smul_azimuth (by positivity)]
  ring

/-- A pair with plus fraction in the unit interval has nonnegative energies. -/
theorem timeComponent_masslessPairMomenta_nonneg {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ∈ Icc 0 1) (φ : ℝ) :
    0 ≤ (masslessPairMomenta a b y φ).1.timeComponent ∧
      0 ≤ (masslessPairMomenta a b y φ).2.timeComponent := by
  have := sub_nonneg.2 hy.2
  have := hy.1
  simp only [masslessPairMomenta_def, timeComponent, ofLightFront_inl]
  constructor <;> positivity

/-- Every vector of the transverse plane has polar coordinates with azimuth in `(-π, π]`. -/
private theorem exists_norm_smul_azimuth_eq (kT : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ ∈ Ioc (-π) π, ‖kT‖ • !₂[cos φ, sin φ] = kT := by
  let w : ℂ := ⟨kT 0, kT 1⟩
  have hw : ‖w‖ = ‖kT‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
    simp [w, Fin.sum_univ_two]
  have hcos : ‖kT‖ * cos w.arg = kT 0 := by rw [← hw, Complex.norm_mul_cos_arg]
  have hsin : ‖kT‖ * sin w.arg = kT 1 := by rw [← hw, Complex.norm_mul_sin_arg]
  refine ⟨w.arg, Complex.arg_mem_Ioc w, ?_⟩
  ext i
  fin_cases i <;> simp [hcos, hsin]

/-- The transverse momentum of a pair in the interior of the phase space is nonzero. -/
private theorem sqrt_mul_one_sub_mul_pos {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ Ioo 0 1) : 0 < √(y * (1 - y) * (2 * a * b)) := by
  have := hy.1
  have := sub_pos.2 hy.2
  positivity

private theorem injOn_masslessPairMomenta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InjOn (fun p : ℝ × ℝ => masslessPairMomenta a b p.1 p.2) (Ioo 0 1 ×ˢ Ioc (-π) π) := by
  intro p hp p' hp' h
  have h1 := congrArg Prod.fst h
  simp only [masslessPairMomenta_def] at h1
  have hy : p.1 = p'.1 := by
    simpa [ha.ne'] using congrArg plusComponent h1
  have hT := congrArg transversePart h1
  rw [transversePart_ofLightFront, transversePart_ofLightFront, hy,
    smul_right_inj (sqrt_mul_one_sub_mul_pos ha hb hp'.1).ne'] at hT
  have hcos : cos p.2 = cos p'.2 := by simpa using congrArg (· 0) hT
  have hsin : sin p.2 = sin p'.2 := by simpa using congrArg (· 1) hT
  refine Prod.ext hy ?_
  rw [← Complex.arg_cos_add_sin_mul_I hp.2, ← Complex.arg_cos_add_sin_mul_I hp'.2,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin, Complex.ofReal_cos,
    Complex.ofReal_sin]

private theorem surjOn_masslessPairMomenta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    SurjOn (fun p : ℝ × ℝ => masslessPairMomenta a b p.1 p.2) (Ioo 0 1 ×ˢ Ioc (-π) π)
      {q | q.1 + q.2 = ofLightFront a b 0 ∧ ⟪q.1, q.1⟫ₘ = 0 ∧ 0 ≤ q.1.timeComponent ∧
        ⟪q.2, q.2⟫ₘ = 0 ∧ 0 ≤ q.2.timeComponent ∧ transversePart q.1 ≠ 0} := by
  intro q hq
  obtain ⟨hsum, h1, hE, h2, -, hT⟩ := hq
  obtain ⟨u, v, kT, hq1⟩ : ∃ u v kT, q.1 = ofLightFront u v kT :=
    ⟨_, _, _, (ofLightFront_plusComponent_minusComponent_transversePart q.1).symm⟩
  have hq2 : q.2 = ofLightFront (a - u) (b - v) (-kT) := by
    rw [eq_sub_of_add_eq' hsum, hq1, sub_eq_add_neg, ← ofLightFront_neg, ← ofLightFront_add,
      zero_add, sub_eq_add_neg, sub_eq_add_neg]
  rw [hq1, transversePart_ofLightFront] at hT
  rw [hq1, minkowskiProduct_ofLightFront_self] at h1
  rw [hq2, minkowskiProduct_ofLightFront_self, norm_neg] at h2
  have hkT : 0 < ‖kT‖ ^ 2 := by positivity
  have huv : 0 < u * v := by linarith
  have hadd : 0 ≤ u + v := by
    rw [hq1, timeComponent, ofLightFront_inl] at hE
    simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < √2)).1 hE
  have hu : 0 < u := by
    by_contra! h
    nlinarith [neg_of_mul_pos_right huv h]
  have hv : 0 < v := pos_of_mul_pos_right huv hu.le
  have hline : a * v + b * u = a * b := by linarith
  have hvb : (1 - u / a) * b = v := by
    field_simp
    linarith
  have hnorm : √(u / a * (1 - u / a) * (2 * a * b)) = ‖kT‖ := by
    rw [show u / a * (1 - u / a) * (2 * a * b) = ‖kT‖ ^ 2 by
      rw [show u / a * (1 - u / a) * (2 * a * b) = 2 * (u / a * a) * ((1 - u / a) * b) by ring,
        hvb, div_mul_cancel₀ _ ha.ne']
      linarith, sqrt_sq (norm_nonneg _)]
  obtain ⟨φ, hφ, hkT'⟩ := exists_norm_smul_azimuth_eq kT
  refine ⟨(u / a, φ), ⟨⟨by positivity, (div_lt_one ha).2 ?_⟩, hφ⟩, ?_⟩
  · nlinarith
  · have hfst : (masslessPairMomenta a b (u / a) φ).1 = q.1 := by
      rw [masslessPairMomenta_def, hq1, hnorm, hkT', hvb, div_mul_cancel₀ _ ha.ne']
    exact Prod.ext hfst (add_left_cancel (a := q.1) (by
      rw [← hfst, masslessPairMomenta_fst_add_snd, hfst, hsum]))

/-- The plus fraction and the azimuth parametrize, without repetition, the pairs of massless momenta
of nonnegative energy that add up to `(a, b, 0)` and are not collinear with the axis. -/
theorem bijOn_masslessPairMomenta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BijOn (fun p : ℝ × ℝ => masslessPairMomenta a b p.1 p.2) (Ioo 0 1 ×ˢ Ioc (-π) π)
      {q | q.1 + q.2 = ofLightFront a b 0 ∧ ⟪q.1, q.1⟫ₘ = 0 ∧ 0 ≤ q.1.timeComponent ∧
        ⟪q.2, q.2⟫ₘ = 0 ∧ 0 ≤ q.2.timeComponent ∧ transversePart q.1 ≠ 0} := by
  refine ⟨fun p hp => ?_, injOn_masslessPairMomenta ha hb, surjOn_masslessPairMomenta ha hb⟩
  have hc := sqrt_pos.1 (sqrt_mul_one_sub_mul_pos ha hb hp.1)
  have hy := Ioo_subset_Icc_self hp.1
  have hE := timeComponent_masslessPairMomenta_nonneg ha.le hb.le hy p.2
  refine ⟨masslessPairMomenta_fst_add_snd .., minkowskiProduct_masslessPairMomenta_fst_self
    ha.le hb.le hy _, hE.1, minkowskiProduct_masslessPairMomenta_snd_self ha.le hb.le hy _,
    hE.2, fun h => ?_⟩
  have hnorm := norm_sq_smul_azimuth hc.le p.2
  simp only [masslessPairMomenta_def, transversePart_ofLightFront] at h
  rw [h, norm_zero, zero_pow two_ne_zero] at hnorm
  exact hc.ne hnorm

/-- The Doppler factor `√(a / b)` turns the light-front component `√(2 a b) / √2` of a rest vector
into `a`. -/
private theorem sqrt_div_mul_sqrt_two_mul_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a / b) * (√(2 * a * b) / √2) = a := by
  rw [← sqrt_div' _ zero_le_two, ← sqrt_mul (by positivity), sqrt_eq_iff_mul_self_eq_of_pos ha]
  field_simp

/-- A boost along the axis takes the rest vector of mass `√(2 a b)` to light-front components
`(a, b, 0)`. Its two Doppler factors are `√(a / b)` and `√(b / a)`. -/
private theorem exists_boost_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (β : ℝ) (hβ : |β| < 1), ∀ p : Lorentz.Vector 3,
      LorentzGroup.boost (2 : Fin 3) β hβ • p =
        ofLightFront (√(a / b) * plusComponent p) (√(b / a) * minusComponent p)
          (transversePart p) := by
  have hβ : |tanh (log √(b / a))| < 1 := abs_tanh_lt_one _
  refine ⟨_, hβ, fun p => ext_lightFront ?_ ?_ ?_⟩
  · rw [plusComponent_boost_two, plusComponent_ofLightFront,
      LorentzGroup.γ_mul_one_sub_eq_exp_neg_artanh hβ, artanh_tanh, exp_neg,
      exp_log (by positivity), ← sqrt_inv, inv_div]
  · rw [minusComponent_boost_two, minusComponent_ofLightFront,
      LorentzGroup.γ_mul_one_add_eq_exp_artanh hβ, artanh_tanh, exp_log (by positivity)]
  · simp

/-- The light-front components of a rest vector. -/
private theorem ofTimeAndSpatial_zero_eq_ofLightFront (M : ℝ) :
    (Lorentz.Vector.ofTimeAndSpatial M 0 : Lorentz.Vector 3) =
      ofLightFront (M / √2) (M / √2) 0 := by
  refine ext_lightFront ?_ ?_ ?_
  · rw [plusComponent_ofLightFront]
    simp [plusComponent_def]
  · rw [minusComponent_ofLightFront]
    simp [minusComponent_def]
  · ext i
    fin_cases i <;> simp [transversePart_def]

/-- The light-front components of a massless on-shell momentum of energy `‖p‖`. -/
private theorem onShellMomentum_zero_eq_ofLightFront (p : EuclideanSpace ℝ (Fin 3)) :
    onShellMomentum 0 p =
      ofLightFront ((‖p‖ + p 2) / √2) ((‖p‖ - p 2) / √2) !₂[p 0, p 1] := by
  refine ext_lightFront ?_ ?_ ?_
  · simp [plusComponent_def, onShellMomentum_def]
  · simp [minusComponent_def, onShellMomentum_def]
  · ext i
    fin_cases i <;> simp [transversePart_def, onShellMomentum_def]

/-- In the frame where the total momentum is `(a, b, 0)`, a massless pair emitted at rest-frame
polar angle `θ` has plus fraction `y = (1 + cos θ) / 2`. -/
private theorem smul_twoBodyRestMomenta_sphericalDirection {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Λ : LorentzGroup 3} (hΛ : ∀ p : Lorentz.Vector 3, Λ • p =
      ofLightFront (√(a / b) * plusComponent p) (√(b / a) * minusComponent p) (transversePart p))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    Λ • twoBodyRestMomenta √(2 * a * b) 0 0 (sphericalDirection θ φ) =
      masslessPairMomenta a b ((1 + cos θ) / 2) φ := by
  have hplus := sqrt_div_mul_sqrt_two_mul_mul ha hb
  have hminus := sqrt_div_mul_sqrt_two_mul_mul hb ha
  rw [mul_right_comm 2 b a] at hminus
  have hT : √((1 + cos θ) / 2 * (1 - (1 + cos θ) / 2) * (2 * a * b)) =
      √(2 * a * b) / 2 * sin θ := by
    have hsin := sin_pos_of_mem_Ioo hθ
    rw [show (1 + cos θ) / 2 * (1 - (1 + cos θ) / 2) * (2 * a * b) =
      2 * a * b * (sin θ / 2) ^ 2 by rw [div_pow, sin_sq]; ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
    ring
  have hnorm : ‖(√(2 * a * b) / 2) • (sphericalDirection θ φ : EuclideanSpace ℝ (Fin 3))‖ =
      √(2 * a * b) / 2 := TauCeti.norm_smul_of_mem_sphere (by positivity) _
  rw [twoBodyRestMomenta_def, twoBodyMomentum_zero_zero, masslessPairMomenta_def, hT]
  simp only [Prod.smul_mk, hΛ, onShellMomentum_zero_eq_ofLightFront, plusComponent_ofLightFront,
    minusComponent_ofLightFront, transversePart_ofLightFront, norm_neg, hnorm, Prod.mk.injEq]
  constructor
  · congr 1
    · simp
      linear_combination (1 + cos θ) / 2 * hplus
    · simp
      linear_combination (1 - cos θ) / 2 * hminus
    · ext i
      fin_cases i <;> simp <;> ring
  · congr 1
    · simp
      linear_combination (1 - cos θ) / 2 * hplus
    · simp
      linear_combination (1 + cos θ) / 2 * hminus
    · ext i
      fin_cases i <;> simp <;> ring

/-- The substitution `y = (1 + cos θ) / 2` from the polar angle to the plus fraction. -/
private theorem setLIntegral_sin_mul_comp_one_add_cos_div_two (f : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) * f ((1 + cos θ) / 2) =
      2 * ∫⁻ y in Ioo (0 : ℝ) 1, f y := by
  have himage : (fun θ => (1 + cos θ) / 2) '' Ioo 0 π = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
      have h2 := cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
      rw [cos_zero] at h1
      rw [cos_pi] at h2
      constructor <;> simp only <;> linarith
    · intro hy
      refine ⟨arccos (2 * y - 1), ⟨arccos_pos.2 (by linarith [hy.2]), ?_⟩, ?_⟩
      · exact (arccos_le_pi _).lt_of_ne fun h => by
          rw [arccos_eq_pi] at h
          linarith [hy.1]
      · simp only [cos_arccos (by linarith [hy.1] : -1 ≤ 2 * y - 1) (by linarith [hy.2])]
        ring
  have hinj : InjOn (fun θ => (1 + cos θ) / 2) (Ioo 0 π) := fun x hx y hy hxy =>
    injOn_cos (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (by simpa using hxy)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (((hasDerivAt_cos θ).const_add 1).div_const 2).hasDerivWithinAt) hinj,
    ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin := sin_pos_of_mem_Ioo hθ
  rw [← mul_assoc, neg_div, abs_neg, abs_of_pos (by positivity),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  congr 2
  ring

/-- The integral of an observable over the phase space of a massless pair with total light-front
components `(a, b, 0)` is its integral over the plus fraction `y` and the azimuth `φ`, divided by
`16π²`. -/
theorem lintegral_twoBodyMeasure_ofLightFront_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : Lorentz.Vector 3 × Lorentz.Vector 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoBodyMeasure (ofLightFront a b 0) 0 0 =
      ENNReal.ofReal (1 / (16 * π ^ 2)) *
        ∫⁻ p in Ioo 0 1 ×ˢ Ioo (-π) π, F (masslessPairMomenta a b p.1 p.2) := by
  obtain ⟨β, hβ, hboost⟩ := exists_boost_two ha hb
  have hM : 0 < √(2 * a * b) := by positivity
  have hP : LorentzGroup.boost (2 : Fin 3) β hβ •
      (Lorentz.Vector.ofTimeAndSpatial √(2 * a * b) 0 : Lorentz.Vector 3) =
        ofLightFront a b 0 := by
    have hminus := sqrt_div_mul_sqrt_two_mul_mul hb ha
    rw [mul_right_comm 2 b a] at hminus
    rw [ofTimeAndSpatial_zero_eq_ofLightFront, hboost, plusComponent_ofLightFront,
      minusComponent_ofLightFront, transversePart_ofLightFront,
      sqrt_div_mul_sqrt_two_mul_mul ha hb, hminus]
  have hF' := hF.comp (measurable_const_smul (LorentzGroup.boost (2 : Fin 3) β hβ))
  rw [← hP, twoBodyMeasure_eq_map_smul_of_isOrthochronous
      (LorentzGroup.isOrthochronous_boost 2 hβ) hM, lintegral_map hF (measurable_const_smul _)]
  refine (lintegral_twoBodyRestMeasure (by simpa using hM) hF').trans ?_
  rw [lintegral_toSphere_eq_setLIntegral_sphericalDirection
      (F := fun u => (F ∘ (LorentzGroup.boost (2 : Fin 3) β hβ • ·)) (twoBodyRestMomenta _ 0 0 u))
      (hF'.comp (measurable_twoBodyRestMomenta_left ..)), Measure.volume_eq_prod,
    setLIntegral_prod_symm _ (by fun_prop), setLIntegral_prod_symm _ (by fun_prop),
    twoBodyMomentum_zero_zero]
  have hinner (φ : ℝ) : ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) *
      F (LorentzGroup.boost (2 : Fin 3) β hβ •
        twoBodyRestMomenta √(2 * a * b) 0 0 (sphericalDirection θ φ)) =
      2 * ∫⁻ y in Ioo (0 : ℝ) 1, F (masslessPairMomenta a b y φ) := by
    rw [← setLIntegral_sin_mul_comp_one_add_cos_div_two fun y => F (masslessPairMomenta a b y φ)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    simp only [smul_twoBodyRestMomenta_sphericalDirection ha hb hboost hθ φ]
  simp only [Function.comp_apply, hinner]
  rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- The two-body phase-space measure of a massless pair with total light-front components
`(a, b, 0)` is `dy dφ / (16π²)` on `(0, 1) × (-π, π)`, transported by `masslessPairMomenta`. -/
theorem twoBodyMeasure_ofLightFront_zero_eq_smul_map {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    twoBodyMeasure (ofLightFront a b 0) 0 0 =
      ENNReal.ofReal (1 / (16 * π ^ 2)) •
        (volume.restrict (Ioo 0 1 ×ˢ Ioo (-π) π)).map
          fun p => masslessPairMomenta a b p.1 p.2 := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_twoBodyMeasure_ofLightFront_zero ha hb hF, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hF (by fun_prop)]

end EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace
