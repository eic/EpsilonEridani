/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.OnShellTriangle
public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Boundary value of the crossed on-shell triangle coefficient

For a pair of massive charged legs, crossing one momentum replaces the positive profile
`((1 - t) p + t q)²` by `((1 - t) p - t q)²`. Above the pair threshold the crossed
profile has two interior zeros. Taking the mixed invariant to `-b` from the lower half-plane
along `-b - iε` as `ε → 0⁺` fixes the Feynman boundary value of the inverse-profile integral.
Its real part matches the uncrossed pair after the sign of the momentum contraction is
reversed, and its imaginary part gives the coefficient of the infrared phase.

The imaginary part of the denominator is `-2 ε t (1 - t)` for `ε > 0`, which fixes the
`-i0` prescription at both interior poles. The integral treated here is the angular
coefficient. The radial asymptotic of the photon-mass-regulated crossed triangle is a
separate limit.

## References

* D. R. Yennie, S. C. Frautschi and H. Suura, Ann. Phys. **13** (1961), 379–452.
* `TauCeti.integral_inv_linear_mul_eq_log_sub` for the logarithmic antiderivative.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate Topology Lorentz.Vector

/-- The integral over `t ∈ [0, 1]` of the inverse Feynman-parameter profile
`(a (1 - t)² + 2 b t (1 - t) + c t²)⁻¹`, for squared masses `a, c` and complex mixed invariant
`b`. For real `b` it is the complex cast of `onShellTriangleLogCoefficient` of the same profile. -/
def complexOnShellTriangleLogCoefficient (a c : ℝ) (b : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, ((a : ℂ) * (1 - (t : ℂ)) ^ 2 +
    2 * b * (t : ℂ) * (1 - (t : ℂ)) + (c : ℂ) * (t : ℂ) ^ 2)⁻¹

lemma complexOnShellTriangleLogCoefficient_def (a c : ℝ) (b : ℂ) :
    complexOnShellTriangleLogCoefficient a c b =
      ∫ t : ℝ in (0 : ℝ)..1, ((a : ℂ) * (1 - (t : ℂ)) ^ 2 +
        2 * b * (t : ℂ) * (1 - (t : ℂ)) + (c : ℂ) * (t : ℂ) ^ 2)⁻¹ := (rfl)

/-- For a real mixed invariant the complex coefficient is the cast of the corresponding
real inverse-profile integral. -/
@[simp] theorem complexOnShellTriangleLogCoefficient_ofReal (a b c : ℝ) :
    complexOnShellTriangleLogCoefficient a c b =
      (onShellTriangleLogCoefficient
        (fun t => a * (1 - t) ^ 2 + 2 * b * t * (1 - t) + c * t ^ 2) : ℂ) := by
  rw [complexOnShellTriangleLogCoefficient_def, onShellTriangleLogCoefficient_def,
    ← intervalIntegral.integral_ofReal]
  push_cast
  rfl

/-- Exchanging the two squared masses leaves the coefficient unchanged by the substitution
`t ↦ 1 - t`. -/
theorem complexOnShellTriangleLogCoefficient_comm (a c : ℝ) (b : ℂ) :
    complexOnShellTriangleLogCoefficient a c b = complexOnShellTriangleLogCoefficient c a b := by
  let f (t : ℝ) : ℂ := ((c : ℂ) * (1 - (t : ℂ)) ^ 2 +
    2 * b * (t : ℂ) * (1 - (t : ℂ)) + (a : ℂ) * (t : ℂ) ^ 2)⁻¹
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, f (1 - t) := by
      rw [complexOnShellTriangleLogCoefficient_def]
      apply integral_congr
      intro t _
      simp only [f, ofReal_sub, ofReal_one, sub_sub_cancel]
      congr 1
      ring
    _ = _ := by
      rw [integral_comp_sub_left, sub_self, sub_zero]
      rfl

/-- Conjugating the mixed invariant conjugates the angular coefficient. -/
theorem complexOnShellTriangleLogCoefficient_conj (a c : ℝ) (b : ℂ) :
    complexOnShellTriangleLogCoefficient a c (conj b) =
      conj (complexOnShellTriangleLogCoefficient a c b) := by
  rw [complexOnShellTriangleLogCoefficient_def, complexOnShellTriangleLogCoefficient_def,
    ← intervalIntegral_conj]
  simp [map_ofNat]

/-- At the Minkowski products of two momenta, the complex angular coefficient is the cast of
the real coefficient of their interpolated mass profile. -/
theorem complexOnShellTriangleLogCoefficient_minkowskiProduct {d : ℕ} (p q : Lorentz.Vector d) :
    complexOnShellTriangleLogCoefficient ⟪p, p⟫ₘ ⟪q, q⟫ₘ (⟪p, q⟫ₘ : ℂ) =
      (onShellTriangleLogCoefficient (interpolatedMassSq p q) : ℂ) := by
  rw [complexOnShellTriangleLogCoefficient_ofReal]
  congr 2
  funext t
  rw [interpolatedMassSq_eq]
  ring

private def linearFactor (a u : ℂ) (t : ℝ) : ℂ :=
  a * (1 - (t : ℂ)) + u * (t : ℂ)

private lemma linearFactor_slit_of_im_pos {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : 0 < u.im) {t : ℝ} (ht : t ∈ Icc 0 1) :
    -I * linearFactor a u t ∈ slitPlane := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, linearFactor, mem_slitPlane_iff, mul_im, ha.ne']
  · apply Or.inl
    simpa [linearFactor, mul_re, mul_im, sub_im] using mul_pos hu h

private lemma linearFactor_slit_of_im_neg {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u.im < 0) {t : ℝ} (ht : t ∈ Icc 0 1) :
    I * linearFactor a u t ∈ slitPlane := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, linearFactor, mem_slitPlane_iff, mul_im, ha.ne']
  · apply Or.inl
    simpa [linearFactor, mul_re, mul_im, sub_im] using neg_pos.mpr (mul_neg_of_neg_of_pos hu h)

private lemma linearFactor_slit_of_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1 : ℂ) * linearFactor a u t ∈ slitPlane := by
  apply Or.inl
  simp only [one_mul, linearFactor, add_re, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, sub_re, one_re]
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sub_nonneg.mpr ht.2)) (mul_pos hu h)

-- A constant rotation of each linear factor places the two pole prescriptions in the
-- principal-log domain. The rotations cancel from the logarithmic derivatives.
private lemma integral_factor_log_deriv {a u k : ℂ}
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, k * linearFactor a u t ∈ slitPlane) :
    (∫ t : ℝ in (0 : ℝ)..1, (u - a) / linearFactor a u t) =
      log (k * u) - log (k * a) := by
  have hlin (t : ℝ) : linearFactor a u t = a + (t : ℂ) * (u - a) := by
    unfold linearFactor
    ring
  simpa only [hlin, div_eq_inv_mul, ofReal_one, ofReal_zero, one_mul, zero_mul,
    add_sub_cancel, add_zero] using
    TauCeti.integral_inv_linear_mul_eq_log_sub
      (a₀ := 0) (b₀ := 1) (u := k) (z₀ := a) (d := u - a)
      (by simpa only [hlin, uIcc_of_le zero_le_one] using hk)

private lemma complexOnShellTriangleLogCoefficient_eq_log {a c : ℝ} {b u v k j : ℂ}
    (huv : u - v ≠ 0) (hs : u + v = 2 * b) (hp : u * v = (a : ℂ) * (c : ℂ))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, k * linearFactor a u t ∈ slitPlane)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, j * linearFactor a v t ∈ slitPlane) :
    complexOnShellTriangleLogCoefficient a c b =
      (log (k * u) - log (k * (a : ℂ)) - (log (j * v) - log (j * (a : ℂ)))) / (u - v) := by
  let f (t : ℝ) := (u - (a : ℂ)) / linearFactor a u t
  let g (t : ℝ) := (v - (a : ℂ)) / linearFactor a v t
  have hi {x m : ℂ} (hm : ∀ t ∈ Icc (0 : ℝ) 1, m * linearFactor a x t ∈ slitPlane) :
      IntervalIntegrable (fun t => (x - (a : ℂ)) / linearFactor a x t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply continuousOn_const.div
    · unfold linearFactor
      fun_prop
    · exact fun t ht => (mul_ne_zero_iff.mp (slitPlane_ne_zero (hm t ht))).2
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, (f t - g t) / (u - v) := by
      rw [complexOnShellTriangleLogCoefficient_def]
      apply integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      obtain ⟨_, hu₀⟩ := mul_ne_zero_iff.mp (slitPlane_ne_zero (hk t ht))
      obtain ⟨_, hv₀⟩ := mul_ne_zero_iff.mp (slitPlane_ne_zero (hj t ht))
      have hprod :
          linearFactor a u t * linearFactor a v t =
            (a : ℂ) * ((a : ℂ) * (1 - (t : ℂ)) ^ 2 + 2 * b * (t : ℂ) * (1 - (t : ℂ)) +
              (c : ℂ) * (t : ℂ) ^ 2) := by
        unfold linearFactor
        linear_combination
          (a : ℂ) * (1 - (t : ℂ)) * (t : ℂ) * hs + (t : ℂ) ^ 2 * hp
      obtain ⟨ha₀, hprofile⟩ := mul_ne_zero_iff.mp (hprod ▸ mul_ne_zero hu₀ hv₀)
      dsimp only [f, g]
      calc
        _ = (a : ℂ) / (linearFactor a u t * linearFactor a v t) := by
          rw [hprod]
          field_simp
        _ = _ := by
          field_simp [huv, hu₀, hv₀]
          unfold linearFactor
          ring
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi hk) (hi hj)]
      rw [integral_factor_log_deriv hk, integral_factor_log_deriv hj]

private lemma log_I_mul_neg_sub_log_I_mul {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    log (I * -(x : ℂ)) - log (I * (a : ℂ)) =
      log (x : ℂ) - log (a : ℂ) - (Real.pi : ℂ) * I := by
  rw [show I * -(x : ℂ) = (x : ℂ) * -I by ring, mul_comm I (a : ℂ),
    log_ofReal_mul hx (neg_ne_zero.mpr I_ne_zero), log_ofReal_mul ha I_ne_zero]
  rw [← ofReal_log hx.le, ← ofReal_log ha.le, log_neg_I, log_I]
  ring

private lemma log_neg_I_mul_neg_sub_log_neg_I_mul {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    log (-I * -(x : ℂ)) - log (-I * (a : ℂ)) =
      log (x : ℂ) - log (a : ℂ) + (Real.pi : ℂ) * I := by
  rw [show -I * -(x : ℂ) = (x : ℂ) * I by ring, mul_comm (-I) (a : ℂ),
    log_ofReal_mul hx I_ne_zero, log_ofReal_mul ha (neg_ne_zero.mpr I_ne_zero)]
  rw [← ofReal_log hx.le, ← ofReal_log ha.le, log_I, log_neg_I]
  ring

-- Both simple poles contribute with the same sign to the imaginary part. The rotations
-- in the two logarithms put their endpoint limits away from the principal branch cut.
private lemma tendsto_crossed_of_factors {a b c U V : ℝ} (ha : 0 < a) (hV : 0 < V)
    (hVU : V < U) (hs : U + V = 2 * b) (hp : U * V = a * c)
    {u v : ℝ → ℂ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 (-(U : ℂ))))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (-(V : ℂ))))
    (hf : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (u ε).im < 0 ∧ 0 < (v ε).im ∧
        u ε + v ε = 2 * (-(b : ℂ) - (ε : ℂ) * I) ∧ u ε * v ε = (a : ℂ) * c) :
    Tendsto (fun ε : ℝ => complexOnShellTriangleLogCoefficient a c (-(b : ℂ) - (ε : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (-complexOnShellTriangleLogCoefficient a c b +
        (2 * (Real.pi : ℂ) * I) / ((U : ℂ) - V))) := by
  have hU := hV.trans hVU
  have hlogu := (tendsto_const_nhds (x := I)).mul hu
  have hlogv := (tendsto_const_nhds (x := -I)).mul hv
  have h₁ : I * -(U : ℂ) ∈ slitPlane := by
    simp [mem_slitPlane_iff, mul_im, hU.ne']
  have h₂ : -I * -(V : ℂ) ∈ slitPlane := by
    simp [mem_slitPlane_iff, mul_im, hV.ne']
  have hne : (U : ℂ) - V ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hVU.ne'
  have hne' : -(U : ℂ) - -(V : ℂ) ≠ 0 := by
    rw [show -(U : ℂ) - -(V : ℂ) = -((U : ℂ) - V) by ring]
    exact neg_ne_zero.mpr hne
  have ht := (((hlogu.clog h₁).sub (tendsto_const_nhds (x := log (I * (a : ℂ))))).sub
      ((hlogv.clog h₂).sub (tendsto_const_nhds (x := log (-I * (a : ℂ)))))).div
    (hu.sub hv) hne'
  have he :
      complexOnShellTriangleLogCoefficient a c b =
        (log (U : ℂ) - log (a : ℂ) - (log (V : ℂ) - log (a : ℂ))) /
          ((U : ℂ) - V) := by
    simpa only [one_mul] using complexOnShellTriangleLogCoefficient_eq_log
      (k := 1) (j := 1) hne (by exact_mod_cast hs) (by exact_mod_cast hp)
      (fun _ ht => linearFactor_slit_of_pos ha hU ht)
      (fun _ ht => linearFactor_slit_of_pos ha hV ht)
  convert ht.congr' ?_ using 1
  · rw [he, log_I_mul_neg_sub_log_I_mul ha hU, log_neg_I_mul_neg_sub_log_neg_I_mul ha hV]
    rw [show -(U : ℂ) - -(V : ℂ) = -((U : ℂ) - V) by ring, div_neg]
    congr 1
    ring
  · filter_upwards [hf] with ε ⟨huε, hvε, hsε, hpε⟩
    exact (complexOnShellTriangleLogCoefficient_eq_log
      (sub_ne_zero.mpr fun h => (huε.trans hvε).ne (congrArg im h))
      hsε hpε (fun _ ht => linearFactor_slit_of_im_neg ha huε ht)
      (fun _ ht => linearFactor_slit_of_im_pos ha hvε ht)).symm

-- A positive real product forces nonreal factors into opposite half-planes.
private lemma im_pos_of_mul_eq_pos_real {u v : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : u.im < 0) (hprod : u * v = (r : ℂ)) : 0 < v.im := by
  have hun : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hv := (eq_div_iff hun).2 ((mul_comm v u).trans hprod)
  rw [hv, div_eq_mul_inv, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, inv_im]
  exact mul_pos hr (div_pos (neg_pos.mpr hu) (normSq_pos.mpr hun))

private lemma exists_crossed_factors {a b c : ℝ}
    (hac : 0 < a * c) (hb : 0 < b) (hdisc : a * c < b ^ 2) :
    let d := √(b ^ 2 - a * c)
    ∃ u v : ℝ → ℂ,
      Tendsto u (𝓝[>] 0) (𝓝 (-((b + d : ℝ) : ℂ))) ∧
      Tendsto v (𝓝[>] 0) (𝓝 (-((b - d : ℝ) : ℂ))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (u ε).im < 0 ∧ 0 < (v ε).im ∧
          u ε + v ε = 2 * (-(b : ℂ) - (ε : ℂ) * I) ∧ u ε * v ε = (a : ℂ) * c := by
  let d := √(b ^ 2 - a * c)
  let z (ε : ℝ) : ℂ := (b : ℂ) + (ε : ℂ) * I
  let D (ε : ℝ) : ℂ := z ε ^ 2 - (a : ℂ) * c
  let s (ε : ℝ) : ℂ := Complex.sqrt (D ε)
  have hD₀ : D 0 = ((b ^ 2 - a * c : ℝ) : ℂ) := by simp [D, z]
  have hs₀ : s 0 = (d : ℂ) := by
    dsimp only [s, d]
    rw [hD₀, Complex.sqrt_ofReal_of_nonneg (sub_nonneg.mpr hdisc.le)]
  have hz : Continuous z := by unfold z; fun_prop
  have hz₀ : z 0 = (b : ℂ) := by simp [z]
  have hDc : Continuous D := by
    unfold D
    fun_prop
  have hs : ContinuousAt s 0 := by
    refine (Complex.continuousAt_sqrt (Or.inl ?_)).comp hDc.continuousAt
    rw [hD₀, ofReal_re]
    exact sub_nonneg.mpr hdisc.le
  let u (ε : ℝ) := -(z ε + s ε)
  let v (ε : ℝ) := -z ε + s ε
  have hu : Tendsto u (𝓝[>] 0) (𝓝 (-((b + d : ℝ) : ℂ))) := by
    have huc : ContinuousAt u 0 := (hz.continuousAt.add hs).neg
    have hu₀ : u 0 = -((b + d : ℝ) : ℂ) := by simp [u, hz₀, hs₀]
    rw [← hu₀]
    exact huc.continuousWithinAt
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (-((b - d : ℝ) : ℂ))) := by
    have hvc : ContinuousAt v 0 := hz.neg.continuousAt.add hs
    have hv₀ : v 0 = -((b - d : ℝ) : ℂ) := by simp [v, hz₀, hs₀, sub_eq_add_neg, add_comm]
    rw [← hv₀]
    exact hvc.continuousWithinAt
  refine ⟨u, v, hu, hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  have hDim : 0 < (D ε).im := by
    simp [D, z, pow_two, mul_im, mul_re, mul_comm ε b, mul_pos hb hε₀]
  have hs₂ : s ε ^ 2 = z ε ^ 2 - (a : ℂ) * c := Complex.sq_sqrt _
  have huε : (u ε).im < 0 := by
    simp only [u, z, neg_im, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero,
      mul_one, add_zero, zero_add]
    exact neg_neg_of_pos (add_pos_of_pos_of_nonneg hε₀
      (Complex.sqrt_im_nonneg hDim.le))
  have hprod : u ε * v ε = (a : ℂ) * c := by
    dsimp only [u, v]
    linear_combination -hs₂
  have hvε := im_pos_of_mul_eq_pos_real hac huε (by simpa only [ofReal_mul] using hprod)
  exact ⟨huε, hvε, by dsimp [u, v, z]; ring, hprod⟩

/-- Above the two-particle threshold, as the mixed invariant approaches `-b` from the lower
half-plane along `-b - iε` with `ε → 0⁺`, the crossed coefficient tends to a limit with
real part minus the uncrossed coefficient and imaginary part `π / √(b² - ac)`.
Here `a, c` are squared masses and `b` is the positive product of the uncrossed momenta. -/
theorem tendsto_complexOnShellTriangleLogCoefficient_crossed {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hdisc : a * c < b ^ 2) :
    Tendsto (fun ε : ℝ => complexOnShellTriangleLogCoefficient a c (-(b : ℂ) - (ε : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (-complexOnShellTriangleLogCoefficient a c b +
        (Real.pi : ℂ) * I / (√(b ^ 2 - a * c) : ℝ))) := by
  let d := √(b ^ 2 - a * c)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hdisc)
  have hd₂ : d ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hdb : d < b := by nlinarith [mul_pos ha hc, mul_nonneg hd.le hb.le]
  obtain ⟨u, v, hu, hv, hf⟩ := exists_crossed_factors (mul_pos ha hc) hb hdisc
  have h := tendsto_crossed_of_factors ha (sub_pos.mpr hdb)
    (show b - d < b + d by linarith) (show (b + d) + (b - d) = 2 * b by ring)
    (show (b + d) * (b - d) = a * c by nlinarith) hu hv hf
  have hden : ((b + d : ℝ) : ℂ) - (b - d : ℝ) = 2 * (d : ℂ) := by push_cast; ring
  rw [hden, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
  exact h

/-- For a pair of massive momenta with positive mutual product and strictly positive
discriminant, the real part of the crossed coefficient with the crossed momentum contraction
tends to the uncrossed pair factor in the soft-emission angular average. -/
theorem tendsto_re_minkowskiProduct_mul_complexOnShellTriangleLogCoefficient_crossed
    {d : ℕ} (p q : Lorentz.Vector d)
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ) (hpq : 0 < ⟪p, q⟫ₘ)
    (hdisc : ⟪p, p⟫ₘ * ⟪q, q⟫ₘ < ⟪p, q⟫ₘ ^ 2) :
    Tendsto
      (fun ε : ℝ => (-(⟪p, q⟫ₘ : ℂ) *
        complexOnShellTriangleLogCoefficient ⟪p, p⟫ₘ ⟪q, q⟫ₘ
          (-(⟪p, q⟫ₘ : ℂ) - (ε : ℂ) * I)).re)
      (𝓝[>] 0)
      (𝓝 (⟪p, q⟫ₘ * onShellTriangleLogCoefficient (interpolatedMassSq p q))) := by
  have h := tendsto_complexOnShellTriangleLogCoefficient_crossed hp hq hpq hdisc
  have hr := continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := -(⟪p, q⟫ₘ : ℂ))).mul h)
  have hphase : ((Real.pi : ℂ) * I /
      (√(⟪p, q⟫ₘ ^ 2 - ⟪p, p⟫ₘ * ⟪q, q⟫ₘ) : ℝ)).re = 0 := by
    rw [mul_comm _ I, mul_div_assoc, ← ofReal_div]
    simp
  simpa only [Function.comp_def, neg_mul, neg_re, ofReal_re, ofReal_im, mul_re, zero_mul,
    sub_zero, add_re, hphase, complexOnShellTriangleLogCoefficient_minkowskiProduct, add_zero,
    mul_neg, neg_neg] using hr

end EpsilonEridani.QFT.Scattering.DIS.Corrections
