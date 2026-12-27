/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.OnShellTriangle
public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Boundary value of the crossed on-shell triangle coefficient

For a pair of massive charged legs, crossing one momentum replaces the positive profile
`((1 - t) p + t q)²` by `((1 - t) p - t q)²`. Above the pair threshold the crossed
profile has two interior zeros. Continuing the mixed invariant from below fixes the
Feynman boundary value of the inverse-profile integral. Its real part matches the uncrossed
pair after the sign of the momentum contraction is reversed, and its imaginary part gives
the coefficient of the infrared phase.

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
open scoped Topology Lorentz.Vector

/-- The inverse Feynman-parameter profile for squared masses `a, c` and complex mixed invariant
`b`. The real, positive-profile case gives `onShellTriangleLogCoefficient`. -/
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
  · have hUarg : I * -(U : ℂ) = (U : ℂ) * -I := by ring
    have hVarg : -I * -(V : ℂ) = (V : ℂ) * I := by ring
    rw [he, hUarg, hVarg, mul_comm I (a : ℂ), mul_comm (-I) (a : ℂ),
      log_ofReal_mul hU (neg_ne_zero.mpr I_ne_zero),
      log_ofReal_mul ha I_ne_zero, log_ofReal_mul hV I_ne_zero,
      log_ofReal_mul ha (neg_ne_zero.mpr I_ne_zero),
      ← ofReal_log hU.le, ← ofReal_log ha.le, ← ofReal_log hV.le,
      log_I, log_neg_I]
    rw [show -(U : ℂ) - -(V : ℂ) = -((U : ℂ) - V) by ring, div_neg]
    congr 1
    ring
  · filter_upwards [hf] with ε ⟨huε, hvε, hsε, hpε⟩
    exact (complexOnShellTriangleLogCoefficient_eq_log
      (sub_ne_zero.mpr fun h => (huε.trans hvε).ne (congrArg im h))
      hsε hpε (fun _ ht => linearFactor_slit_of_im_neg ha huε ht)
      (fun _ ht => linearFactor_slit_of_im_pos ha hvε ht)).symm

/-- Above the two-particle threshold, the boundary value from below of the crossed coefficient
has real part minus the uncrossed coefficient and imaginary part `π / √(b² - ac)`.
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
  -- The two linear factors have endpoint coefficients approaching `-b ± d`.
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
    have hslit : D 0 ∈ slitPlane := by
      rw [hD₀]
      exact Or.inl (by simpa only [ofReal_re] using sub_pos.mpr hdisc)
    exact (continuousAt_cpow_const hslit).comp hDc.continuousAt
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
  have hf : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (u ε).im < 0 ∧ 0 < (v ε).im ∧
        u ε + v ε = 2 * (-(b : ℂ) - (ε : ℂ) * I) ∧ u ε * v ε = (a : ℂ) * c := by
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
    have hun : u ε ≠ 0 := by
      intro h
      simp [h] at huε
    -- The product of the two factors is real and positive, so their imaginary parts
    -- have opposite signs.
    have hvε : 0 < (v ε).im := by
      have h := (eq_div_iff hun).2 ((mul_comm _ _).trans hprod)
      rw [h, div_eq_mul_inv, ← ofReal_mul, mul_im, ofReal_re, ofReal_im, zero_mul,
        add_zero, inv_im]
      exact mul_pos (mul_pos ha hc) (div_pos (neg_pos.mpr huε) (normSq_pos.mpr hun))
    exact ⟨huε, hvε, by dsimp [u, v, z]; ring, hprod⟩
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
  have hprof :
      (fun t : ℝ => ⟪p, p⟫ₘ * (1 - t) ^ 2 + 2 * ⟪p, q⟫ₘ * t * (1 - t) +
        ⟪q, q⟫ₘ * t ^ 2) = interpolatedMassSq p q := by
    funext t
    rw [interpolatedMassSq_eq]
    ring
  have hphase : ((Real.pi : ℂ) * I /
      (√(⟪p, q⟫ₘ ^ 2 - ⟪p, p⟫ₘ * ⟪q, q⟫ₘ) : ℝ)).re = 0 := by
    rw [mul_comm _ I, mul_div_assoc, ← ofReal_div]
    simp
  simpa only [Function.comp_def, neg_mul, neg_re, ofReal_re, ofReal_im, mul_re, zero_mul,
    sub_zero, add_re, hphase, complexOnShellTriangleLogCoefficient_ofReal, hprof, add_zero,
    mul_neg, neg_neg] using hr

end EpsilonEridani.QFT.Scattering.DIS.Corrections
