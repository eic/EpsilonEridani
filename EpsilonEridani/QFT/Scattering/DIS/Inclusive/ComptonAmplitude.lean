/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Dispersion
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Moment
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntegralEqImproperExtensions

/-!
# The forward Compton amplitude of deep-inelastic scattering

The hadronic tensor of inclusive deep-inelastic scattering is the absorptive part of the amplitude
for forward scattering of a virtual photon on the target. At fixed `Q²` an invariant amplitude `T`
of this process is a function of `ω = 2 p·q / Q² = 1/x`. The physical region `0 < x < 1` is the cut
`ω > 1`. The left-hand cut `ω < -1` belongs to the crossed process, and around `ω = 0`, between the
cuts, no real intermediate state exists. The operator product expansion is an expansion of `T`
about `ω = 0`, while the structure functions are measured on the cut. The dispersion relation
connects the two:

  `T(ω) = T(0) + 4 ω² ∫₀¹ dx x F(x, Q²) / (1 - x² ω²)`.

Expanded in `ω` it says that the Taylor coefficient of order `n = 2, 4, …` is `4 ∫₀¹ dx x^(n-1) F`.

## The hypotheses

Analyticity, crossing symmetry, reality between the cuts, a finite limit at the branch point
`ω = 1`, the high-energy bound on `T` and the convergence of the dispersion integral, which is that
of `∫₀¹ dx x F(x, Q²)`, are **hypotheses, not results**. They are collected in `IsEvenDispersive`,
and `IsComptonAmplitude F Q2 T A` adds the optical theorem
`Im T(ω + i0) = 2π F(1/ω, Q²)`. In the normalisation where `T^{μν} = i ∫ d⁴z e^{iq·z} ⟨p| T J J |p⟩`
and `W^{μν} = (4π)⁻¹ ∫ d⁴z e^{iq·z} ⟨p| [J, J] |p⟩`, one has `Im T^{μν} = 2π W^{μν}`, and `F` is

* `F₁(x, Q²)` for the amplitude `T₁` multiplying `-g^{μν} + q^μ q^ν / q²`, which is even in `ω`;
* `F₂(x, Q²) / x` for `ω T₂`, where `T₂` multiplies `p_T^μ p_T^ν / (p·q)` and is odd in `ω`.

`T` must have a finite limit at the branch point `ω = 1`. This excludes the elastic pole at `x = 1`,
which has to be subtracted from `T` first. The bound at infinity is `T(ω) = o(ω²)`, weak enough for
the growth of `F₁` at small `x` as long as the second moment `∫₀¹ dx x F₁` converges. The price is
one subtraction: `T(0)` is not determined by the structure function
(`IsComptonAmplitude.add_const`).

## Main definitions

* `IsComptonAmplitude F Q2 T A`: `T` is a crossing-even forward amplitude at the scale `Q2`, with
  boundary value `A` on the cut and absorptive part `2π F(1/ω, Q²)`.

## Main results

* `IsComptonAmplitude.im_inv_eq`: the optical theorem in the variable `x`.
* `IsComptonAmplitude.eq_add_integral`: the subtracted dispersion relation, on the whole cut plane.
* `IsComptonAmplitude.hasSum_momentF`: the moment expansion for `|ω| < 1`.
* `IsComptonAmplitude.iteratedDeriv_apply_zero_eq_momentF`: the Taylor coefficients of order
  `n = 2, 4, …` are moments of the structure function. The subtraction constant does not enter them.
  `IsComptonAmplitude.iteratedDeriv_apply_zero_eq_momentF_of_div` is the form with the weight
  `x^(n-2)` of `F₂`. The coefficients of odd order vanish
  (`IsEvenDispersive.iteratedDeriv_apply_zero_of_odd`).
* `IsComptonAmplitude.forall_sub_apply_zero_eq_iff`: two amplitudes agree up to their subtraction
  constants exactly when their structure functions agree for `0 < x < 1`.
* `isComptonAmplitude_twoCutPowerAmplitude`: the amplitude `(1 - ω)^α + (1 + ω)^α` with `0 < α < 2`
  satisfies the hypotheses, with a structure function proportional to `((1 - x) / x)^α`.

## References

* N. Christ, B. Hasslacher, A. H. Mueller, *Light-cone behavior of perturbation theory*,
  Phys. Rev. D 6 (1972) 3543.
* R. Devenish, A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004), ch. 7.
* A. J. Chambers et al., *Nucleon structure functions from operator product expansion on the
  lattice*, Phys. Rev. Lett. 118 (2017) 242001, for the dispersion relation in this normalisation.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Inclusive

open Amplitude Complex MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet)

variable {F F' : ℝ → ℝ → ℝ} {Q2 : ℝ} {T T' : ℂ → ℂ} {A A' : ℝ → ℂ} {ω : ℂ}

/-- `T` is a forward Compton amplitude at the scale `Q2`, as a function of `ω = 1/x`, with the
structure function `F`. It is holomorphic outside the cuts `|ω| ≥ 1`, real between them, even under
crossing `ω ↦ -ω`, and `o(ω²)` at infinity. It has a finite limit at the branch point `ω = 1`, and
the dispersion integral converges absolutely (`IsEvenDispersive.integrableOn`), which for `F` is the
convergence of `∫₀¹ dx x F(x, Q²)`. Its boundary value `A` on the right-hand cut satisfies the
optical theorem `Im A(ω) = 2π F(1/ω, Q²)`. These are assumptions about the amplitude.
For `T₁` the function `F` is `F₁`, and for `ω T₂` it is `F₂ / x`. -/
structure IsComptonAmplitude (F : ℝ → ℝ → ℝ) (Q2 : ℝ) (T : ℂ → ℂ) (A : ℝ → ℂ) : Prop
    extends IsEvenDispersive 1 T A where
  /-- The optical theorem: the absorptive part on the cut is `2π` times the structure function. -/
  im_eq : ∀ ω : ℝ, 1 < ω → (A ω).im = 2 * Real.pi * F ω⁻¹ Q2

namespace IsComptonAmplitude

/-- The hypotheses constrain the structure function only at the scale `Q2` for `0 < x < 1`, the
amplitude only on the cut plane, and its boundary value only for `ω ≥ 1`. -/
theorem congr (h : IsComptonAmplitude F Q2 T A) (hT : EqOn T' T (cutPlane (-1) 1))
    (hA : EqOn A' A (Ici 1)) (hF : ∀ x ∈ Ioo (0 : ℝ) 1, F' x Q2 = F x Q2) :
    IsComptonAmplitude F' Q2 T' A' where
  toIsEvenDispersive := h.toIsEvenDispersive.congr hT hA
  im_eq ω hω := by
    rw [hA (mem_Ici.mpr hω.le), h.im_eq ω hω,
      hF _ ⟨inv_pos.mpr (one_pos.trans hω), inv_lt_one_of_one_lt₀ hω⟩]

/-- Forward Compton amplitudes at the same scale add, and their structure functions add with
them, as for a sum over quark flavours. -/
theorem add (h : IsComptonAmplitude F Q2 T A) (h' : IsComptonAmplitude F' Q2 T' A') :
    IsComptonAmplitude (fun x Q2 ↦ F x Q2 + F' x Q2) Q2 (T + T') (A + A') where
  toIsEvenDispersive := h.toIsEvenDispersive.add h'.toIsEvenDispersive
  im_eq ω hω := by simp [h.im_eq ω hω, h'.im_eq ω hω, mul_add]

/-- The difference of two forward Compton amplitudes at the same scale, such as a nonsinglet one,
has the difference of their structure functions. -/
theorem sub (h : IsComptonAmplitude F Q2 T A) (h' : IsComptonAmplitude F' Q2 T' A') :
    IsComptonAmplitude (fun x Q2 ↦ F x Q2 - F' x Q2) Q2 (T - T') (A - A') where
  toIsEvenDispersive := h.toIsEvenDispersive.sub h'.toIsEvenDispersive
  im_eq ω hω := by simp [h.im_eq ω hω, h'.im_eq ω hω, mul_sub]

/-- A real factor of the amplitude, such as a squared quark charge, multiplies the structure
function. -/
theorem const_smul (h : IsComptonAmplitude F Q2 T A) (c : ℝ) :
    IsComptonAmplitude (fun x Q2 ↦ c * F x Q2) Q2 ((c : ℂ) • T) ((c : ℂ) • A) where
  toIsEvenDispersive := h.toIsEvenDispersive.const_smul c
  im_eq ω hω := by
    simp only [Pi.smul_apply, smul_eq_mul, im_ofReal_mul, h.im_eq ω hω]
    ring

/-- **The subtraction constant is free.** Adding a real constant to a forward Compton amplitude
gives a forward Compton amplitude with the same structure function. -/
theorem add_const (h : IsComptonAmplitude F Q2 T A) (c : ℝ) :
    IsComptonAmplitude F Q2 (fun ω ↦ T ω + c) (fun ω ↦ A ω + c) where
  toIsEvenDispersive := h.toIsEvenDispersive.add_const c
  im_eq ω hω := by simp [h.im_eq ω hω]

variable (h : IsComptonAmplitude F Q2 T A)
include h

/-- The optical theorem in the variable `x = 1/ω`: `Im A(1/x) = 2π F(x, Q²)`
for `0 < x < 1`. -/
theorem im_inv_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (A x⁻¹).im = 2 * Real.pi * F x Q2 := by
  rw [h.im_eq _ ((one_lt_inv₀ hx.1).mpr hx.2), inv_inv]

/-- The absorptive part in the variable `x = 1/ω`, with the Jacobian of the substitution. -/
private theorem eqOn_im_div_pow (n : ℕ) :
    EqOn (fun x : ℝ ↦ (x ^ 2)⁻¹ • ((A x⁻¹).im / x⁻¹ ^ (n + 2)))
      (fun x ↦ 2 * Real.pi * (x ^ n * F x Q2)) (Ioo 0 1) := fun x hx ↦ by
  have hx0 : x ≠ 0 := hx.1.ne'
  simp only [h.im_inv_eq hx, smul_eq_mul, inv_pow, pow_add]
  field_simp

/-- The moments of the structure function with weight `x^n` converge for `n ≥ 1`. For `n = 1` this
is the assumed convergence of the dispersion integral, and the higher moments follow from it. The
moment with weight `1` need not converge. -/
theorem intervalIntegrable_pow_mul {n : ℕ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x ↦ x ^ n * F x Q2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hint := (integrableOn_Ioi_iff_integrableOn_Ioo_inv one_pos _).mp
    (h.integrableOn_im_div_pow one_pos (n := n + 2) (by lia))
  rw [inv_one] at hint
  refine ((hint.congr_fun (h.eqOn_im_div_pow n) measurableSet_Ioo).const_mul
    (2 * Real.pi)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  field_simp

/-- The integrals of the absorptive part over the cut are moments of the structure function. -/
theorem integral_im_div_pow (n : ℕ) :
    ∫ ω in Ioi 1, (A ω).im / ω ^ (n + 2) = 2 * Real.pi * momentF F (fun x ↦ x ^ n) Q2 := by
  rw [integral_Ioi_eq_integral_Ioo_inv one_pos, inv_one,
    setIntegral_congr_fun measurableSet_Ioo (h.eqOn_im_div_pow n),
    integral_const_mul, momentF_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- **The dispersion relation of the forward Compton amplitude.** At every `ω` outside the cuts,
`T(ω) = T(0) + 4 ω² ∫₀¹ dx x F(x, Q²) / (1 - x² ω²)`. -/
theorem eq_add_integral (hω : ω ∈ cutPlane (-1) 1) :
    T ω = T 0 + 4 * ω ^ 2 * ∫ x in (0 : ℝ)..1, (x * F x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2) := by
  have hker : ∫ y in Ioi 1, ((A y).im : ℂ) / (y * (y ^ 2 - ω ^ 2)) =
      2 * Real.pi * ∫ x in (0 : ℝ)..1, (x * F x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2) := by
    rw [integral_Ioi_eq_integral_Ioo_inv one_pos, inv_one,
      intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    have hden : ((x : ℂ)⁻¹ ^ 2 - ω ^ 2) = (1 - x ^ 2 * ω ^ 2) / x ^ 2 := by field_simp
    simp only [h.im_inv_eq hx, real_smul]
    push_cast
    rw [hden]
    field_simp
  rw [IsEvenDispersive.eq_add_integral h.toIsEvenDispersive one_pos hω, hker]
  field_simp
  ring

/-- **The moment expansion.** For `|ω| < 1` the forward Compton amplitude is the power series
`T(ω) = T(0) + 4 ∑ₙ ω^n ∫₀¹ dx x^(n-1) F(x, Q²)` over `n = 2, 4, …`. -/
theorem hasSum_momentF (hω : ‖ω‖ < 1) :
    HasSum (fun k : ℕ ↦ 4 * (momentF F (fun x ↦ x ^ (2 * k + 1)) Q2 : ℂ) * ω ^ (2 * k + 2))
      (T ω - T 0) := by
  refine (h.hasSum_sub_apply_zero hω).congr_fun fun k ↦ ?_
  rw [h.integral_im_div_pow (2 * k + 1)]
  push_cast
  field_simp
  ring

/-- **The Taylor coefficients in `1/x` are the moments.** For even `n ≥ 2` the coefficient
`T⁽ⁿ⁾(0) / n!` of the forward Compton amplitude is `4 ∫₀¹ dx x^(n-1) F(x, Q²)`. It does not depend
on the subtraction constant `T(0)`. -/
theorem iteratedDeriv_apply_zero_eq_momentF {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    iteratedDeriv n T 0 = n.factorial * (4 * momentF F (fun x ↦ x ^ (n - 1)) Q2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [h.iteratedDeriv_apply_zero one_pos hn hn0, h.integral_im_div_pow m, Nat.succ_sub_one]
  push_cast
  field_simp
  ring

omit h in
/-- The Taylor coefficients for an amplitude with absorptive part `2π F / x`, as `ω T₂` has for
`F = F₂`: for even `n ≥ 2` they are the moments `4 ∫₀¹ dx x^(n-2) F(x, Q²)`. -/
theorem iteratedDeriv_apply_zero_eq_momentF_of_div
    (h : IsComptonAmplitude (fun x Q2 ↦ F x Q2 / x) Q2 T A) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    iteratedDeriv n T 0 = n.factorial * (4 * momentF F (fun x ↦ x ^ (n - 2)) Q2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by grind⟩
  rw [h.iteratedDeriv_apply_zero_eq_momentF hn hn0,
    momentF_congr (G := F) (v := fun x ↦ x ^ (m + 2 - 2))]
  intro x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by lia, pow_succ]
  field_simp

/-- **Uniqueness of the spectral representation.** Two forward Compton amplitudes at the same scale
agree up to their subtraction constants if and only if their structure functions agree for
`0 < x < 1`. -/
theorem forall_sub_apply_zero_eq_iff (h' : IsComptonAmplitude F' Q2 T' A') :
    (∀ ω ∈ cutPlane (-1) 1, T ω - T 0 = T' ω - T' 0) ↔ ∀ x ∈ Ioo (0 : ℝ) 1, F x Q2 = F' x Q2 := by
  rw [h.toIsEvenDispersive.forall_sub_apply_zero_eq_iff h'.toIsEvenDispersive one_pos]
  constructor
  · intro heq x hx
    have him := heq x⁻¹ ((one_lt_inv₀ hx.1).mpr hx.2)
    rw [h.im_inv_eq hx, h'.im_inv_eq hx] at him
    exact mul_left_cancel₀ (by positivity) him
  · intro heq ω hω
    rw [h.im_eq ω hω, h'.im_eq ω hω,
      heq _ ⟨inv_pos.mpr (one_pos.trans hω), inv_lt_one_of_one_lt₀ hω⟩]

end IsComptonAmplitude

/-- **An explicit forward Compton amplitude.** For `0 < α < 2`, `(1 - ω)^α + (1 + ω)^α` is a forward
Compton amplitude with the structure function `-sin(πα) / (2π) ((1 - x) / x)^α`. For `1 < α < 2`
this is positive for `0 < x < 1`, with the small-`x` behaviour `x^(-α)` of a Regge pole of intercept
`α`, and its moment with weight `1` diverges while those with weight `x^n`, `n ≥ 1`, converge. -/
theorem isComptonAmplitude_twoCutPowerAmplitude {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2) (Q2 : ℝ) :
    IsComptonAmplitude (fun x _ ↦ -Real.sin (Real.pi * α) / (2 * Real.pi) * (x⁻¹ - 1) ^ α) Q2
      (twoCutPowerAmplitude (-1) 1 α 1)
      fun ω ↦ (ω - 1 : ℂ) ^ (α : ℂ) * exp (-(Real.pi * I * α)) + (ω + 1 : ℂ) ^ (α : ℂ) where
  toIsEvenDispersive := by simpa using isEvenDispersive_twoCutPowerAmplitude one_pos hα
  im_eq ω hω := by
    have him := im_sub_cpow_mul_exp_add_mul_sub_cpow (sL := -1) (α := α) (η := 1) hω.le
      (by linarith)
    rw [ofReal_neg, ofReal_one, one_mul, sub_neg_eq_add] at him
    rw [him, inv_inv]
    field_simp

end EpsilonEridani.QFT.Scattering.DIS.Inclusive
