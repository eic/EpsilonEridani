/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Superconvergence
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.ComptonAmplitude
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.SumRules
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntegralEqImproperExtensions
import TauCeti.Analysis.SpecialFunctions.Integrals.OneSubSqMulSqrt

/-!
# The Burkhardt-Cottingham sum rule from a dispersion relation

The antisymmetric part of the forward amplitude for scattering a virtual photon on a polarised
target has two invariant amplitudes. The spin-flip amplitude `S₂` is the coefficient of the
structure `ε^{μναβ} q_α ((p·q) s_β - (s·q) p_β)`, which is odd under crossing `q ↦ -q`, `μ ↔ ν`. At
fixed `Q²` it is therefore an odd function of `ω = 2 p·q / Q² = 1/x`. In the hadronic tensor the
same structure has the coefficient `M g₂ / (p·q)² = M (2/Q²)² x² g₂`. In the normalisation in which
the absorptive part of the amplitude is `2π` times the hadronic tensor, and with the factor
`M (2/Q²)²` divided out,

  `Im S₂(ω + i0) = 2π x² g₂(x, Q²)`, `x = 1/ω`.

Analyticity and crossing give the unsubtracted dispersion relation

  `S₂(ω) = 4 ω ∫₀¹ dx x² g₂(x, Q²) / (1 - x² ω²)`,

whose behaviour at large `ω` is `ω S₂(ω) → -4 ∫₀¹ dx g₂(x, Q²)`. If `S₂` falls faster than `1/ω`,
the integral vanishes. This is the Burkhardt-Cottingham sum rule.

## The three hypotheses

The sum rule is not a consequence of analyticity alone. `BurkhardtCottinghamAssumptions` lists what
is assumed, in separate fields:

* the dispersion relation of `S₂`, through the analytic properties in `IsSpinFlipAmplitude`;
* the convergence of `∫₀¹ dx g₂` at `x = 0`. The dispersion integral converges as soon as
  `∫₀¹ dx x² g₂` does, so this is a separate assumption about small `x`;
* the absence of a term `δ(x)` in `g₂`. Such a term does not contribute to the dispersion integral
  of `S₂`, because of the weight `x²`, and it is invisible at every `x > 0`. It appears in the
  amplitude as a real term `4κ / ω` at large `ω`, a fixed pole at angular momentum `J = 0`
  (`HasDeltaTerm`). The dispersion relation of `ω S₂` then has the additional constant `4κ`, as if
  `κ δ(x)` were added to `g₂` (`IsSpinFlipAmplitude.mul_eq_of_hasDeltaTerm`).

With a `δ(x)` term the integral over `x > 0` is `-κ` instead of zero
(`IsSpinFlipAmplitude.hasDeltaTerm_iff`). The last two hypotheses do not follow from the first, and
the third does not follow from the other two:

* `exists_isSpinFlipAmplitude_not_integrableOn`: an amplitude satisfies the dispersion relation with
  a `g₂` that is not integrable at `x = 0`;
* `exists_isSpinFlipAmplitude_hasDeltaTerm`: another has an integrable `g₂` with the first moment
  `1/2`;
* `exists_burkhardtCottinghamAssumptions`: all three hypotheses hold for a third one.

As for `Inclusive.IsComptonAmplitude`, a finite limit is required at the branch point `ω = 1`. This
excludes the elastic pole at `x = 1`. The first moment here is the integral of a function on
`[0, 1]`, which does not contain an elastic contribution `δ(1 - x)` either.

## Two routes to the sum rule

`burkhardtCottingham_wandzuraWilczek` proves the sum rule for the Wandzura-Wilczek expression `g2WW`
built from any integrable `g₁`, with no assumption about an amplitude. The theorem
`burkhardtCottingham_of_dispersion` proves it for any `g₂` that is the absorptive part of an
amplitude with the properties above, with no assumption relating `g₂` to `g₁`. Where both apply they
agree: a spin-flip amplitude of the Wandzura-Wilczek `g₂` has no `δ(x)` term
(`IsSpinFlipAmplitude.hasDeltaTerm_zero_of_wandzuraWilczek`).

## References

* H. Burkhardt, W. N. Cottingham, *Sum rules for forward virtual Compton scattering*,
  Ann. Phys. 56 (1970) 453.
* R. L. Jaffe, X. Ji, *Studies of the transverse spin-dependent structure function `g₂(x, Q²)`*,
  Phys. Rev. D 43 (1991) 724.
* M. Anselmino, A. Efremov, E. Leader, *The theory and phenomenology of polarized deep inelastic
  scattering*, Phys. Rep. 261 (1995) 1.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

open Amplitude Complex Filter MeasureTheory Set Topology
open Inclusive (IsComptonAmplitude)

variable {g g' : ℝ → ℝ → ℝ} {G : StructureFunctions} {Q2 κ κ' : ℝ} {S S' : ℂ → ℂ} {A A' : ℝ → ℂ}
  {ω : ℂ}

/-- `S` is a spin-flip forward Compton amplitude `S₂` at the scale `Q2`, as a function of `ω = 1/x`,
with the structure function `g`, which is `g₂`. It is holomorphic outside the cuts `|ω| ≥ 1`, real
between them, odd under crossing `ω ↦ -ω`, and `o(ω)` at infinity. It has a finite limit at the
branch point `ω = 1`, and the dispersion integral `∫₀¹ dx x² g(x, Q²)` converges absolutely. Its
boundary value `A` on the right-hand cut satisfies the optical theorem
`Im A(ω) = 2π x² g(x, Q²)` for `x = 1/ω`. These are assumptions about the amplitude. -/
structure IsSpinFlipAmplitude (g : ℝ → ℝ → ℝ) (Q2 : ℝ) (S : ℂ → ℂ) (A : ℝ → ℂ) : Prop
    extends IsOddDispersive 1 S A where
  /-- The optical theorem: the absorptive part on the cut is `2π x²` times the structure
  function. -/
  im_eq : ∀ ω : ℝ, 1 < ω → (A ω).im = 2 * Real.pi * (ω⁻¹ ^ 2 * g ω⁻¹ Q2)

/-- The amplitude `S` behaves as `4κ / ω` when `ω → ∞` along the imaginary axis. In Regge theory a
real `κ ≠ 0` corresponds to a fixed pole at `J = 0`. By
`IsSpinFlipAmplitude.mul_eq_of_hasDeltaTerm` it is the coefficient of a term `κ δ(x)` in `g₂`. -/
def HasDeltaTerm (S : ℂ → ℂ) (κ : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (t * I) * S (t * I)) atTop (𝓝 (4 * κ))

theorem hasDeltaTerm_iff_tendsto :
    HasDeltaTerm S κ ↔ Tendsto (fun t : ℝ ↦ (t * I) * S (t * I)) atTop (𝓝 (4 * κ)) := Iff.rfl

/-- An amplitude has at most one `δ(x)` coefficient. -/
theorem HasDeltaTerm.unique (h : HasDeltaTerm S κ) (h' : HasDeltaTerm S κ') : κ = κ' := by
  simpa using tendsto_nhds_unique h h'

/-- The `δ(x)` coefficients of two amplitudes add. -/
theorem HasDeltaTerm.add (h : HasDeltaTerm S κ) (h' : HasDeltaTerm S' κ') :
    HasDeltaTerm (S + S') (κ + κ') := by
  simpa [hasDeltaTerm_iff_tendsto, mul_add] using Tendsto.add h h'

/-- The `δ(x)` coefficient of a difference is the difference of the coefficients. In particular the
difference of two amplitudes with the same coefficient has no `δ(x)` term. -/
theorem HasDeltaTerm.sub (h : HasDeltaTerm S κ) (h' : HasDeltaTerm S' κ') :
    HasDeltaTerm (S - S') (κ - κ') := by
  simpa [hasDeltaTerm_iff_tendsto, mul_sub] using Tendsto.sub h h'

/-- A real factor of the amplitude multiplies its `δ(x)` coefficient. -/
theorem HasDeltaTerm.const_smul (h : HasDeltaTerm S κ) (c : ℝ) :
    HasDeltaTerm ((c : ℂ) • S) (c * κ) := by
  simpa [hasDeltaTerm_iff_tendsto, mul_left_comm] using Tendsto.const_mul (c : ℂ) h

/-- The denominator of the dispersion integral does not vanish outside the cuts. -/
private theorem one_sub_sq_mul_sq_ne_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hω : ω ∈ cutPlane (-1) 1) : (1 - x ^ 2 * ω ^ 2 : ℂ) ≠ 0 := fun h ↦ by
  have hsq : (x * ω : ℂ) ^ 2 = 1 := by linear_combination -h
  have hx0 : x ≠ 0 := by rintro rfl; simp at hsq
  have hpos : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
  have hx0' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0
  have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hpos).mpr hx.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (one_pow 2).symm) with h1 | h1
  · rw [show ω = (x⁻¹ : ℝ) by push_cast; field_simp; linear_combination h1,
      ofReal_mem_cutPlane] at hω
    exact hinv.not_gt hω.2
  · rw [show ω = (-x⁻¹ : ℝ) by push_cast; field_simp; linear_combination h1,
      ofReal_mem_cutPlane] at hω
    linarith [hω.1]

namespace IsSpinFlipAmplitude

/-- The hypotheses constrain the structure function only at the scale `Q2` for `0 < x < 1`, the
amplitude only on the closed right-hand cut, and its continuation only on the cut plane. -/
theorem congr (h : IsSpinFlipAmplitude g Q2 S A) (hS : EqOn S' S (cutPlane (-1) 1))
    (hA : EqOn A' A (Ici 1)) (hg : ∀ x ∈ Ioo (0 : ℝ) 1, g' x Q2 = g x Q2) :
    IsSpinFlipAmplitude g' Q2 S' A' where
  toIsOddDispersive := h.toIsOddDispersive.congr hS hA
  im_eq ω hω := by
    rw [hA (mem_Ici.mpr hω.le), h.im_eq ω hω,
      hg _ ⟨inv_pos.mpr (one_pos.trans hω), inv_lt_one_of_one_lt₀ hω⟩]

/-- The sum of two spin-flip amplitudes at the same scale, such as those of two quark flavours, has
the sum of their structure functions. -/
theorem add (h : IsSpinFlipAmplitude g Q2 S A) (h' : IsSpinFlipAmplitude g' Q2 S' A') :
    IsSpinFlipAmplitude (fun x Q2 ↦ g x Q2 + g' x Q2) Q2 (S + S') (A + A') where
  toIsOddDispersive := h.toIsOddDispersive.add h'.toIsOddDispersive
  im_eq ω hω := by simp [h.im_eq ω hω, h'.im_eq ω hω, mul_add]

/-- The difference of two spin-flip amplitudes at the same scale, such as a nonsinglet one, has the
difference of their structure functions. -/
theorem sub (h : IsSpinFlipAmplitude g Q2 S A) (h' : IsSpinFlipAmplitude g' Q2 S' A') :
    IsSpinFlipAmplitude (fun x Q2 ↦ g x Q2 - g' x Q2) Q2 (S - S') (A - A') where
  toIsOddDispersive := h.toIsOddDispersive.sub h'.toIsOddDispersive
  im_eq ω hω := by simp [h.im_eq ω hω, h'.im_eq ω hω, mul_sub]

/-- A real factor of the amplitude, such as a squared quark charge, multiplies the structure
function. -/
theorem const_smul (h : IsSpinFlipAmplitude g Q2 S A) (c : ℝ) :
    IsSpinFlipAmplitude (fun x Q2 ↦ c * g x Q2) Q2 ((c : ℂ) • S) ((c : ℂ) • A) where
  toIsOddDispersive := h.toIsOddDispersive.const_smul c
  im_eq ω hω := by
    simp only [Pi.smul_apply, smul_eq_mul, im_ofReal_mul, h.im_eq ω hω]
    ring

variable (h : IsSpinFlipAmplitude g Q2 S A)
include h

/-- The optical theorem in the variable `x = 1/ω`: `Im A(1/x) = 2π x² g₂(x, Q²)` for
`0 < x < 1`. -/
theorem im_inv_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (A x⁻¹).im = 2 * Real.pi * (x ^ 2 * g x Q2) := by
  rw [h.im_eq _ ((one_lt_inv₀ hx.1).mpr hx.2), inv_inv]

/-- The amplitude `ω S₂` is even under crossing. It is a forward Compton amplitude in the sense of
the unpolarised structure functions, with `x g₂(x, Q²)` in the place of `F₁(x, Q²)`. -/
theorem isComptonAmplitude_mul :
    IsComptonAmplitude (fun x Q2 ↦ x * g x Q2) Q2 (fun ω ↦ ω * S ω) (fun ω ↦ ω * A ω) where
  toIsEvenDispersive := h.toIsOddDispersive.isEvenDispersive_mul
  im_eq ω hω := by
    have hω0 : ω ≠ 0 := (one_pos.trans hω).ne'
    rw [im_ofReal_mul, h.im_eq ω hω]
    field_simp

/-- **The unsubtracted dispersion relation of the spin-flip amplitude.** At every `ω` outside the
cuts, `S₂(ω) = 4 ω ∫₀¹ dx x² g₂(x, Q²) / (1 - x² ω²)`. -/
theorem eq_mul_integral (hω : ω ∈ cutPlane (-1) 1) :
    S ω = 4 * ω * ∫ x in (0 : ℝ)..1, (x ^ 2 * g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2) := by
  rcases eq_or_ne ω 0 with rfl | hω0
  · simp [h.apply_zero one_pos]
  have key := h.isComptonAmplitude_mul.eq_add_integral hω
  simp only [zero_mul, zero_add, ofReal_mul, ← mul_assoc, ← sq] at key
  refine mul_left_cancel₀ hω0 ?_
  linear_combination key

/-- **Uniqueness of the spectral representation.** Two spin-flip amplitudes at the same scale agree
outside the cuts if and only if their structure functions agree for `0 < x < 1`. -/
theorem eqOn_iff (h' : IsSpinFlipAmplitude g' Q2 S' A') :
    EqOn S S' (cutPlane (-1) 1) ↔ ∀ x ∈ Ioo (0 : ℝ) 1, g x Q2 = g' x Q2 := by
  rw [h.toIsOddDispersive.eqOn_iff h'.toIsOddDispersive one_pos]
  constructor
  · intro heq x hx
    have him := heq x⁻¹ ((one_lt_inv₀ hx.1).mpr hx.2)
    rw [h.im_inv_eq hx, h'.im_inv_eq hx] at him
    have hx0 : 0 < x := hx.1
    exact mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) him)
  · intro heq ω hω
    rw [h.im_eq ω hω, h'.im_eq ω hω,
      heq _ ⟨inv_pos.mpr (one_pos.trans hω), inv_lt_one_of_one_lt₀ hω⟩]

/-- The absorptive part in the variable `x = 1/ω`, with the Jacobian of the substitution. -/
private theorem eqOn_im_inv :
    EqOn (fun x : ℝ ↦ (x ^ 2)⁻¹ • (A x⁻¹).im) (fun x ↦ 2 * Real.pi * g x Q2) (Ioo 0 1) :=
  fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [h.im_inv_eq hx, smul_eq_mul]
    field_simp

/-- The absorptive part is integrable on the cut if and only if `∫₀¹ dx g₂(x, Q²)` converges
absolutely. -/
theorem integrableOn_im_iff :
    IntegrableOn (fun ω ↦ (A ω).im) (Ioi 1) ↔ IntegrableOn (fun x ↦ g x Q2) (Icc 0 1) := by
  rw [integrableOn_Ioi_iff_integrableOn_Ioo_inv one_pos, inv_one,
    integrableOn_congr_fun h.eqOn_im_inv measurableSet_Ioo, integrableOn_Icc_iff_integrableOn_Ioo]
  exact integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)) _

/-- The integral of the absorptive part over the cut is `2π` times the first moment of `g₂`. -/
theorem integral_im :
    ∫ ω in Ioi 1, (A ω).im = 2 * Real.pi * ∫ x in Icc (0 : ℝ) 1, g x Q2 := by
  rw [integral_Ioi_eq_integral_Ioo_inv one_pos, inv_one,
    setIntegral_congr_fun measurableSet_Ioo h.eqOn_im_inv, integral_const_mul,
    integral_Icc_eq_integral_Ioo]

/-- **The first moment of `g₂` and the `δ(x)` term.** If `∫₀¹ dx g₂(x, Q²)` converges absolutely,
the amplitude behaves as `4κ / ω` at infinity for exactly one `κ`, the one for which the first
moment of `g₂(x, Q²) + κ δ(x)` vanishes. -/
theorem hasDeltaTerm_iff (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) :
    HasDeltaTerm S κ ↔ (∫ x in Icc (0 : ℝ) 1, g x Q2) + κ = 0 := by
  have hlim : HasDeltaTerm S (-∫ x in Icc (0 : ℝ) 1, g x Q2) := by
    have := h.tendsto_mul_I one_pos (h.integrableOn_im_iff.mpr hg)
    rw [h.integral_im] at this
    rw [hasDeltaTerm_iff_tendsto]
    convert this using 2
    push_cast
    field_simp
    ring
  exact ⟨fun hκ ↦ by rw [hκ.unique hlim, add_neg_cancel],
    fun hκ ↦ by rwa [← eq_neg_of_add_eq_zero_right hκ] at hlim⟩

/-- **The dispersion relation of `ω S₂`.** If `∫₀¹ dx g₂(x, Q²)` converges absolutely, then
`ω S₂(ω) = 4 (κ + ∫₀¹ dx g₂(x, Q²) / (1 - x² ω²))` outside the cuts. This is an unsubtracted
dispersion relation for `g₂(x, Q²) + κ δ(x)`. -/
theorem mul_eq_of_hasDeltaTerm (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1))
    (hκ : HasDeltaTerm S κ) (hω : ω ∈ cutPlane (-1) 1) :
    ω * S ω = 4 * (κ + ∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) := by
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x ^ 2 * ω ^ 2 : ℂ) ≠ 0 := fun x hx ↦
    one_sub_sq_mul_sq_ne_zero hx hω
  have hint : IntervalIntegrable (fun x ↦ (g x Q2 : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg.ofReal
  have hint' : IntervalIntegrable (fun x : ℝ ↦ (g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) volume 0 1 := by
    simp only [div_eq_mul_inv]
    refine hint.mul_continuousOn (ContinuousOn.inv₀ (by fun_prop) ?_)
    rwa [uIcc_of_le zero_le_one]
  have hκ' : (κ : ℂ) = -∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← ofReal_neg,
      eq_neg_of_add_eq_zero_right ((h.hasDeltaTerm_iff hg).mp hκ)]
  rw [h.eq_mul_integral hω, hκ', neg_add_eq_sub, ← intervalIntegral.integral_sub hint' hint,
    show ω * (4 * ω * ∫ x in (0 : ℝ)..1, (x ^ 2 * g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) =
      4 * (ω ^ 2 * ∫ x in (0 : ℝ)..1, (x ^ 2 * g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) by ring,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have := hne x (by rwa [uIcc_of_le zero_le_one] at hx)
  rw [div_sub' this, ← mul_div_assoc]
  congr 1
  ring

omit h in
/-- **The two routes to the sum rule agree.** If the structure function of a spin-flip amplitude is
the Wandzura-Wilczek `g₂` of an integrable `g₁`, the amplitude has no `δ(x)` term. -/
theorem hasDeltaTerm_zero_of_wandzuraWilczek (h : IsSpinFlipAmplitude (g2WW G) Q2 S A)
    (hWW : WandzuraWilczekAssumptions G Q2) : HasDeltaTerm S 0 :=
  (h.hasDeltaTerm_iff hWW.g2WW_integrableOn).mpr (by simp [firstMoment_g2WW_eq_zero G Q2 hWW])

end IsSpinFlipAmplitude

/-! ### The sum rule -/

/-- The hypotheses under which the Burkhardt-Cottingham sum rule holds at the scale `Q2`, for a
structure function `g₂` with the spin-flip amplitude `S`. -/
structure BurkhardtCottinghamAssumptions (G : StructureFunctions) (Q2 : ℝ) (S : ℂ → ℂ)
    (A : ℝ → ℂ) : Prop where
  /-- The amplitude satisfies the hypotheses of the unsubtracted dispersion relation, and its
  absorptive part is given by `g₂`. -/
  isSpinFlipAmplitude : IsSpinFlipAmplitude G.g2 Q2 S A
  /-- The integral `∫₀¹ dx g₂(x, Q²)` converges absolutely, in particular at `x = 0`. -/
  integrableOn_g2 : IntegrableOn (fun x ↦ G.g2 x Q2) (Icc 0 1)
  /-- There is no `δ(x)` contribution to `g₂`: the amplitude falls faster than `1/ω`. -/
  hasDeltaTerm_zero : HasDeltaTerm S 0

/-- **The Burkhardt-Cottingham sum rule at one scale**, `∫₀¹ dx g₂(x, Q²) = 0`, from the dispersion
relation of the spin-flip amplitude, the convergence of the integral, and the absence of a `δ(x)`
term. -/
theorem BurkhardtCottinghamAssumptions.firstMomentG2_eq_zero
    (h : BurkhardtCottinghamAssumptions G Q2 S A) : firstMomentG2 G Q2 = 0 := by
  simpa [firstMomentG2] using
    (h.isSpinFlipAmplitude.hasDeltaTerm_iff h.integrableOn_g2).mp h.hasDeltaTerm_zero

/-- **The Burkhardt-Cottingham sum rule from a dispersion relation.** It holds for a pair of
structure functions whose `g₂` has, at every scale, a spin-flip amplitude with the properties in
`BurkhardtCottinghamAssumptions`. -/
theorem burkhardtCottingham_of_dispersion {S : ℝ → ℂ → ℂ} {A : ℝ → ℝ → ℂ}
    (h : ∀ Q2, BurkhardtCottinghamAssumptions G Q2 (S Q2) (A Q2)) : BurkhardtCottingham G :=
  ⟨fun Q2 ↦ (h Q2).firstMomentG2_eq_zero⟩

/-! ### Explicit amplitudes

The function `h = cutPlaneDiscMap 1` is `e^{iθ}` on the cut, with `cos θ = 1/ω = x`. The odd
polynomials in `h` are spin-flip amplitudes with elementary structure functions. -/

/-- The boundary value of `cutPlaneDiscMap 1` on the cut. -/
private def discBoundary (ω : ℝ) : ℂ := ((1 : ℝ) + √(ω ^ 2 - 1 ^ 2) * I) / ω

private theorem isOddDispersive_pow {n : ℕ} (hn : Odd n) :
    IsOddDispersive 1 (fun ω ↦ cutPlaneDiscMap 1 ω ^ n) fun ω ↦ discBoundary ω ^ n :=
  isOddDispersive_cutPlaneDiscMap_pow one_pos hn

/-- In terms of `x = 1/ω` the boundary value is `x + i √(1 - x²)`. -/
private theorem exists_discBoundary_eq {ω : ℝ} (hω : 1 < ω) :
    ∃ s : ℝ, s = √(1 - ω⁻¹ ^ 2) ∧ s ^ 2 = 1 - ω⁻¹ ^ 2 ∧
      discBoundary ω = (ω⁻¹ : ℝ) + s * I := by
  have hω0 : 0 < ω := one_pos.trans hω
  refine ⟨_, rfl, Real.sq_sqrt (sub_nonneg.mpr
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hω.le))), ?_⟩
  have hsqrt : √(1 - ω⁻¹ ^ 2) = √(ω ^ 2 - 1 ^ 2) / ω := by
    rw [show 1 - ω⁻¹ ^ 2 = (ω ^ 2 - 1 ^ 2) / ω ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg ω),
      Real.sqrt_sq hω0.le]
  rw [hsqrt, discBoundary]
  push_cast
  ring

/-- **The dispersion relation does not imply convergence at `x = 0`.** The function
`cutPlaneDiscMap 1` is a spin-flip amplitude with `g₂ = √(1 - x²) / (2π x²)`, whose first moment
diverges at `x = 0`. -/
theorem exists_isSpinFlipAmplitude_not_integrableOn (Q2 : ℝ) :
    ∃ A, IsSpinFlipAmplitude (fun x _ ↦ √(1 - x ^ 2) / (2 * Real.pi * x ^ 2)) Q2
        (cutPlaneDiscMap 1) A ∧
      ¬ IntegrableOn (fun x : ℝ ↦ √(1 - x ^ 2) / (2 * Real.pi * x ^ 2)) (Icc 0 1) := by
  have him : ∀ ω : ℝ, 1 < ω → (discBoundary ω).im = √(1 - ω⁻¹ ^ 2) := fun ω hω ↦ by
    obtain ⟨s, hs, -, hA⟩ := exists_discBoundary_eq hω
    simp [hA, hs]
  have hS : IsSpinFlipAmplitude (fun x _ ↦ √(1 - x ^ 2) / (2 * Real.pi * x ^ 2)) Q2
      (cutPlaneDiscMap 1) discBoundary := by
    refine ⟨by simpa using isOddDispersive_pow odd_one, fun ω hω ↦ ?_⟩
    have hω0 : ω ≠ 0 := (one_pos.trans hω).ne'
    rw [him ω hω]
    field_simp
  refine ⟨_, hS, fun hint ↦ one_ne_zero (α := ℝ) ?_⟩
  -- the absorptive part tends to one at infinity
  have hlim : Tendsto (fun ω ↦ (discBoundary ω).im) atTop (𝓝 1) := by
    have h0 : Tendsto (fun ω : ℝ ↦ √(1 - ω⁻¹ ^ 2)) atTop (𝓝 1) := by
      simpa using ((tendsto_inv_atTop_zero.pow 2).const_sub (1 : ℝ)).sqrt
    exact h0.congr' ((eventually_gt_atTop 1).mono fun ω hω ↦ (him ω hω).symm)
  refine IntegrableAtFilter.eq_zero_of_tendsto (μ := volume)
    ⟨Ioi 1, Ioi_mem_atTop 1, hS.integrableOn_im_iff.mpr hint⟩ (fun s hs ↦ ?_) hlim
  obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
  exact top_unique (Real.volume_Ici (a := b) ▸ measure_mono hb)

/-- **A `δ(x)` term violates the sum rule.** With `h = cutPlaneDiscMap 1`, the function `h + h³` is
a spin-flip amplitude with `g₂ = (2/π) √(1 - x²)`, whose first moment is `1/2`. It behaves as
`-2/ω` at infinity. -/
theorem exists_isSpinFlipAmplitude_hasDeltaTerm (Q2 : ℝ) :
    (∃ A, IsSpinFlipAmplitude (fun x _ ↦ 2 / Real.pi * √(1 - x ^ 2)) Q2
        (fun ω ↦ cutPlaneDiscMap 1 ω + cutPlaneDiscMap 1 ω ^ 3) A) ∧
      ∫ x in Icc (0 : ℝ) 1, 2 / Real.pi * √(1 - x ^ 2) = 1 / 2 ∧
      HasDeltaTerm (fun ω ↦ cutPlaneDiscMap 1 ω + cutPlaneDiscMap 1 ω ^ 3) (-(1 / 2)) := by
  have hS : IsSpinFlipAmplitude (fun x _ ↦ 2 / Real.pi * √(1 - x ^ 2)) Q2
      (fun ω ↦ cutPlaneDiscMap 1 ω + cutPlaneDiscMap 1 ω ^ 3)
      (fun ω ↦ discBoundary ω + discBoundary ω ^ 3) := by
    refine ⟨((isOddDispersive_pow odd_one).add (isOddDispersive_pow (n := 3) (by decide))).congr
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp), fun ω hω ↦ ?_⟩
    obtain ⟨s, hs, hs2, hA⟩ := exists_discBoundary_eq hω
    have him : ((ω⁻¹ : ℝ) + s * I + ((ω⁻¹ : ℝ) + s * I) ^ 3 : ℂ).im =
        s + 3 * ω⁻¹ ^ 2 * s - s ^ 3 := by
      simp [pow_succ, -ofReal_inv]
      ring
    have hpi := Real.pi_ne_zero
    rw [hA, him, ← hs]
    have hω0 : ω ≠ 0 := (one_pos.trans hω).ne'
    calc s + 3 * ω⁻¹ ^ 2 * s - s ^ 3 = 4 * ω⁻¹ ^ 2 * s := by linear_combination -s * hs2
      _ = _ := by field_simp; ring
  have hmom : ∫ x in Icc (0 : ℝ) 1, 2 / Real.pi * √(1 - x ^ 2) = 1 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, TauCeti.integral_zero_one_sqrt_one_sub_sq]
    field_simp
    norm_num
  refine ⟨⟨_, hS⟩, hmom, (hS.hasDeltaTerm_iff ?_).mpr (by rw [hmom]; norm_num)⟩
  exact (by fun_prop : Continuous fun x : ℝ ↦ 2 / Real.pi * √(1 - x ^ 2)).integrableOn_Icc

/-- **The hypotheses are satisfiable.** With `h = cutPlaneDiscMap 1`, the function `h (1 + h²)²` is
a spin-flip amplitude with `g₂ = (2/π) √(1 - x²) (4x² - 1)`. It falls as `1/ω²` at infinity, and
satisfies all the hypotheses of the Burkhardt-Cottingham sum rule, for any `g₁`. -/
theorem exists_burkhardtCottinghamAssumptions (g₁ : ℝ → ℝ → ℝ) (Q2 : ℝ) :
    ∃ A, BurkhardtCottinghamAssumptions
      ⟨g₁, fun x _ ↦ 2 / Real.pi * (√(1 - x ^ 2) * (4 * x ^ 2 - 1))⟩ Q2
      (fun ω ↦ cutPlaneDiscMap 1 ω * (1 + cutPlaneDiscMap 1 ω ^ 2) ^ 2) A := by
  refine ⟨fun ω ↦ discBoundary ω + 2 * discBoundary ω ^ 3 + discBoundary ω ^ 5, ⟨?_, ?_⟩,
    (by fun_prop : Continuous fun x : ℝ ↦
      2 / Real.pi * (√(1 - x ^ 2) * (4 * x ^ 2 - 1))).integrableOn_Icc, ?_⟩
  · refine (((isOddDispersive_pow odd_one).add
      ((isOddDispersive_pow (n := 3) (by decide)).const_smul 2)).add
      (isOddDispersive_pow (n := 5) (by decide))).congr (fun _ _ ↦ ?_) (fun _ _ ↦ by simp)
    simp
    ring
  · intro ω hω
    obtain ⟨s, hs, hs2, hA⟩ := exists_discBoundary_eq hω
    have him : ((ω⁻¹ : ℝ) + s * I + 2 * ((ω⁻¹ : ℝ) + s * I) ^ 3 + ((ω⁻¹ : ℝ) + s * I) ^ 5 : ℂ).im =
        s + 2 * (3 * ω⁻¹ ^ 2 * s - s ^ 3) +
          (5 * ω⁻¹ ^ 4 * s - 10 * ω⁻¹ ^ 2 * s ^ 3 + s ^ 5) := by
      simp [pow_succ, -ofReal_inv]
      ring
    dsimp only
    rw [hA, him, ← hs]
    calc _ = 4 * ω⁻¹ ^ 2 * (s * (4 * ω⁻¹ ^ 2 - 1)) := by
          linear_combination (-2 * s - 10 * ω⁻¹ ^ 2 * s + s ^ 3 + s * (1 - ω⁻¹ ^ 2)) * hs2
      _ = _ := by field_simp; ring
  · -- `z S(z) = 4 h³ / z`, and `h` is bounded
    rw [hasDeltaTerm_iff_tendsto, ofReal_zero, mul_zero]
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hz : (t * I : ℂ) ≠ 0 := by simp [ht.ne']
    have key := mul_one_add_cutPlaneDiscMap_sq one_pos (t * I)
    have hS : (t * I : ℂ) * (cutPlaneDiscMap 1 (t * I) * (1 + cutPlaneDiscMap 1 (t * I) ^ 2) ^ 2) =
        4 * cutPlaneDiscMap 1 (t * I) ^ 3 / (t * I) := by
      rw [eq_div_iff hz]
      rw [ofReal_one, mul_one] at key
      linear_combination (cutPlaneDiscMap 1 (t * I) * (t * I * (1 + cutPlaneDiscMap 1 (t * I) ^ 2) +
        2 * cutPlaneDiscMap 1 (t * I))) * key
    rw [hS, norm_div, norm_mul, norm_pow, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg ht.le, id]
    gcongr
    have := pow_le_one₀ (n := 3) (norm_nonneg _) (norm_cutPlaneDiscMap_le_one one_pos (t * I))
    norm_num
    linarith

end EpsilonEridani.QFT.Scattering.DIS.Polarized
