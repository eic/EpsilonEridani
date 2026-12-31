/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Superconvergence
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.ComptonAmplitude
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.SumRules
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntegralEqImproperExtensions
import TauCeti.Analysis.SpecialFunctions.Integrals.OneSubSqMulSqrt
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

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

The hypotheses on the amplitude are collected in `IsSpinFlipAmplitude`. Besides this optical theorem
they are: `S₂` is holomorphic outside the cuts `|ω| ≥ 1`, real between them and odd under crossing,
it has a finite limit at the branch point `ω = 1`, it grows more slowly than `ω` at high energy, and
`∫₀¹ dx x² g₂` converges absolutely. Together they give the unsubtracted dispersion relation

  `S₂(ω) = 4 ω ∫₀¹ dx x² g₂(x, Q²) / (1 - x² ω²)`.

Analyticity and crossing alone do not: a real multiple of `ω` has no absorptive part, and only the
bound at high energy excludes such a term.

If `∫₀¹ dx g₂` converges absolutely, then `ω S₂(ω) → -4 ∫₀¹ dx g₂(x, Q²)` for `ω = it` with
`t → +∞`. If `S₂` falls faster than `1/ω` in this direction, the integral vanishes. This is the
Burkhardt-Cottingham sum rule. The statements about the `1/ω` behaviour below all refer to this
direction, along the imaginary axis; nothing is claimed about paths that approach the cuts.

## The three hypotheses

The sum rule is not a consequence of analyticity alone. The function `g₂` on `0 < x < 1` does not
determine a term `δ(x)` in the physical structure function, so the latter is given as a signed
measure `μ` on `[0, 1]`. `BurkhardtCottinghamAssumptions` lists what is assumed, in separate fields:

* the dispersion relations. The amplitude `S₂` has the analytic properties in `IsSpinFlipAmplitude`,
  with the absorptive part given by `g₂`. The measure `μ` is `g₂(x, Q²) dx` apart from a possible
  mass at `x = 0`, and `ω S₂` satisfies the unsubtracted dispersion relation with `μ`,
  `ω S₂(ω) = 4 ∫ dμ(x) / (1 - x² ω²)`;
* the convergence of `∫₀¹ dx g₂` at `x = 0`. The dispersion integral of `S₂` converges as soon as
  `∫₀¹ dx x² g₂` does, so this is a separate assumption about small `x`;
* the absence of a term `δ(x)`: the mass of `μ` at `x = 0` vanishes.

The relation between `μ` and `ω S₂` is a separate assumption, because a mass at `x = 0` does not
contribute to the dispersion integral of `S₂`, which has the weight `x²`. At `ω = 0` it says that
the total mass of `μ` vanishes. The integral of `g₂` over `x > 0` is therefore minus the mass at
`x = 0`, and the third hypothesis is what gives the sum rule.

The analytic properties of `S₂` do not imply the convergence of `∫₀¹ dx g₂`, and the first two
hypotheses do not imply the third:

* `exists_isSpinFlipAmplitude_not_integrableOn`: an amplitude has these properties with a
  `g₂` that is not integrable at `x = 0`;
* `exists_isSpinFlipAmplitude_hasInverseTail`: another has an integrable `g₂` with the first moment
  `1/2`. The dispersion relation for `ω S₂` holds with the measure `g₂ dx - δ(x) / 2`, so everything
  but the vanishing of the mass at `x = 0` is satisfied;
* `exists_burkhardtCottinghamAssumptions`: all three hypotheses hold for a third one.

As for `Inclusive.IsComptonAmplitude`, a finite limit is required at the branch point `ω = 1`. This
excludes the elastic pole at `x = 1`. The first moment here is the integral of a function on
`[0, 1]`, which does not contain an elastic contribution `δ(1 - x)` either.

## The mass at `x = 0` and the tail of the amplitude

The assumptions about `μ` can be replaced by superconvergence, `ω S₂(ω) → 0` for `ω = it`,
`t → +∞`, which refers to the amplitude alone. If `∫₀¹ dx g₂` converges absolutely, the limit is in
general a real number `4κ` (`HasInverseTail`). A term `4κ / ω` is the inverse-energy behaviour that
a fixed pole at angular momentum `J = 0` would contribute. The limit along the imaginary axis does
not establish such a pole, which is a property of the partial-wave amplitudes continued in `J`.

Let `spinFlipMeasure` be the signed measure `g₂(x, Q²) dx + κ δ(x)` on `[0, 1]`. `HasEndpointMass`
says that `ω S₂` satisfies the unsubtracted dispersion relation with this measure:

  `ω S₂(ω) = 4 ∫ (g₂(x, Q²) dx + κ δ(x)) / (1 - x² ω²)`.

If `∫₀¹ dx g₂` converges absolutely, this holds if and only if `ω S₂(ω) → 4κ` along the imaginary
axis (`IsSpinFlipAmplitude.hasEndpointMass_iff`), and both hold if and only if the total mass
`∫₀¹ dx g₂ + κ` vanishes (`IsSpinFlipAmplitude.hasInverseTail_iff`). Given only the amplitude, `κ`
is the mass of the measure selected by this relation. It is the mass of the physical structure
function `μ` if `μ` satisfies the relation, which `BurkhardtCottinghamAssumptions` assumes. If the
amplitude is superconvergent, the measure `g₂(x, Q²) dx` satisfies all the assumptions
(`BurkhardtCottinghamAssumptions.of_hasInverseTail_zero`), and conversely they imply
superconvergence (`BurkhardtCottinghamAssumptions.hasInverseTail_zero`).

## Two routes to the sum rule

`burkhardtCottingham_wandzuraWilczek` proves the sum rule for the Wandzura-Wilczek expression `g2WW`
built from any integrable `g₁`, with no assumption about an amplitude. The theorem
`burkhardtCottingham_of_dispersion` proves it for any `g₂` that is the absorptive part of an
amplitude with the properties above, with no assumption relating `g₂` to `g₁`. Where both apply they
agree: a spin-flip amplitude of the Wandzura-Wilczek `g₂` is superconvergent
(`IsSpinFlipAmplitude.hasInverseTail_zero_of_wandzuraWilczek`).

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

/-- The amplitude `S` has the tail `4κ / ω` along the imaginary axis: `ω S(ω) → 4κ` for `ω = it`
with `t → +∞`. The amplitude is superconvergent in this direction if `κ = 0`. A tail with `κ ≠ 0` is
compatible with the contribution of a fixed pole at `J = 0` in Regge theory, but does not by itself
establish one. This is a statement about the amplitude alone;
`IsSpinFlipAmplitude.hasEndpointMass_iff` relates it to the mass at `x = 0` of the signed measure in
the unsubtracted dispersion relation of `ω S(ω)`. -/
def HasInverseTail (S : ℂ → ℂ) (κ : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (t * I) * S (t * I)) atTop (𝓝 (4 * κ))

theorem hasInverseTail_iff_tendsto :
    HasInverseTail S κ ↔ Tendsto (fun t : ℝ ↦ (t * I) * S (t * I)) atTop (𝓝 (4 * κ)) := Iff.rfl

/-- An amplitude has at most one tail coefficient. -/
theorem HasInverseTail.unique (h : HasInverseTail S κ) (h' : HasInverseTail S κ') : κ = κ' := by
  simpa using tendsto_nhds_unique h h'

/-- The tail coefficients of two amplitudes add. -/
theorem HasInverseTail.add (h : HasInverseTail S κ) (h' : HasInverseTail S' κ') :
    HasInverseTail (S + S') (κ + κ') := by
  simpa [hasInverseTail_iff_tendsto, mul_add] using Tendsto.add h h'

/-- The tail coefficient of a difference is the difference of the coefficients. In particular the
difference of two amplitudes with the same coefficient is superconvergent. -/
theorem HasInverseTail.sub (h : HasInverseTail S κ) (h' : HasInverseTail S' κ') :
    HasInverseTail (S - S') (κ - κ') := by
  simpa [hasInverseTail_iff_tendsto, mul_sub] using Tendsto.sub h h'

/-- A real factor of the amplitude multiplies its tail coefficient. -/
theorem HasInverseTail.const_smul (h : HasInverseTail S κ) (c : ℝ) :
    HasInverseTail ((c : ℂ) • S) (c * κ) := by
  simpa [hasInverseTail_iff_tendsto, mul_left_comm] using Tendsto.const_mul (c : ℂ) h

/-! ### The signed measure with a mass at `x = 0` -/

/-- The signed measure `g(x, Q²) dx + κ δ(x)` on `[0, 1]`: the structure function `g`, which is
`g₂`, together with a mass `κ` at the endpoint `x = 0`. The function `g` does not determine `κ`. If
`g` is not integrable on `[0, 1]`, the first term is zero by convention; `HasEndpointMass` therefore
requires integrability. -/
def spinFlipMeasure (g : ℝ → ℝ → ℝ) (Q2 κ : ℝ) : SignedMeasure ℝ :=
  (volume.restrict (Icc 0 1)).withDensityᵥ (fun x ↦ g x Q2) + VectorMeasure.dirac 0 κ

theorem spinFlipMeasure_def : spinFlipMeasure g Q2 κ =
    (volume.restrict (Icc 0 1)).withDensityᵥ (fun x ↦ g x Q2) + VectorMeasure.dirac 0 κ := (rfl)

/-- The mass of the point `x = 0` is `κ`. -/
@[simp]
theorem spinFlipMeasure_singleton_zero : spinFlipMeasure g Q2 κ {0} = κ := by
  have h0 : (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (fun x ↦ g x Q2) {0} = 0 :=
    Measure.withDensityᵥ_absolutelyContinuous _ _ (by simp)
  simp [spinFlipMeasure_def, h0]

/-- The total mass is the first moment of the structure function plus the mass at `x = 0`. -/
theorem spinFlipMeasure_univ (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) :
    spinFlipMeasure g Q2 κ univ = (∫ x in Icc (0 : ℝ) 1, g x Q2) + κ := by
  simp [spinFlipMeasure_def, withDensityᵥ_apply hg MeasurableSet.univ]

/-- The integral of a function continuous on `[0, 1]` against `g(x, Q²) dx + κ δ(x)`. -/
theorem integral_spinFlipMeasure (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ∫ᵛ x, f x ∂<•(spinFlipMeasure g Q2 κ) =
      κ * f 0 + ∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) * f x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hint : ((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ fun x ↦ g x Q2).Integrable f :=
    VectorMeasure.integrable_withDensityᵥ_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hC))
  have hdirac : (VectorMeasure.dirac (0 : ℝ) κ).Integrable f := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac]
    exact (integrable_dirac (by simp)).smul_measure (by simp)
  rw [spinFlipMeasure_def, VectorMeasure.integral_add_vectorMeasure hint hdirac,
    VectorMeasure.integral_withDensityᵥ _ hg hint, VectorMeasure.integral_dirac, add_comm,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp

/-- The unsubtracted dispersion relation for `ω S(ω)` holds with the signed measure
`g(x, Q²) dx + κ δ(x)`, where `g` is integrable on `[0, 1]`: outside the cuts,
`ω S(ω) = 4 ∫ (g(x, Q²) dx + κ δ(x)) / (1 - x² ω²)`. The mass `κ` at `x = 0` is that of the measure
in this relation. It is a mass of the physical structure function only if the latter is
independently known to be this measure. -/
structure HasEndpointMass (g : ℝ → ℝ → ℝ) (Q2 : ℝ) (S : ℂ → ℂ) (κ : ℝ) : Prop where
  /-- The density is integrable. Otherwise `spinFlipMeasure` would discard it. -/
  integrableOn : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)
  /-- The unsubtracted dispersion relation for `ω S(ω)`, outside the cuts. -/
  mul_eq : ∀ ω ∈ cutPlane (-1) 1,
    ω * S ω = 4 * ∫ᵛ x, (1 - x ^ 2 * ω ^ 2 : ℂ)⁻¹ ∂<•(spinFlipMeasure g Q2 κ)

/-- The kernel of the dispersion integral is continuous on `[0, 1]` outside the cuts. -/
private theorem continuousOn_inv_one_sub_sq_mul_sq (hω : ω ∈ cutPlane (-1) 1) :
    ContinuousOn (fun x : ℝ ↦ (1 - x ^ 2 * ω ^ 2 : ℂ)⁻¹) (Icc 0 1) :=
  ContinuousOn.inv₀ (by fun_prop) fun x hx ↦
    one_sub_sq_mul_sq_ne_zero (by rw [mul_one, abs_of_nonneg hx.1]; exact hx.2) hω

private theorem intervalIntegrable_div_one_sub_sq_mul_sq
    (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) (hω : ω ∈ cutPlane (-1) 1) :
    IntervalIntegrable (fun x : ℝ ↦ (g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) volume 0 1 := by
  have hint : IntervalIntegrable (fun x ↦ (g x Q2 : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg.ofReal
  simp only [div_eq_mul_inv]
  refine hint.mul_continuousOn ?_
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_inv_one_sub_sq_mul_sq hω

/-- The dispersion relation of `HasEndpointMass`, with the mass at `x = 0` written separately. -/
theorem hasEndpointMass_iff_forall_eq_add (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) :
    HasEndpointMass g Q2 S κ ↔ ∀ ω ∈ cutPlane (-1) 1,
      ω * S ω = 4 * (κ + ∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) := by
  refine Iff.trans ⟨HasEndpointMass.mul_eq, HasEndpointMass.mk hg⟩ (forall₂_congr fun ω hω ↦ ?_)
  rw [integral_spinFlipMeasure hg (continuousOn_inv_one_sub_sq_mul_sq hω)]
  simp [div_eq_mul_inv]

namespace HasEndpointMass

/-- The dispersion relation of `ω S(ω)` with the mass at `x = 0` written separately:
`ω S(ω) = 4 (κ + ∫₀¹ dx g(x, Q²) / (1 - x² ω²))` outside the cuts. -/
theorem mul_eq_add (h : HasEndpointMass g Q2 S κ) (hω : ω ∈ cutPlane (-1) 1) :
    ω * S ω = 4 * (κ + ∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) :=
  (hasEndpointMass_iff_forall_eq_add h.integrableOn).mp h ω hω

/-- The total mass of the measure in the dispersion relation of `ω S(ω)` vanishes, which is the
relation at `ω = 0`. -/
theorem integral_add_eq_zero (h : HasEndpointMass g Q2 S κ) :
    (∫ x in Icc (0 : ℝ) 1, g x Q2) + κ = 0 := by
  have h0 := h.mul_eq_add (zero_mem_cutPlane.mpr ⟨by norm_num, one_pos⟩)
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    div_one, intervalIntegral.integral_ofReal, zero_eq_mul, false_or] at h0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, add_comm]
  exact_mod_cast h0

/-- The structure function determines the mass at `x = 0` in the dispersion relation. The amplitudes
may differ. -/
theorem unique (h : HasEndpointMass g Q2 S κ) (h' : HasEndpointMass g Q2 S' κ') : κ = κ' :=
  add_left_cancel (h.integral_add_eq_zero.trans h'.integral_add_eq_zero.symm)

/-- The masses at `x = 0` of two amplitudes at the same scale add, as their structure functions
do. -/
theorem add (h : HasEndpointMass g Q2 S κ) (h' : HasEndpointMass g' Q2 S' κ') :
    HasEndpointMass (fun x Q2 ↦ g x Q2 + g' x Q2) Q2 (S + S') (κ + κ') := by
  have hint : IntegrableOn (fun x ↦ g x Q2 + g' x Q2) (Icc 0 1) :=
    Integrable.add h.integrableOn h'.integrableOn
  refine (hasEndpointMass_iff_forall_eq_add hint).mpr fun ω hω ↦ ?_
  simp only [ofReal_add, add_div, Pi.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_div_one_sub_sq_mul_sq h.integrableOn hω)
    (intervalIntegrable_div_one_sub_sq_mul_sq h'.integrableOn hω)]
  linear_combination h.mul_eq_add hω + h'.mul_eq_add hω

/-- The mass at `x = 0` of a difference of two amplitudes at the same scale is the difference of the
masses. -/
theorem sub (h : HasEndpointMass g Q2 S κ) (h' : HasEndpointMass g' Q2 S' κ') :
    HasEndpointMass (fun x Q2 ↦ g x Q2 - g' x Q2) Q2 (S - S') (κ - κ') := by
  have hint : IntegrableOn (fun x ↦ g x Q2 - g' x Q2) (Icc 0 1) :=
    Integrable.sub h.integrableOn h'.integrableOn
  refine (hasEndpointMass_iff_forall_eq_add hint).mpr fun ω hω ↦ ?_
  simp only [ofReal_sub, sub_div, Pi.sub_apply]
  rw [intervalIntegral.integral_sub (intervalIntegrable_div_one_sub_sq_mul_sq h.integrableOn hω)
    (intervalIntegrable_div_one_sub_sq_mul_sq h'.integrableOn hω)]
  linear_combination h.mul_eq_add hω - h'.mul_eq_add hω

/-- A real factor of the amplitude multiplies the structure function and the mass at `x = 0`. -/
theorem const_smul (h : HasEndpointMass g Q2 S κ) (c : ℝ) :
    HasEndpointMass (fun x Q2 ↦ c * g x Q2) Q2 ((c : ℂ) • S) (c * κ) := by
  have hint : IntegrableOn (fun x ↦ c * g x Q2) (Icc 0 1) := Integrable.const_mul h.integrableOn c
  refine (hasEndpointMass_iff_forall_eq_add hint).mpr fun ω hω ↦ ?_
  simp only [ofReal_mul, mul_div_assoc, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  linear_combination c * h.mul_eq_add hω

end HasEndpointMass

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

/-- **The first moment of `g₂` and the `1/ω` tail.** If `∫₀¹ dx g₂(x, Q²)` converges absolutely,
then `ω S₂(ω) → 4κ` for `ω = it`, `t → +∞`, for exactly one `κ`, which is minus the first moment
of `g₂`. -/
theorem hasInverseTail_iff (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) :
    HasInverseTail S κ ↔ (∫ x in Icc (0 : ℝ) 1, g x Q2) + κ = 0 := by
  have hlim : HasInverseTail S (-∫ x in Icc (0 : ℝ) 1, g x Q2) := by
    have := h.tendsto_mul_I one_pos (h.integrableOn_im_iff.mpr hg)
    rw [h.integral_im] at this
    rw [hasInverseTail_iff_tendsto]
    convert this using 2
    push_cast
    field_simp
    ring
  exact ⟨fun hκ ↦ by rw [hκ.unique hlim, add_neg_cancel],
    fun hκ ↦ by rwa [← eq_neg_of_add_eq_zero_right hκ] at hlim⟩

/-- **The dispersion relation of `ω S₂`.** If `∫₀¹ dx g₂(x, Q²)` converges absolutely and
`ω S₂(ω) → 4κ` for `ω = it`, `t → +∞`, then
`ω S₂(ω) = 4 (κ + ∫₀¹ dx g₂(x, Q²) / (1 - x² ω²))` outside the cuts. -/
theorem mul_eq_of_hasInverseTail (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1))
    (hκ : HasInverseTail S κ) (hω : ω ∈ cutPlane (-1) 1) :
    ω * S ω = 4 * (κ + ∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) := by
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x ^ 2 * ω ^ 2 : ℂ) ≠ 0 := fun x hx ↦
    one_sub_sq_mul_sq_ne_zero (by rw [mul_one, abs_of_nonneg hx.1]; exact hx.2) hω
  have hint : IntervalIntegrable (fun x ↦ (g x Q2 : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg.ofReal
  have hκ' : (κ : ℂ) = -∫ x in (0 : ℝ)..1, (g x Q2 : ℂ) := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← ofReal_neg,
      eq_neg_of_add_eq_zero_right ((h.hasInverseTail_iff hg).mp hκ)]
  rw [h.eq_mul_integral hω, hκ', neg_add_eq_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_div_one_sub_sq_mul_sq hg hω) hint,
    show ω * (4 * ω * ∫ x in (0 : ℝ)..1, (x ^ 2 * g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) =
      4 * (ω ^ 2 * ∫ x in (0 : ℝ)..1, (x ^ 2 * g x Q2 : ℂ) / (1 - x ^ 2 * ω ^ 2)) by ring,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have := hne x (by rwa [uIcc_of_le zero_le_one] at hx)
  rw [div_sub' this, ← mul_div_assoc]
  congr 1
  ring

/-- **The mass at `x = 0` and the `1/ω` tail.** If `∫₀¹ dx g₂(x, Q²)` converges absolutely, then
`ω S₂` satisfies the unsubtracted dispersion relation of `g₂(x, Q²) dx + κ δ(x)` if and only if
`ω S₂(ω) → 4κ` for `ω = it`, `t → +∞`. -/
theorem hasEndpointMass_iff (hg : IntegrableOn (fun x ↦ g x Q2) (Icc 0 1)) :
    HasEndpointMass g Q2 S κ ↔ HasInverseTail S κ :=
  ⟨fun hS ↦ (h.hasInverseTail_iff hg).mpr hS.integral_add_eq_zero, fun hκ ↦
    (hasEndpointMass_iff_forall_eq_add hg).mpr fun _ hω ↦ h.mul_eq_of_hasInverseTail hg hκ hω⟩

omit h in
/-- **The two routes to the sum rule agree.** If the structure function of a spin-flip amplitude is
the Wandzura-Wilczek `g₂` of an integrable `g₁`, then `ω S₂(ω) → 0` for `ω = it`, `t → +∞`. By
`hasEndpointMass_iff` the unsubtracted dispersion relation for `ω S₂` then holds with
`g₂(x, Q²) dx` alone, without a mass at `x = 0`. -/
theorem hasInverseTail_zero_of_wandzuraWilczek (h : IsSpinFlipAmplitude (g2WW G) Q2 S A)
    (hWW : WandzuraWilczekAssumptions G Q2) : HasInverseTail S 0 :=
  (h.hasInverseTail_iff hWW.g2WW_integrableOn).mpr (by simp [firstMoment_g2WW_eq_zero G Q2 hWW])

end IsSpinFlipAmplitude

/-! ### The sum rule -/

/-- The hypotheses under which the Burkhardt-Cottingham sum rule holds at the scale `Q2`. The
physical structure function `g₂` is given as a signed measure `μ` on `[0, 1]`, which may have a mass
at `x = 0`, and `G.g2` is its density for `x > 0`. The spin-flip amplitude is `S`, with the boundary
value `A` on the cut. -/
structure BurkhardtCottinghamAssumptions (G : StructureFunctions) (Q2 : ℝ) (μ : SignedMeasure ℝ)
    (S : ℂ → ℂ) (A : ℝ → ℂ) : Prop where
  /-- The amplitude satisfies the hypotheses of the unsubtracted dispersion relation, and its
  absorptive part is given by `g₂`. -/
  isSpinFlipAmplitude : IsSpinFlipAmplitude G.g2 Q2 S A
  /-- The integral `∫₀¹ dx g₂(x, Q²)` converges absolutely, in particular at `x = 0`. -/
  integrableOn_g2 : IntegrableOn (fun x ↦ G.g2 x Q2) (Icc 0 1)
  /-- The measure `μ` is `g₂(x, Q²) dx` apart from its mass at `x = 0`, which is arbitrary here. -/
  eq_spinFlipMeasure : μ = spinFlipMeasure G.g2 Q2 (μ {0})
  /-- The unsubtracted dispersion relation for `ω S₂(ω)` holds with the measure `μ`, including its
  mass at `x = 0`. -/
  mul_eq : ∀ ω ∈ cutPlane (-1) 1, ω * S ω = 4 * ∫ᵛ x, (1 - x ^ 2 * ω ^ 2 : ℂ)⁻¹ ∂<•μ
  /-- The physical structure function has no `δ(x)` term: the mass of `μ` at `x = 0` vanishes. -/
  singleton_zero : μ {0} = 0

namespace BurkhardtCottinghamAssumptions

variable {μ : SignedMeasure ℝ}

/-- Under the hypotheses of the sum rule, the unsubtracted dispersion relation for `ω S₂` holds with
`g₂(x, Q²) dx` alone, without a mass at `x = 0`. -/
theorem hasEndpointMass_zero (h : BurkhardtCottinghamAssumptions G Q2 μ S A) :
    HasEndpointMass G.g2 Q2 S 0 where
  integrableOn := h.integrableOn_g2
  mul_eq := by
    rw [← h.singleton_zero, ← h.eq_spinFlipMeasure]
    exact h.mul_eq

/-- Under the hypotheses of the sum rule the amplitude is superconvergent: `ω S₂(ω) → 0` for
`ω = it`, `t → +∞`. -/
theorem hasInverseTail_zero (h : BurkhardtCottinghamAssumptions G Q2 μ S A) :
    HasInverseTail S 0 :=
  (h.isSpinFlipAmplitude.hasEndpointMass_iff h.integrableOn_g2).mp h.hasEndpointMass_zero

/-- **Superconvergence as the third hypothesis.** If `∫₀¹ dx g₂(x, Q²)` converges absolutely and
`ω S₂(ω) → 0` for `ω = it`, `t → +∞`, then the hypotheses of the sum rule hold for the structure
function `g₂(x, Q²) dx`, without a mass at `x = 0`. -/
theorem of_hasInverseTail_zero (h : IsSpinFlipAmplitude G.g2 Q2 S A)
    (hg : IntegrableOn (fun x ↦ G.g2 x Q2) (Icc 0 1)) (hS : HasInverseTail S 0) :
    BurkhardtCottinghamAssumptions G Q2 (spinFlipMeasure G.g2 Q2 0) S A where
  isSpinFlipAmplitude := h
  integrableOn_g2 := hg
  eq_spinFlipMeasure := by rw [spinFlipMeasure_singleton_zero]
  mul_eq := ((h.hasEndpointMass_iff hg).mpr hS).mul_eq
  singleton_zero := spinFlipMeasure_singleton_zero

/-- **The Burkhardt-Cottingham sum rule at one scale**, `∫₀¹ dx g₂(x, Q²) = 0`, from the dispersion
relations, the convergence of the integral, and the absence of a `δ(x)` term in the structure
function. -/
theorem firstMomentG2_eq_zero (h : BurkhardtCottinghamAssumptions G Q2 μ S A) :
    firstMomentG2 G Q2 = 0 := by
  simpa [firstMomentG2] using
    (h.isSpinFlipAmplitude.hasInverseTail_iff h.integrableOn_g2).mp h.hasInverseTail_zero

end BurkhardtCottinghamAssumptions

/-- **The Burkhardt-Cottingham sum rule from a dispersion relation.** It holds for a pair of
structure functions whose `g₂` has, at every scale, a signed measure and a spin-flip amplitude with
the properties in `BurkhardtCottinghamAssumptions`. -/
theorem burkhardtCottingham_of_dispersion {μ : ℝ → SignedMeasure ℝ} {S : ℝ → ℂ → ℂ}
    {A : ℝ → ℝ → ℂ} (h : ∀ Q2, BurkhardtCottinghamAssumptions G Q2 (μ Q2) (S Q2) (A Q2)) :
    BurkhardtCottingham G :=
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

/-- **The first two hypotheses do not exclude a mass at `x = 0`.** With `h = cutPlaneDiscMap 1`, the
function `h + h³` is a spin-flip amplitude with `g₂ = (2/π) √(1 - x²)`, whose first moment is `1/2`.
It behaves as `-2/ω` for `ω = it`, `t → +∞`, and the unsubtracted dispersion relation for `ω S₂`
holds with the signed measure `g₂(x) dx - δ(x) / 2`. -/
theorem exists_isSpinFlipAmplitude_hasInverseTail (Q2 : ℝ) :
    (∃ A, IsSpinFlipAmplitude (fun x _ ↦ 2 / Real.pi * √(1 - x ^ 2)) Q2
        (fun ω ↦ cutPlaneDiscMap 1 ω + cutPlaneDiscMap 1 ω ^ 3) A) ∧
      ∫ x in Icc (0 : ℝ) 1, 2 / Real.pi * √(1 - x ^ 2) = 1 / 2 ∧
      HasInverseTail (fun ω ↦ cutPlaneDiscMap 1 ω + cutPlaneDiscMap 1 ω ^ 3) (-(1 / 2)) ∧
      HasEndpointMass (fun x _ ↦ 2 / Real.pi * √(1 - x ^ 2)) Q2
        (fun ω ↦ cutPlaneDiscMap 1 ω + cutPlaneDiscMap 1 ω ^ 3) (-(1 / 2)) := by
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
  have hint : IntegrableOn (fun x : ℝ ↦ 2 / Real.pi * √(1 - x ^ 2)) (Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 / Real.pi * √(1 - x ^ 2)).integrableOn_Icc
  have htail := (hS.hasInverseTail_iff (κ := -(1 / 2)) hint).mpr (by rw [hmom]; norm_num)
  exact ⟨⟨_, hS⟩, hmom, htail, (hS.hasEndpointMass_iff hint).mpr htail⟩

/-- **The hypotheses are satisfiable.** With `h = cutPlaneDiscMap 1`, the function `h (1 + h²)²` is
a spin-flip amplitude with `g₂ = (2/π) √(1 - x²) (4x² - 1)`. It falls as `1/ω²` for `ω = it`,
`t → +∞`, and satisfies all the hypotheses of the Burkhardt-Cottingham sum rule with the measure
`g₂(x) dx`, for any `g₁`. -/
theorem exists_burkhardtCottinghamAssumptions (g₁ : ℝ → ℝ → ℝ) (Q2 : ℝ) :
    ∃ A, BurkhardtCottinghamAssumptions
      ⟨g₁, fun x _ ↦ 2 / Real.pi * (√(1 - x ^ 2) * (4 * x ^ 2 - 1))⟩ Q2
      (spinFlipMeasure (fun x _ ↦ 2 / Real.pi * (√(1 - x ^ 2) * (4 * x ^ 2 - 1))) Q2 0)
      (fun ω ↦ cutPlaneDiscMap 1 ω * (1 + cutPlaneDiscMap 1 ω ^ 2) ^ 2) A := by
  refine ⟨fun ω ↦ discBoundary ω + 2 * discBoundary ω ^ 3 + discBoundary ω ^ 5,
    .of_hasInverseTail_zero ⟨?_, ?_⟩ (by fun_prop : Continuous fun x : ℝ ↦
      2 / Real.pi * (√(1 - x ^ 2) * (4 * x ^ 2 - 1))).integrableOn_Icc ?_⟩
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
    rw [hasInverseTail_iff_tendsto, ofReal_zero, mul_zero]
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
