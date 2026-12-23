/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.PositiveDefinite.FourierAtom
import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import PhyslibAlpha.Mathematics.Fourier.Integral

/-!
# Laplacian of a Fourier integral at the origin

For an almost everywhere strongly measurable real density with integrable moments of orders
zero through two, the Laplacian of the subtracted real Fourier integral at zero separation
is `4π²` times its second moment.
-/

public section

open MeasureTheory InnerProductSpace TauCeti
open scoped FourierTransform Laplacian RealInnerProductSpace Real ContDiff

namespace EpsilonEridani

/-- The Laplacian at zero separation of the subtracted Fourier integral of any real density
that is almost everywhere strongly measurable and has integrable moments of orders zero
through two is `4π²` times its second moment. -/
theorem laplacian_integral_mul_one_sub_fourierAtom_re_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hm : ∀ k : ℕ, k ≤ 2 → Integrable (fun q => ‖q‖ ^ k * ‖f q‖)) :
    Δ (fun r => ∫ q, f q * (1 - (fourierAtom r q).re)) 0 =
      4 * Real.pi ^ 2 * ∫ q, ‖q‖ ^ 2 * f q := by
  have h₀ : Integrable f := (integrable_norm_iff hf).mp (by simpa using hm 0 (by decide))
  have hm' (k : ℕ) (hk : k ≤ 2) : Integrable (fun q => ‖q‖ ^ k * ‖(f q : ℂ)‖) := by
    simpa only [Complex.norm_real] using hm k hk
  have hc : ContDiff ℝ 2 (𝓕 (fun q => (f q : ℂ))) :=
    Real.contDiff_fourier fun k hk => hm' k (by exact_mod_cast hk)
  have hrep : (fun r => ∫ q, f q * (1 - (fourierAtom r q).re)) =
      (fun _ => ∫ q, f q) - Complex.reCLM ∘ 𝓕 (fun q => (f q : ℂ)) :=
    funext (integral_mul_one_sub_fourierAtom_re_eq_sub_fourier h₀)
  -- Reflect the density to use PhyslibAlpha's `FourierIntegral.laplacian_fourierInvIntegral`.
  -- Importing TauCeti's forward Laplacian lemma conflicts with Physlib's temperate growth API.
  have hfourier : (𝓕 (fun q => (f q : ℂ))) =
      fun y => ∫ q : E, (𝐞 ⟪q, y⟫_ℝ : ℂ) • (f (-q) : ℂ) := by
    funext y
    rw [FourierIntegral.fourierInvIntegral_eq_fourier]
    simp
  have hΔ := FourierIntegral.laplacian_fourierInvIntegral (h := fun q => (f (-q) : ℂ))
    (h₀.ofReal.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_neg volume))
    (fun k hk => by simpa using (hm' k hk).comp_neg) 0
  have hreflect : (∫ q, ‖q‖ ^ 2 * f (-q)) = ∫ q, ‖q‖ ^ 2 * f q := by
    simpa only [norm_neg] using integral_neg_eq_self (fun q => ‖q‖ ^ 2 * f q) volume
  rw [hrep, ContDiffAt.laplacian_sub contDiffAt_const (Complex.reCLM.contDiff.comp hc).contDiffAt,
    hc.contDiffAt.laplacian_CLM_comp_left]
  simp only [laplacian_const, Pi.zero_apply, zero_sub, Function.comp_apply, Complex.reCLM_apply]
  rw [hfourier, hΔ]
  simp only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
    smul_eq_mul, ← Complex.ofReal_mul, neg_mul, mul_assoc, integral_complex_ofReal,
    integral_neg, integral_const_mul, Complex.neg_re, Complex.ofReal_re, neg_neg, hreflect]
  ring

end EpsilonEridani
