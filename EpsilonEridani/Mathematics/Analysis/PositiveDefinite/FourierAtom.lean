/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.FourierAtom
public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Bochner.Fourier.Convention

/-!
# Real part of a Fourier atom

The real part is a cosine, so subtraction from unity gives a continuous weight between
zero and two. Integrating a density against this weight subtracts the real Fourier transform
from the total integral.
-/

public section

open MeasureTheory Set TauCeti InnerProductSpace
open scoped FourierTransform RealInnerProductSpace

namespace EpsilonEridani

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real part of a Fourier atom in the `2π` convention. -/
theorem fourierAtom_re (r q : E) :
    (fourierAtom r q).re = Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ) := by
  simp [fourierAtom_apply, Complex.exp_re, Complex.mul_re, Complex.mul_im, mul_assoc]

/-- The zero-momentum-subtracted real Fourier atom is continuous in the momentum. -/
theorem continuous_one_sub_fourierAtom_re (r : E) :
    Continuous (fun q => 1 - (fourierAtom r q).re) :=
  continuous_const.sub (Complex.continuous_re.comp (continuous_fourierAtom r))

/-- The subtracted real Fourier atom takes values in the interval `[0, 2]`. -/
theorem one_sub_fourierAtom_re_mem_Icc (r q : E) : 1 - (fourierAtom r q).re ∈ Icc 0 2 := by
  rw [fourierAtom_re]
  exact ⟨by linarith [Real.cos_le_one (2 * Real.pi * ⟪q, r⟫_ℝ)],
    by linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪q, r⟫_ℝ)]⟩

/-- An integrable density remains integrable when weighted by the subtracted real Fourier atom. -/
theorem integrable_mul_one_sub_fourierAtom_re [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ) (r : E) :
    Integrable (fun q => f q * (1 - (fourierAtom r q).re)) μ := by
  apply hf.mul_bdd (c := 2) (continuous_one_sub_fourierAtom_re r).aestronglyMeasurable
  exact ae_of_all _ fun q => by
    have h := one_sub_fourierAtom_re_mem_Icc r q
    change ‖1 - (fourierAtom r q).re‖ ≤ 2
    rw [Real.norm_of_nonneg h.1]
    exact h.2

/-- The integral against the subtracted real Fourier atom is the difference of the total
integral and the real part of the Fourier transform. -/
theorem integral_mul_one_sub_fourierAtom_re_eq_sub_fourier
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {f : V → ℝ} (hf : Integrable f) (r : V) :
    (∫ q, f q * (1 - (fourierAtom r q).re)) =
      (∫ q, f q) - (𝓕 (fun q => (f q : ℂ)) r).re := by
  have hi : Integrable (fun q => fourierAtom r q * (f q : ℂ)) := by
    apply hf.ofReal.bdd_mul (c := 1) (continuous_fourierAtom r).aestronglyMeasurable
    exact ae_of_all _ fun q => (norm_fourierAtom r q).le
  have hre : (∫ q, (fourierAtom r q * (f q : ℂ)).re) =
      (∫ q, fourierAtom r q * (f q : ℂ)).re := integral_re hi
  rw [fourier_eq_integral_fourierAtom_mul, ← hre]
  simp_rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_comm _ (f _), mul_sub, mul_one]
  apply integral_sub hf
  have hRe : Integrable (fun q => (fourierAtom r q * (f q : ℂ)).re) := hi.re
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_comm _ (f _)] using hRe

end EpsilonEridani
