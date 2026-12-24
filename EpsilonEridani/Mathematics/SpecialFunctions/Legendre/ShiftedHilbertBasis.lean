/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Shifted Legendre expansion on the unit interval

The polynomials `Pₙ(2x - 1)` have squared norm `1/(2n+1)` for Lebesgue measure on
`(0, 1]`. Their normalized versions form a Hilbert basis of the square-integrable
functions on that interval. This is the coordinate system for reconstructing densities
from their Mellin moments. The construction follows `legendreHilbertBasis`, using
TauCeti's `hilbertBasisOfOrthogonalSystem` and polynomial completeness.
-/

public section

noncomputable section

namespace EpsilonEridani.Polynomial

open _root_.Polynomial MeasureTheory Set

/-- The shifted Legendre polynomials are orthogonal with squared norm `1/(2n+1)`. -/
theorem setIntegral_Ioc_legendre_two_mul_sub_one_mul_legendre (m n : ℕ) :
    ∫ x in Ioc (0 : ℝ) 1, (legendre m).eval (2 * x - 1) * (legendre n).eval (2 * x - 1) =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x => (legendre m).eval x * (legendre n).eval x) two_ne_zero 1
  rw [h]
  norm_num [integral_legendre_mul_legendre]
  split_ifs <;> ring

/-- The shifted polynomial still has degree `n`. -/
@[simp] theorem degree_legendre_comp_two_mul_X_sub_one (n : ℕ) :
    ((legendre n).comp (2 * X - 1)).degree = n := by
  have h : (2 * X - 1 : ℝ[X]).degree = 1 := by
    simpa only [C_ofNat, C_neg, C_1, ← sub_eq_add_neg] using
      (degree_linear (R := ℝ) (a := 2) (b := -1) (by norm_num))
  rw [degree_comp (by rw [h]; exact zero_lt_one), degree_legendre, h, mul_one]

private theorem exists_integrable_exp_mul_abs_Ioc :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun _ => ENNReal.ofReal 1) := by
  refine ⟨1, one_pos, ?_⟩
  rw [ENNReal.ofReal_one, ← Pi.one_def, withDensity_one]
  exact (by fun_prop : Continuous fun x : ℝ => Real.exp (1 * |x|)).integrableOn_Ioc

variable (𝕜 : Type*) [RCLike 𝕜]

private theorem memLp_shiftedLegendre_div_sqrt (n : ℕ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜)
      (((legendre n).comp (2 * X - 1)).eval x / Real.sqrt (1 / (2 * n + 1)))) 2
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun _ => ENNReal.ofReal 1) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜) exists_integrable_exp_mul_abs_Ioc
    (fun n => (legendre n).comp (2 * X - 1)) (fun n => 1 / (2 * n + 1)) n

/-- The normalized shifted Legendre polynomials `√(2n+1) Pₙ(2x-1)` are a Hilbert basis
of `L²((0,1])`. -/
def shiftedLegendreHilbertBasis :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioc (0 : ℝ) 1))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem
    (fun n x => ((legendre n).comp (2 * X - 1)).eval x) (fun _ => 1)
    (fun n => 1 / (2 * n + 1)) (ae_of_all _ fun _ => one_pos) aemeasurable_const
    (fun n => by positivity)
    (fun m n => by simpa using setIntegral_Ioc_legendre_two_mul_sub_one_mul_legendre m n)
    (memLp_shiftedLegendre_div_sqrt 𝕜)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot
      (𝕜 := 𝕜) (fun n => (legendre n).comp (2 * X - 1)) (fun _ => 1)
      (fun n => 1 / (2 * n + 1)) degree_legendre_comp_two_mul_X_sub_one
      (fun n => by positivity) exists_integrable_exp_mul_abs_Ioc (memLp_shiftedLegendre_div_sqrt 𝕜))

/-- The function represented by the `n`-th basis vector on the unit interval. -/
theorem coeFn_shiftedLegendreHilbertBasis (n : ℕ) :
    ⇑(shiftedLegendreHilbertBasis 𝕜 n) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x => (algebraMap ℝ 𝕜) (Real.sqrt (2 * n + 1) * (legendre n).eval (2 * x - 1)) := by
  refine (TauCeti.coeFn_hilbertBasisOfOrthogonalSystem _ _ _ _ _ _ _ _ _ n).trans
    (ae_of_all _ fun x => ?_)
  simp only [eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one, Real.sqrt_one, mul_one]
  rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div, div_one, mul_comm]

variable {𝕜}

/-- The Hilbert basis coordinates are the normalized shifted Legendre integrals. -/
theorem shiftedLegendreHilbertBasis_repr_apply
    (f : Lp 𝕜 2 (volume.restrict (Ioc (0 : ℝ) 1))) (n : ℕ) :
    (shiftedLegendreHilbertBasis 𝕜).repr f n =
      Real.sqrt (2 * n + 1) • ∫ x in Ioc (0 : ℝ) 1, (legendre n).eval (2 * x - 1) • f x := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftedLegendreHilbertBasis 𝕜 n] with x hx
  rw [hx, RCLike.inner_apply', RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, smul_smul,
    RCLike.real_smul_eq_coe_mul]

end EpsilonEridani.Polynomial
