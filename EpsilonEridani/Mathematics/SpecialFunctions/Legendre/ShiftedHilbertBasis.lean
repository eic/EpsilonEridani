/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity

/-!
# Shifted Legendre expansion on the unit interval

The polynomials `Pₙ(2x - 1)` have squared norm `1/(2n+1)` for Lebesgue measure on
`(0, 1]`. Their normalized versions form a Hilbert basis of the square-integrable
functions on that interval. This is the coordinate system for reconstructing densities
from their Mellin moments. The construction follows `legendreHilbertBasis`, using
TauCeti's `hilbertBasisOfOrthogonalSystem` and polynomial completeness.

The shift `2x - 1` follows [NIST DLMF, §18.7.10](https://dlmf.nist.gov/18.7.E10).
Mathlib's `Polynomial.shiftedLegendre` uses the reflected argument `1 - 2x`.
-/

public section

noncomputable section

namespace EpsilonEridani.Polynomial

open _root_.Polynomial MeasureTheory Set

variable (𝕜 : Type*) [RCLike 𝕜]

private theorem memLp_shiftedLegendre_div_sqrt (n : ℕ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜)
      (((legendre n).comp (2 * X - 1)).eval x / Real.sqrt (1 / (2 * n + 1)))) 2
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun _ => ENNReal.ofReal 1) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜)
    (exists_integrable_exp_mul_abs_of_subset_Icc Ioc_subset_Icc_self)
    (fun n => (legendre n).comp (2 * X - 1)) (fun n => 1 / (2 * n + 1)) n

/-- The normalized shifted Legendre polynomials `√(2n+1) Pₙ(2x-1)` are a Hilbert basis
of `L²((0,1])`. -/
def shiftedLegendreHilbertBasis :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioc (0 : ℝ) 1))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem
    (fun n x => ((legendre n).comp (2 * X - 1)).eval x) (fun _ => 1)
    (fun n => 1 / (2 * n + 1)) (ae_of_all _ fun _ => one_pos) aemeasurable_const
    (fun n => by positivity)
    (fun m n => by
      simpa using setIntegral_Ioc_legendre_two_mul_sub_one_mul_legendre_two_mul_sub_one m n)
    (memLp_shiftedLegendre_div_sqrt 𝕜)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot
      (𝕜 := 𝕜) (fun n => (legendre n).comp (2 * X - 1)) (fun _ => 1)
      (fun n => 1 / (2 * n + 1)) degree_legendre_comp_two_mul_X_sub_one
      (fun n => by positivity) (exists_integrable_exp_mul_abs_of_subset_Icc Ioc_subset_Icc_self)
      (memLp_shiftedLegendre_div_sqrt 𝕜))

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
