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

The polynomials `Polynomial.shiftedLegendre n`, corresponding to `Pₙ(1 - 2x)`, have squared norm
`1/(2n+1)` for Lebesgue measure on `(0, 1]`. Their normalized versions form a Hilbert
basis for the square-integrable functions on that interval. The expansion coefficients are
normalized Legendre integrals, which give coordinates for reconstructing densities from their
Mellin moments.
-/

public section

noncomputable section

namespace EpsilonEridani.Polynomial

open _root_.Polynomial MeasureTheory Set

variable (𝕜 : Type*) [RCLike 𝕜]

private theorem memLp_shiftedLegendre_div_sqrt (n : ℕ) :
    MemLp (fun x : ℝ => (algebraMap ℝ 𝕜)
      (((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / Real.sqrt (1 / (2 * n + 1)))) 2
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun _ => ENNReal.ofReal 1) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜)
    (exists_integrable_exp_mul_abs_of_subset_Icc Ioc_subset_Icc_self)
    (fun n => (shiftedLegendre n).map (Int.castRingHom ℝ)) (fun n => 1 / (2 * n + 1)) n

-- This adapts `legendreHilbertBasis` using `TauCeti.hilbertBasisOfOrthogonalSystem`
-- and `TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot`.
/-- The normalized shifted Legendre polynomials `√(2n+1) Pₙ(1 - 2x)` are a Hilbert basis
of `L²((0,1])`. -/
def shiftedLegendreHilbertBasis :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioc (0 : ℝ) 1))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem
    (fun n x => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x) (fun _ => 1)
    (fun n => 1 / (2 * n + 1)) (ae_of_all _ fun _ => one_pos) aemeasurable_const
    (fun n => by positivity)
    (fun m n => by
      simpa using setIntegral_Ioc_shiftedLegendre_mul_shiftedLegendre m n)
    (memLp_shiftedLegendre_div_sqrt 𝕜)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot
      (𝕜 := 𝕜) (fun n => (shiftedLegendre n).map (Int.castRingHom ℝ)) (fun _ => 1)
      (fun n => 1 / (2 * n + 1))
      (fun n => by
        rw [degree_map_eq_of_injective (Int.castRingHom ℝ).injective_int, degree_shiftedLegendre])
      (fun n => by positivity) (exists_integrable_exp_mul_abs_of_subset_Icc Ioc_subset_Icc_self)
      (memLp_shiftedLegendre_div_sqrt 𝕜))

/-- The function represented by the `n`-th basis vector on the unit interval. -/
theorem coeFn_shiftedLegendreHilbertBasis (n : ℕ) :
    ⇑(shiftedLegendreHilbertBasis 𝕜 n) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x => (algebraMap ℝ 𝕜)
        (Real.sqrt (2 * n + 1) * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x) := by
  refine (TauCeti.coeFn_hilbertBasisOfOrthogonalSystem _ _ _ _ _ _ _ _ _ n).trans
    (ae_of_all _ fun x => ?_)
  simp only [Real.sqrt_one, mul_one]
  rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div, div_one, mul_comm]

variable {𝕜}

/-- The Hilbert basis coordinates are the normalized shifted Legendre integrals. -/
theorem shiftedLegendreHilbertBasis_repr_apply
    (f : Lp 𝕜 2 (volume.restrict (Ioc (0 : ℝ) 1))) (n : ℕ) :
    (shiftedLegendreHilbertBasis 𝕜).repr f n =
      Real.sqrt (2 * n + 1) •
        ∫ x in Ioc (0 : ℝ) 1,
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x • f x := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftedLegendreHilbertBasis 𝕜 n] with x hx
  rw [hx, RCLike.inner_apply', RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, smul_smul,
    RCLike.real_smul_eq_coe_mul]

end EpsilonEridani.Polynomial
