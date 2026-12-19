/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Mellin
public import EpsilonEridani.QFT.Scattering.DIS.Inference.Identifiability
public import TauCeti.MeasureTheory.Function.PolynomialMemLp
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# The truncated Mellin moment map on square-integrable densities

A Euclidean calculation of local twist-two matrix elements returns finitely many Mellin moments
`∫₀¹ xⁿ f(x) dx`, `n < N`, of a collinear density `f`. This file sets up the map from a density to
those `N` numbers as a bounded linear map on the density space
`DensityL2 = L²((0, 1])` of `DIS.Inference.Identifiability`, the experiment
`truncatedMoments N` whose measurement kernels are the monomials `xⁿ`, and identifies its range
and kernel exactly.

* **The map is onto.** Every vector of `N` real numbers is the list of the first `N` moments of
  some square-integrable density (`predict_truncatedMoments_surjective`). The monomials are
  linearly independent in `L²((0, 1])`, because a nonzero polynomial does not vanish almost
  everywhere on an interval (`linearIndependent_polynomialEvalLp_X_pow`), so the Gram matrix of
  the kernels, the Hilbert matrix, is invertible
  (`Identifiability.predict_experimentOfKernels_surjective_iff`). Without a positivity
  hypothesis the moments therefore satisfy no relation among themselves; for nonnegative
  densities the Hausdorff moment conditions do constrain them, and that is not addressed here.
* **The kernel has codimension exactly `N`** (`finrank_quotient_blindSubspace_truncatedMoments`):
  each moment removes one dimension of ambiguity and no fewer. The map is bounded
  (`Identifiability.coe_pi_eq_predict`), its kernel is closed
  (`Identifiability.isClosed_blindSubspace`) and not finite-dimensional
  (`not_finiteDimensional_blindSubspace_truncatedMoments`), and the set of densities with the same
  first `N` moments as `f` is the closed affine subspace through `f` that it directs
  (`Identifiability.mem_mk'_blindSubspace_iff`, `Identifiability.isClosed_mk'_blindSubspace`).

So the non-uniqueness of the truncated moment problem is a statement about the rank of a linear
map, not about statistics: the first `N` moments of a density leave an infinite-dimensional
closed affine subspace of densities consistent with them, however precisely they are known.
The explicit, supremum-norm form of the same failure is
`EpsilonEridani.QFT.Lattice.Moments.exists_not_ae_eq_mellinDis_eq_and_abs_sub_le`, and the
moments are the Mellin transform `mellinDis` at the integer points
(`ofReal_truncatedMoments_apply`).

The density space is `L²` and not `L¹`. A valence density behaving like `x^(-1/2)` near `x = 0` is
integrable but not square integrable, so `L²` is the smaller space; the non-uniqueness proved here
transfers to any larger space containing it, since the blind subspace only grows, and the
surjectivity holds a fortiori. Working in `L²` keeps the measurements inner products, which is
what makes the range computable through a Gram matrix.

## Main definitions

* `truncatedMoments N`: the experiment returning the moments `∫₀¹ xⁿ f(x) dx`, `n < N`, whose
  kernels are the monomials embedded in `L²((0, 1])` by `TauCeti.polynomialEvalLp`.

## Main statements

* `polynomialEvalLp_injective`: a polynomial is determined by its class in `L²((0, 1])`.
* `truncatedMoments_apply`: the `n`-th measurement is the moment `∫₀¹ xⁿ f(x) dx`.
* `predict_truncatedMoments_surjective`: every vector in `ℝᴺ` is a list of first `N` moments.
* `finrank_quotient_blindSubspace_truncatedMoments`: the densities with vanishing first `N`
  moments form a subspace of codimension exactly `N`.
* `not_finiteDimensional_blindSubspace_truncatedMoments`: that subspace is not
  finite-dimensional.

## References

* J. A. Shohat and J. D. Tamarkin, *The Problem of Moments*, American Mathematical Society (1943).
* W. Detmold, W. Melnitchouk and A. W. Thomas, *Parton distributions from lattice QCD*,
  Eur. Phys. J. direct 3 (2001) 13.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Lattice
namespace Moments

open Set MeasureTheory Polynomial EpsilonEridani.QFT.Factorization.Convolution
open EpsilonEridani.QFT.Scattering.DIS.Inference.Identifiability

/-- A polynomial is determined by its class in `L²((0, 1])`: a nonzero polynomial has finitely
many roots, so it does not vanish almost everywhere on the interval. -/
theorem polynomialEvalLp_injective
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) (volume.restrict (Ioc (0 : ℝ) 1))) :
    Function.Injective (TauCeti.polynomialEvalLp ℝ hmom) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  by_contra hne
  refine not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero zero_lt_one hne ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hcoe := TauCeti.coeFn_polynomialEvalLp ℝ hmom p
  rw [hp] at hcoe
  filter_upwards [hcoe, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))] with x hx h0
  rw [← Algebra.algebraMap_self_apply (p.eval x), ← hx, h0, Pi.zero_apply]

/-- The monomials `xⁿ` are linearly independent in `L²((0, 1])`. -/
theorem linearIndependent_polynomialEvalLp_X_pow
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) (volume.restrict (Ioc (0 : ℝ) 1))) :
    LinearIndependent ℝ fun n : ℕ => TauCeti.polynomialEvalLp ℝ hmom (X ^ n) := by
  have h := (basisMonomials ℝ).linearIndependent.map' (TauCeti.polynomialEvalLp ℝ hmom)
    (LinearMap.ker_eq_bot.mpr (polynomialEvalLp_injective hmom))
  simpa [Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow] using h

/-- **The truncated Mellin moment map.** The experiment returning the first `N` moments
`∫₀¹ xⁿ f(x) dx`, `n < N`, of a square-integrable density `f` on `(0, 1]`: its `n`-th measurement
kernel is the monomial `xⁿ`. -/
def truncatedMoments (N : ℕ) : Experiment DensityL2 N :=
  experimentOfKernels fun n =>
    TauCeti.polynomialEvalLp ℝ (fun k => (continuous_pow k).integrableOn_Ioc) (X ^ (n : ℕ))

/-- The `n`-th measurement of `truncatedMoments N` is the moment `∫₀¹ xⁿ f(x) dx`. -/
@[simp]
theorem truncatedMoments_apply (N : ℕ) (n : Fin N) (f : DensityL2) :
    truncatedMoments N n f = ∫ x in Ioc (0 : ℝ) 1, x ^ (n : ℕ) * f x := by
  rw [truncatedMoments, experimentOfKernels, kernelMeasurement_apply]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_polynomialEvalLp ℝ (fun k => (continuous_pow k).integrableOn_Ioc)
    (X ^ (n : ℕ))] with x hx
  rw [hx, eval_X_pow, Algebra.algebraMap_self_apply]

/-- The moments returned by `truncatedMoments N` are the Mellin transform `mellinDis` of the
density at the integer points `1, …, N`. -/
theorem ofReal_truncatedMoments_apply (N : ℕ) (n : Fin N) (f : DensityL2) :
    (truncatedMoments N n f : ℂ) = mellinDis f ((n : ℕ) + 1) := by
  rw [mellinDis_natCast_add_one_eq_ofReal, truncatedMoments_apply]

/-- **The truncated moment map is onto.** Every vector of `N` real numbers is the list of the
first `N` Mellin moments of some square-integrable density on `(0, 1]`. -/
theorem predict_truncatedMoments_surjective (N : ℕ) :
    Function.Surjective (predict (truncatedMoments N)) := by
  rw [truncatedMoments]
  exact predict_experimentOfKernels_surjective_iff.mpr <|
    (linearIndependent_polynomialEvalLp_X_pow _).comp _ Fin.val_injective

/-- **The kernel of the truncated moment map has codimension exactly `N`.** The densities whose
first `N` moments vanish form a subspace of `L²((0, 1])` of codimension `N`, so each moment cuts
the ambiguity by exactly one dimension. -/
theorem finrank_quotient_blindSubspace_truncatedMoments (N : ℕ) :
    Module.finrank ℝ (DensityL2 ⧸ blindSubspace (truncatedMoments N)) = N :=
  finrank_quotient_blindSubspace _ (predict_truncatedMoments_surjective N)

/-- **Exact non-uniqueness of the truncated moment problem.** The square-integrable densities on
`(0, 1]` whose first `N` moments vanish form a subspace that is not finite-dimensional, so the
densities sharing their first `N` moments with a given one form an affine subspace of infinite
dimension (`Identifiability.mem_mk'_blindSubspace_iff`), however large `N` is. -/
theorem not_finiteDimensional_blindSubspace_truncatedMoments (N : ℕ) :
    ¬ FiniteDimensional ℝ (blindSubspace (truncatedMoments N)) := by
  rw [truncatedMoments]
  exact not_finiteDimensional_blindSubspace_kernels _

end Moments
end Lattice
end QFT
end EpsilonEridani
