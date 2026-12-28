/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Eigenfunction
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import TauCeti.Analysis.Semigroups.Generator.Basic
import EpsilonEridani.Mathematics.Analysis.Semigroups.Dissipative.HilbertExtensions
import TauCeti.Analysis.Semigroups.CauchyProblem.Eigenbasis
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# The leading-order ERBL evolution semigroup

In the variable `τ`, the integral of `α_s / (2π)` over `log Q²`, with `Q²` the squared scale, the
leading-order evolution equation of the leading-twist distribution amplitude of a pseudoscalar
meson is `∂_τ φ = V φ`, with the operator `V = C_F [V₀]₊ ⊗` of
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Basic`, which does not depend on `τ`.
This file solves it: `V` generates a strongly continuous contraction semigroup `S τ = exp (τ V)`.

An amplitude is written `φ(u) = u (1 - u) g(u)`, and the semigroup acts on the reduced amplitude `g`
in `L²(u (1 - u) du)`, the space `Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure` in which the
polynomials `C_n^{(3/2)}(2u - 1)` are orthogonal. In terms of `φ` this is the space of amplitudes
with `∫₀¹ φ(u)² / (u (1 - u)) du < ∞`. It contains the asymptotic amplitude `6 u (1 - u)`, whose
reduced amplitude is constant, but not the flat amplitude, which does not vanish at the endpoints.
The support condition is part of the space, the measure being carried by the unit interval.

The semigroup is obtained from the Lumer–Phillips theorem: the operator with eigenvalue `-γ_n` on
the `n`-th Gegenbauer polynomial is densely defined and m-dissipative, the anomalous dimensions
`γ_n` being nonnegative. That this operator is the ERBL operator, and not only an operator with the
same spectrum, is the content of two theorems.

* If an amplitude `φ` and its image `V φ` both lie in the space, and the plus-prescription integrand
  of `φ` is integrable on the unit square, then the generator maps `φ` to `V φ`
  (`toLp_mem_graph_generator_erblSemigroup`).
* On the reduced amplitudes `g = p` with `p` a polynomial, the generator is the kernel integral
  `C_F ∫₀¹ V₀(v, u) (p(v) - p(u)) dv`, again a reduced amplitude, and the semigroup is the only
  strongly continuous one with this property (`toLp_eval_mem_graph_generator_erblSemigroup`,
  `eq_erblSemigroup_of_forall_toLp_eval_mem_graph_generator`).

The general theory then applies to the generator. It is closed, densely defined and dissipative
(`TauCeti.Semigroups.ContractionSemigroup.real_inner_generator_nonpos`), and the evolution equation
has a unique classical solution from every reduced amplitude in its domain, and a unique mild
solution from every reduced amplitude, namely the orbit of the semigroup
(`TauCeti.Semigroups.IsClassicalSolution.eq_realOperator`,
`TauCeti.Semigroups.IsMildSolution.eq_realOperator`).

## Main definitions

* `EpsilonEridani.Particles.Meson.erblSemigroup`: the leading-order ERBL evolution semigroup.

## Main statements

* `generator_erblSemigroup`: the generator is the diagonal operator with entries `-γ_n` in the
  Gegenbauer basis of `L²(u (1 - u) du)`.
* `generator_erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis`: the basis vectors are its
  eigenvectors.
* `mem_graph_generator_erblSemigroup_iff`: the generator multiplies the `n`-th Gegenbauer moment by
  `-γ_n`, on the largest domain on which this makes sense.
* `gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_erblSemigroup`,
  `erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis`: the evolution multiplies the `n`-th
  coordinate in the Gegenbauer basis, and the `n`-th basis vector, by `exp (-γ_n τ)`.
* `integral_gegenbauerThreeHalves_two_mul_sub_one_mul_erblSemigroup`: the `n`-th Gegenbauer
  moment evolves by the factor `exp (-γ_n τ)`.
* `integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp_div`: the Gegenbauer moments of the
  class of a reduced amplitude are those of the amplitude on the unit interval.
* `integral_erblSemigroup`: the integral `∫₀¹ φ(u) du` is conserved.
* `erblSemigroup_compMeasurePreserving_one_sub`: the evolution commutes with the reflection
  `u ↦ 1 - u`.
* `toLp_mem_graph_generator_erblSemigroup`: the generator is the ERBL operator.
* `toLp_eval_mem_graph_generator_erblSemigroup`,
  `eq_erblSemigroup_of_forall_toLp_eval_mem_graph_generator`: its action on polynomials, which
  determines the semigroup.

## References

* A. V. Efremov and A. V. Radyushkin, *Factorization and asymptotical behaviour of pion form
  factor in QCD*, Phys. Lett. B **94** (1980) 245.
* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Theorem II.3.15, for the Lumer–Phillips theorem.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open MeasureTheory Set Polynomial QFT.QCD QFT.Factorization.Convolution TauCeti.Semigroups
open scoped NNReal

/-- **The leading-order ERBL evolution semigroup.** For `C_F ≥ 0`, the contraction semigroup
`S τ = exp (τ V)` generated by the ERBL operator `V = C_F [V₀]₊ ⊗`, acting on the reduced amplitude
`g` in `L²(u (1 - u) du)` of an amplitude `φ(u) = u (1 - u) g(u)`. The variable `τ` is the integral
of `α_s / (2π)` over `log Q²`, with `Q²` the squared scale. -/
def erblSemigroup (c : ColorFactors) (hc : 0 ≤ c.cF) :
    ContractionSemigroup (Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure) :=
  ((gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ).isMDissipative_diagonalPMap_iff.2
    fun n => neg_nonpos.2 (erblAnomalousDimension_nonneg hc n)).yosidaLimitSemigroup
      (HilbertBasis.dense_diagonalPMap_domain _ _)

variable (c : ColorFactors) (hc : 0 ≤ c.cF)

/-- **The generator is diagonal**: it is the diagonal operator with entries `-γ_n` in the Gegenbauer
basis of `L²(u (1 - u) du)`, on its maximal domain. -/
@[simp]
theorem generator_erblSemigroup :
    (erblSemigroup c hc).toStronglyContinuousSemigroup.generator =
      (gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ).diagonalPMap
        fun n => -erblAnomalousDimension c n :=
  IsMDissipative.yosidaLimitSemigroup_generator _ _

/-- The `n`-th vector of the Gegenbauer basis lies in the domain of the generator and is an
eigenvector of it with eigenvalue `-γ_n`. -/
theorem generator_erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis (n : ℕ) :
    ∃ hn : gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n ∈
        (erblSemigroup c hc).toStronglyContinuousSemigroup.generator.domain,
      (erblSemigroup c hc).toStronglyContinuousSemigroup.generator ⟨_, hn⟩ =
        -erblAnomalousDimension c n • gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n := by
  rw [generator_erblSemigroup]
  exact ⟨_, HilbertBasis.diagonalPMap_apply_self _ _ n⟩

/-- **The generator is multiplication by the negated anomalous dimensions on Gegenbauer moments.** A
pair `(g, h)` lies in the graph of the generator of the ERBL evolution exactly when, for every `n`,
`∫₀¹ C_n^{(3/2)}(2u - 1) h(u) u (1 - u) du` is `-γ_n` times the same moment of `g`. In particular
the domain of the generator consists of all `g` for which these products are again the moments of
an element of `L²(u (1 - u) du)`. -/
theorem mem_graph_generator_erblSemigroup_iff
    {g h : Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure} :
    (g, h) ∈ (erblSemigroup c hc).toStronglyContinuousSemigroup.generator.graph ↔
      ∀ n, ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * h u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure =
        -erblAnomalousDimension c n *
          ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * g u
            ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [generator_erblSemigroup, HilbertBasis.mem_graph_diagonalPMap_iff]
  refine forall_congr' fun n => ?_
  rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_iff]
  simp only [Algebra.algebraMap_self_apply]

/-- **The coordinates in the Gegenbauer basis evolve independently**, the `n`-th by the factor
`exp (-γ_n τ)`. -/
theorem gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_erblSemigroup (n : ℕ) (τ : ℝ≥0)
    (g : Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure) :
    (gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ).repr (erblSemigroup c hc τ g) n =
      Real.exp (-erblAnomalousDimension c n * τ) *
        (gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ).repr g n :=
  StronglyContinuousSemigroup.repr_apply_of_generator_eq_smul
    (S := (erblSemigroup c hc).toStronglyContinuousSemigroup)
    (generator_erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis c hc) τ g n

/-- The evolution multiplies the `n`-th vector of the Gegenbauer basis by `exp (-γ_n τ)`. -/
theorem erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis (n : ℕ) (τ : ℝ≥0) :
    erblSemigroup c hc τ (gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n) =
      Real.exp (-erblAnomalousDimension c n * τ) •
        gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n := by
  obtain ⟨hn, h⟩ := generator_erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis c hc n
  exact StronglyContinuousSemigroup.apply_eq_exp_smul_of_generator_eq_smul _ ⟨_, hn⟩ h τ

/-- **The Gegenbauer moments evolve independently**, the `n`-th by the factor `exp (-γ_n τ)`. -/
@[simp]
theorem integral_gegenbauerThreeHalves_two_mul_sub_one_mul_erblSemigroup (n : ℕ) (τ : ℝ≥0)
    (g : Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure) :
    ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * erblSemigroup c hc τ g u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      Real.exp (-erblAnomalousDimension c n * τ) *
        ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * g u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  simpa only [Algebra.algebraMap_self_apply] using
    gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_iff.1
      (gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_erblSemigroup c hc n τ g)

/-- **Conservation of the normalisation**: the evolution preserves the integral
`∫₀¹ g(u) u (1 - u) du = ∫₀¹ φ(u) du` of the amplitude. -/
@[simp]
theorem integral_erblSemigroup (τ : ℝ≥0) (g : Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure) :
    ∫ u, erblSemigroup c hc τ g u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u, g u ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  simpa using integral_gegenbauerThreeHalves_two_mul_sub_one_mul_erblSemigroup c hc 0 τ g

/-! ### Reflection -/

/-- **The evolution commutes with the reflection `u ↦ 1 - u`**, which exchanges the fractions of the
quark and the antiquark. In particular it preserves reflection-invariant amplitudes. -/
theorem erblSemigroup_compMeasurePreserving_one_sub (τ : ℝ≥0)
    (g : Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure) :
    erblSemigroup c hc τ (Lp.compMeasurePreserving (fun u => 1 - u)
        measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure g) =
      Lp.compMeasurePreserving (fun u => 1 - u)
        measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure
          (erblSemigroup c hc τ g) := by
  -- Reflection multiplies the `n`-th Gegenbauer moment by `(-1)ⁿ`.
  have hR (n : ℕ) (f : Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure) :
      ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) *
          Lp.compMeasurePreserving (fun u => 1 - u)
            measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure f u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure =
        (-1) ^ n * ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * f u
          ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
    have h := integral_gegenbauerThreeHalves_two_mul_sub_one_smul_comp_one_sub n f
    simp only [smul_eq_mul] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f
      measurePreserving_one_sub_gegenbauerThreeHalvesUnitIntervalMeasure] with u hu
    rw [hu, Function.comp_apply]
  refine eq_of_forall_integral_gegenbauerThreeHalves_two_mul_sub_one_mul_eq fun n => ?_
  simp only [Algebra.algebraMap_self_apply]
  rw [integral_gegenbauerThreeHalves_two_mul_sub_one_mul_erblSemigroup, hR, hR,
    integral_gegenbauerThreeHalves_two_mul_sub_one_mul_erblSemigroup]
  ring

/-! ### The generator is the ERBL operator -/

/-- The `n`-th Gegenbauer moment of the class of a function `f`, with the Gegenbauer polynomial
written as the polynomial `C_n^{(3/2)}(2X - 1)` on which `erblPolynomial` acts. -/
private theorem integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp {f : ℝ → ℝ}
    (hf : MemLp f 2 gegenbauerThreeHalvesUnitIntervalMeasure) (n : ℕ) :
    ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * hf.toLp f u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u, ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)).eval u * f u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with u hu
  simp [hu]

/-- **The Gegenbauer moments of a reduced amplitude.** The weight `u (1 - u)` cancels the
denominator of the reduced amplitude `φ / (u (1 - u))`, so the `n`-th moment of its class in
`L²(u (1 - u) du)` is that of `φ` on the unit interval. -/
theorem integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp_div {φ : ℝ → ℝ}
    (hφ : MemLp (fun u => φ u / (u * (1 - u))) 2 gegenbauerThreeHalvesUnitIntervalMeasure)
    (n : ℕ) :
    ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * hφ.toLp _ u
        ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u in Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * φ u := by
  rw [← integral_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with u hu
  rw [hu, smul_eq_mul, div_eq_inv_mul, mul_left_comm]

/-- **The generator is the ERBL operator.** Let `φ` be an amplitude whose reduced amplitude
`φ(u) / (u (1 - u))` and that of its image `V φ` under the ERBL operator lie in
`L²(u (1 - u) du)`, and let the plus-prescription integrand of `φ` be integrable on the unit square,
as it is for `φ` Hölder continuous on `[0, 1]` (`integrable_erblKernel_mul_sub_erblKernel_mul`).
Then `φ` lies in the domain of the generator of the ERBL evolution, which maps it to `V φ`. -/
theorem toLp_mem_graph_generator_erblSemigroup {φ : ℝ → ℝ}
    (hφ : MemLp (fun u => φ u / (u * (1 - u))) 2 gegenbauerThreeHalvesUnitIntervalMeasure)
    (hV : MemLp (fun u => erbl c φ u / (u * (1 - u))) 2 gegenbauerThreeHalvesUnitIntervalMeasure)
    (hint : Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 - erblKernel p.2 p.1 * φ p.1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    (hφ.toLp _, hV.toLp _) ∈
      (erblSemigroup c hc).toStronglyContinuousSemigroup.generator.graph := by
  refine (mem_graph_generator_erblSemigroup_iff c hc).2 fun n => ?_
  have hφ' : IntegrableOn φ (Icc 0 1) :=
    integrable_inv_mul_one_sub_smul_gegenbauerThreeHalvesUnitIntervalMeasure_iff.1 <| by
      simpa only [div_eq_inv_mul, smul_eq_mul] using hφ.integrable one_le_two
  have h := setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel
    ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) hφ' hint
  rw [erblPolynomial_gegenbauerThreeHalves_comp] at h
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one] at h
  rw [integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp_div,
    integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp_div]
  simp_rw [erbl_def, mul_left_comm _ c.cF]
  rw [integral_const_mul, h, erblAnomalousDimension_eq, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  ring

/-- **The generator on polynomials.** The reduced amplitude `p`, a polynomial, lies in the domain of
the generator of the ERBL evolution, which maps it to `C_F erblPolynomial p`, the function
`C_F ∫₀¹ V₀(v, u) (p(v) - p(u)) dv` of `u` (`setIntegral_erblKernel_mul_sub_eq_eval`). -/
theorem toLp_eval_mem_graph_generator_erblSemigroup (p : ℝ[X]) :
    ((p.continuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure 2).toLp (p.eval ·),
      ((c.cF • erblPolynomial p).continuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure
        2).toLp ((c.cF • erblPolynomial p).eval ·)) ∈
      (erblSemigroup c hc).toStronglyContinuousSemigroup.generator.graph := by
  refine (mem_graph_generator_erblSemigroup_iff c hc).2 fun n => ?_
  rw [integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp,
    integral_gegenbauerThreeHalves_two_mul_sub_one_mul_toLp]
  simp only [eval_smul, smul_eq_mul, mul_left_comm _ c.cF]
  rw [integral_const_mul, integral_eval_mul_eval_erblPolynomial_comm,
    erblPolynomial_gegenbauerThreeHalves_comp, erblAnomalousDimension_eq, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [eval_mul, eval_C]
  ring

/-- The `n`-th vector of the Gegenbauer basis is the class of a polynomial, on which the ERBL
operator is multiplication by `-γ_n`. -/
private theorem exists_polynomial_toLp_eq_hilbertBasis (n : ℕ) :
    ∃ p : ℝ[X],
      (p.continuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure 2).toLp (p.eval ·) =
        gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n ∧
      c.cF • erblPolynomial p = (-erblAnomalousDimension c n) • p := by
  refine ⟨(Real.sqrt 8 / Real.sqrt (gegenbauerThreeHalvesNormSq n)) •
    (gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1), Lp.ext ?_, ?_⟩
  · refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [coeFn_gegenbauerThreeHalvesUnitIntervalHilbertBasis (𝕜 := ℝ) n] with u h
    rw [h, Algebra.algebraMap_self_apply, normalizedGegenbauerThreeHalves_def]
    simp only [eval_smul, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, smul_eq_mul]
    ring
  · rw [map_smul, erblPolynomial_gegenbauerThreeHalves_comp, erblAnomalousDimension_eq,
      ← smul_eq_C_mul]
    simp only [smul_smul]
    congr 1
    ring

/-- **The ERBL operator on polynomials determines the evolution.** A strongly continuous semigroup
on `L²(u (1 - u) du)` whose generator maps every polynomial `p` to `C_F erblPolynomial p` is the
ERBL evolution semigroup. -/
theorem eq_erblSemigroup_of_forall_toLp_eval_mem_graph_generator
    {S : StronglyContinuousSemigroup (Lp ℝ 2 gegenbauerThreeHalvesUnitIntervalMeasure)}
    (hS : ∀ p : ℝ[X],
      ((p.continuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure 2).toLp (p.eval ·),
        ((c.cF • erblPolynomial p).continuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure
          2).toLp ((c.cF • erblPolynomial p).eval ·)) ∈ S.generator.graph) :
    S = (erblSemigroup c hc).toStronglyContinuousSemigroup := by
  -- The Gegenbauer modes are polynomials, so they are eigenvectors of the generator of `S` too.
  have hb (n : ℕ) : ∃ hn : gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n ∈ S.generator.domain,
      S.generator ⟨_, hn⟩ =
        -erblAnomalousDimension c n • gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n := by
    obtain ⟨p, h₁, hVp⟩ := exists_polynomial_toLp_eq_hilbertBasis c n
    have h₂ : ((c.cF • erblPolynomial p).continuousOn.memLp_gegenbauerThreeHalvesUnitIntervalMeasure
        2).toLp ((c.cF • erblPolynomial p).eval ·) =
        -erblAnomalousDimension c n • gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ n := by
      rw [← h₁, ← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun u => ?_)
      simp only [hVp, eval_smul, Pi.smul_apply]
    have h := hS p
    rw [h₁, h₂] at h
    exact ⟨LinearPMap.mem_domain_of_mem_graph h, ((LinearPMap.image_iff _).2 h).symm⟩
  refine StronglyContinuousSemigroup.ext fun τ =>
    (gegenbauerThreeHalvesUnitIntervalHilbertBasis ℝ).ext_continuousLinearMap fun n => ?_
  obtain ⟨hn, h⟩ := hb n
  rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    erblSemigroup_gegenbauerThreeHalvesUnitIntervalHilbertBasis]
  exact S.apply_eq_exp_smul_of_generator_eq_smul ⟨_, hn⟩ h τ

end Meson
end Particles
end EpsilonEridani
