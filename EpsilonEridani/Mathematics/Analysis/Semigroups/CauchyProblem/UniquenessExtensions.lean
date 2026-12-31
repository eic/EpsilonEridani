/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import EpsilonEridani.Mathematics.Analysis.Semigroups.Generator.OrbitDerivativeExtensions

/-!
# Bounded maps that intertwine two semigroups

A bounded linear map `L : X → Y` that carries the graph of the generator of a strongly continuous
semigroup `S` on `X` into the graph of the generator of a semigroup `T` on `Y` intertwines the
semigroups, `L (S t x) = T t (L x)`: it sends the classical solutions of the evolution equation on
`X` to classical solutions on `Y`, where they are unique, and the initial values of classical
solutions are dense. The map need not be injective or surjective. For an invertible operator that
commutes with one generator this is TauCeti's `map_comm_of_generator_comm`.

If the generator on `Y` is a bounded operator `B`, then `T t = exp (t B)`. An integral transform
which turns an unbounded generator into multiplication by a matrix therefore turns its semigroup
into multiplication by the exponential of that matrix.

## Main results

In the namespace `TauCeti.Semigroups.StronglyContinuousSemigroup`:

* `map_apply_of_forall_mem_graph_generator`: a bounded map between the graphs of two generators
  intertwines the semigroups.
* `mem_graph_generator_ofBounded_iff`: the generator of `t ↦ exp (t B)` has the graph of `B`.
* `map_apply_eq_exp_smul_apply`: if `L (A x) = B (L x)` for the generator `A` and a bounded
  operator `B`, then `L (S t x) = exp (t B) (L x)`.
* `map_apply_eq_exp_smul_mulVec`: the same for `B` the multiplication by a real or complex matrix.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Section II.6, for classical solutions and their
  uniqueness.
-/

public section

open NormedSpace
open scoped Matrix NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : StronglyContinuousSemigroup X)

/-- A bounded linear map that carries the graph of the generator of `S` into the graph of the
generator of `T` intertwines the two semigroups. -/
theorem map_apply_of_forall_mem_graph_generator (T : StronglyContinuousSemigroup Y) (L : X →L[ℝ] Y)
    (h : ∀ x y, (x, y) ∈ S.generator.graph → (L x, L y) ∈ T.generator.graph) (t : ℝ≥0) (x : X) :
    L (S t x) = T t (L x) := by
  suffices hLT : L.comp (S t) = (T t).comp L from congr($hLT x)
  refine ContinuousLinearMap.ext_on (R₁ := ℝ) (s := (S.domain : Set X))
    (by rw [Submodule.span_eq]; exact S.dense_domain) fun z hz => ?_
  have hzy := LinearPMap.mem_graph S.generator ⟨z, S.generator_domain.ge hz⟩
  set y := S.generator ⟨z, S.generator_domain.ge hz⟩
  -- the image of the orbit of `z` is a classical solution for the generator of `T`
  have hu : IsClassicalSolution T.generator (L z) fun s => L (S.realOperator s z) := by
    refine isClassicalSolution_iff.2 ⟨by rw [S.realOperator_zero_apply],
      fun s => L (S.realOperator s y),
      L.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici y), fun s hs => ?_⟩
    have hg := h _ _ (S.realOperator_mem_graph_generator hzy s)
    exact ⟨LinearPMap.mem_domain_of_mem_graph hg, L.hasFDerivAt.comp_hasDerivWithinAt s
      (S.hasDerivWithinAt_realOperator_of_mem_graph_generator hzy hs),
      (LinearPMap.image_iff _).2 hg⟩
  simpa using hu.eq_realOperator t.coe_nonneg

/-- The graph of the generator `B` of the semigroup `t ↦ exp (t B)` of a bounded operator `B` is the
graph of `B`. -/
@[simp]
theorem mem_graph_generator_ofBounded_iff {B : Y →L[ℝ] Y} {x y : Y} :
    (x, y) ∈ (ofBounded B).generator.graph ↔ y = B x := by
  rw [ofBounded_generator, LinearPMap.mem_graph_iff]
  refine ⟨?_, fun h => ⟨⟨x, Submodule.mem_top⟩, rfl, h.symm⟩⟩
  rintro ⟨z, hz, hy⟩
  obtain rfl : (z : Y) = x := hz
  exact hy.symm

/-- **A bounded map that intertwines the generator with a bounded operator.** If `L y = B (L x)`
whenever `y = A x` for the generator `A` of `S`, then `L (S t x) = exp (t B) (L x)`. -/
theorem map_apply_eq_exp_smul_apply (L : X →L[ℝ] Y) {B : Y →L[ℝ] Y}
    (h : ∀ x y, (x, y) ∈ S.generator.graph → L y = B (L x)) (t : ℝ≥0) (x : X) :
    L (S t x) = exp ((t : ℝ) • B) (L x) := by
  rw [← ofBounded_apply_apply]
  refine S.map_apply_of_forall_mem_graph_generator _ L (fun x y hxy => ?_) t x
  exact mem_graph_generator_ofBounded_iff.2 (h x y hxy)

/-- **A bounded map that intertwines the generator with a matrix.** If `L y = M *ᵥ L x` whenever
`y = A x` for the generator `A` of `S`, then `L (S t x) = exp (t M) *ᵥ L x`. -/
theorem map_apply_eq_exp_smul_mulVec {n 𝕂 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕂]
    (L : X →L[ℝ] (n → 𝕂)) {M : Matrix n n 𝕂}
    (h : ∀ x y, (x, y) ∈ S.generator.graph → L y = M *ᵥ L x) (t : ℝ≥0) (x : X) :
    L (S t x) = exp (((t : ℝ) : 𝕂) • M) *ᵥ L x := by
  have hB := S.map_apply_eq_exp_smul_apply L
    (B := M.mulVecLin.toContinuousLinearMap.restrictScalars ℝ) (fun x y hxy => by
      simpa using h x y hxy) t x
  have hs : (t : ℝ) • M.mulVecLin.toContinuousLinearMap.restrictScalars ℝ =
      (((t : ℝ) : 𝕂) • M).mulVecLin.toContinuousLinearMap.restrictScalars ℝ := by
    ext v i
    simp [RCLike.real_smul_eq_coe_mul]
  rw [hB, hs, ← ContinuousLinearMap.restrictScalars_exp,
    Matrix.exp_mulVecLin_toContinuousLinearMap]
  simp

end TauCeti.Semigroups.StronglyContinuousSemigroup
