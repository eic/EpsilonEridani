/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Mellin
public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.Matrix
public import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.ColumnSums
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
/-!

# DGLAP Evolution in Moment Space

## i. Overview

Under a Mellin transform in the momentum fraction, the DGLAP integro-differential system
becomes, at each moment index `N`, a *linear* ordinary differential system in the log-scale
variable `τ = log Q2`:

`d F i / d τ = (αs (exp τ) / (2 * π)) * ∑ j, γ i j N * F j`,

where `γ i j N` are the anomalous dimensions. The moment index counts powers of `x` (section iii),
so for a system derived from splitting kernels they are the Mellin transforms of the kernels at
`N + 1`. This module formalizes that system, its well-posedness, and the conservation of
the sum rules that follows from vanishing column sums of `γ`.

Moment space is the recommended route to well-posedness: the system is linear with
continuous coefficients, so global existence and uniqueness are standard. Well-posedness
directly in `x`-space would need a function-space setting and the plus-distribution
structure of the physical kernels, which is a much larger project and is not attempted
here.

## ii. Key results

- `DglapMomentSystem` is the data of the moment-space system: anomalous dimensions as a
  function of the moment index, and a running coupling continuous in the log scale.
- `IsMomentSolution` is the linear ODE system, componentwise with `HasDerivAt` in
  `isMomentSolution_iff`; `momentRhs_eq_smul_mulVec` is the matrix form of its right-hand side.
- `momentFlow γ a τ₀ τ` is the exponential `exp ((∫_{τ₀}^{τ} a(s)/(2π) ds) • γ)` of the
  `integratedCouplingLogScale` of a log-scale coupling `a` times a matrix `γ`, and
  `momentEvolution S N τ₀ τ` is the evolution operator of a system `S`, the case `γ = S.gamma N` and
  `a = S.alphaSLogScale` (`momentEvolution_eq_momentFlow`);
  `momentEvolution_mul_adjacent` is its cocycle law, and `hasDerivAt_momentEvolution` is the matrix
  form of the system it solves.
- `momentSolution_exists_unique` is well-posedness: a unique global solution for each initial
  condition, and `IsMomentSolution.eq_momentEvolution_mulVec` identifies every solution with
  the evolution operator applied to its value at a reference scale.
- `IsMomentSolutionOn γ a T F` is the same system on a set `T` of log scales, with the derivative
  taken within `T`; `IsMomentSolution` is its case `T = Set.univ`. Solutions are closed under sums
  and multiples, and a right null vector of `γ` is a constant solution. On an interval on which the
  coupling is continuous, such as the scales above a Landau pole, existence, uniqueness and the
  closed form are `isMomentSolutionOn_momentFlow_mulVec`, `IsMomentSolutionOn.eqOn` and
  `IsMomentSolutionOn.eq_momentFlow_mulVec`, from which those at all log scales are derived.
- `IsMomentSolution.apply_eq_exp_mul_of_gamma_row_apply_eq_zero_of_ne` is the closed form for a
  channel whose evolution receives no contribution from any other channel (row `i` of `γ(N)` has
  no off-diagonal entries): it evolves by the scalar exponential of the integrated coupling
  times its own anomalous dimension. `momentEvolution_apply_of_gamma_row_apply_eq_zero_of_ne` is
  the same fact for the corresponding row of the evolution operator, and
  `momentEvolution_eq_diagonal_of_gamma_eq_diagonal` is the evolution operator of a diagonal
  anomalous-dimension matrix.
- `IsMomentSolutionOn.hasDerivWithinAt_dotProduct_of_vecMul_eq_smul`,
  `IsMomentSolution.hasDerivAt_dotProduct_of_vecMul_eq_smul`: the combination of a solution
  along a left eigenvector of `γ(N)` with eigenvalue `μ` evolves alone, at the rate `a(τ) μ / (2π)`
  in the log scale, which is the rate `μ` in the integrated coupling.
- `IsMomentSolutionOn.dotProduct_eq_of_vecMul_eq_zero`,
  `IsMomentSolution.dotProduct_eq_of_vecMul_eq_zero`: the combination along a left null vector of
  `γ(N)` is conserved.
- `sumRule_conserved` is the conservation law: if the anomalous-dimension matrix has
  vanishing column sums at `N`, then `∑ i, F i` is `τ`-independent.
- `momentum_sumRule_conserved` and `valence_sumRule_conserved` are its specializations to
  the two physical sum rules.
- `DglapMomentSystem.transpose` is the system with the transposed anomalous-dimension matrix,
  whose evolution operator is the transpose (`momentEvolution_transpose`). A left null vector of
  `γ(N)` is fixed by the evolution operator (`vecMul_momentEvolution_eq_self_of_vecMul_eq_zero`),
  and by `momentFlow` for any coupling (`vecMul_momentFlow_eq_self_of_vecMul_eq_zero`).
  In particular, vanishing column sums make every column of the evolution operator sum to one
  (`one_vecMul_momentEvolution`), and
  vanishing row sums make it fix the constant vector one (`momentEvolution_mulVec_one`), so a
  family of solutions summing to one at one scale sums to one at every scale
  (`sum_eq_one_of_isMomentSolution_of_sum_eq_zero`).
- `sum_eq_of_isMomentSolutionOn_of_mulVec_eq_zero` is the corresponding statement on an interval of
  log scales on which the coupling is continuous, for any right null vector.
- `momentVector_eq_mellinDis`: the integer moments of the densities are their Mellin transforms at
  the index `n + 1`.
- `isMomentSolution_momentVector` reduces an `x`-space solution to a moment-space one,
  under the assumption bundle `MomentReductionAssumptions`.

## iii. Conventions

The moment index of this module, the argument `N` of `DglapMomentSystem.gamma`, is the index of
`EpsilonEridani.Particles.Parton.PDF.mellinMoment`:

`mellinMoment f n i Q2 = ∫ x in Set.Icc 0 1, x ^ n * f i x Q2`,

i.e. the index `n` counts powers of `x` directly. The momentum sum rule is therefore the
`n = 1` moment and the valence (number) sum rules are the `n = 0` moments. The literature's
`N`-th moment is `∫ x ^ (N - 1) * f`, which puts the momentum sum rule at `N = 2` and the
valence sum rules at `N = 1`. The two indices are recorded as `momentumMomentIndex` and
`valenceMomentIndex` so that no statement in this development has to spell the number out.

The prefactor convention is inherited from `dglapRhsLogScale`: `αs / (2 * π)`, with `αs`
the standard strong coupling.

## iv. Table of contents

- A. The moment-space system
- B. Well-posedness
  - B.1. Uniqueness
  - B.2. Existence: the evolution operator
- C. Sum-rule conservation
  - C.1. The general conservation law
  - C.2. The physical sum rules
  - C.3. The transposed system
- D. Reduction of an `x`-space solution to moment space

-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

variable {Flavor : Type}

/-! ## A. The moment-space system -/

/-- The data of the DGLAP system in moment space, on a finite index set `ι` of flavor
channels.

`gamma N` is the anomalous-dimension matrix at the moment index `N`, which counts powers of `x`. For
a system derived from splitting kernels `P` it is the matrix of their Mellin transforms at `N + 1`,
`γ i j N = M[P i j] (N + 1)`, so the momentum moment `N = 1` uses them at `2`. `alphaSLogScale` is
the running coupling in the log scale `τ = log Q2`, `alphaSLogScale τ = αs (exp τ)`, required to be
continuous, which is what makes the coefficient matrix of the system continuous in `τ` and
hence the system well posed. A running coupling `αs` of `Q2` that is continuous at all positive
`Q2` gives such a coupling. The one-loop coupling with a Landau pole does not: for it use
`IsMomentSolutionOn` on an interval of log scales away from the pole. -/
structure DglapMomentSystem (ι : Type) where
  /-- The anomalous-dimension matrix as a function of the moment index. -/
  gamma : ℂ → Matrix ι ι ℂ
  /-- The running coupling as a function of the log scale `τ = log Q2`. -/
  alphaSLogScale : ℝ → ℝ
  /-- Continuity of the running coupling in the log scale. -/
  alphaSLogScale_continuous : Continuous alphaSLogScale

/-- The right-hand side of the moment-space DGLAP system in channel `i`:

`momentRhs S N τ F i = (S.alphaSLogScale τ / (2 * π)) * ∑ j, S.gamma N i j * F j`.

This is the `i`-th component of the matrix-vector product of the coefficient matrix
`(S.alphaSLogScale τ / (2 * π)) • S.gamma N` with `F`, written out as a sum so that no matrix
notation is needed downstream; `momentRhs_eq_smul_mulVec` is the matrix form. -/
def momentRhs {ι : Type} [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ) (τ : ℝ)
    (F : ι → ℂ) (i : ι) : ℂ :=
  ((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) * ∑ j, S.gamma N i j * F j

/-- The right-hand side of the moment-space DGLAP system in matrix form: the coupling
`S.alphaSLogScale τ / (2 * π)` times the matrix-vector product `S.gamma N *ᵥ F`. -/
theorem momentRhs_eq_smul_mulVec {ι : Type} [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ)
    (τ : ℝ) (F : ι → ℂ) :
    momentRhs S N τ F = ((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) • (S.gamma N *ᵥ F) :=
  (rfl)

/-- `F` solves on the set `T` of log scales the linear system with matrix `γ` and log-scale
coupling `a`: at every `τ ∈ T` it has within `T` the derivative `(a τ / (2 * π)) • (γ *ᵥ F τ)`.

The set is needed because a perturbative coupling need not exist at every scale, and because the
systems on either side of a flavour threshold each hold on their own side only. At an endpoint of an
interval the derivative is one-sided.

The definition is opaque outside this module; unfold it with `isMomentSolutionOn_iff`. -/
@[no_expose]
def IsMomentSolutionOn {ι : Type} [Fintype ι] (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (T : Set ℝ)
    (F : ℝ → ι → ℂ) : Prop :=
  ∀ τ ∈ T, HasDerivWithinAt F (((a τ / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ F τ)) T τ

/-- Characterisation of `IsMomentSolutionOn`, whose body is not exposed. -/
theorem isMomentSolutionOn_iff {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ}
    {F : ℝ → ι → ℂ} :
    IsMomentSolutionOn γ a T F ↔
      ∀ τ ∈ T, HasDerivWithinAt F (((a τ / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ F τ)) T τ :=
  Iff.rfl

/-- The derivative of one component of a solution on a set `T` of log scales. -/
theorem IsMomentSolutionOn.hasDerivWithinAt_apply {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ}
    {a : ℝ → ℝ} {T : Set ℝ} {F : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F) {τ : ℝ} (hτ : τ ∈ T)
    (i : ι) :
    HasDerivWithinAt (fun s => F s i) (((a τ / (2 * Real.pi) : ℝ) : ℂ) * (γ *ᵥ F τ) i) T τ := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    hasDerivWithinAt_pi.1 (isMomentSolutionOn_iff.mp hF τ hτ) i

/-- A solution on a set of log scales is a solution on every subset. -/
theorem IsMomentSolutionOn.mono {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ} {a : ℝ → ℝ}
    {T T' : Set ℝ} {F : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F) (h : T' ⊆ T) :
    IsMomentSolutionOn γ a T' F :=
  isMomentSolutionOn_iff.mpr fun τ hτ => (isMomentSolutionOn_iff.mp hF τ (h hτ)).mono h

/-- The sum of two solutions is a solution. -/
theorem IsMomentSolutionOn.add {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ}
    {F G : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F) (hG : IsMomentSolutionOn γ a T G) :
    IsMomentSolutionOn γ a T fun τ => F τ + G τ :=
  isMomentSolutionOn_iff.mpr fun τ hτ => by
    simpa only [Matrix.mulVec_add, smul_add] using
      (isMomentSolutionOn_iff.mp hF τ hτ).fun_add (isMomentSolutionOn_iff.mp hG τ hτ)

/-- A complex multiple of a solution is a solution. -/
theorem IsMomentSolutionOn.smul {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ}
    {F : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F) (c : ℂ) :
    IsMomentSolutionOn γ a T fun τ => c • F τ :=
  isMomentSolutionOn_iff.mpr fun τ hτ => by
    simpa only [Matrix.mulVec_smul, smul_comm c] using
      (isMomentSolutionOn_iff.mp hF τ hτ).fun_const_smul c

/-- A right null vector of the matrix is a constant solution, for any coupling. -/
theorem isMomentSolutionOn_const_of_mulVec_eq_zero {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ}
    {u : ι → ℂ} (hu : γ *ᵥ u = 0) (a : ℝ → ℝ) (T : Set ℝ) :
    IsMomentSolutionOn γ a T fun _ => u :=
  isMomentSolutionOn_iff.mpr fun τ _ => by
    simpa only [hu, smul_zero] using hasDerivWithinAt_const τ T u

/-- Zero is a solution. -/
theorem isMomentSolutionOn_zero {ι : Type} [Fintype ι] (γ : Matrix ι ι ℂ) (a : ℝ → ℝ)
    (T : Set ℝ) : IsMomentSolutionOn γ a T fun _ => 0 :=
  isMomentSolutionOn_const_of_mulVec_eq_zero (Matrix.mulVec_zero γ) a T

/-- A finite sum of solutions is a solution. -/
theorem IsMomentSolutionOn.sum {ι : Type} {H : Type*} [Fintype ι] {γ : Matrix ι ι ℂ} {a : ℝ → ℝ}
    {T : Set ℝ} {F : H → ℝ → ι → ℂ} {s : Finset H} (hF : ∀ h ∈ s, IsMomentSolutionOn γ a T (F h)) :
    IsMomentSolutionOn γ a T fun τ => ∑ h ∈ s, F h τ :=
  isMomentSolutionOn_iff.mpr fun τ hτ => by
    simpa only [Matrix.mulVec_sum, Finset.smul_sum] using
      HasDerivWithinAt.fun_sum fun h hh => isMomentSolutionOn_iff.mp (hF h hh) τ hτ

/-- `F` solves the moment-space DGLAP system at the moment index `N`: at all log scales it solves
the linear system with matrix `S.gamma N` and the coupling of `S`. If `S` is derived from splitting
kernels, `S.gamma N` is the matrix of their Mellin transforms at `N + 1`. The componentwise form, in
terms of `momentRhs`, is `isMomentSolution_iff`.

The definition is opaque outside this module; unfold it with `isMomentSolution_iff`, or with
`isMomentSolution_iff_isMomentSolutionOn` for the form on a set of log scales. -/
@[no_expose]
def IsMomentSolution {ι : Type} [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ)
    (F : ℝ → ι → ℂ) : Prop :=
  IsMomentSolutionOn (S.gamma N) S.alphaSLogScale Set.univ F

/-- `IsMomentSolution` unfolded to the system on the set of all log scales. -/
theorem isMomentSolution_iff_isMomentSolutionOn {ι : Type} [Fintype ι] {S : DglapMomentSystem ι}
    {N : ℂ} {F : ℝ → ι → ℂ} :
    IsMomentSolution S N F ↔ IsMomentSolutionOn (S.gamma N) S.alphaSLogScale Set.univ F :=
  Iff.rfl

/-- `F` solves the moment-space system exactly when every component is differentiable in
`τ = log Q2` with derivative the corresponding component of `momentRhs`. -/
theorem isMomentSolution_iff {ι : Type} [Fintype ι] {S : DglapMomentSystem ι} {N : ℂ}
    {F : ℝ → ι → ℂ} :
    IsMomentSolution S N F ↔ ∀ i τ, HasDerivAt (fun s => F s i) (momentRhs S N τ (F τ) i) τ := by
  simp only [isMomentSolution_iff_isMomentSolutionOn, isMomentSolutionOn_iff, Set.mem_univ,
    true_imp_iff, hasDerivWithinAt_univ, hasDerivAt_pi, momentRhs_eq_smul_mulVec]
  exact forall_comm

/-! ## B. Well-posedness

The system is linear in `F` with a coefficient matrix continuous in `τ`, so solutions that agree at
one scale agree at every scale of an interval on which the coupling is continuous
(`IsMomentSolutionOn.eqOn`); the case of all log scales is `momentSolution_unique`. Existence is
global and explicit: the solution is the evolution operator `momentEvolution` applied to the initial
condition (`momentSolution_exists`). The two together are `momentSolution_exists_unique`. This is
the achievable form of DGLAP well-posedness; see the module docstring on why `x`-space is not
attempted. -/

/-! ### B.1. Uniqueness -/

/-- **Uniqueness on an interval.** Two solutions of the linear system with matrix `γ` and coupling
`a` on an interval `T` of log scales, stated as an order-connected set on which `a` is continuous,
that agree at one scale of `T` agree on `T`. -/
theorem IsMomentSolutionOn.eqOn {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ}
    {F G : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F) (hG : IsMomentSolutionOn γ a T G)
    (hT : T.OrdConnected) (ha : ContinuousOn a T) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ T) (h : F τ₀ = G τ₀) :
    Set.EqOn F G T := by
  have hA (s : ℝ) (X : ι → ℂ) :
      ((a s / (2 * Real.pi)) • (Matrix.mulVecCLM γ).restrictScalars ℝ) X =
        ((a s / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ X) := by
    rw [smul_apply, ContinuousLinearMap.coe_restrictScalars', Matrix.mulVecCLM_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact hT.convex.eqOn_of_hasDerivWithinAt_clm_apply
    (A := fun s => (a s / (2 * Real.pi)) • (Matrix.mulVecCLM γ).restrictScalars ℝ)
    ((ha.div_const _).smul continuousOn_const)
    (fun s hs => by rw [hA]; exact isMomentSolutionOn_iff.mp hF s hs)
    (fun s hs => by rw [hA]; exact isMomentSolutionOn_iff.mp hG s hs) hτ₀ h

/-- Uniqueness for the moment-space system: two solutions agreeing at one point agree
everywhere. This is `IsMomentSolutionOn.eqOn` on the set of all log scales. -/
lemma momentSolution_unique {ι : Type} [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ)
    {F G : ℝ → ι → ℂ} (hF : IsMomentSolution S N F) (hG : IsMomentSolution S N G)
    (τ0 : ℝ) (h0 : F τ0 = G τ0) (τ : ℝ) :
    F τ = G τ :=
  (isMomentSolution_iff_isMomentSolutionOn.1 hF).eqOn
    (isMomentSolution_iff_isMomentSolutionOn.1 hG) Set.ordConnected_univ
    S.alphaSLogScale_continuous.continuousOn (Set.mem_univ τ0) h0 (Set.mem_univ τ)

/-! ### B.2. Existence: the evolution operator

The coefficient matrix of the system at log scale `τ` is `(a(τ) / (2π)) • γ(N)`, with
`a(τ) = αs(e^τ)`: a scalar multiple of the single matrix `γ(N)`. The coefficient matrices
at different scales therefore commute, and the system is solved by the exponential of the
*integrated* coupling times `γ(N)`, with no time ordering. The integrated coupling
`∫_{τ₀}^{τ} a(s) / (2π) ds` is the evolution variable in which the moment-space flow becomes a
one-parameter group generated by `γ(N)`; on log scales the evolution operators satisfy the
two-parameter cocycle law instead.

The matrix exponential is `NormedSpace.exp` on `Matrix ι ι ℂ` with its product topology. Its
derivative comes from `HasDerivWithinAt.matrix_exp_smul_const'` and the closed form of an unmixed
channel from the row lemma `Matrix.exp_apply_of_row_apply_eq_zero_of_ne`, both in
`EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential`; its action on a fixed
vector comes from `HasDerivWithinAt.mulVec_const` in
`EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.Matrix`. No norm on matrices appears in any
statement here. -/

section Existence

variable {ι : Type}

section Interval

variable [Fintype ι] [DecidableEq ι]

/-- The exponential flow of the linear system with matrix `γ` and log-scale coupling `a`, from log
scale `τ₀` to log scale `τ`: `momentFlow γ a τ₀ τ = exp ((∫ s in τ₀..τ, a s / (2π)) • γ)`. It solves
the system on an interval that contains the initial scale `τ₀` and on which `a` is continuous
(`isMomentSolutionOn_momentFlow_mulVec`). Where `a` is not integrable between the two scales, as
across a Landau pole, the integral is zero by convention, and the flow is the identity.

The definition is opaque outside this module; unfold it with `momentFlow_def`. -/
@[no_expose]
def momentFlow (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (τ₀ τ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((integratedCouplingLogScale a τ₀ τ : ℂ) • γ)

/-- The exponential flow unfolded to its defining matrix exponential. -/
theorem momentFlow_def (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    momentFlow γ a τ₀ τ = NormedSpace.exp ((integratedCouplingLogScale a τ₀ τ : ℂ) • γ) :=
  (rfl)

/-- The flow over an empty scale interval is the identity. -/
@[simp]
theorem momentFlow_self (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (τ : ℝ) : momentFlow γ a τ τ = 1 := by
  simp [momentFlow_def]

/-- The flow from `τ₀` to `τ` depends only on the coupling at the log scales between them. -/
theorem momentFlow_congr (γ : Matrix ι ι ℂ) {a b : ℝ → ℝ} {τ₀ τ : ℝ}
    (h : Set.EqOn a b (Set.uIcc τ₀ τ)) : momentFlow γ a τ₀ τ = momentFlow γ b τ₀ τ := by
  rw [momentFlow_def, momentFlow_def, integratedCouplingLogScale_congr h]

/-- **The cocycle law of the exponential flow.** For a coupling `a` integrable between `τ₀` and `τ₁`
and between `τ₁` and `τ₂`, as it is when continuous there, the flow from `τ₀` to `τ₁` followed by
the one from `τ₁` to `τ₂` is the one from `τ₀` to `τ₂`. -/
theorem momentFlow_mul_adjacent (γ : Matrix ι ι ℂ) {a : ℝ → ℝ} {τ₀ τ₁ τ₂ : ℝ}
    (h₀₁ : IntervalIntegrable a MeasureTheory.volume τ₀ τ₁)
    (h₁₂ : IntervalIntegrable a MeasureTheory.volume τ₁ τ₂) :
    momentFlow γ a τ₁ τ₂ * momentFlow γ a τ₀ τ₁ = momentFlow γ a τ₀ τ₂ := by
  simp only [momentFlow_def]
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl γ).smul_left _).smul_right _), ← add_smul,
    ← integratedCouplingLogScale_add_adjacent h₀₁ h₁₂,
    add_comm (integratedCouplingLogScale a τ₀ τ₁), Complex.ofReal_add]

/-- The flow from `τ` back to `τ₀` is the inverse of the flow from `τ₀` to `τ`. -/
theorem momentFlow_swap (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    momentFlow γ a τ τ₀ = (momentFlow γ a τ₀ τ)⁻¹ := by
  rw [momentFlow_def, momentFlow_def, integratedCouplingLogScale_swap, Complex.ofReal_neg, neg_smul,
    Matrix.exp_neg]

/-- The flow of the transposed matrix is the transpose of the flow. -/
theorem momentFlow_transpose (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (τ₀ τ : ℝ) :
    momentFlow γᵀ a τ₀ τ = (momentFlow γ a τ₀ τ)ᵀ := by
  rw [momentFlow_def, momentFlow_def, ← Matrix.transpose_smul, Matrix.exp_transpose]

/-- **Left null vectors are fixed by the exponential flow.** If `w ᵥ* γ = 0`, then `w` is fixed by
the flow of `γ` between any two log scales. Nothing is assumed of the coupling `a`. -/
theorem vecMul_momentFlow_eq_self_of_vecMul_eq_zero {γ : Matrix ι ι ℂ} {w : ι → ℂ}
    (hw : w ᵥ* γ = 0) (a : ℝ → ℝ) (τ₀ τ : ℝ) : w ᵥ* momentFlow γ a τ₀ τ = w := by
  have h : w ᵥ* ((integratedCouplingLogScale a τ₀ τ : ℂ) • γ) = (0 : ℂ) • w := by
    rw [Matrix.vecMul_smul, hw, smul_zero, zero_smul]
  rw [momentFlow_def, Matrix.vecMul_exp_of_vecMul_eq_smul h, NormedSpace.exp_zero, one_smul]

/-- **The derivative of the exponential flow.** Under the hypotheses on the coupling `a` of
`hasDerivWithinAt_integratedCouplingLogScale`, which allow `a` to jump between `τ₀` and `τ`, the
flow of `γ` from `τ₀` has within the interval `T` the derivative `a τ / (2π)` times `γ` times
itself. -/
theorem hasDerivWithinAt_momentFlow (γ : Matrix ι ι ℂ) {a : ℝ → ℝ} {T : Set ℝ} {τ₀ τ : ℝ}
    (hT : T.OrdConnected) (hτ : τ ∈ T) (hint : IntervalIntegrable a MeasureTheory.volume τ₀ τ)
    (hmeas : StronglyMeasurableAtFilter a (nhdsWithin τ T)) (ha : ContinuousWithinAt a T τ) :
    HasDerivWithinAt (momentFlow γ a τ₀)
      (((a τ / (2 * Real.pi) : ℝ) : ℂ) • (γ * momentFlow γ a τ₀ τ)) T τ := by
  rw [funext (momentFlow_def γ a τ₀)]
  exact (hasDerivWithinAt_integratedCouplingLogScale hT hτ hint hmeas ha
    ).ofReal_comp.matrix_exp_smul_const' γ

/-- The case of `hasDerivWithinAt_momentFlow` of a coupling continuous on an interval `T` of log
scales that contains `τ₀`. -/
theorem hasDerivWithinAt_momentFlow_of_continuousOn (γ : Matrix ι ι ℂ) {a : ℝ → ℝ} {T : Set ℝ}
    (hT : T.OrdConnected) (ha : ContinuousOn a T) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T) :
    HasDerivWithinAt (momentFlow γ a τ₀)
      (((a τ / (2 * Real.pi) : ℝ) : ℂ) • (γ * momentFlow γ a τ₀ τ)) T τ :=
  hasDerivWithinAt_momentFlow γ hT hτ (ha.mono (hT.uIcc_subset hτ₀ hτ)).intervalIntegrable
    (ha.stronglyMeasurableAtFilter_nhdsWithin hT.measurableSet τ) (ha τ hτ)

/-- **Existence on an interval.** On an interval `T` of log scales, stated as an order-connected
set, on which the coupling `a` is continuous, the flow of `γ` from `τ₀ ∈ T`, applied to a fixed
vector, solves the linear system. -/
theorem isMomentSolutionOn_momentFlow_mulVec (γ : Matrix ι ι ℂ) {a : ℝ → ℝ} {T : Set ℝ}
    (hT : T.OrdConnected) (ha : ContinuousOn a T) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ T) (F₀ : ι → ℂ) :
    IsMomentSolutionOn γ a T fun τ => momentFlow γ a τ₀ τ *ᵥ F₀ :=
  isMomentSolutionOn_iff.mpr fun τ hτ => by
    simpa only [Matrix.smul_mulVec, Matrix.mulVec_mulVec] using
      (hasDerivWithinAt_momentFlow_of_continuousOn γ hT ha hτ₀ hτ).mulVec_const F₀

/-- **The closed form on an interval.** Let `F` solve the linear system with matrix `γ` and coupling
`a` on an interval `T` of log scales, stated as an order-connected set, on which `a` is continuous.
Then `F` at `τ ∈ T` is the flow of `γ` from `τ₀ ∈ T` to `τ` applied to `F` at `τ₀`. For a coupling
continuous at all log scales this is `IsMomentSolution.eq_momentEvolution_mulVec`. -/
theorem IsMomentSolutionOn.eq_momentFlow_mulVec {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ}
    {F : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F) (hT : T.OrdConnected)
    (ha : ContinuousOn a T) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T) :
    F τ = momentFlow γ a τ₀ τ *ᵥ F τ₀ :=
  hF.eqOn (isMomentSolutionOn_momentFlow_mulVec γ hT ha hτ₀ (F τ₀)) hT ha hτ₀ (by simp) hτ

end Interval

/-- The moment-space evolution operator from log scale `τ₀` to log scale `τ` at the moment
index `N`: the matrix exponential of the integrated coupling times the anomalous-dimension
matrix,

`momentEvolution S N τ₀ τ = exp ((∫ s in τ₀..τ, S.alphaSLogScale s / (2π)) • γ(N))`,

the `momentFlow` of `S.gamma N` and the coupling of `S`.
This is the standard moment-space solution of DGLAP evolution (Furmanski and Petronzio,
Z. Phys. C 11 (1982) 293).

The definition is opaque outside this module; unfold it with `momentEvolution_def`. -/
@[no_expose]
def momentEvolution [Fintype ι] [DecidableEq ι] (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ) :
    Matrix ι ι ℂ :=
  momentFlow (S.gamma N) S.alphaSLogScale τ₀ τ

section momentEvolution

variable [Fintype ι] [DecidableEq ι]

/-- The evolution operator is the exponential flow of the matrix and the coupling of the system. -/
lemma momentEvolution_eq_momentFlow (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ = momentFlow (S.gamma N) S.alphaSLogScale τ₀ τ :=
  (rfl)

/-- The evolution operator written as a matrix exponential. -/
lemma momentEvolution_def (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ =
      NormedSpace.exp ((integratedCouplingLogScale S.alphaSLogScale τ₀ τ : ℂ) • S.gamma N) := by
  rw [momentEvolution_eq_momentFlow, momentFlow_def]

/-- Evolving over an empty scale interval is the identity. -/
@[simp]
lemma momentEvolution_self (S : DglapMomentSystem ι) (N : ℂ) (τ : ℝ) :
    momentEvolution S N τ τ = 1 := by
  rw [momentEvolution_eq_momentFlow, momentFlow_self]

/-- **The cocycle law.** Evolving from `τ₀` to `τ₁` and then from `τ₁` to `τ₂` is evolving from
`τ₀` to `τ₂`. -/
lemma momentEvolution_mul_adjacent (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ₁ τ₂ : ℝ) :
    momentEvolution S N τ₁ τ₂ * momentEvolution S N τ₀ τ₁ = momentEvolution S N τ₀ τ₂ := by
  simpa only [momentEvolution_eq_momentFlow] using
    momentFlow_mul_adjacent (S.gamma N) (S.alphaSLogScale_continuous.intervalIntegrable τ₀ τ₁)
      (S.alphaSLogScale_continuous.intervalIntegrable τ₁ τ₂)

/-- Evolving backwards from `τ` to `τ₀` inverts evolving from `τ₀` to `τ`. -/
lemma momentEvolution_swap (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ) :
    momentEvolution S N τ τ₀ = (momentEvolution S N τ₀ τ)⁻¹ := by
  rw [momentEvolution_eq_momentFlow, momentFlow_swap, momentEvolution_eq_momentFlow]

/-- The evolution operator solves the matrix form of the moment-space system: its derivative in
the log scale is `(a(τ) / (2π)) • (γ(N) * momentEvolution S N τ₀ τ)`. -/
lemma hasDerivAt_momentEvolution (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ) :
    HasDerivAt (fun s => momentEvolution S N τ₀ s)
      (((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) •
        (S.gamma N * momentEvolution S N τ₀ τ)) τ := by
  simpa only [momentEvolution_eq_momentFlow, hasDerivWithinAt_univ] using
    hasDerivWithinAt_momentFlow_of_continuousOn (S.gamma N) Set.ordConnected_univ
      S.alphaSLogScale_continuous.continuousOn (Set.mem_univ τ₀) (Set.mem_univ τ)

/-- The evolution operator applied to a fixed vector has the moment-space right-hand side
`(a(τ) / (2π)) • γ(N) *ᵥ ·` as its derivative in the log scale. -/
lemma hasDerivAt_momentEvolution_mulVec (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ)
    (F₀ : ι → ℂ) :
    HasDerivAt (fun s => momentEvolution S N τ₀ s *ᵥ F₀)
      (((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) •
        (S.gamma N *ᵥ (momentEvolution S N τ₀ τ *ᵥ F₀))) τ := by
  simpa only [Matrix.smul_mulVec, Matrix.mulVec_mulVec] using
    (hasDerivAt_momentEvolution S N τ₀ τ).mulVec_const F₀

/-- The evolution operator applied to an initial vector solves the moment-space system. -/
theorem isMomentSolution_momentEvolution_mulVec (S : DglapMomentSystem ι) (N : ℂ) (τ₀ : ℝ)
    (F₀ : ι → ℂ) :
    IsMomentSolution S N fun τ => momentEvolution S N τ₀ τ *ᵥ F₀ := by
  simpa only [isMomentSolution_iff_isMomentSolutionOn, momentEvolution_eq_momentFlow] using
    isMomentSolutionOn_momentFlow_mulVec (S.gamma N) Set.ordConnected_univ
      S.alphaSLogScale_continuous.continuousOn (Set.mem_univ τ₀) F₀

/-- Every solution of the moment-space system is the evolution operator applied to its value at
any reference scale: `F τ = momentEvolution S N τ₀ τ *ᵥ F τ₀`. -/
theorem IsMomentSolution.eq_momentEvolution_mulVec {S : DglapMomentSystem ι} {N : ℂ}
    {F : ℝ → ι → ℂ} (hF : IsMomentSolution S N F) (τ₀ τ : ℝ) :
    F τ = momentEvolution S N τ₀ τ *ᵥ F τ₀ := by
  rw [momentEvolution_eq_momentFlow]
  exact (isMomentSolution_iff_isMomentSolutionOn.1 hF).eq_momentFlow_mulVec Set.ordConnected_univ
    S.alphaSLogScale_continuous.continuousOn (Set.mem_univ τ₀) (Set.mem_univ τ)

/-- **The evolution operator of an unmixed channel.** If the off-diagonal entries of row `i` of
the anomalous-dimension matrix at `N` vanish, row `i` of the evolution operator is the scalar
exponential of the integrated coupling times `γ i i`, placed on the diagonal. -/
lemma momentEvolution_apply_of_gamma_row_apply_eq_zero_of_ne {S : DglapMomentSystem ι} {N : ℂ}
    {i : ι} (h : ∀ j, j ≠ i → S.gamma N i j = 0) (τ₀ τ : ℝ) (j : ι) :
    momentEvolution S N τ₀ τ i j =
      if i = j then Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * S.gamma N i i)
      else 0 := by
  have hrow (l : ι) (hl : l ≠ i) :
      ((integratedCouplingLogScale S.alphaSLogScale τ₀ τ : ℂ) • S.gamma N) i l = 0 := by
    rw [Matrix.smul_apply, h l hl, smul_zero]
  rw [momentEvolution_def, Matrix.exp_apply_of_row_apply_eq_zero_of_ne hrow, Matrix.smul_apply,
    smul_eq_mul, Complex.exp_eq_exp_ℂ]

omit [DecidableEq ι] in
/-- **The closed form for an unmixed channel.** If the evolution of channel `i` receives no
contribution from any other channel at `N`, that is if the off-diagonal entries of row `i` of the
anomalous-dimension matrix vanish (column `i` may be nonzero),
channel `i` of a solution evolves multiplicatively:
`F τ i = exp ((∫ s in τ₀..τ, S.alphaSLogScale s / (2π)) * γ i i) * F τ₀ i`.

Only row `i` enters, so this applies to a non-singlet channel inside a full flavor system whose
singlet sector mixes quarks and gluons. -/
theorem IsMomentSolution.apply_eq_exp_mul_of_gamma_row_apply_eq_zero_of_ne
    {S : DglapMomentSystem ι} {N : ℂ} {F : ℝ → ι → ℂ} (hF : IsMomentSolution S N F) {i : ι}
    (h : ∀ j, j ≠ i → S.gamma N i j = 0) (τ₀ τ : ℝ) :
    F τ i =
      Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * S.gamma N i i) * F τ₀ i := by
  classical
  rw [hF.eq_momentEvolution_mulVec τ₀ τ, Matrix.mulVec_apply_eq_sum]
  simp only [momentEvolution_apply_of_gamma_row_apply_eq_zero_of_ne h, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- For a diagonal anomalous-dimension matrix `γ(N) = diagonal d`, the evolution operator is
itself diagonal, with entries `exp ((∫ s in τ₀..τ, S.alphaSLogScale s / (2π)) * d i)`. -/
lemma momentEvolution_eq_diagonal_of_gamma_eq_diagonal {S : DglapMomentSystem ι} {N : ℂ}
    {d : ι → ℂ} (h : S.gamma N = Matrix.diagonal d) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ =
      Matrix.diagonal fun i =>
        Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * d i) := by
  ext i j
  rw [momentEvolution_apply_of_gamma_row_apply_eq_zero_of_ne
      (fun k hk => by rw [h, Matrix.diagonal_apply_ne _ (Ne.symm hk)]) τ₀ τ j,
    Matrix.diagonal_apply, h, Matrix.diagonal_apply_eq]

end momentEvolution

/-- Global existence for the moment-space system: for every moment index, initial log scale and
initial condition there is a solution, namely `τ ↦ momentEvolution S N τ0 τ *ᵥ F0`. -/
lemma momentSolution_exists [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ) (F0 : ι → ℂ) (τ0 : ℝ) :
    ∃ F : ℝ → ι → ℂ, F τ0 = F0 ∧ IsMomentSolution S N F := by
  classical
  exact ⟨fun τ => momentEvolution S N τ0 τ *ᵥ F0,
    by simp only [momentEvolution_self, Matrix.one_mulVec],
    isMomentSolution_momentEvolution_mulVec S N τ0 F0⟩

/-- **Well-posedness of DGLAP evolution in moment space.** For each moment index `N` and
each initial condition `F0` at `τ0`, the linear moment-space system has a unique global
solution. -/
theorem momentSolution_exists_unique [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ) (F0 : ι → ℂ)
    (τ0 : ℝ) :
    ∃! F : ℝ → ι → ℂ, F τ0 = F0 ∧ IsMomentSolution S N F := by
  obtain ⟨F, hF0, hF⟩ := momentSolution_exists S N F0 τ0
  refine ⟨F, ⟨hF0, hF⟩, ?_⟩
  intro G hG
  funext τ
  exact momentSolution_unique S N hG.2 hF τ0 (hG.1.trans hF0.symm) τ

end Existence

/-! ## C. Sum-rule conservation -/

/-! ### C.1. The general conservation law -/

/-- **Left eigenvectors evolve alone, within a set of log scales.** Let `F` solve the system with
matrix `γ` and coupling `a` on a set `T` of log scales. If `w` is a left eigenvector of `γ` with
eigenvalue `μ`, `w ᵥ* γ = μ • w`, then within `T` the combination `w ⬝ᵥ F` has derivative
`a τ / (2π)` times `μ` times `w ⬝ᵥ F` itself: no other combination of the channels enters its
evolution. -/
theorem IsMomentSolutionOn.hasDerivWithinAt_dotProduct_of_vecMul_eq_smul {ι : Type} [Fintype ι]
    {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ} {F : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F)
    {w : ι → ℂ} {μ : ℂ} (hw : w ᵥ* γ = μ • w) {τ : ℝ} (hτ : τ ∈ T) :
    HasDerivWithinAt (fun s => w ⬝ᵥ F s)
      (((a τ / (2 * Real.pi) : ℝ) : ℂ) * μ * (w ⬝ᵥ F τ)) T τ := by
  have hd := ((TauCeti.dotProductCLM w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
    (isMomentSolutionOn_iff.mp hF τ hτ)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    TauCeti.dotProductCLM_apply, dotProduct_smul, Matrix.dotProduct_mulVec, hw, smul_dotProduct,
    smul_eq_mul, mul_assoc] using hd

/-- **Left eigenvectors evolve alone.** If `w` is a left eigenvector of the anomalous-dimension
matrix at `N` with eigenvalue `μ`, `w ᵥ* S.gamma N = μ • w`, then the combination `w ⬝ᵥ F` of a
solution `F` has derivative in the log scale the coupling `α_s / (2π)` times `μ` times
`w ⬝ᵥ F` itself: no other combination of the channels enters its evolution. -/
theorem IsMomentSolution.hasDerivAt_dotProduct_of_vecMul_eq_smul {ι : Type} [Fintype ι]
    {S : DglapMomentSystem ι} {N : ℂ} {F : ℝ → ι → ℂ} (hF : IsMomentSolution S N F)
    {w : ι → ℂ} {μ : ℂ} (hw : w ᵥ* S.gamma N = μ • w) (τ : ℝ) :
    HasDerivAt (fun s => w ⬝ᵥ F s)
      (((S.alphaSLogScale τ / (2 * Real.pi) : ℝ) : ℂ) * μ * (w ⬝ᵥ F τ)) τ :=
  hasDerivWithinAt_univ.1 <| (isMomentSolution_iff_isMomentSolutionOn.1
    hF).hasDerivWithinAt_dotProduct_of_vecMul_eq_smul hw (Set.mem_univ τ)

/-- **Conserved linear functionals on an interval.** If `w` is a left null vector of the matrix `γ`,
`w ᵥ* γ = 0`, then `w ⬝ᵥ F` takes the same value at any two log scales of an interval `T`, stated as
an order-connected set, on which `F` solves the system. The coupling need not be continuous. -/
theorem IsMomentSolutionOn.dotProduct_eq_of_vecMul_eq_zero {ι : Type} [Fintype ι]
    {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ} {F : ℝ → ι → ℂ} (hF : IsMomentSolutionOn γ a T F)
    (hT : T.OrdConnected) {w : ι → ℂ} (hw : w ᵥ* γ = 0) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ T)
    (hτ₂ : τ₂ ∈ T) : w ⬝ᵥ F τ₁ = w ⬝ᵥ F τ₂ :=
  hT.isPreconnected.eq_of_hasDerivWithinAt_zero (fun τ hτ => by
    simpa only [mul_zero, zero_mul] using
      hF.hasDerivWithinAt_dotProduct_of_vecMul_eq_smul (hw.trans (zero_smul ℂ w).symm) hτ) hτ₁ hτ₂

/-- **Conserved linear functionals.** If `w` is a left null vector of the anomalous-dimension
matrix at `N`, `w ᵥ* γ(N) = 0`, then `w ⬝ᵥ F` is independent of the log scale for every solution
`F`. -/
theorem IsMomentSolution.dotProduct_eq_of_vecMul_eq_zero {ι : Type} [Fintype ι]
    {S : DglapMomentSystem ι} {N : ℂ} {F : ℝ → ι → ℂ} (hF : IsMomentSolution S N F)
    {w : ι → ℂ} (hw : w ᵥ* S.gamma N = 0) (τ₁ τ₂ : ℝ) : w ⬝ᵥ F τ₁ = w ⬝ᵥ F τ₂ := by
  exact (isMomentSolution_iff_isMomentSolutionOn.1 hF).dotProduct_eq_of_vecMul_eq_zero
    Set.ordConnected_univ hw (Set.mem_univ τ₁) (Set.mem_univ τ₂)

/-- **Sum-rule conservation in moment space.** If the anomalous-dimension matrix at the moment
index `N` has vanishing column sums, `∑ i, γ i j N = 0` for every `j`, then the total moment
`∑ i, F i` of any solution is independent of the log scale.

The hypothesis is exactly the constraint the splitting kernels satisfy in QCD: momentum
conservation in the splitting process is `∑ i, ∫ z * P i j z = 0`, which in moment space is
the vanishing of the column sums of `γ` at the momentum index. -/
theorem sumRule_conserved {ι : Type} [Fintype ι] (S : DglapMomentSystem ι) (N : ℂ)
    (hcol : ∀ j, ∑ i, S.gamma N i j = 0)
    (F : ℝ → ι → ℂ) (hF : IsMomentSolution S N F) (τ₁ τ₂ : ℝ) :
    ∑ i, F τ₁ i = ∑ i, F τ₂ i := by
  simpa [one_dotProduct] using
    hF.dotProduct_eq_of_vecMul_eq_zero (Matrix.one_vecMul_eq_zero_iff.2 hcol) τ₁ τ₂

/-! ### C.2. The physical sum rules -/

/-- The moment index carrying the momentum sum rule, in the convention of
`EpsilonEridani.Particles.Parton.PDF.mellinMoment` (`mellinMoment f n = ∫ x ^ n * f`), namely
`n = 1`. In the literature's convention, where the `N`-th moment is `∫ x ^ (N - 1) * f`, the
same sum rule sits at `N = 2`. -/
def momentumMomentIndex : ℂ := 1

/-- The value of `momentumMomentIndex`, for rewriting without unfolding the definition. -/
theorem momentumMomentIndex_eq_one : momentumMomentIndex = 1 :=
  (rfl)

/-- The moment index carrying the valence (number) sum rules, in the convention of
`EpsilonEridani.Particles.Parton.PDF.mellinMoment`, namely `n = 0`. In the literature's convention
the same sum rules sit at `N = 1`. -/
def valenceMomentIndex : ℂ := 0

/-- The value of `valenceMomentIndex`, for rewriting without unfolding the definition. -/
theorem valenceMomentIndex_eq_zero : valenceMomentIndex = 0 :=
  (rfl)

/-- **Momentum sum-rule conservation.** If the anomalous dimensions have vanishing column
sums at the momentum index, the total momentum fraction carried by the partons is
independent of the scale.

This is the moment-space counterpart of the `momentum` field of
`EpsilonEridani.Particles.Parton.PDF.SumRuleAssumptions`, which asserts
`∑ i, mellinMoment f 1 i Q2 = 1` at every `Q2`: the theorem here supplies the reason that
assertion can hold at every scale at once, namely that the DGLAP flow preserves the total
first moment. Connecting the two literally — turning `∑ i, F τ i` into
`∑ i, mellinMoment f 1 i (exp τ)` — needs the reduction of section D together with the
Mellin convolution theorem. For the generator form of the equation that reduction is
`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`. -/
theorem momentum_sumRule_conserved {ι : Type} [Fintype ι] (S : DglapMomentSystem ι)
    (hcol : ∀ j, ∑ i, S.gamma momentumMomentIndex i j = 0)
    (F : ℝ → ι → ℂ) (hF : IsMomentSolution S momentumMomentIndex F) (τ₁ τ₂ : ℝ) :
    ∑ i, F τ₁ i = ∑ i, F τ₂ i :=
  sumRule_conserved S momentumMomentIndex hcol F hF τ₁ τ₂

/-- **Valence sum-rule conservation.** If the anomalous dimensions have vanishing column
sums at the valence index, the total parton number is independent of the scale.

For the physical valence sum rules one applies this to the non-singlet combinations, whose
anomalous dimension at the valence index vanishes on its own. -/
theorem valence_sumRule_conserved {ι : Type} [Fintype ι] (S : DglapMomentSystem ι)
    (hcol : ∀ j, ∑ i, S.gamma valenceMomentIndex i j = 0)
    (F : ℝ → ι → ℂ) (hF : IsMomentSolution S valenceMomentIndex F) (τ₁ τ₂ : ℝ) :
    ∑ i, F τ₁ i = ∑ i, F τ₂ i :=
  sumRule_conserved S valenceMomentIndex hcol F hF τ₁ τ₂

/-! ### C.3. The transposed system

Evolution in the parent index instead of the daughter index is governed by the transposed
anomalous-dimension matrix. At leading order this is the timelike evolution of the fragmentation
functions into a fixed hadron, indexed by the fragmenting parton. Its sum rule fixes the constant
vector one, so it is a statement about the row sums of the matrix, the transpose of the
column-sum condition of `sumRule_conserved`. -/

section Transpose

variable {ι : Type}

/-- The moment-space system with the transposed anomalous-dimension matrix
`(S.gamma N)ᵀ` and the same running coupling. -/
@[no_expose]
def DglapMomentSystem.transpose (S : DglapMomentSystem ι) : DglapMomentSystem ι where
  gamma N := (S.gamma N)ᵀ
  alphaSLogScale := S.alphaSLogScale
  alphaSLogScale_continuous := S.alphaSLogScale_continuous

@[simp]
lemma DglapMomentSystem.transpose_gamma (S : DglapMomentSystem ι) (N : ℂ) :
    S.transpose.gamma N = (S.gamma N)ᵀ := (rfl)

@[simp]
lemma DglapMomentSystem.transpose_alphaSLogScale (S : DglapMomentSystem ι) :
    S.transpose.alphaSLogScale = S.alphaSLogScale := (rfl)

@[simp]
lemma DglapMomentSystem.transpose_transpose (S : DglapMomentSystem ι) :
    S.transpose.transpose = S := (rfl)

section Evolution

variable [Fintype ι] [DecidableEq ι]

/-- The evolution operator of the transposed system is the transpose of the evolution operator. -/
theorem momentEvolution_transpose (S : DglapMomentSystem ι) (N : ℂ) (τ₀ τ : ℝ) :
    momentEvolution S.transpose N τ₀ τ = (momentEvolution S N τ₀ τ)ᵀ := by
  rw [momentEvolution_eq_momentFlow, momentEvolution_eq_momentFlow,
    DglapMomentSystem.transpose_gamma, DglapMomentSystem.transpose_alphaSLogScale,
    momentFlow_transpose]

/-- **Left null vectors are fixed by the evolution operator.** If `w` is a left null vector of
the anomalous-dimension matrix at `N`, `w ᵥ* γ(N) = 0`, then `w ᵥ* momentEvolution S N τ₀ τ = w`:
the linear functional `F ↦ w ⬝ᵥ F` of the moments is conserved by the flow. -/
theorem vecMul_momentEvolution_eq_self_of_vecMul_eq_zero (S : DglapMomentSystem ι) (N : ℂ)
    {w : ι → ℂ} (hw : w ᵥ* S.gamma N = 0) (τ₀ τ : ℝ) :
    w ᵥ* momentEvolution S N τ₀ τ = w := by
  rw [momentEvolution_eq_momentFlow, vecMul_momentFlow_eq_self_of_vecMul_eq_zero hw]

/-- **Column sums of the evolution operator.** If the anomalous-dimension matrix has vanishing
column sums at `N`, every column of the evolution operator sums to one: the constant vector one is
a left null vector of `γ(N)` (`vecMul_momentEvolution_eq_self_of_vecMul_eq_zero`). -/
theorem one_vecMul_momentEvolution (S : DglapMomentSystem ι) (N : ℂ)
    (hcol : ∀ j, ∑ i, S.gamma N i j = 0) (τ₀ τ : ℝ) :
    1 ᵥ* momentEvolution S N τ₀ τ = 1 :=
  vecMul_momentEvolution_eq_self_of_vecMul_eq_zero S N (Matrix.one_vecMul_eq_zero_iff.2 hcol) τ₀ τ

/-- **Row sums of the evolution operator.** If the anomalous-dimension matrix has vanishing row
sums at `N`, every row of the evolution operator sums to one: it fixes the constant vector one.
This is `one_vecMul_momentEvolution` for the transposed system. -/
theorem momentEvolution_mulVec_one (S : DglapMomentSystem ι) (N : ℂ)
    (hrow : ∀ i, ∑ j, S.gamma N i j = 0) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ *ᵥ 1 = 1 := by
  rw [← S.transpose_transpose, momentEvolution_transpose, Matrix.mulVec_transpose]
  exact one_vecMul_momentEvolution S.transpose N (by simpa using hrow) τ₀ τ

end Evolution

/-- **A right null vector is conserved on an interval.** Let each member of a finite family `F h`
solve the linear system with matrix `γ` and coupling `a` on an interval `T` of log scales, stated as
an order-connected set, on which `a` is continuous. If `γ *ᵥ u = 0` and the family sum `∑ h, F h τ`
equals `u` at one log scale in `T`, then it equals `u` at every log scale in `T`. -/
theorem sum_eq_of_isMomentSolutionOn_of_mulVec_eq_zero [Fintype ι] {H : Type*} [Fintype H]
    {γ : Matrix ι ι ℂ} {a : ℝ → ℝ} {T : Set ℝ} {F : H → ℝ → ι → ℂ}
    (hF : ∀ h, IsMomentSolutionOn γ a T (F h)) (hT : T.OrdConnected) (ha : ContinuousOn a T)
    {u : ι → ℂ} (hu : γ *ᵥ u = 0) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∑ h, F h τ₀ = u) : ∑ h, F h τ = u := by
  -- The family sum and the constant `u` solve the same linear system, so they agree by uniqueness.
  exact (IsMomentSolutionOn.sum fun h _ => hF h).eqOn
    (isMomentSolutionOn_const_of_mulVec_eq_zero hu a T) hT ha hτ₀ h₀ hτ

/-- **Sum-rule conservation for row sums.** If the anomalous-dimension matrix has vanishing row
sums at `N` and each member of a finite family `F τ h` solves the moment-space system, then the
family sum `∑ h, F τ h` equals the constant vector one at every scale once it does at one scale.

For the fragmentation functions into the hadrons `h`, indexed by the fragmenting parton, this is
the scale independence of the momentum sum rule `∑ h, ∫ z D_h^i = 1` for every parton `i`. -/
theorem sum_eq_one_of_isMomentSolution_of_sum_eq_zero [Fintype ι] {H : Type*} [Fintype H]
    {S : DglapMomentSystem ι} {N : ℂ} (hrow : ∀ i, ∑ j, S.gamma N i j = 0)
    {F : ℝ → H → ι → ℂ} (hF : ∀ h, IsMomentSolution S N fun τ => F τ h) {τ₀ : ℝ}
    (h₀ : ∑ h, F τ₀ h = 1) (τ : ℝ) :
    ∑ h, F τ h = 1 := by
  refine sum_eq_of_isMomentSolutionOn_of_mulVec_eq_zero (F := fun h τ => F τ h)
    (fun h => isMomentSolution_iff_isMomentSolutionOn.1 (hF h)) Set.ordConnected_univ
    S.alphaSLogScale_continuous.continuousOn ?_ (Set.mem_univ τ₀) (Set.mem_univ τ) h₀
  exact funext fun i => by simpa [Matrix.mulVec, dotProduct] using hrow i

end Transpose

/-! ## D. Reduction of an `x`-space solution to moment space -/

/-- The Mellin-moment vector of a PDF family at index `n`, as a function of the log scale
`τ = log Q2`, valued in `ℂ` so that it can be fed to the moment-space system. -/
def momentVector (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (n : ℕ) (τ : ℝ)
    (i : Flavor) : ℂ :=
  ((EpsilonEridani.Particles.Parton.PDF.mellinMoment f n i (Real.exp τ) : ℝ) : ℂ)

/-- The entries of `momentVector`: the `n`-th Mellin moments at the squared scale `e^τ`. -/
@[simp]
theorem momentVector_apply (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (n : ℕ) (τ : ℝ)
    (i : Flavor) :
    momentVector f n τ i =
      ((EpsilonEridani.Particles.Parton.PDF.mellinMoment f n i (Real.exp τ) : ℝ) : ℂ) :=
  (rfl)

/-- The moment vector at the index `n` is the vector of Mellin transforms at `N = n + 1`. -/
theorem momentVector_eq_mellinDis (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (n : ℕ) :
    momentVector f n =
      fun τ i => Convolution.mellinDis (fun x => f i x (Real.exp τ)) ((n : ℂ) + 1) := by
  funext τ i
  rw [momentVector_apply, Convolution.mellinDis_eq_mellinMoment]

/-- Assumptions reducing an `x`-space DGLAP solution to the moment-space linear system at
index `n`, with real anomalous dimensions `γ`.

Neither field is an opaque proposition: `derivMoment` is the interchange of the
`τ`-derivative with the moment integral (differentiation under the integral sign), and
`mellinFactorization` is the Mellin convolution theorem for the collinear kernel. For the
generator form of the equation, `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector`
reaches the conclusion of `isMomentSolution_momentVector` without this structure: it derives the
counterpart of `derivMoment` from integrability and domination hypotheses, but still takes the
counterpart of `mellinFactorization`, the Mellin intertwining of the generator, as its hypothesis
`hC`. For a flavour-blind matrix of kernels in normal form, and so for the leading-order spacelike
kernels, that hypothesis is discharged by `mellinDis_dglapGenerator_flavorBlindMatrix`, and for
the leading-order timelike kernels by `mellinDis_dglapGenerator_loTimelikeKernelMatrix`. -/
structure MomentReductionAssumptions [Fintype Flavor]
    (P : SplittingKernel Flavor) (αs : RunningCoupling)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (S : DglapMomentSystem Flavor) (n : ℕ) (γ : Flavor → Flavor → ℝ) : Prop where
  /-- The system's log-scale coupling is the one driving the `x`-space equation, read in the log
  scale `τ = log Q2`. -/
  coupling : S.alphaSLogScale = fun τ => αs (Real.exp τ)
  /-- The system's anomalous dimensions at the real index `n` are the real matrix `γ`. -/
  gamma_ofReal : ∀ i j, S.gamma (n : ℂ) i j = ((γ i j : ℝ) : ℂ)
  /-- Differentiation under the moment integral: the `τ`-derivative of the `n`-th moment of
  `f` is the `n`-th moment of the DGLAP right-hand side. -/
  derivMoment : ∀ i τ,
    HasDerivAt (fun s => EpsilonEridani.Particles.Parton.PDF.mellinMoment f n i (Real.exp s))
      (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * dglapRhsLogScale P αs f i x τ) τ
  /-- Mellin convolution theorem: the `n`-th moment of the convolution right-hand side is
  the anomalous-dimension matrix acting on the moments. -/
  mellinFactorization : ∀ i τ,
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * dglapRhsLogScale P αs f i x τ)
      = αs (Real.exp τ) / (2 * Real.pi)
        * ∑ j, γ i j * EpsilonEridani.Particles.Parton.PDF.mellinMoment f n j (Real.exp τ)

/-- Under `MomentReductionAssumptions`, the Mellin moments of an `x`-space DGLAP solution
solve the moment-space linear system, so the well-posedness and conservation results of this
module apply to them. -/
lemma isMomentSolution_momentVector [Fintype Flavor]
    (P : SplittingKernel Flavor) (αs : RunningCoupling)
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor)
    (S : DglapMomentSystem Flavor) (n : ℕ) (γ : Flavor → Flavor → ℝ)
    (h : MomentReductionAssumptions P αs f S n γ) :
    IsMomentSolution S (n : ℂ) (momentVector f n) := by
  refine isMomentSolution_iff.2 fun i τ => ?_
  have hreal : HasDerivAt
      (fun s => EpsilonEridani.Particles.Parton.PDF.mellinMoment f n i (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi)
        * ∑ j, γ i j * EpsilonEridani.Particles.Parton.PDF.mellinMoment f n j (Real.exp τ)) τ := by
    have hd := h.derivMoment i τ
    rwa [h.mellinFactorization i τ] at hd
  have hrhs : momentRhs S (n : ℂ) τ (momentVector f n τ) i
      = ((αs (Real.exp τ) / (2 * Real.pi)
          * ∑ j, γ i j
            * EpsilonEridani.Particles.Parton.PDF.mellinMoment f n j (Real.exp τ) : ℝ) : ℂ) := by
    simp only [momentRhs, momentVector, h.coupling, h.gamma_ofReal]
    push_cast
    ring
  rw [hrhs]
  exact hreal.ofReal_comp

end Evolution
end Factorization
end QFT
end EpsilonEridani
