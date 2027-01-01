/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.ColumnSums

/-!
# Moment-space evolution across a flavour threshold

Below and above a flavour threshold the moments of the parton densities obey different linear
systems, with different numbers of components, and a matching matrix `M` relates their values at the
matching scale `τm`. Given the anomalous-dimension matrix `γ` and log-scale coupling `a` below the
threshold, and `γ'` and `a'` above it, the evolution from `τ₀` below to `τ` above is

`thresholdMomentEvolution γ a γ' a' M τ₀ τm τ = momentFlow γ' a' τm τ * M * momentFlow γ a τ₀ τm`,

where `momentFlow γ a τ₀ τm` is the exponential of `γ` times the integrated coupling `∫ a / 2π` from
`τ₀` to `τm`. The matrix `M` is arbitrary here. The leading-order one at a heavy-quark threshold,
`loMatchingMatrix`, is in
`EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.HeavyQuarkMatching`.

A one-loop coupling diverges at its Landau pole, and each system describes the evolution on its own
side of the threshold only. The operator is therefore built from matrices and couplings, and each
law assumes of a coupling only what it uses: integrability between the scales involved for the
cocycle laws, and continuity on an interval of log scales on its own side for existence and
uniqueness. Solutions are taken on an interval `T` below and an interval `T'` above the threshold,
both containing `τm`. For two systems `DglapMomentSystem`, whose couplings are continuous at all log
scales, the operator is a product of evolution operators
(`thresholdMomentEvolution_eq_momentEvolution_mul_mul`).

The operator is defined for every pair of couplings, but it describes evolution only where they are
integrable. The integral of a coupling over a range on which it is not integrable, for instance
across a Landau pole, is zero by convention in Mathlib, and the corresponding exponential is then
the identity matrix: that leg silently does not evolve. The uniqueness theorem and
`thresholdMomentEvolution_one` also guard both legs by their hypotheses. Each cocycle law guards the
leg on its own side, `momentFlow_mul_thresholdMomentEvolution` by a hypothesis on `a'` and
`thresholdMomentEvolution_mul_momentFlow` by one on `a`. The existence theorem
`exists_isMomentSolutionOn_thresholdMomentEvolution_mulVec` guards both legs, while
`isMomentSolutionOn_thresholdMomentEvolution_mulVec`, on the solution above the threshold alone,
assumes continuity of `a'` only. The conservation law
`vecMul_thresholdMomentEvolution_eq_of_vecMul_eq_zero_of_vecMul_eq` assumes nothing of either
coupling, since an identity factor also fixes `w`.

The index of a `DglapMomentSystem` counts powers of `x`, as that of `momentVector` does, so the
momentum moment is the one at `n = 1` (`momentumMomentIndex`). The Mellin transforms of the
splitting kernels are indexed by `N = n + 1` and are evaluated at `N = 2` for it.

A solution above the threshold that takes at `τm` the matched value of a solution below it is this
flow applied to the initial moments (`IsMomentSolutionOn.eq_thresholdMomentEvolution_mulVec`). Let
`w` be a left null vector of `γ` and `w'` one of `γ'`, so that each is a conserved functional of its
own system. If they match through `M`, `w' ᵥ* M = w`, then `w'` on the solution above takes the same
value as `w` on the solution below (`IsMomentSolutionOn.dotProduct_eq_dotProduct_of_eq_mulVec`).
Matching of the weights alone does not suffice.

Only a single threshold is treated: the flow across several thresholds at different scales (charm,
then bottom) is not defined here.

## Main definitions

* `thresholdMomentEvolution γ a γ' a' M τ₀ τm τ`: the moment-space evolution across a threshold at
  `τm` with matching matrix `M`.

## Main statements

* `momentFlow_mul_thresholdMomentEvolution`, `thresholdMomentEvolution_mul_momentFlow`: the cocycle
  laws above and below the threshold.
* `exists_isMomentSolutionOn_thresholdMomentEvolution_mulVec`,
  `IsMomentSolutionOn.eq_thresholdMomentEvolution_mulVec`: on an interval below the threshold there
  is a solution with given initial moments, and the evolution across the threshold is its unique
  matched continuation to an interval above it.
* `vecMul_thresholdMomentEvolution_eq_of_vecMul_eq_zero_of_vecMul_eq`,
  `IsMomentSolutionOn.dotProduct_eq_dotProduct_of_eq_mulVec`: functionals conserved on either side
  that match through `M` are conserved across the threshold.
* `IsMomentSolutionOn.sum_eq_sum_of_eq_mulVec`: the sum rule across the threshold, when `γ` and `γ'`
  have vanishing column sums and the columns of `M` sum to one.

The results on solutions are stated on sets of log scales. For two systems `DglapMomentSystem` they
apply at all log scales with `T = T' = Set.univ`, through `isMomentSolution_iff_isMomentSolutionOn`.

## References

* J. C. Collins and W.-K. Tung, *Calculating heavy quark distributions*, Nucl. Phys. B **278**
  (1986) 934.
* M. Buza, Y. Matiounine, J. Smith and W. L. van Neerven, *Charm electroproduction viewed in the
  variable-flavour number scheme*, Eur. Phys. J. C **1** (1998) 301.
-/

public section

noncomputable section

open Matrix MeasureTheory

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

section Operator

variable [DecidableEq ι] [DecidableEq ι'] (γ : Matrix ι ι ℂ) (a : ℝ → ℝ) (γ' : Matrix ι' ι' ℂ)
  (a' : ℝ → ℝ) (M : Matrix ι' ι ℂ)

/-- The moment-space evolution across a threshold at the log-scale `τm`, with matching matrix `M`:
evolution from `τ₀` to `τm` with the anomalous-dimension matrix `γ` and log-scale coupling `a` of
the system below the threshold, matching by `M`, and evolution from `τm` to `τ` with the matrix `γ'`
and coupling `a'` of the system above it. Each evolution is a `momentFlow`. Where a coupling is not
integrable between the two scales of its factor, as across a Landau pole, its integral is zero by
convention and the factor is the identity matrix, not an evolution. -/
def thresholdMomentEvolution (τ₀ τm τ : ℝ) : Matrix ι' ι ℂ :=
  momentFlow γ' a' τm τ * M * momentFlow γ a τ₀ τm

/-- The evolution across the threshold unfolded to its defining product. -/
theorem thresholdMomentEvolution_def (τ₀ τm τ : ℝ) :
    thresholdMomentEvolution γ a γ' a' M τ₀ τm τ =
      momentFlow γ' a' τm τ * M * momentFlow γ a τ₀ τm :=
  (rfl)

/-- For two systems with couplings continuous at all log scales, the evolution across the threshold
at the index `N` of a `DglapMomentSystem`, which is `1` for the momentum moment, is the product
`momentEvolution S' N τm τ * M * momentEvolution S N τ₀ τm`: the evolution operator below it acts
first, then the matching matrix, then the evolution operator above it. -/
theorem thresholdMomentEvolution_eq_momentEvolution_mul_mul (S : DglapMomentSystem ι)
    (S' : DglapMomentSystem ι') (N : ℂ) (τ₀ τm τ : ℝ) :
    thresholdMomentEvolution (S.gamma N) S.alphaSLogScale (S'.gamma N) S'.alphaSLogScale M τ₀ τm τ =
      momentEvolution S' N τm τ * M * momentEvolution S N τ₀ τm := by
  simp only [thresholdMomentEvolution_def, momentEvolution_eq_momentFlow]

/-- At the matching scale the evolution across the threshold is the matched evolution below it. -/
@[simp]
theorem thresholdMomentEvolution_self_right (τ₀ τm : ℝ) :
    thresholdMomentEvolution γ a γ' a' M τ₀ τm τm = M * momentFlow γ a τ₀ τm := by
  simp [thresholdMomentEvolution_def]

/-- Starting at the matching scale, the evolution across the threshold is matching followed by the
evolution above it. -/
@[simp]
theorem thresholdMomentEvolution_self_left (τm τ : ℝ) :
    thresholdMomentEvolution γ a γ' a' M τm τm τ = momentFlow γ' a' τm τ * M := by
  simp [thresholdMomentEvolution_def]

variable {a a'}

/-- With the same system on both sides and the identity as matching matrix, the evolution across
the threshold is the ordinary evolution. The coupling has to be integrable between the scales, as it
is when it is continuous there. -/
theorem thresholdMomentEvolution_one {τ₀ τm τ : ℝ} (h₀ : IntervalIntegrable a volume τ₀ τm)
    (h : IntervalIntegrable a volume τm τ) :
    thresholdMomentEvolution γ a γ a 1 τ₀ τm τ = momentFlow γ a τ₀ τ := by
  rw [thresholdMomentEvolution_def, Matrix.mul_one, momentFlow_mul_adjacent γ h₀ h]

variable (a) in
/-- The cocycle law above the threshold: evolving across the threshold to `τ₁` and then with the
system above it from `τ₁` to `τ₂` is evolving across the threshold to `τ₂`. The coupling above the
threshold has to be integrable between the scales, as it is when it is continuous there. -/
theorem momentFlow_mul_thresholdMomentEvolution (τ₀ : ℝ) {τm τ₁ τ₂ : ℝ}
    (h₁ : IntervalIntegrable a' volume τm τ₁) (h₂ : IntervalIntegrable a' volume τ₁ τ₂) :
    momentFlow γ' a' τ₁ τ₂ * thresholdMomentEvolution γ a γ' a' M τ₀ τm τ₁ =
      thresholdMomentEvolution γ a γ' a' M τ₀ τm τ₂ := by
  rw [thresholdMomentEvolution_def, thresholdMomentEvolution_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, momentFlow_mul_adjacent γ' h₁ h₂]

variable (a') in
/-- The cocycle law below the threshold: evolving with the system below it from `τ₀` to `τ₁` and
then across the threshold from `τ₁` is evolving across the threshold from `τ₀`. The coupling below
the threshold has to be integrable between the scales, as it is when it is continuous there. -/
theorem thresholdMomentEvolution_mul_momentFlow {τ₀ τ₁ τm : ℝ}
    (h₀ : IntervalIntegrable a volume τ₀ τ₁) (h₁ : IntervalIntegrable a volume τ₁ τm) (τ : ℝ) :
    thresholdMomentEvolution γ a γ' a' M τ₁ τm τ * momentFlow γ a τ₀ τ₁ =
      thresholdMomentEvolution γ a γ' a' M τ₀ τm τ := by
  rw [thresholdMomentEvolution_def, thresholdMomentEvolution_def, Matrix.mul_assoc,
    momentFlow_mul_adjacent γ h₀ h₁]

variable (a) in
/-- **The solution above a threshold.** On an interval `T'` of log scales, stated as an
order-connected set containing the matching scale `τm`, on which the coupling `a'` is continuous,
the evolution across the threshold applied to a vector `F₀` solves the system above the threshold.
The factor below it only supplies the value at `τm`, and nothing is assumed of `a`, so this does not
say that `F₀` evolves from `τ₀` to `τm`. That is part of
`exists_isMomentSolutionOn_thresholdMomentEvolution_mulVec`. -/
theorem isMomentSolutionOn_thresholdMomentEvolution_mulVec {T' : Set ℝ} (hT' : T'.OrdConnected)
    (ha' : ContinuousOn a' T') {τm : ℝ} (hτm' : τm ∈ T') (τ₀ : ℝ) (F₀ : ι → ℂ) :
    IsMomentSolutionOn γ' a' T' fun τ => thresholdMomentEvolution γ a γ' a' M τ₀ τm τ *ᵥ F₀ := by
  simpa only [thresholdMomentEvolution_def, ← Matrix.mulVec_mulVec] using
    isMomentSolutionOn_momentFlow_mulVec γ' hT' ha' hτm' (M *ᵥ (momentFlow γ a τ₀ τm *ᵥ F₀))

/-- **Existence of the evolution across a threshold.** Let `T` and `T'` be intervals of log scales,
stated as order-connected sets, both containing the matching scale `τm`, with `a` continuous on `T`
and `a'` on `T'`. For initial moments `F₀` at `τ₀ ∈ T` the system below the threshold has a solution
`F` on `T` with `F τ₀ = F₀`, the evolution across the threshold applied to `F₀` is a solution on
`T'` of the system above it, and this takes at `τm` the matched value `M *ᵥ F τm` of every such `F`.
Uniqueness is `IsMomentSolutionOn.eqOn` and `IsMomentSolutionOn.eq_thresholdMomentEvolution_mulVec`.
-/
theorem exists_isMomentSolutionOn_thresholdMomentEvolution_mulVec {T T' : Set ℝ}
    (hT : T.OrdConnected) (hT' : T'.OrdConnected) (ha : ContinuousOn a T)
    (ha' : ContinuousOn a' T') {τ₀ τm : ℝ} (hτ₀ : τ₀ ∈ T) (hτm : τm ∈ T) (hτm' : τm ∈ T')
    (F₀ : ι → ℂ) :
    (∃ F : ℝ → ι → ℂ, F τ₀ = F₀ ∧ IsMomentSolutionOn γ a T F) ∧
      IsMomentSolutionOn γ' a' T' (fun τ => thresholdMomentEvolution γ a γ' a' M τ₀ τm τ *ᵥ F₀) ∧
      ∀ F : ℝ → ι → ℂ, F τ₀ = F₀ → IsMomentSolutionOn γ a T F →
        thresholdMomentEvolution γ a γ' a' M τ₀ τm τm *ᵥ F₀ = M *ᵥ F τm :=
  ⟨⟨_, by simp, isMomentSolutionOn_momentFlow_mulVec γ hT ha hτ₀ F₀⟩,
    isMomentSolutionOn_thresholdMomentEvolution_mulVec γ a γ' M hT' ha' hτm' τ₀ F₀,
    fun F h₀ hF => by
      rw [thresholdMomentEvolution_self_right, ← Matrix.mulVec_mulVec,
        hF.eq_momentFlow_mulVec hT ha hτ₀ hτm, h₀]⟩

variable {γ γ' M}

/-- **Uniqueness of the evolution across a threshold, on intervals.** Let `F` solve the system with
matrix `γ` and coupling `a` on an interval `T` of log scales, and `G` the system with `γ'` and `a'`
on an interval `T'`, both stated as order-connected sets containing the matching scale `τm`, with
`a` continuous on `T` and `a'` on `T'`. If `G τm = M *ᵥ F τm`, then for `τ₀ ∈ T` and `τ ∈ T'` the
value of `G` at `τ` is the evolution across the threshold applied to `F τ₀`. With `T` ending and
`T'` starting at `τm`, neither system is used on the other side of the threshold, and neither
coupling need be continuous outside its interval. -/
theorem IsMomentSolutionOn.eq_thresholdMomentEvolution_mulVec {T T' : Set ℝ} {F : ℝ → ι → ℂ}
    {G : ℝ → ι' → ℂ} (hF : IsMomentSolutionOn γ a T F) (hG : IsMomentSolutionOn γ' a' T' G)
    (hT : T.OrdConnected) (hT' : T'.OrdConnected) (ha : ContinuousOn a T)
    (ha' : ContinuousOn a' T') {τm : ℝ} (hτm : τm ∈ T) (hτm' : τm ∈ T') (hm : G τm = M *ᵥ F τm)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T') :
    G τ = thresholdMomentEvolution γ a γ' a' M τ₀ τm τ *ᵥ F τ₀ := by
  rw [hG.eq_momentFlow_mulVec hT' ha' hτm' hτ, hm, hF.eq_momentFlow_mulVec hT ha hτ₀ hτm,
    thresholdMomentEvolution_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Conserved functionals continue across a threshold.** If `w` and `w'` are left null vectors of
the matrices `γ` and `γ'` of the systems below and above the threshold, and `w' ᵥ* M = w`, then `w'`
composed with the evolution across the threshold is `w`. -/
theorem vecMul_thresholdMomentEvolution_eq_of_vecMul_eq_zero_of_vecMul_eq {w : ι → ℂ} {w' : ι' → ℂ}
    (hw : w ᵥ* γ = 0) (hw' : w' ᵥ* γ' = 0) (hww' : w' ᵥ* M = w) (a a' : ℝ → ℝ) (τ₀ τm τ : ℝ) :
    w' ᵥ* thresholdMomentEvolution γ a γ' a' M τ₀ τm τ = w := by
  rw [thresholdMomentEvolution_def, ← vecMul_vecMul, ← vecMul_vecMul,
    vecMul_momentFlow_eq_self_of_vecMul_eq_zero hw', hww',
    vecMul_momentFlow_eq_self_of_vecMul_eq_zero hw]

end Operator

/-! ### Conserved functionals and the sum rule -/

section Conservation

variable {M : Matrix ι' ι ℂ} {F : ℝ → ι → ℂ} {G : ℝ → ι' → ℂ} {τm : ℝ}
  {γ : Matrix ι ι ℂ} {γ' : Matrix ι' ι' ℂ} {a a' : ℝ → ℝ} {T T' : Set ℝ}

/-- **Conserved functionals across a threshold on intervals.** Let `F` solve the system with matrix
`γ` on an interval `T` of log scales and `G` the system with `γ'` on an interval `T'`, both
containing the matching scale `τm`, with `G τm = M *ᵥ F τm`. If `w` and `w'` are left null vectors
of `γ` and `γ'` with `w' ᵥ* M = w`, the value of `w'` on `G` at any scale in `T'` equals the value
of `w` on `F` at any scale in `T`. -/
theorem IsMomentSolutionOn.dotProduct_eq_dotProduct_of_eq_mulVec
    (hF : IsMomentSolutionOn γ a T F) (hG : IsMomentSolutionOn γ' a' T' G) (hT : T.OrdConnected)
    (hT' : T'.OrdConnected) (hτm : τm ∈ T) (hτm' : τm ∈ T') (hm : G τm = M *ᵥ F τm)
    {w : ι → ℂ} {w' : ι' → ℂ} (hw : w ᵥ* γ = 0) (hw' : w' ᵥ* γ' = 0) (hww' : w' ᵥ* M = w)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T') :
    w' ⬝ᵥ G τ = w ⬝ᵥ F τ₀ := by
  rw [hG.dotProduct_eq_of_vecMul_eq_zero hT' hw' hτ hτm', hm, dotProduct_mulVec, hww',
    hF.dotProduct_eq_of_vecMul_eq_zero hT hw hτm hτ₀]

/-- **The sum rule across a threshold on intervals.** Let `F` solve the system with matrix `γ` on an
interval `T` of log scales and `G` the system with `γ'` on an interval `T'`, both containing the
matching scale `τm`, with `G τm = M *ᵥ F τm`. If `γ` and `γ'` both have vanishing column sums and
every column of the matching matrix `M` sums to one, the total moment of `G` at any scale in `T'`
equals that of `F` at any scale in `T`. -/
theorem IsMomentSolutionOn.sum_eq_sum_of_eq_mulVec
    (hF : IsMomentSolutionOn γ a T F) (hG : IsMomentSolutionOn γ' a' T' G) (hT : T.OrdConnected)
    (hT' : T'.OrdConnected) (hτm : τm ∈ T) (hτm' : τm ∈ T') (hm : G τm = M *ᵥ F τm)
    (hcol : ∀ j, ∑ i, γ i j = 0) (hcol' : ∀ j, ∑ i, γ' i j = 0) (hM : 1 ᵥ* M = 1) {τ₀ τ : ℝ}
    (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T') :
    ∑ s, G τ s = ∑ t, F τ₀ t := by
  simpa only [one_dotProduct] using
    hF.dotProduct_eq_dotProduct_of_eq_mulVec hG hT hT' hτm hτm' hm
      (one_vecMul_eq_zero_iff.2 hcol) (one_vecMul_eq_zero_iff.2 hcol') hM hτ₀ hτ

end Conservation

end Evolution
end Factorization
end QFT
end EpsilonEridani
