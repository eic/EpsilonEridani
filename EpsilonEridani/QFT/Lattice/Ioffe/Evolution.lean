/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Semigroup.NonSinglet
public import EpsilonEridani.QFT.Lattice.Ioffe.Convolution
import EpsilonEridani.Mathematics.Analysis.Semigroups.Generator.OrbitDerivativeExtensions

/-!
# Collinear evolution in Ioffe time

A density that evolves with the plus distribution of a kernel `K`, `∂_τ f = [K]₊ ⊗ f`, has an
Ioffe-time distribution `Q` that evolves by the convolution in Ioffe time,

  `∂_τ Q ν = ∫₀¹ K w (Q (w ν) - Q ν) dw`.

This is proved for the semigroup `plusSemigroup` of a non-negative kernel on `DensitySpace 1`, for
densities in the domain of its generator, and specialised to the leading-order non-singlet
evolution, where `K w = C_F (1 + w²) / (1 - w)`.

## Main results

* `lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_plusSemigroup`: the generator acts in
  Ioffe time as convolution with `[K]₊`.
* `hasDerivWithinAt_lightConeIoffeTimeDistributionL_plusSemigroup`: the evolution equation in Ioffe
  time.
* `lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_nonSingletSemigroup`,
  `hasDerivWithinAt_lightConeIoffeTimeDistributionL_nonSingletSemigroup`: the same for the
  leading-order non-singlet evolution.

## References

* V. Braun, P. Górnicki and L. Mankiewicz, *Ioffe-time distributions instead of parton momentum
  distributions in description of deep inelastic scattering*, Phys. Rev. D 51 (1995) 6036.
* A. V. Radyushkin, *One-loop evolution of parton pseudo-distribution functions on the lattice*,
  Phys. Rev. D 98 (2018) 014019, arXiv:1801.02427.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups

namespace EpsilonEridani.QFT.Lattice.Ioffe

open Factorization.Convolution Factorization.Evolution QCD

variable {f h : DensitySpace 1}

section PlusSemigroup

variable {K : ℝ → ℝ} (hK0 : ∀ᵐ w ∂volume.restrict (Ioc 0 1), 0 ≤ K w)
  (hK : IntegrableOn (fun w => K w * (1 - w)) (Ioc 0 1))

/-- The generator of the evolution semigroup of `[K]₊` acts in Ioffe time as convolution with
`[K]₊`, on its whole domain. Pairs `(f, h)` in its graph, that is `h = [K]₊ ⊗ f`, are supplied by
`toDensitySpace_mem_graph_generator_plusSemigroup`. -/
theorem lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_plusSemigroup
    (hfh : (f, h) ∈ (plusSemigroup hK0 hK le_rfl).generator.graph) (ν : ℝ) :
    lightConeIoffeTimeDistributionL ν h =
      ioffePlusConvolve K (fun ν => lightConeIoffeTimeDistributionL ν f) ν := by
  refine lightConeIoffeTimeDistributionL_eq_ioffePlusConvolve_of_mellinDisL_eq hK (fun n => ?_) ν
  rw [mellinDisL_eq_of_mem_graph_generator_plusSemigroup hK0 hK le_rfl hfh (by simp)]
  simp only [add_sub_cancel_right, Complex.cpow_natCast]

/-- **The evolution equation in Ioffe time.** Along the evolution of a density in the domain of the
generator of the evolution semigroup of `[K]₊`, `∂_τ Q = [K]₊ ⊗ Q`. -/
theorem hasDerivWithinAt_lightConeIoffeTimeDistributionL_plusSemigroup
    (hfh : (f, h) ∈ (plusSemigroup hK0 hK le_rfl).generator.graph) (ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt
      (fun τ => lightConeIoffeTimeDistributionL ν ((plusSemigroup hK0 hK le_rfl).realOperator τ f))
      (ioffePlusConvolve K
        (fun ν => lightConeIoffeTimeDistributionL ν
          ((plusSemigroup hK0 hK le_rfl).realOperator τ f)) ν)
      (Ici 0) τ := by
  rw [← lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_plusSemigroup hK0 hK
    (StronglyContinuousSemigroup.realOperator_mem_graph_generator _ hfh τ)]
  exact (lightConeIoffeTimeDistributionL ν).hasFDerivAt.comp_hasDerivWithinAt τ
    (StronglyContinuousSemigroup.hasDerivWithinAt_realOperator_of_mem_graph_generator _ hfh hτ)

end PlusSemigroup

/-! ### The leading-order non-singlet evolution -/

variable (c : ColorFactors) (hc : 0 ≤ c.cF)

/-- The generator of the leading-order non-singlet evolution acts in Ioffe time as convolution with
`[C_F (1 + w²) / (1 - w)]₊`, on its whole domain. Pairs `(f, h)` in its graph, that is
`h = P_qq ⊗ f`, are supplied by `toDensitySpace_mem_graph_generator_nonSingletSemigroup` and, for
densities `x ^ (-α) g x` with `g` Lipschitz and `α < 1`, by
`toDensitySpace_mem_graph_generator_nonSingletSemigroup_of_rpow_neg_mul_lipschitzOnWith`. -/
theorem lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_nonSingletSemigroup
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) (ν : ℝ) :
    lightConeIoffeTimeDistributionL ν h =
      ioffePlusConvolve (fun w => c.cF * ((1 + w ^ 2) / (1 - w)))
        (fun ν => lightConeIoffeTimeDistributionL ν f) ν := by
  rw [nonSingletSemigroup_def] at hfh
  exact lightConeIoffeTimeDistributionL_eq_of_mem_graph_generator_plusSemigroup _ _ hfh ν

/-- **The non-singlet evolution equation in Ioffe time.** Along the leading-order non-singlet
evolution of a density in the domain of the generator, `∂_τ Q = [C_F (1 + w²) / (1 - w)]₊ ⊗ Q`. -/
theorem hasDerivWithinAt_lightConeIoffeTimeDistributionL_nonSingletSemigroup
    (hfh : (f, h) ∈ (nonSingletSemigroup c hc le_rfl).generator.graph) (ν : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    HasDerivWithinAt
      (fun τ => lightConeIoffeTimeDistributionL ν
        ((nonSingletSemigroup c hc le_rfl).realOperator τ f))
      (ioffePlusConvolve (fun w => c.cF * ((1 + w ^ 2) / (1 - w)))
        (fun ν => lightConeIoffeTimeDistributionL ν
          ((nonSingletSemigroup c hc le_rfl).realOperator τ f)) ν)
      (Ici 0) τ := by
  rw [nonSingletSemigroup_def] at hfh ⊢
  exact hasDerivWithinAt_lightConeIoffeTimeDistributionL_plusSemigroup _ _ hfh ν hτ

end EpsilonEridani.QFT.Lattice.Ioffe
