/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.Thickness
public import Mathlib.Analysis.Convolution
import EpsilonEridani.Mathematics.Analysis.RadialConvolution
import TauCeti.Analysis.Convolution.Basic

/-!
# The nuclear overlap function

Two nuclei `A` and `B` whose centres are separated by `bSep` in the transverse plane overlap,
along the common beam direction, in the *nuclear overlap function*
`T_AB(bSep) = ∫ T_A(s) T_B(s - bSep) d²s`,
where `T_A` and `T_B` are the thickness functions of the two density profiles
(`Nucleus.DensityProfile.thickness`). It is the number of nucleon–nucleon pairs per unit area
that meet in a collision at separation `bSep`, the geometric input of the Glauber description of
nucleus–nucleus collisions: the mean number of inelastic nucleon–nucleon collisions is
`σ_NN T_AB(bSep)`, and the probability that none occurs, the hadronic survival factor of an
ultra-peripheral collision, is built from it.

The overlap function is the convolution of `T_A` with the reflection `s ↦ T_B(-s)` of `T_B`,
and is defined as such through Mathlib's `MeasureTheory.convolution`. Its integral over all
separations is therefore the product of the integrals of the two thickness functions, the product
`A B` of the mass numbers.

## Main definitions

* `Nucleus.DensityProfile.overlap`: the overlap function `T_AB : Space 2 → ℝ` of two density
  profiles.

## Main statements

* `Nucleus.DensityProfile.overlap_eq_integral`: `T_AB(bSep) = ∫ T_A(s) T_B(s - bSep) d²s`.
* `Nucleus.DensityProfile.overlap_nonneg`: `0 ≤ T_AB(bSep)`.
* `Nucleus.DensityProfile.overlap_swap_neg`: `T_BA(-bSep) = T_AB(bSep)`.
* `Nucleus.DensityProfile.integrable_overlap`: `T_AB` is integrable over the transverse plane.
* `Nucleus.DensityProfile.integral_overlap`: `∫ T_AB(bSep) d²bSep = A B`.
* `Nucleus.DensityProfile.overlap_le_of_norm_le`: for two radially decreasing densities,
  the overlap is radially decreasing in the separation.
* `Nucleus.DensityProfile.tendsto_overlap_cocompact`: if `T_B` is bounded and vanishes at
  infinity, then the overlap vanishes at large separation. Both hypotheses hold when the density
  of `B` does not increase with the distance from its centre
  (`Nucleus.DensityProfile.bddAbove_range_thickness`,
  `Nucleus.DensityProfile.tendsto_thickness_cocompact`).
* `Nucleus.DensityProfile.hardSphere_overlap_eq_zero_of_add_le`: two hard spheres of radii
  `R_A` and `R_B` do not overlap at separations `R_A + R_B ≤ ‖bSep‖`.

## References

* M. L. Miller, K. Reygers, S. J. Sanders and P. Steinberg, *Glauber modeling in high-energy
  nuclear collisions*, Ann. Rev. Nucl. Part. Sci. **57** (2007) 205, section 3.1.
* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*, Phys. Rep. **458**
  (2008) 1, section 2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Nuclei

open MeasureTheory Real Set Filter Topology
open scoped Convolution

namespace Nucleus.DensityProfile

variable {nucA nucB : Nucleus} (ρA : DensityProfile nucA) (ρB : DensityProfile nucB)

/-- The nuclear overlap function `T_AB(bSep) = ∫ T_A(s) T_B(s - bSep) d²s` of two density
profiles whose centres are separated by `bSep` in the transverse plane: the convolution of the
thickness function `T_A` with the reflection of the thickness function `T_B`. -/
def overlap (bSep : Space 2) : ℝ :=
  (ρA.thickness ⋆[ContinuousLinearMap.mul ℝ ℝ] fun s => ρB.thickness (-s)) bSep

theorem overlap_def :
    ρA.overlap ρB = ρA.thickness ⋆[ContinuousLinearMap.mul ℝ ℝ] fun s => ρB.thickness (-s) :=
  (rfl)

/-- The overlap function as an integral over the transverse plane,
`T_AB(bSep) = ∫ T_A(s) T_B(s - bSep) d²s`. -/
theorem overlap_eq_integral (bSep : Space 2) :
    ρA.overlap ρB bSep = ∫ s, ρA.thickness s * ρB.thickness (s - bSep) := by
  simp only [overlap_def, convolution_mul, neg_sub]

/-- The overlap function is non-negative. -/
theorem overlap_nonneg (bSep : Space 2) : 0 ≤ ρA.overlap ρB bSep := by
  rw [overlap_eq_integral]
  exact integral_nonneg fun s => mul_nonneg (ρA.thickness_nonneg s) (ρB.thickness_nonneg _)

/-- Exchanging the two nuclei reverses the separation, `T_BA(-bSep) = T_AB(bSep)`. -/
theorem overlap_swap_neg (bSep : Space 2) : ρB.overlap ρA (-bSep) = ρA.overlap ρB bSep := by
  rw [overlap_eq_integral, overlap_eq_integral,
    ← integral_add_right_eq_self (fun s => ρA.thickness s * ρB.thickness (s - bSep)) bSep]
  simp [mul_comm]

/-- The overlap function is integrable over the transverse plane. -/
@[fun_prop]
theorem integrable_overlap : Integrable (ρA.overlap ρB) := by
  rw [overlap_def]
  exact ρA.integrable_thickness.integrable_convolution _ ρB.integrable_thickness.comp_neg

/-- The overlap function integrates to the product of the mass numbers over the transverse
plane, `∫ T_AB(bSep) d²bSep = A B`. -/
@[simp]
theorem integral_overlap : ∫ bSep, ρA.overlap ρB bSep =
    (nucA.massNumber : ℝ) * nucB.massNumber := by
  rw [overlap_def,
    integral_convolution _ ρA.integrable_thickness ρB.integrable_thickness.comp_neg]
  simp [integral_neg_eq_self]

/-- For radially decreasing densities the nuclear overlap decreases with the distance between
the centres of the nuclei, since both thickness functions are radially decreasing. -/
theorem overlap_le_of_norm_le
    (hA : ∀ ⦃x y : Space⦄, ‖x‖ ≤ ‖y‖ → ρA.density y ≤ ρA.density x)
    (hB : ∀ ⦃x y : Space⦄, ‖x‖ ≤ ‖y‖ → ρB.density y ≤ ρB.density x)
    {b b' : Space 2} (hb : ‖b‖ ≤ ‖b'‖) : ρA.overlap ρB b' ≤ ρA.overlap ρB b := by
  have hg : ∀ ⦃u v : Space 2⦄, ‖u‖ ≤ ‖v‖ → ρB.thickness (-v) ≤ ρB.thickness (-u) := by
    intro u v huv
    exact thickness_le_of_norm_le hB (by simpa using huv)
  have hex := convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℝ)
    ρA.integrable_thickness ρB.integrable_thickness.comp_neg.aestronglyMeasurable
    (M := ρB.thickness 0) (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (ρB.thickness_nonneg _)]
      exact thickness_le_of_norm_le hB (by simp))
  rw [overlap_def]
  exact convolution_mul_le_of_norm_le (fun _ _ h ↦ thickness_le_of_norm_le hA h) hg hb
    (hex b) (hex b')

/-- If the thickness function of `B` is bounded and vanishes at infinity in the transverse
plane, then the overlap function vanishes at large separation. -/
theorem tendsto_overlap_cocompact (hbdd : BddAbove (range ρB.thickness))
    (hlim : Tendsto ρB.thickness (cocompact (Space 2)) (𝓝 0)) :
    Tendsto (ρA.overlap ρB) (cocompact (Space 2)) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  -- Dominated convergence needs a countably generated filter: pass to the cobounded filter,
  -- which equals the cocompact one in the proper space `Space 2`.
  rw [← Metric.cobounded_eq_cocompact] at hlim ⊢
  rw [show ρA.overlap ρB = _ from funext (ρA.overlap_eq_integral ρB)]
  -- Dominated convergence gives the limit `∫ T_A(s) * 0 d²s`, which is `0`.
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun b s => ρA.thickness s * ρB.thickness (s - b)) (f := fun s => ρA.thickness s * 0)
    (fun s => ρA.thickness s * C)
    (Eventually.of_forall fun b => ρA.integrable_thickness.aestronglyMeasurable.mul
      (ρB.integrable_thickness.comp_sub_right b).aestronglyMeasurable)
    (Eventually.of_forall fun b => Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (mul_nonneg (ρA.thickness_nonneg s) (ρB.thickness_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hC (mem_range_self _)) (ρA.thickness_nonneg s))
    (ρA.integrable_thickness.mul_const C)
    (Eventually.of_forall fun s =>
      tendsto_const_nhds.mul (hlim.comp (tendsto_const_sub_cobounded s)))
  simpa using h

/-! ### Hard spheres -/

/-- Two hard spheres of radii `R_A` and `R_B` do not overlap once their centres are at least
`R_A + R_B` apart in the transverse plane. -/
theorem hardSphere_overlap_eq_zero_of_add_le {RA RB : ℝ} (hRA : 0 < RA) (hRB : 0 < RB)
    {bSep : Space 2} (h : RA + RB ≤ ‖bSep‖) :
    (hardSphere nucA RA hRA).overlap (hardSphere nucB RB hRB) bSep = 0 := by
  rw [overlap_eq_integral]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
  rcases le_or_gt RA ‖s‖ with hs | hs
  · simp [hardSphere_thickness_eq_zero_of_ge _ _ hs]
  · -- The line through `s` crosses `A`, so it lies farther than `R_B` from the centre of `B`.
    have : RB ≤ ‖s - bSep‖ := by
      have := norm_sub_norm_le bSep s
      rw [norm_sub_rev] at this
      linarith
    simp [hardSphere_thickness_eq_zero_of_ge _ _ this]

end Nucleus.DensityProfile

end Nuclei
end Particles
end EpsilonEridani
