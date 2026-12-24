/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis

/-!
# Coordinates of a weighted orthogonal system

For Tau Ceti's `hilbertBasisOfOrthogonalSystem`, the basis vectors are given by
`coeFn_hilbertBasisOfOrthogonalSystem_eq_sqrt_inv_mul`, and their coordinates as integrals by
`hilbertBasisOfOrthogonalSystem_repr_apply`. Both formulas express the normalization as an
inverse square root multiplying the weighted function or its integral.
-/

public section

namespace EpsilonEridani

open MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α] {μ : Measure α}
  (f : ℕ → α → ℝ) (w : α → ℝ) (c : ℕ → ℝ)
  (hwpos : ∀ᵐ x ∂μ, 0 < w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
  (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
  (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
    (μ.withDensity (fun x => ENNReal.ofReal (w x))))
  (hcomplete : (Submodule.span 𝕜 (Set.range (TauCeti.bareNormalizedLp f w c hmem)))ᗮ = ⊥)

/-- The envelope basis vector is the weighted function times the square root of the inverse
squared norm. -/
theorem coeFn_hilbertBasisOfOrthogonalSystem_eq_sqrt_inv_mul (n : ℕ) :
    ⇑(TauCeti.hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete n)
      =ᵐ[μ] fun x => (algebraMap ℝ 𝕜) (Real.sqrt ((c n)⁻¹) * (f n x * Real.sqrt (w x))) := by
  simpa only [Real.sqrt_inv, div_eq_inv_mul] using
    TauCeti.coeFn_hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete n

/-- An envelope basis coordinate is the weighted integral times the square root of the inverse
squared norm. -/
theorem hilbertBasisOfOrthogonalSystem_repr_apply (g : Lp 𝕜 2 μ) (n : ℕ) :
    (TauCeti.hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete).repr g n =
      Real.sqrt ((c n)⁻¹) • ∫ x, (f n x * Real.sqrt (w x)) • g x ∂μ := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertBasisOfOrthogonalSystem_eq_sqrt_inv_mul
    f w c hwpos hwm hc horth hmem hcomplete n] with x hx
  rw [hx, RCLike.inner_apply']
  simp [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul, mul_assoc]

end EpsilonEridani
