/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Coordinates of a weighted orthogonal system

`hilbertBasisOfOrthogonalSystem_repr_apply` expresses coordinates in Tau Ceti's
`hilbertBasisOfOrthogonalSystem` by integrating a function against `fₙ · √w` over `μ`
and scaling by `1/√cₙ`.

`exists_integrable_exp_mul_abs_of_subset_Icc` supplies the exponential moment hypothesis
for polynomial bases on bounded real intervals with constant weight `1`.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- Lebesgue measure restricted to a subset of a bounded interval, with constant density `1`,
has a finite exponential moment. -/
theorem exists_integrable_exp_mul_abs_of_subset_Icc {s : Set ℝ} {a b : ℝ} (hs : s ⊆ Set.Icc a b) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|))
      ((volume.restrict s).withDensity fun _ => ENNReal.ofReal 1) := by
  refine ⟨1, one_pos, ?_⟩
  rw [ENNReal.ofReal_one, ← Pi.one_def, withDensity_one]
  exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (1 * |x|)).integrableOn_Icc).mono_set hs

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α] {μ : Measure α}
  (f : ℕ → α → ℝ) (w : α → ℝ) (c : ℕ → ℝ)
  (hwpos : ∀ᵐ x ∂μ, 0 < w x) (hwm : AEMeasurable w μ) (hc : ∀ n, 0 < c n)
  (horth : ∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0)
  (hmem : ∀ n, MemLp (fun x => (algebraMap ℝ 𝕜) (f n x / Real.sqrt (c n))) 2
    (μ.withDensity (fun x => ENNReal.ofReal (w x))))
  (hcomplete : (Submodule.span 𝕜 (Set.range (TauCeti.bareNormalizedLp f w c hmem)))ᗮ = ⊥)

/-- The `n`-th coordinate of the `√w`-envelope basis is the integral of `g` against
`fₙ · √w` over `μ`, scaled by `1/√cₙ`. -/
theorem hilbertBasisOfOrthogonalSystem_repr_apply (g : Lp 𝕜 2 μ) (n : ℕ) :
    (TauCeti.hilbertBasisOfOrthogonalSystem f w c hwpos hwm hc horth hmem hcomplete).repr g n =
      Real.sqrt ((c n)⁻¹) • ∫ x, (f n x * Real.sqrt (w x)) • g x ∂μ := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem
    f w c hwpos hwm hc horth hmem hcomplete n] with x hx
  rw [hx, RCLike.inner_apply']
  simp [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul, Real.sqrt_inv, div_eq_inv_mul,
    mul_assoc]

end EpsilonEridani
