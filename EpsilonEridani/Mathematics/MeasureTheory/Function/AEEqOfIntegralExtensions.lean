/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Integral.PosSemidef
import TauCeti.MeasureTheory.Function.L1Space.Star

/-!
# Positive-semidefinite densities from their set integrals

Mathlib's `MeasureTheory.ae_nonneg_of_forall_setIntegral_nonneg` recovers the pointwise sign of an
integrable real function from the signs of its integrals over sets of finite measure. This file
proves the matrix version: a family of square matrices over an `RCLike` field with integrable
entries, whose entrywise integral over every set of finite measure is positive semidefinite, is
itself positive semidefinite almost everywhere.

It is a converse to `TauCeti.posSemidef_integral`, which integrates an almost everywhere
positive-semidefinite family, and is the form in which positivity passes from a matrix-valued
measure to its density, for example from a matrix of final-state sums restricted to a range of a
kinematic variable to the matrix at a single value of that variable.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MeasureTheory

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [Finite ι] [RCLike 𝕜]
  {ρ : α → Matrix ι ι 𝕜}

/-- **A matrix density with positive-semidefinite set integrals is positive semidefinite almost
everywhere.** If every entry of `ρ` is integrable and the entrywise integral of `ρ` over every
measurable set of finite measure is positive semidefinite, then `ρ x` is positive semidefinite for
almost every `x`. This is the matrix analogue of `ae_nonneg_of_forall_setIntegral_nonneg`, and a
converse to `TauCeti.posSemidef_integral`. -/
theorem ae_posSemidef_of_forall_setIntegral_posSemidef
    (hint : ∀ i j, Integrable (fun x => ρ x i j) μ)
    (hρ : ∀ s, MeasurableSet s → μ s < ⊤ →
      (Matrix.of fun i j => ∫ x in s, ρ x i j ∂μ).PosSemidef) :
    ∀ᵐ x ∂μ, (ρ x).PosSemidef := by
  have := Fintype.ofFinite ι
  -- The density is hermitian almost everywhere, entry by entry.
  have hherm : ∀ᵐ x ∂μ, ∀ i j, star (ρ x j i) = ρ x i j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have hstar : Integrable (fun x => star (ρ x j i)) μ := integrable_star_iff.2 (hint j i)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hstar (hint i j) fun s hs hμs => ?_
    simpa [RCLike.star_def, integral_conj] using (hρ s hs hμs).isHermitian.apply i j
  -- Each quadratic form has a non-negative real part almost everywhere.
  have hquad (v : ι → 𝕜) : ∀ᵐ x ∂μ, 0 ≤ RCLike.re (star v ⬝ᵥ (ρ x *ᵥ v)) := by
    have hv := TauCeti.integrable_dotProduct_mulVec hint (star v) v
    refine ae_nonneg_of_forall_setIntegral_nonneg hv.re fun s hs hμs => ?_
    rw [integral_re hv.integrableOn, ← TauCeti.dotProduct_mulVec_integral
      fun i j => (hint i j).integrableOn]
    exact (hρ s hs hμs).re_dotProduct_nonneg v
  -- Only countably many vectors can be treated at once: take a countable dense set.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ι → 𝕜)
  have : Countable D := hDc.to_subtype
  filter_upwards [hherm, ae_all_iff.2 fun v : D => hquad v] with x hx hxD
  have hH : (ρ x).IsHermitian := Matrix.IsHermitian.ext hx
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  -- The real part of the quadratic form of the fixed matrix `ρ x` is continuous in the vector.
  have hclosed : IsClosed {v : ι → 𝕜 | 0 ≤ RCLike.re (star v ⬝ᵥ (ρ x *ᵥ v))} :=
    isClosed_le continuous_const (RCLike.continuous_re.comp
      ((continuous_id.star).dotProduct (continuous_const.matrix_mulVec continuous_id)))
  have hv : 0 ≤ RCLike.re (star v ⬝ᵥ (ρ x *ᵥ v)) :=
    hclosed.closure_subset_iff.2 (fun w hw => hxD ⟨w, hw⟩) (hDd.closure_eq ▸ Set.mem_univ v)
  exact RCLike.nonneg_iff.2 ⟨hv, hH.im_star_dotProduct_mulVec_self v⟩

end MeasureTheory
