/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.Bochner.ConvexDetection

/-!
# Positive-semidefinite densities from their set integrals

Mathlib's `MeasureTheory.ae_nonneg_of_forall_setIntegral_nonneg` recovers the pointwise sign of an
integrable real function from the signs of its integrals over sets of finite measure. This file
proves the matrix version: a family of square matrices over an `RCLike` field with integrable
entries, whose entrywise integral over every set of finite measure is positive semidefinite, is
itself positive semidefinite almost everywhere. For a finite index type it is the instance, for the
closed convex cone of positive-semidefinite matrices, of TauCeti's
`TauCeti.ae_mem_of_set_averages_of_zero_mem`, which detects a closed convex set containing zero from
set averages. A countable index type reduces to this case through the finite principal submatrices.

It is a converse to `TauCeti.posSemidef_integral`, which integrates an almost everywhere
positive-semidefinite family, and is the form in which positivity passes from a matrix-valued
measure to its density, for example from a matrix of final-state sums restricted to a range of a
kinematic variable to the matrix at a single value of that variable.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MeasureTheory

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  {ρ : α → Matrix ι ι 𝕜}

/-- The case of a finite index type of `ae_posSemidef_of_forall_setIntegral_posSemidef`: it is
`TauCeti.ae_mem_of_set_averages_of_zero_mem` for the cone of positive-semidefinite matrices. -/
private theorem ae_posSemidef_of_forall_setIntegral_posSemidef_of_finite [Finite ι]
    (hint : ∀ i j, Integrable (fun x => ρ x i j) μ)
    (hρ : ∀ s, MeasurableSet s → μ s < ⊤ →
      (Matrix.of fun i j => ∫ x in s, ρ x i j ∂μ).PosSemidef) :
    ∀ᵐ x ∂μ, (ρ x).PosSemidef := by
  have := Fintype.ofFinite ι
  -- Work in the normed space `ι → ι → 𝕜` underlying the matrices (`Matrix ι ι 𝕜` is this function
  -- type, and `Matrix.of` the identification), with the closed convex cone of
  -- positive-semidefinite matrices.
  let f : α → ι → ι → 𝕜 := fun x => Matrix.of.symm (ρ x)
  have hf (i j : ι) : Integrable (fun x => f x i j) μ := by
    simpa only [f, Matrix.of_symm_apply] using hint i j
  have hrow (s : Set α) (i : ι) : Integrable (fun x => f x i) (μ.restrict s) :=
    integrable_pi_iff.2 fun j => (hf i j).restrict
  have hconv : Convex ℝ {M : ι → ι → 𝕜 | (Matrix.of M).PosSemidef} :=
    fun M hM N hN a b ha hb _ => (hM.smul ha).add (hN.smul hb)
  have hae := TauCeti.ae_mem_of_set_averages_of_zero_mem (C := {M | (Matrix.of M).PosSemidef})
    (f := f) (integrable_pi_iff.2 fun i => integrable_pi_iff.2 (hf i)) hconv
    isClosed_setOfPred_posSemidef PosSemidef.zero fun s hs _ hμs => ?_
  · filter_upwards [hae] with x hx
    simpa only [f, Equiv.apply_symm_apply] using hx
  -- Each set average is a non-negative multiple of the entrywise set integral.
  have havg : Matrix.of (⨍ x in s, f x ∂μ) =
      (μ s).toReal⁻¹ • Matrix.of fun i j => ∫ x in s, ρ x i j ∂μ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, average_eq, Measure.real_def,
      Measure.restrict_apply_univ, Pi.smul_apply, eval_integral (hrow s) i,
      eval_integral (fun j => (hf i j).restrict) j, f, Matrix.of_symm_apply]
  rw [Set.mem_ofPred_eq, havg]
  exact (hρ s hs hμs).smul (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- **A matrix density with positive-semidefinite set integrals is positive semidefinite almost
everywhere.** If every entry of `ρ` is integrable and the entrywise integral of `ρ` over every
measurable set of finite measure is positive semidefinite, then `ρ x` is positive semidefinite for
almost every `x`. The index type may be any countable type. This is the matrix analogue of
`ae_nonneg_of_forall_setIntegral_nonneg`, and a converse to `TauCeti.posSemidef_integral`. -/
theorem ae_posSemidef_of_forall_setIntegral_posSemidef [Countable ι]
    (hint : ∀ i j, Integrable (fun x => ρ x i j) μ)
    (hρ : ∀ s, MeasurableSet s → μ s < ⊤ →
      (Matrix.of fun i j => ∫ x in s, ρ x i j ∂μ).PosSemidef) :
    ∀ᵐ x ∂μ, (ρ x).PosSemidef := by
  -- Positivity is tested on the countably many finite principal submatrices.
  have h : ∀ᵐ x ∂μ, ∀ t : Finset ι, ((ρ x).submatrix (↑) (↑) : Matrix t t 𝕜).PosSemidef :=
    ae_all_iff.2 fun t => ae_posSemidef_of_forall_setIntegral_posSemidef_of_finite
      (fun i j => hint i j) fun s hs hμs => (hρ s hs hμs).submatrix _
  exact h.mono fun x hx => posSemidef_iff_submatrix_finset.2 hx

end MeasureTheory
