/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over the product of a finite type and a measure space

For the counting measure on a finite type `ι` and a measure `ν`, a function on `ι × α` is
integrable for the product measure exactly when each of its sections is integrable for `ν`, and its
integral is then the sum over `ι` of the integrals of the sections. The product measure thus
packages a finite sum of integrals as one integral.

## Main results

* `MeasureTheory.Measure.count_prod_eq_sum_map`: the product measure is the finite sum of the copies
  of `ν` on the sections.
* `MeasureTheory.integrable_count_prod_iff`: integrability section by section.
* `MeasureTheory.integral_count_prod`: the integral is the finite sum of the integrals.
-/

public section

namespace MeasureTheory

variable {ι α E : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace α] {ν : Measure α} [SFinite ν] [NormedAddCommGroup E] {f : ι × α → E}

omit [MeasurableSingletonClass ι] in
/-- The product of the counting measure on a finite type with `ν` is the sum of the copies of `ν` on
the sections. -/
theorem Measure.count_prod_eq_sum_map [Fintype ι] :
    (Measure.count : Measure ι).prod ν = ∑ i, ν.map (Prod.mk i) := by
  rw [Measure.count, Measure.prod_sum_left, Measure.sum_fintype]
  simp only [Measure.dirac_prod]

/-- A function on the product of a finite type with the counting measure and a measure space is
integrable if and only if each of its sections is. -/
theorem integrable_count_prod_iff [Finite ι] :
    Integrable f (Measure.count.prod ν) ↔ ∀ i, Integrable (fun a => f (i, a)) ν := by
  cases nonempty_fintype ι
  simp only [Measure.count_prod_eq_sum_map, integrable_finsetSum_measure, Finset.mem_univ,
    forall_const, (measurableEmbedding_prodMk_left _).integrable_map_iff, Function.comp_def]

/-- The integral over the product of a finite type with the counting measure and a measure space is
the sum of the integrals of the sections. -/
theorem integral_count_prod [Fintype ι] [NormedSpace ℝ E]
    (h : ∀ i, Integrable (fun a => f (i, a)) ν) :
    ∫ p, f p ∂(Measure.count.prod ν) = ∑ i, ∫ a, f (i, a) ∂ν := by
  rw [Measure.count_prod_eq_sum_map, integral_finsetSum_measure fun i _ =>
    (measurableEmbedding_prodMk_left i).integrable_map_iff.mpr (h i)]
  simp only [(measurableEmbedding_prodMk_left _).integral_map]

end MeasureTheory
