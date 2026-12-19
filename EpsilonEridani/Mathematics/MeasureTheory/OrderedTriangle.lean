/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.SetIntegralProd
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Integrals over an ordered triangle

The ordered triangle `{(y, u) | a ≤ y ≤ u ≤ b}` in `γ × γ`, for an ordered type `γ`, is the
domain of a pair of ordered points of `[a, b]`. This file computes its slices and exchanges the
order of the two integrations over it, by the slice-by-slice Fubini theorem
`EpsilonEridani.setIntegral_prod_eq_integral_setIntegral_mk_preimage` and the swap invariance
`EpsilonEridani.setIntegral_preimage_swap`.

## Main statements

* `EpsilonEridani.orderedTriangle`: the ordered triangle `{(y, u) | a ≤ y ≤ u ≤ b}` in `γ × γ`,
  a measurable set (`EpsilonEridani.measurableSet_orderedTriangle`) of finite measure for
  locally finite measures (`EpsilonEridani.measure_orderedTriangle_lt_top`).
* `EpsilonEridani.mk_preimage_orderedTriangle_of_mem`,
  `EpsilonEridani.mk_preimage_preimage_swap_orderedTriangle_of_mem`: the slices of the ordered
  triangle at a point of `[a, b]` are the intervals `[y, b]` and `[a, u]`; the
  `_eq_empty_of_notMem_Icc` variants state that the slices off `[a, b]` are empty, and
  `EpsilonEridani.setIntegral_mk_preimage_orderedTriangle`,
  `EpsilonEridani.setIntegral_mk_preimage_preimage_swap_orderedTriangle` write the integrals over
  the slices as indicators of the interval integrals.
* `EpsilonEridani.setLIntegral_orderedTriangle`: Tonelli on the ordered triangle,
  `∫⁻_{triangle} F = ∫⁻_{[a,b]} dy ∫⁻_{[y,b]} du F`, for `ℝ≥0∞`-valued `F`; the closed-slice,
  general-`γ` counterpart of TauCeti's `MeasureTheory.setLIntegral_regionBetween`.
* `EpsilonEridani.setIntegral_orderedTriangle`, `EpsilonEridani.setIntegral_orderedTriangle_symm`:
  Fubini on the ordered triangle in either order,
  `∫_{triangle} F = ∫_{[a,b]} dy ∫_{[y,b]} du F = ∫_{[a,b]} du ∫_{[a,u]} dy F`, with the
  integrability of the outer integrands
  (`EpsilonEridani.integrableOn_Icc_setIntegral_Icc_of_integrableOn_orderedTriangle` and its
  `_symm` variant).
* `EpsilonEridani.setIntegral_Icc_setIntegral_Icc_swap_of_integrableOn_orderedTriangle`: the
  exchange of the two iterated integrals,
  `∫_{[a,b]} dy ∫_{[y,b]} du F = ∫_{[a,b]} du ∫_{[a,u]} dy F`.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory Set ENNReal

variable {γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordered triangle `{(y, u) | a ≤ y ≤ u ≤ b}` in `γ × γ`: the pairs of points of `[a, b]`
whose first coordinate is at most the second. Its slices are `[y, b]` at fixed first coordinate
`y` and `[a, u]` at fixed second coordinate `u`, and empty off `[a, b]`
(`mk_preimage_orderedTriangle_of_mem`, `mk_preimage_preimage_swap_orderedTriangle_of_mem`). -/
def orderedTriangle [LE γ] (a b : γ) : Set (γ × γ) := {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}

@[simp]
theorem mem_orderedTriangle [LE γ] {a b : γ} {p : γ × γ} :
    p ∈ orderedTriangle a b ↔ a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b :=
  Iff.rfl

/-- The slice of the ordered triangle at fixed first coordinate `y ∈ [a, b]` is `[y, b]`. -/
theorem mk_preimage_orderedTriangle_of_mem [Preorder γ] {a b y : γ} (hy : y ∈ Icc a b) :
    Prod.mk y ⁻¹' orderedTriangle a b = Icc y b := by
  ext u
  simp [hy.1]

/-- The slice of the ordered triangle at fixed first coordinate `y` is empty off `[a, b]`. -/
theorem mk_preimage_orderedTriangle_eq_empty_of_notMem_Icc [Preorder γ] {a b y : γ}
    (hy : y ∉ Icc a b) : Prod.mk y ⁻¹' orderedTriangle a b = ∅ :=
  eq_empty_of_forall_notMem fun _ hu => hy ⟨hu.1, hu.2.1.trans hu.2.2⟩

/-- The slice of the ordered triangle at fixed second coordinate `u ∈ [a, b]` is `[a, u]`: the
preimage of the reflected triangle `Prod.swap ⁻¹' orderedTriangle a b` under `Prod.mk u`. -/
theorem mk_preimage_preimage_swap_orderedTriangle_of_mem [Preorder γ] {a b u : γ}
    (hu : u ∈ Icc a b) :
    Prod.mk u ⁻¹' (Prod.swap ⁻¹' orderedTriangle a b) = Icc a u := by
  ext y
  simp [hu.2]

/-- The slice of the ordered triangle at fixed second coordinate `u` is empty off `[a, b]`. -/
theorem mk_preimage_preimage_swap_orderedTriangle_eq_empty_of_notMem_Icc [Preorder γ] {a b u : γ}
    (hu : u ∉ Icc a b) :
    Prod.mk u ⁻¹' (Prod.swap ⁻¹' orderedTriangle a b) = ∅ :=
  eq_empty_of_forall_notMem fun _ hy => hu ⟨hy.1.trans hy.2.1, hy.2.2⟩

/-- The ordered triangle lies in the square `[a, b] × [a, b]`. -/
theorem orderedTriangle_subset_Icc_prod_Icc [Preorder γ] (a b : γ) :
    orderedTriangle a b ⊆ Icc a b ×ˢ Icc a b := fun _ ⟨h1, h12, h2⟩ =>
  ⟨⟨h1, h12.trans h2⟩, ⟨h1.trans h12, h2⟩⟩

/-- The integral over the slice of the ordered triangle at fixed first coordinate `y` is the
integral over `[y, b]` when `y ∈ [a, b]`, and `0` otherwise. -/
theorem setIntegral_mk_preimage_orderedTriangle [Preorder γ] [MeasurableSpace γ]
    (ν : Measure γ) (a b : γ) (F : γ × γ → E) (y : γ) :
    ∫ u in Prod.mk y ⁻¹' orderedTriangle a b, F (y, u) ∂ν =
      (Icc a b).indicator (fun y => ∫ u in Icc y b, F (y, u) ∂ν) y := by
  by_cases hy : y ∈ Icc a b
  · rw [indicator_of_mem hy, mk_preimage_orderedTriangle_of_mem hy]
  · rw [indicator_of_notMem hy, mk_preimage_orderedTriangle_eq_empty_of_notMem_Icc hy,
      Measure.restrict_empty, integral_zero_measure]

/-- The integral over the slice of the ordered triangle at fixed second coordinate `u` is the
integral over `[a, u]` when `u ∈ [a, b]`, and `0` otherwise. -/
theorem setIntegral_mk_preimage_preimage_swap_orderedTriangle [Preorder γ] [MeasurableSpace γ]
    (μ : Measure γ) (a b : γ) (F : γ × γ → E) (u : γ) :
    ∫ y in Prod.mk u ⁻¹' (Prod.swap ⁻¹' orderedTriangle a b), F (y, u) ∂μ =
      (Icc a b).indicator (fun u => ∫ y in Icc a u, F (y, u) ∂μ) u := by
  by_cases hu : u ∈ Icc a b
  · rw [indicator_of_mem hu, mk_preimage_preimage_swap_orderedTriangle_of_mem hu]
  · rw [indicator_of_notMem hu, mk_preimage_preimage_swap_orderedTriangle_eq_empty_of_notMem_Icc hu,
      Measure.restrict_empty, integral_zero_measure]

variable [TopologicalSpace γ] [PartialOrder γ] [OrderClosedTopology γ]
  [SecondCountableTopology γ] [MeasurableSpace γ] [OpensMeasurableSpace γ]

/-- The ordered triangle `{(y, u) | a ≤ y ≤ u ≤ b}` is measurable. -/
@[simp, measurability]
theorem measurableSet_orderedTriangle (a b : γ) : MeasurableSet (orderedTriangle a b) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

variable {μ ν : Measure γ} [SFinite μ] [SFinite ν] {a b : γ} {F : γ × γ → E}

omit [OrderClosedTopology γ] [SecondCountableTopology γ] [OpensMeasurableSpace γ] [SFinite μ] in
/-- The ordered triangle has finite measure for a product of locally finite measures, such as
Lebesgue measure on `ℝ × ℝ`: it lies in the square `[a, b] × [a, b]`. -/
theorem measure_orderedTriangle_lt_top [CompactIccSpace γ] [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] (a b : γ) : μ.prod ν (orderedTriangle a b) < ⊤ :=
  (measure_mono (orderedTriangle_subset_Icc_prod_Icc a b)).trans_lt <| by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

omit [SFinite μ] in
/-- **Tonelli on an ordered triangle**, with the second coordinate integrated innermost: for
`F : γ × γ → ℝ≥0∞`, `∫⁻_{triangle} F = ∫⁻_{[a,b]} dy ∫⁻_{[y,b]} du F (y, u)`. No integrability
is needed. TauCeti's `MeasureTheory.setLIntegral_regionBetween` is Tonelli on a region between two
graphs over `ℝ`-valued functions, with open slices `Ioo (f x) (g x)`; this is the triangle with
closed slices `[y, b]`, over any ordered `γ` and any s-finite `ν`. -/
theorem setLIntegral_orderedTriangle {F : γ × γ → ℝ≥0∞}
    (hF : AEMeasurable F ((μ.prod ν).restrict (orderedTriangle a b))) :
    ∫⁻ p in orderedTriangle a b, F p ∂μ.prod ν =
      ∫⁻ y in Icc a b, ∫⁻ u in Icc y b, F (y, u) ∂ν ∂μ := by
  rw [← lintegral_indicator (measurableSet_orderedTriangle a b),
    lintegral_prod _ ((aemeasurable_indicator_iff (measurableSet_orderedTriangle a b)).mpr hF),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun y => ?_
  rw [lintegral_indicator_comp_mk (measurableSet_orderedTriangle a b)]
  by_cases hy : y ∈ Icc a b
  · rw [indicator_of_mem hy, mk_preimage_orderedTriangle_of_mem hy]
  · rw [indicator_of_notMem hy, mk_preimage_orderedTriangle_eq_empty_of_notMem_Icc hy,
      Measure.restrict_empty, lintegral_zero_measure]

/-- **Fubini on an ordered triangle**, with the second coordinate integrated innermost:
`∫_{triangle} F = ∫_{[a,b]} dy ∫_{[y,b]} du F (y, u)`. -/
theorem setIntegral_orderedTriangle (hF : IntegrableOn F (orderedTriangle a b) (μ.prod ν)) :
    ∫ p in orderedTriangle a b, F p ∂μ.prod ν = ∫ y in Icc a b, ∫ u in Icc y b, F (y, u) ∂ν ∂μ := by
  rw [setIntegral_prod_eq_integral_setIntegral_mk_preimage (measurableSet_orderedTriangle a b) hF,
    ← integral_indicator measurableSet_Icc]
  simp only [setIntegral_mk_preimage_orderedTriangle]

/-- **Fubini on an ordered triangle**, with the first coordinate integrated innermost:
`∫_{triangle} F = ∫_{[a,b]} du ∫_{[a,u]} dy F (y, u)`. -/
theorem setIntegral_orderedTriangle_symm
    (hF : IntegrableOn F (orderedTriangle a b) (μ.prod ν)) :
    ∫ p in orderedTriangle a b, F p ∂μ.prod ν = ∫ u in Icc a b, ∫ y in Icc a u, F (y, u) ∂μ ∂ν := by
  rw [← setIntegral_preimage_swap, setIntegral_prod_eq_integral_setIntegral_mk_preimage
    (measurable_swap (measurableSet_orderedTriangle a b)) (integrableOn_preimage_swap_iff.mpr hF),
    ← integral_indicator measurableSet_Icc]
  simp only [Prod.swap_prod_mk, setIntegral_mk_preimage_preimage_swap_orderedTriangle]

omit [SFinite μ] in
/-- The outer integrand `y ↦ ∫_{[y,b]} du F (y, u)` of `setIntegral_orderedTriangle` is
integrable on `[a, b]`. -/
theorem integrableOn_Icc_setIntegral_Icc_of_integrableOn_orderedTriangle
    (hF : IntegrableOn F (orderedTriangle a b) (μ.prod ν)) :
    IntegrableOn (fun y => ∫ u in Icc y b, F (y, u) ∂ν) (Icc a b) μ := by
  rw [← integrable_indicator_iff measurableSet_Icc]
  refine (integrable_setIntegral_mk_preimage (measurableSet_orderedTriangle a b) hF).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [setIntegral_mk_preimage_orderedTriangle]

/-- The outer integrand `u ↦ ∫_{[a,u]} dy F (y, u)` of `setIntegral_orderedTriangle_symm` is
integrable on `[a, b]`. -/
theorem integrableOn_Icc_setIntegral_Icc_of_integrableOn_orderedTriangle_symm
    (hF : IntegrableOn F (orderedTriangle a b) (μ.prod ν)) :
    IntegrableOn (fun u => ∫ y in Icc a u, F (y, u) ∂μ) (Icc a b) ν := by
  rw [← integrable_indicator_iff measurableSet_Icc]
  refine (integrable_setIntegral_mk_preimage (g := fun q => F q.swap)
    (measurable_swap (measurableSet_orderedTriangle a b))
    (integrableOn_preimage_swap_iff.mpr hF)).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Prod.swap_prod_mk, setIntegral_mk_preimage_preimage_swap_orderedTriangle]

/-- **Exchanging the order of integration on an ordered triangle.** For `F` integrable on the
triangle `{(y, u) | a ≤ y ≤ u ≤ b}`, the two orders of iterated integration agree:
`∫_{[a,b]} dy ∫_{[y,b]} du F (y, u) = ∫_{[a,b]} du ∫_{[a,u]} dy F (y, u)`. Both sides are the
integral of `F` over the triangle (`setIntegral_orderedTriangle`,
`setIntegral_orderedTriangle_symm`). TauCeti's `TauCeti.Green.integral_verticalRegion` and
`TauCeti.Green.integral_horizontalRegion` slice graph cells in `ℂ` with respect to Lebesgue
measure; this is the form on `γ × γ` for any s-finite product measure. -/
theorem setIntegral_Icc_setIntegral_Icc_swap_of_integrableOn_orderedTriangle
    (hF : IntegrableOn F (orderedTriangle a b) (μ.prod ν)) :
    ∫ y in Icc a b, ∫ u in Icc y b, F (y, u) ∂ν ∂μ =
      ∫ u in Icc a b, ∫ y in Icc a u, F (y, u) ∂μ ∂ν :=
  (setIntegral_orderedTriangle hF).symm.trans (setIntegral_orderedTriangle_symm hF)

end EpsilonEridani
