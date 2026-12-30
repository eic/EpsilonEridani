/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Integrability of the complement of a product of complements

For finitely many integrable functions `a i` that are essentially bounded, `1 - ∏ i, (1 - a i)` is
integrable (`MeasureTheory.Integrable.one_sub_prod_one_sub`), although neither the constant `1` nor
the product need be: the difference is at most a constant times `∑ i, ‖a i‖`.

The case met in multiple scattering is that of translates `a i (s, b) = f (b - s i)` of one function
on a group, as functions of the shifts `s` and the point `b` together. It is integrable for the
product of any finite measure on the shifts with an invariant measure on the group
(`MeasureTheory.Integrable.one_sub_prod_one_sub_comp_sub`).
-/

public section

open Finset

namespace MeasureTheory

variable {ι R : Type*} [Fintype ι] [NormedCommRing R]

/-- For finitely many integrable and essentially bounded functions `a i`, the function
`1 - ∏ i, (1 - a i)` is integrable. The measure need not be finite. -/
theorem Integrable.one_sub_prod_one_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ι → α → R} {C : ℝ} (ha : ∀ i, Integrable (a i) μ) (hC : ∀ i, ∀ᵐ x ∂μ, ‖a i x‖ ≤ C) :
    Integrable (fun x ↦ 1 - ∏ i, (1 - a i x)) μ := by
  refine ((integrable_finsetSum univ fun i _ ↦ (ha i).norm).const_mul
    ((‖(1 : R)‖ + |C|) ^ (#(univ : Finset ι) - 1))).mono' ?_ ?_
  · exact aestronglyMeasurable_const.sub (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
      aestronglyMeasurable_const.sub (ha i).aestronglyMeasurable)
  · filter_upwards [ae_all_iff.2 hC] with x hx
    simpa using TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub univ
      (a := fun _ ↦ (1 : R)) (b := fun i ↦ 1 - a i x) (c := ‖(1 : R)‖ + |C|) (by simp)
      fun i _ ↦ (norm_sub_le _ _).trans (by grw [hx i, ← le_abs_self C])

/-- For an integrable and essentially bounded function `f` on a group, the function
`1 - ∏ i, (1 - f (b - s i))` of the shifts `s` and the point `b` is integrable for the product of
any finite measure on the shifts with an invariant measure on the group. -/
theorem Integrable.one_sub_prod_one_sub_comp_sub {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {f : G → R} {C : ℝ} (hf : Integrable f μ) (hC : ∀ᵐ b ∂μ, ‖f b‖ ≤ C)
    (P : Measure (ι → G)) [IsFiniteMeasure P] :
    Integrable (fun p : (ι → G) × G ↦ 1 - ∏ i, (1 - f (p.2 - p.1 i))) (P.prod μ) := by
  have hshear (i : ι) :
      MeasurePreserving (fun p : (ι → G) × G ↦ (p.1, p.2 - p.1 i)) (P.prod μ) (P.prod μ) :=
    (MeasurePreserving.id P).skew_product (g := fun s b ↦ b - s i) (by fun_prop)
      (.of_forall fun s ↦ (measurePreserving_sub_right μ (s i)).map_eq)
  exact .one_sub_prod_one_sub (fun i ↦ (hshear i).integrable_comp_of_integrable (hf.comp_snd P))
    fun i ↦ (hshear i).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hC)

end MeasureTheory
