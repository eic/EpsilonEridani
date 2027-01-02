/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors, witeg4, Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure extensions

To prove that a measurable property holds almost everywhere it is enough to move every point by a
family of measure-preserving maps `T φ` and to show that, for almost every point, the moved point
has the property for almost every parameter `φ`. This is Fubini's theorem on the product of the
space with the parameter space.

Swapping the coordinates of a joint measure transfers σ-finiteness from the original second
marginal to the swapped first marginal. Dividing a jointly measurable product density by
its slice integral against an s-finite measure preserves measurability. Multiplication by
the slice integral recovers the original density almost everywhere when the integral is
finite almost everywhere.
-/

public section

open Filter

namespace MeasureTheory

/-- If every `T φ` preserves `μ` and, for almost every `x`, the property `P` holds at `T φ x` for
almost every parameter `φ`, then `P` holds almost everywhere. -/
theorem ae_of_ae_ae_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {ν : Measure β} [SFinite ν] [NeZero ν] {T : β → α → α}
    (hT : Measurable fun x : α × β => T x.2 x.1) (hμ : ∀ φ, MeasurePreserving (T φ) μ μ)
    {P : α → Prop} (hP : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂μ, ∀ᵐ φ ∂ν, P (T φ x)) :
    ∀ᵐ x ∂μ, P x := by
  obtain ⟨φ, hφ⟩ := ((Measure.ae_ae_comm (p := fun x φ => P (T φ x)) (hT hP)).1 h).exists
  rw [← (hμ φ).map_eq]
  exact (ae_map_iff (hμ φ).aemeasurable hP).2 hφ

end MeasureTheory

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- After swapping, the first marginal is σ-finite if the original second marginal is. -/
instance fst.instSigmaFiniteMapSwap {β : Type*} [MeasurableSpace β]
    (ρ : Measure (α × β)) [SigmaFinite ρ.snd] :
    SigmaFinite (ρ.map Prod.swap).fst := by
  rw [Measure.fst_map_swap]
  infer_instance

end MeasureTheory.Measure

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {w : α × β → ℝ≥0∞}

local notation "Z" => fun x => ∫⁻ y, w (x, y) ∂ν

/-- A jointly measurable product density remains measurable after dividing by the mass of
each slice in the second coordinate against an s-finite reference measure. -/
theorem _root_.Measurable.div_lintegral_prod_right' [SFinite ν] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun p : α × β => f p / ∫⁻ y, f (p.1, y) ∂ν) :=
  hf.div (hf.lintegral_prod_right'.comp measurable_fst)

/-- Multiplying the normalized density by the slice mass recovers the joint density
almost everywhere when slice mass is finite almost everywhere. -/
theorem ae_mul_div_lintegral_prod_right [SFinite ν] (hw : Measurable w)
    (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (fun p => Z p.1 * (w p / Z p.1)) =ᵐ[m.prod ν] w := by
  have hfst : Measurable (fun p : α × β => Z p.1) :=
    hw.lintegral_prod_right'.comp measurable_fst
  have hEq := measurableSet_eq_fun (hfst.mul (hw.div_lintegral_prod_right' (ν := ν))) hw
  refine (Measure.ae_prod_iff_ae_ae hEq).2 ?_
  filter_upwards [hfin] with x htop
  by_cases h0 : Z x = 0
  · have hslice : Measurable (fun y => w (x, y)) := hw.comp measurable_prodMk_left
    filter_upwards [(lintegral_eq_zero_iff hslice).1 h0] with y hy
    simpa [h0] using hy.symm
  · exact .of_forall fun y => ENNReal.mul_div_cancel h0 htop

end EpsilonEridani
