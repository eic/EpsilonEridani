/-
Copyright (c) 2026 The EpsilonEridani contributors and witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors, witeg4, Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Product measure extensions

To prove that a measurable property holds almost everywhere it is enough to move every point by a
family of measure-preserving maps `T φ` and to show that, for almost every point, the moved point
has the property for almost every parameter `φ`. This is Fubini's theorem on the product of the
space with the parameter space.

Swapping the coordinates of a joint measure transfers σ-finiteness from the original second
marginal to the swapped first marginal.

For changes of variable in the first coordinate, this file also provides:

* `AEMeasurable.quasiMeasurePreserving_prodMk_snd_of_left`: when the source, target, and
  shared second-coordinate measures are s-finite, a jointly almost everywhere measurable
  map changing the first coordinate pulls back product null sets to null sets if it is
  quasi-measure-preserving on almost every fiber.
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

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For s-finite measures `μ`, `ν`, and `ρ`, a family that changes the first coordinate of a
product is quasi-measure-preserving if it is jointly almost everywhere measurable and
quasi-measure-preserving on almost every fiber. -/
theorem AEMeasurable.quasiMeasurePreserving_prodMk_snd_of_left {β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ]
    {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ρ] {f : β × α → γ}
    (hf : AEMeasurable f (ν.prod μ))
    (hfiber : ∀ᵐ a ∂μ, QuasiMeasurePreserving (fun b => f (b, a)) ν ρ) :
    QuasiMeasurePreserving (fun p : β × α => (f p, p.2)) (ν.prod μ) (ρ.prod μ) := by
  have hm := hf.prodMk measurable_snd.aemeasurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hs, ← compl_mem_ae_iff]
  have hsections := Measure.ae_ae_snd_of_ae_prod ρ μ
    (P := fun p => p ∈ sᶜ) (compl_mem_ae_iff.mpr hnull)
  have hmeas := hm.nullMeasurableSet_preimage hs.compl
  apply (Measure.ae_prod_iff_ae_ae₀ hmeas).2
  apply (Measure.ae_ae_comm₀ hmeas).2
  filter_upwards [hsections, hfiber] with a ha hfa
  exact hfa.ae ha
