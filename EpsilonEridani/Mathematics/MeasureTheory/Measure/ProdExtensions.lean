/-
Copyright (c) 2026 The EpsilonEridani contributors and witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors, witeg4
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Almost-everywhere statements on product measures

To prove that a measurable property holds almost everywhere it is enough to move every point by a
family of measure-preserving maps `T φ` and to show that, for almost every point, the moved point
has the property for almost every parameter `φ`. This is Fubini's theorem on the product of the
space with the parameter space.

For changes of variable in the first coordinate, this file also provides:

* `AEMeasurable.quasiMeasurePreserving_prodMk_snd_of_left`: when the source, target, and
  shared second-coordinate measures are s-finite, a jointly almost everywhere measurable
  map changing the first coordinate pulls back product null sets to null sets if it is
  quasi-measure-preserving on almost every fiber.
* `AEMeasurable.quasiMeasurePreserving_div_prod`: for an s-finite measure `μ`, division of the real
  coordinate by a `μ`-almost everywhere measurable and nonzero factor is such a change
  of variable.
* `Filter.EventuallyEq.ae_ae_eq_comp_div_prod` and
  `Filter.EventuallyEq.ae_ae_eq_inv_mul_comp_div_prod`: under the same hypotheses,
  dividing the real coordinate preserves product-almost everywhere equality, including
  when both sides are weighted by the inverse factor.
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

/-- For an s-finite measure `μ`, dividing the real coordinate by an almost everywhere measurable
and nonzero factor depending on the second coordinate pulls back null sets of `volume.prod μ`
to null sets. -/
theorem AEMeasurable.quasiMeasurePreserving_div_prod [SFinite μ] {c : α → ℝ}
    (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × α => (p.1 / c p.2, p.2)) (volume.prod μ)
      (volume.prod μ) := by
  refine (measurable_fst.aemeasurable.div (hc.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd)).quasiMeasurePreserving_prodMk_snd_of_left
      (f := fun p : ℝ × α => p.1 / c p.2) ?_
  filter_upwards [hc0] with a ha
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)

/-- If `μ` is s-finite and `c` is `μ`-almost everywhere measurable and nonzero, functions equal
almost everywhere for `volume.prod μ` agree after division of the real coordinate by `c a`, for
Lebesgue-almost every real coordinate and `μ`-almost every `a`. -/
theorem Filter.EventuallyEq.ae_ae_eq_comp_div_prod [SFinite μ] {β : Type*} {c : α → ℝ}
    {f g : ℝ × α → β} (h : f =ᵐ[volume.prod μ] g) (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    ∀ᵐ x : ℝ, (fun a => f (x / c a, a)) =ᵐ[μ] fun a => g (x / c a, a) :=
  Measure.ae_ae_of_ae_prod ((hc.quasiMeasurePreserving_div_prod hc0).ae_eq_comp h)

/-- Under the hypotheses of `ae_ae_eq_comp_div_prod`, the section equality also holds
after weighting both functions by the inverse of the divisor. -/
theorem Filter.EventuallyEq.ae_ae_eq_inv_mul_comp_div_prod [SFinite μ] {c : α → ℝ}
    {f g : ℝ × α → ℝ} (h : f =ᵐ[volume.prod μ] g) (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    ∀ᵐ x : ℝ, (fun a => (c a)⁻¹ * f (x / c a, a)) =ᵐ[μ] fun a => (c a)⁻¹ * g (x / c a, a) := by
  filter_upwards [h.ae_ae_eq_comp_div_prod hc hc0] with x hx
  exact hx.mono fun a ha => congrArg ((c a)⁻¹ * ·) ha
