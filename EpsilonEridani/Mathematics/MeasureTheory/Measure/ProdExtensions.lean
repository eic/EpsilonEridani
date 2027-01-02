/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Changes of variable on product measures

* `quasiMeasurePreserving_prod_fiberwise`: a jointly almost everywhere measurable map
  changing the first coordinate pulls back product null sets to null sets if it is
  quasi-measure-preserving on almost every fiber.
* `quasiMeasurePreserving_div_prod`: for an s-finite measure `μ`, division of the real
  coordinate by a `μ`-almost everywhere measurable and nonzero factor is such a change
  of variable.
* `ae_ae_eq_comp_div_prod` and `ae_ae_eq_inv_mul_comp_div_prod`: under the same hypotheses,
  product-almost everywhere equality survives division of the real coordinate, with or
  without the inverse factor as a weight.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For s-finite measures `μ`, `ν`, and `ρ`, a family that changes the first coordinate of a
product is quasi-measure-preserving if it is jointly almost everywhere measurable and
quasi-measure-preserving on almost every fiber. -/
theorem quasiMeasurePreserving_prod_fiberwise {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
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
theorem quasiMeasurePreserving_div_prod [SFinite μ] {c : α → ℝ} (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × α => (p.1 / c p.2, p.2)) (volume.prod μ)
      (volume.prod μ) := by
  refine quasiMeasurePreserving_prod_fiberwise
    (measurable_fst.aemeasurable.div (hc.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)) ?_
  filter_upwards [hc0] with a ha
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)

/-- If `μ` is s-finite and `c` is `μ`-almost everywhere measurable and nonzero, functions equal
almost everywhere for `volume.prod μ` agree after division of the real coordinate by `c a`, for
Lebesgue-almost every real coordinate and `μ`-almost every `a`. -/
theorem ae_ae_eq_comp_div_prod [SFinite μ] {β : Type*} {c : α → ℝ} (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) {f g : ℝ × α → β} (h : f =ᵐ[volume.prod μ] g) :
    ∀ᵐ x : ℝ, (fun a => f (x / c a, a)) =ᵐ[μ] fun a => g (x / c a, a) :=
  Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_div_prod hc hc0).ae_eq_comp h)

/-- Under the hypotheses of `ae_ae_eq_comp_div_prod`, the section equality also holds
after weighting both functions by the inverse of the divisor. -/
theorem ae_ae_eq_inv_mul_comp_div_prod [SFinite μ] {c : α → ℝ} (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) {f g : ℝ × α → ℝ} (h : f =ᵐ[volume.prod μ] g) :
    ∀ᵐ x : ℝ, (fun a => (c a)⁻¹ * f (x / c a, a)) =ᵐ[μ] fun a => (c a)⁻¹ * g (x / c a, a) := by
  filter_upwards [ae_ae_eq_comp_div_prod hc hc0 h] with x hx
  exact hx.mono fun a ha => congrArg ((c a)⁻¹ * ·) ha

end EpsilonEridani
