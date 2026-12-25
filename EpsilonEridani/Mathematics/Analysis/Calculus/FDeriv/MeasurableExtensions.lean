/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of a parameter derivative from nearby measurability

Tau Ceti's `TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt` makes the derivative in a
parameter `θ` of a family of functions `f s` almost everywhere strongly measurable when every
member `f s` is. A difference quotient at `θ` only involves members `f s` with `s` near `θ`, so
measurability of the members near `θ` is enough. This file records that local form, the
fixed-measure counterpart of `TauCeti.aestronglyMeasurable_of_hasDerivAt_Ioi`. It provides the
measurability of the derivative required by Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, from the measurability of the integrands
that it already requires near `θ`.

## Main statements

* `EpsilonEridani.aestronglyMeasurable_of_hasDerivAt`: if the members `f s` are almost everywhere
  strongly measurable for `s` near `θ`, and almost every `s ↦ f s x` has derivative `g x` at
  `θ`, then `g` is almost everywhere strongly measurable.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace EpsilonEridani

/-- A derivative `g` in the parameter at `θ` of a family of functions `f s` is almost everywhere
strongly measurable if the members `f s` are for `s` near `θ`. -/
theorem aestronglyMeasurable_of_hasDerivAt {𝕜 α F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace α] {μ : Measure α}
    {f : 𝕜 → α → F} {g : α → F} {θ : 𝕜} (hm : ∀ᶠ s in 𝓝 θ, AEStronglyMeasurable (f s) μ)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun s ↦ f s x) (g x) θ) :
    AEStronglyMeasurable g μ := by
  classical
  -- Replace the members away from `θ` by `f θ`; this leaves every `s ↦ f s x` unchanged near `θ`.
  obtain ⟨t, ht, htm⟩ := eventually_iff_exists_mem.1 hm
  let G : 𝕜 → α → F := t.piecewise f fun _ ↦ f θ
  have hG (s : 𝕜) : AEStronglyMeasurable (G s) μ := by
    by_cases hs : s ∈ t
    · simpa only [G, piecewise_eq_of_mem _ _ _ hs] using htm s hs
    · simpa only [G, piecewise_eq_of_notMem _ _ _ hs] using htm θ (mem_of_mem_nhds ht)
  have hD : ∀ᵐ x ∂μ, HasDerivAt (fun s ↦ G s x) (g x) θ := by
    filter_upwards [hd] with x hx
    refine hx.congr_of_eventuallyEq ?_
    filter_upwards [ht] with s hs
    simp only [G, piecewise_eq_of_mem _ _ _ hs]
  refine (TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt (f := G) hG
    (hD.mono fun _ h ↦ h.differentiableAt)).congr ?_
  exact hD.mono fun _ h ↦ h.deriv

end EpsilonEridani
