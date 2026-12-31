/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Weak derivatives of functions of one real variable

TauCeti's weak derivative `TauCeti.HasWeakLineDerivOn` is directional. This file gives its relation
to `HasDerivAt` for functions on the real line, where the direction is `1`.

## Main results

* `hasWeakLineDerivOn_of_hasDerivAt`: a derivative at every point of an open set is a weak
  derivative there as soon as it is locally integrable.
-/

public section

namespace EpsilonEridani

open MeasureTheory TauCeti
open TopologicalSpace (Opens)

/-- **A derivative on the real line is a weak derivative.** If `u` has derivative `u' x` at every
point `x` of the open set `Ω ⊆ ℝ`, and `u'` is locally integrable on `Ω`, then `u'` is a weak
derivative of `u` on `Ω`. Local integrability of `u` is automatic, since `u` is continuous on `Ω`;
that of `u'` is necessary, since it is part of `TauCeti.HasWeakLineDerivOn`. -/
theorem hasWeakLineDerivOn_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure ℝ} [μ.IsAddHaarMeasure] {Ω : Opens ℝ} {u u' : ℝ → F}
    (hu' : LocallyIntegrableOn u' Ω μ) (h : ∀ x ∈ Ω, HasDerivAt u (u' x) x) :
    HasWeakLineDerivOn μ Ω u u' 1 :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    (ContinuousOn.locallyIntegrableOn (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      Ω.isOpen.measurableSet) hu'
    fun x hx => by simpa using (h x hx).hasFDerivAt.hasLineDerivAt 1

end EpsilonEridani
