/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.LargeX
public import EpsilonEridani.QFT.Factorization.Convolution.Strip
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrability.BasicExtensions
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# The large-`x` exponent and convergence of the Mellin transform

A density with large-`x` exponent `β` (`PDF.HasLargeXExponent`) behaves as a positive multiple of
`(1 - x) ^ β` as `x → 1⁻`, so it is integrable near `1` exactly when `-1 < β`. The Mellin transform
on the unit interval therefore converges nowhere for `β ≤ -1`. For `-1 < β` the endpoint `x = 1` is
no obstruction, and the half-plane of convergence is set by the behaviour at small `x`.

The exponent describes the density only near `x = 1`. Away from the endpoints the hypothesis is
local integrability on the open interval `(0, 1)`.

## Main results

* `neg_one_lt_of_mellinDisConvergent_of_hasLargeXExponent`: a density with large-`x` exponent `β`
  and a Mellin transform convergent at some `N` has `-1 < β`.
* `mellinDisConvergent_iff_neg_one_lt_of_hasLargeXExponent`: for a density locally integrable on
  `(0, 1)` and `O(x ^ (-b))` as `x → 0⁺`, convergence at an `N` with `b < Re N` is equivalent to
  `-1 < β`.
-/

public section

open MeasureTheory Set Filter Asymptotics Topology
open EpsilonEridani.Particles.Parton.PDF

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

variable {f : ℝ → ℝ} {β : ℝ} {N : ℂ}

/-- **A convergent Mellin transform bounds the large-`x` exponent**: if `f` has large-`x` exponent
`β` and its Mellin transform converges at some index, then `-1 < β`. -/
theorem neg_one_lt_of_mellinDisConvergent_of_hasLargeXExponent (hβ : HasLargeXExponent f β)
    (h : MellinDisConvergent f N) : -1 < β :=
  integrableAtFilter_sub_rpow_nhdsLT_iff.1 <|
    hβ.isTheta.symm.isBigO.integrableAtFilter
      (Measurable.aestronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter
      h.integrableAtFilter_nhdsLT_one

/-- **Convergence of the Mellin transform from the large-`x` exponent**: let `f` be locally
integrable on the open interval `(0, 1)`, with `f x = O(x ^ (-b))` as `x → 0⁺` and large-`x`
exponent `β`. At every `N` with `b < Re N` its Mellin transform converges exactly when `-1 < β`. -/
theorem mellinDisConvergent_iff_neg_one_lt_of_hasLargeXExponent
    (hf : LocallyIntegrableOn f (Ioo 0 1)) {b : ℝ} (h0 : f =O[𝓝[>] 0] fun x => x ^ (-b))
    (hβ : HasLargeXExponent f β) (hN : b < N.re) : MellinDisConvergent f N ↔ -1 < β :=
  ⟨neg_one_lt_of_mellinDisConvergent_of_hasLargeXExponent hβ, fun h =>
    mellinDisConvergent_of_isBigO_rpow_of_isBigO_one_sub_rpow hf h0 h hβ.isTheta.isBigO hN⟩

end Convolution
end Factorization
end QFT
end EpsilonEridani
