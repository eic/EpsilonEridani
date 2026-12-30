/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Shower.Emission.Process
public import EpsilonEridani.QFT.Shower.Veto
public import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# The kernel of the first emission

As the hard scale varies, the laws of the first emission scale of the emission process form the
kernel `thinnedKernel K K`, the proposal step of the veto algorithm. The rate is assumed measurable
and integrable on every bounded interval. For a rate non-negative below `T` whose integral diverges
as the scale falls, the value of the kernel at `T` is the law of the first emission
(`thinnedKernel_self_eq_map_poissonLaw`). For a non-negative rate with that divergence it is a
Markov kernel (`EpsilonEridani.QFT.Shower.isMarkovKernel_thinnedKernel_self`).

## Main results

* `EpsilonEridani.QFT.Shower.thinnedKernel_self_eq_map_poissonLaw`: the proposal step of the veto
  algorithm is the law of the first emission scale.
-/

public section

open MeasureTheory Measure Filter

namespace EpsilonEridani

namespace QFT

namespace Shower

/-- **The kernel from the hard scale to the first emission scale.** For a measurable,
locally integrable rate, non-negative below `T`, whose integral diverges as the scale falls, the
value at `T` of `thinnedKernel K K` is the law of the first emission scale of the emission process
below `T`, realised on Tau Ceti's sampling law of that process. -/
theorem thinnedKernel_self_eq_map_poissonLaw {K : ℝ → ℝ} {T : ℝ} (hKm : Measurable K)
    (hKi : ∀ a b, IntervalIntegrable K volume a b) (hK0 : ∀ t < T, 0 ≤ K t)
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    thinnedKernel K K T =
      (emissionIntensity K T).poissonLaw.map fun μ => (μ.lastOccurrenceTime T).toReal := by
  rw [thinnedKernel_self hKm hKi]
  exact (hasLaw_toReal_lastOccurrenceTime hK0 hdiv
    (isPoissonRandomMeasure_poissonLaw (emissionIntensity K T))).map_eq.symm

end Shower

end QFT

end EpsilonEridani
