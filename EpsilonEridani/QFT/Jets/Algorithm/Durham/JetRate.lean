/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Durham.Basic
public import EpsilonEridani.QFT.Jets.Algorithm.JetRate

/-!
# The Durham `n`-jet rates and the resolution scales

As a function of a positive cut `b`, each positive-jet rate of a nonempty event in the exclusive
Durham algorithm of the `E` scheme is the indicator of an interval between resolution scales.
The rate for `k + 1` jets, with `0 < k`, is one exactly when `b` exceeds the resolution
`Frame.durhamResolution` for `k + 1` jets and is at most the resolution for `k` jets. The one-jet
rate has no upper limit on the cut. These intervals are disjoint and cover the positive cuts
because the resolution does not increase with the number of jets
(`Frame.antitone_durhamResolution`). An empty event has no jets at any cut: its zero-jet rate is
one and every other rate vanishes.

The resolution for `k` jets is the largest of the merge scales down to `k` jets. It is the scale of
the last of these merges when the merge scales of the event are non-decreasing, and the rate is then
the indicator that the cut lies between two consecutive merge scales. In the `E` scheme the merge
scales can decrease (`Frame.Witness.not_isMergeMonotone_durhamDist_eScheme_restFrameFour`), so this
form carries the ordering of the scales as a hypothesis.

As in `Frame.jetMultiplicity_durhamMeasure_le_iff`, the interval form of the rate for `k + 1` jets
assumes that all minimizing pairs below the cut recombine identically at every state with more than
`k + 1` pseudojets reachable from the event. Ties at larger pair distances do not affect the choice
of merge, and ties among at most `k + 1` pseudojets do not affect whether the event has at most `k`
jets. The rate `Frame.jetRate_add_one_durhamMeasure_of_card_eq_add_one` needs no such assumption,
and neither does the sum rule `sum_Icc_jetRate_eq_one`.

## Main statements

* `Frame.sum_range_succ_jetRate_durhamMeasure`: the rates for at most `k` jets sum to the indicator
  that the cut exceeds the resolution for `k` jets.
* `Frame.jetRate_add_one_durhamMeasure` and `Frame.jetRate_one_durhamMeasure`: the rates as
  indicators of intervals between resolution scales.
* `Frame.jetRate_add_one_durhamMeasure_of_sortedLE`: the rates as indicators of intervals between
  consecutive merge scales, for an event with non-decreasing merge scales.
* `Frame.jetRate_add_one_durhamMeasure_of_card_eq_add_one`: for an event of `k + 1`
  particles, the rate for `k + 1` jets is the indicator that the cut is at most the first merge
  scale, at every cut and without assumptions on ties. For three particles this scale is `y₂₃`.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
-/

public section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Relation

namespace Frame

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)
  {s : Multiset V} {k : ℕ} {b : ℝ}

/-- At a positive cut, if all minimizing pairs below the cut recombine identically at every state
with more than `k + 1` pseudojets reachable from the event, the Durham rates for at most `k` jets,
with `0 < k`, sum to the indicator that the cut exceeds the resolution for `k` jets. -/
theorem sum_range_succ_jetRate_durhamMeasure (hk : 0 < k) (hb : 0 < b)
    (huniq : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) :
    ∑ n ∈ Finset.range (k + 1), jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) n s =
      (Set.Ioi (F.durhamResolution hg hs Q2 hQ2 k s)).indicator 1 b := by
  have hmin : min s.card 1 ≤ k := (min_le_right _ _).trans hk
  simp [sum_range_succ_jetRate, F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 hb huniq, hmin,
    Set.indicator_apply]

/-- At a positive cut, if all minimizing pairs below the cut recombine identically at every state
with more than `k + 1` pseudojets reachable from the event, the Durham rate for `k + 1` jets, with
`0 < k`, is the indicator that the cut lies above the resolution for `k + 1` jets and at or below
the resolution for `k` jets. -/
theorem jetRate_add_one_durhamMeasure (hk : 0 < k) (hb : 0 < b)
    (huniq : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (k + 1) s =
      (Set.Ioc (F.durhamResolution hg hs Q2 hQ2 (k + 1) s)
        (F.durhamResolution hg hs Q2 hQ2 k s)).indicator 1 b := by
  have hle := F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 (k := k) hb huniq
  have hle' := F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 (k := k + 1) hb
    fun u hu hcard => huniq u hu (by omega)
  have hiff : jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s = k + 1 ↔
      b ∈ Set.Ioc (F.durhamResolution hg hs Q2 hQ2 (k + 1) s)
        (F.durhamResolution hg hs Q2 hQ2 k s) := by
    rw [Set.mem_Ioc, ← not_lt]
    grind
  simp only [jetRate_def, hiff, Set.indicator_apply, Pi.one_apply]

/-- At a positive cut, if all minimizing pairs below the cut recombine identically at every state
with more than two pseudojets reachable from the event, the Durham one-jet rate of a nonempty event
is the indicator that the cut exceeds the resolution for one jet. -/
theorem jetRate_one_durhamMeasure (hs₀ : s ≠ 0) (hb : 0 < b)
    (huniq : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      2 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) 1 s =
      (Set.Ioi (F.durhamResolution hg hs Q2 hQ2 1 s)).indicator 1 b := by
  rw [← F.sum_range_succ_jetRate_durhamMeasure hg hs Q2 hQ2 one_pos hb huniq,
    Finset.sum_range_succ, Finset.sum_range_one, jetRate_zero_of_ne_zero hs₀, zero_add]

/-- For an event with non-decreasing merge scales, at a positive cut, if all minimizing pairs below
the cut recombine identically at every state with more than `k + 1` pseudojets reachable from the
event, the Durham rate for `k + 1` jets, with `0 < k`, is the indicator that the cut lies above the
scale of the merge to `k + 1` jets and at or below the scale of the merge to `k` jets. -/
theorem jetRate_add_one_durhamMeasure_of_sortedLE (hk : 0 < k) (hb : 0 < b)
    (hsort : (F.durhamMergeScales hg hs Q2 hQ2 s).SortedLE)
    (huniq : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (k + 1) s =
      (Set.Ioc (F.durhamMergeScale hg hs Q2 hQ2 (k + 1) s)
        (F.durhamMergeScale hg hs Q2 hQ2 k s)).indicator 1 b := by
  rw [F.jetRate_add_one_durhamMeasure hg hs Q2 hQ2 hk hb huniq,
    F.durhamMergeScale_eq_durhamResolution_of_sortedLE hg hs Q2 hQ2 hk hsort,
    F.durhamMergeScale_eq_durhamResolution_of_sortedLE hg hs Q2 hQ2 k.succ_pos hsort]

/-- For an event of `k + 1` particles, with `0 < k`, the Durham rate for `k + 1` jets at a cut `b`
is the indicator that the cut is at most the scale of the first merge, the minimum pair distance
of the event; for three particles this scale is `Frame.durhamY23`. The rate tests only whether
any pair distance lies below the cut, so it holds at every cut and needs no assumption on
ties. -/
theorem jetRate_add_one_durhamMeasure_of_card_eq_add_one (hk : 0 < k) (hcard : s.card = k + 1) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (k + 1) s =
      (Set.Iic (F.durhamMergeScale hg hs Q2 hQ2 k s)).indicator 1 b := by
  obtain ⟨⟨a₁, a₂, r₁, hr₁, heq⟩, hmin⟩ :=
    F.isLeast_durhamMergeScale_of_card_eq_add_one hg hs Q2 hQ2 hk hcard
  have hiff : jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s = k + 1 ↔
      b ≤ F.durhamMergeScale hg hs Q2 hQ2 k s := by
    rw [← hcard, jetMultiplicity_eq_card_iff (by simp)]
    simp only [durhamMeasure_pairDist, WithTop.coe_le_coe]
    exact ⟨fun h => heq ▸ h a₁ a₂ r₁ hr₁, fun h c d r hr => h.trans (hmin ⟨c, d, r, hr, rfl⟩)⟩
  simp only [jetRate_def, hiff, Set.indicator_apply, Pi.one_apply, Set.mem_Iic]

end Frame

end EpsilonEridani.QFT.Jets
