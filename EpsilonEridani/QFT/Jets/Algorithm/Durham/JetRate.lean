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

As a function of a positive cut `b`, each `n`-jet rate of the exclusive Durham algorithm in the
`E` scheme is the indicator of an interval between resolution scales. The rate for `k + 1` jets,
with `0 < k`, is one exactly when `b` exceeds the resolution `Frame.durhamResolution` for `k + 1`
jets and is at most the resolution for `k` jets. The one-jet rate has no upper limit on the cut.
These intervals are disjoint and cover the positive cuts because the resolution does not increase
with the number of jets (`Frame.antitone_durhamResolution`).

The resolution for `k` jets is the largest of the merge scales down to `k` jets. It is the scale of
the last of these merges when the merge scales of the event are non-decreasing, and the rate is then
the indicator that the cut lies between two consecutive merge scales. In the `E` scheme the merge
scales can decrease (`Frame.Witness.not_isMergeMonotone_durhamDist_eScheme_restFrameFour`), so this
form carries the ordering of the scales as a hypothesis.

As in `Frame.jetMultiplicity_durhamMeasure_le_iff`, no pair distance below the cut may be tied at a
state reachable from the event, so that the jets are a function of the event. The sum rule
`sum_Icc_jetRate_eq_one` does not need this.

## Main statements

* `Frame.sum_range_succ_jetRate_durhamMeasure`: the rates for at most `k` jets sum to the indicator
  that the cut exceeds the resolution for `k` jets.
* `Frame.jetRate_add_one_durhamMeasure` and `Frame.jetRate_one_durhamMeasure`: the rates as
  indicators of intervals between resolution scales.
* `Frame.jetRate_add_one_durhamMeasure_of_sortedLE`: the rates as indicators of intervals between
  consecutive merge scales, for an event with non-decreasing merge scales.
* `Frame.jetRate_add_one_durhamMeasure_of_card_eq`: for an event of `k + 1` particles, the rate for
  `k + 1` jets is the indicator that the cut is at most the first merge scale. For three particles
  this scale is `y₂₃`.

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

/-- At a positive cut with no pair ties below it, the Durham rates for at most `k` jets, with
`0 < k`, sum to the indicator that the cut exceeds the resolution for `k` jets. -/
theorem sum_range_succ_jetRate_durhamMeasure (hk : 0 < k) (hb : 0 < b)
    (hsep : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    ∑ n ∈ Finset.range (k + 1), jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) n s =
      (Set.Ioi (F.durhamResolution hg hs Q2 hQ2 k s)).indicator 1 b := by
  have hmin : min s.card 1 ≤ k := (min_le_right _ _).trans hk
  simp [sum_range_succ_jetRate, F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 hb hsep, hmin,
    Set.indicator_apply]

/-- At a positive cut with no pair ties below it, the Durham rate for `k + 1` jets, with `0 < k`,
is the indicator that the cut lies above the resolution for `k + 1` jets and at or below the
resolution for `k` jets. -/
theorem jetRate_add_one_durhamMeasure (hk : 0 < k) (hb : 0 < b)
    (hsep : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (k + 1) s =
      (Set.Ioc (F.durhamResolution hg hs Q2 hQ2 (k + 1) s)
        (F.durhamResolution hg hs Q2 hQ2 k s)).indicator 1 b := by
  have hle := F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 (k := k) hb hsep
  have hle' := F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 (k := k + 1) hb hsep
  have hiff : jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s = k + 1 ↔
      b ∈ Set.Ioc (F.durhamResolution hg hs Q2 hQ2 (k + 1) s)
        (F.durhamResolution hg hs Q2 hQ2 k s) := by
    rw [Set.mem_Ioc, ← not_lt]
    grind
  simp only [jetRate_def, hiff, Set.indicator_apply, Pi.one_apply]

/-- At a positive cut with no pair ties below it, the Durham one-jet rate of a nonempty event is
the indicator that the cut exceeds the resolution for one jet. -/
theorem jetRate_one_durhamMeasure (hs₀ : s ≠ 0) (hb : 0 < b)
    (hsep : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) 1 s =
      (Set.Ioi (F.durhamResolution hg hs Q2 hQ2 1 s)).indicator 1 b := by
  rw [← F.sum_range_succ_jetRate_durhamMeasure hg hs Q2 hQ2 one_pos hb hsep,
    Finset.sum_range_succ, Finset.sum_range_one, jetRate_zero_of_ne_zero hs₀, zero_add]

/-- For an event with non-decreasing merge scales, the Durham rate for `k + 1` jets, with `0 < k`,
at a positive cut with no pair ties below it is the indicator that the cut lies above the scale of
the merge to `k + 1` jets and at or below the scale of the merge to `k` jets. -/
theorem jetRate_add_one_durhamMeasure_of_sortedLE (hk : 0 < k) (hb : 0 < b)
    (hsort : (F.durhamMergeScales hg hs Q2 hQ2 s).SortedLE)
    (hsep : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (k + 1) s =
      (Set.Ioc (F.durhamMergeScale hg hs Q2 hQ2 (k + 1) s)
        (F.durhamMergeScale hg hs Q2 hQ2 k s)).indicator 1 b := by
  rw [F.jetRate_add_one_durhamMeasure hg hs Q2 hQ2 hk hb hsep,
    F.durhamMergeScale_eq_durhamResolution_of_sortedLE hg hs Q2 hQ2 hk hsort,
    F.durhamMergeScale_eq_durhamResolution_of_sortedLE hg hs Q2 hQ2 k.succ_pos hsort]

/-- For an event of `k + 1` particles, with `0 < k`, the Durham rate for `k + 1` jets at a positive
cut with no pair ties below it is the indicator that the cut is at most the scale of the first
merge. For `k = 2` this scale is `Frame.durhamY23`. -/
theorem jetRate_add_one_durhamMeasure_of_card_eq (hk : 0 < k) (hcard : s.card = k + 1) (hb : 0 < b)
    (hsep : ∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetRate (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (k + 1) s =
      (Set.Iic (F.durhamMergeScale hg hs Q2 hQ2 k s)).indicator 1 b := by
  rw [F.jetRate_add_one_durhamMeasure hg hs Q2 hQ2 hk hb hsep,
    F.durhamResolution_eq_zero_of_card_le hg hs Q2 hQ2 hcard.le,
    F.durhamMergeScale_eq_durhamResolution_of_card_eq_add_one hg hs Q2 hQ2 hcard]
  simp [Set.indicator_apply, hb]

end Frame

end EpsilonEridani.QFT.Jets
