/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Durham.Basic

/-!
# Collinear safety of the Durham merge scales

An exact collinear split prepends zero to the complete scale list if every zero-distance pair
in the split event recombines to the original event. The comparison uses
`Frame.durhamMergeScales_eq_of_clusterHistory`: at arbitrarily large cuts, every state reachable
from the unsplit event at that cut must have the same recombined state for all minimizing pairs
below the cut. The zero prefix preserves the merge scale for each target jet count, including
`y₂₃`. The low-multiplicity result `Frame.durhamMergeScale_smul_cons_one_sub_smul_cons` also
covers events where the merge to the target jet count exists only after the split.
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Relation

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

/-- An exact collinear splitting in an event with at most `k` particles leaves the Durham
merge scale for positive `k` unchanged if the split momentum has zero energy or nonzero
spatial norm. -/
theorem durhamMergeScale_smul_cons_one_sub_smul_cons {r : Multiset V} {k : ℕ}
    (hk : 0 < k) (h : r.card ≤ k - 1) {p : V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    F.durhamMergeScale hg hs Q2 hQ2 k (z • p ::ₘ (1 - z) • p ::ₘ r) =
      F.durhamMergeScale hg hs Q2 hQ2 k (p ::ₘ r) := by
  have hcons : (p ::ₘ r).card ≤ k := by simp; omega
  rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hcons]
  by_cases hcard : r.card = k - 1
  · have hsplit : (z • p ::ₘ (1 - z) • p ::ₘ r).card = k + 1 := by
      simp only [Multiset.card_cons]
      omega
    exact le_antisymm ((F.isLeast_durhamMergeScale_of_card_eq_add_one hg hs Q2 hQ2 hk hsplit).2
      ⟨_, _, r, rfl, (F.durhamDist_smul_one_sub_smul Q2 hp hz).symm⟩)
      (F.durhamMergeScale_nonneg hg hs Q2 hQ2 k _)
  · have hsplit : (z • p ::ₘ (1 - z) • p ::ₘ r).card ≤ k := by
      simp only [Multiset.card_cons]
      omega
    exact F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hsplit

/-- An exact collinear splitting in an event with at most two particles leaves the Durham
three-to-two scale unchanged if the split momentum has zero energy or nonzero spatial norm. -/
theorem durhamY23_smul_cons_one_sub_smul_cons {r : Multiset V} (h : r.card ≤ 1) {p : V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    F.durhamY23 hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ r) =
      F.durhamY23 hg hs Q2 hQ2 (p ::ₘ r) :=
  F.durhamMergeScale_smul_cons_one_sub_smul_cons hg hs Q2 hQ2 (by decide) h hp hz

/-- An exact collinear split of a parent with zero energy or nonzero spatial norm prepends
zero to the Durham merge scales if every zero-distance pair in the split event recombines to the
original event. At arbitrarily large cuts, all minimizing pairs below the cut must give the
same recombined state in every state reachable from the original event at that cut. -/
theorem durhamMergeScales_smul_cons_one_sub_smul_cons {p : V} {s : Multiset V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      F.durhamDist Q2 c d = 0 → (c + d) ::ₘ r = p ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamMergeScales hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s) =
      0 :: F.durhamMergeScales hg hs Q2 hQ2 (p ::ₘ s) := by
  have hzero := F.durhamDist_smul_one_sub_smul Q2 hp hz
  simpa only [hzero, smul_add_one_sub_smul] using
    F.durhamMergeScales_cons_cons_of_minPair hg hs Q2 hQ2
      (a := z • p) (b := (1 - z) • p) (s := s)
      (fun c d _ _ => by rw [hzero]; exact F.durhamDist_nonneg hg hs hQ2 c d)
      (by simpa only [hzero, smul_add_one_sub_smul] using hmerge)
      (by simpa only [smul_add_one_sub_smul] using huniq)

/-- The Durham merge scale for `k` jets is invariant under a collinear split of a parent
with zero energy or nonzero spatial norm when every zero-distance pair recombines to the original
event. At arbitrarily large cuts, all minimizing pairs below the cut must give the same
recombined state in every state reachable from the original event at that cut. -/
theorem durhamMergeScale_smul_cons_one_sub_smul_cons_of_frequently_isMinPairMergeUnique
    {p : V} {s : Multiset V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      F.durhamDist Q2 c d = 0 → (c + d) ::ₘ r = p ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets)
    (k : ℕ) :
    F.durhamMergeScale hg hs Q2 hQ2 k (z • p ::ₘ (1 - z) • p ::ₘ s) =
      F.durhamMergeScale hg hs Q2 hQ2 k (p ::ₘ s) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  by_cases hcard : s.card ≤ k - 1
  · exact F.durhamMergeScale_smul_cons_one_sub_smul_cons hg hs Q2 hQ2 hk hcard hp hz
  exact F.durhamMergeScale_eq_of_mergeScales_eq_zero_cons hg hs Q2 hQ2 (by simp)
    (F.durhamMergeScales_smul_cons_one_sub_smul_cons hg hs Q2 hQ2 hp hz hmerge huniq) k

/-- An exact collinear split preserves the Durham three-to-two scale if the parent has zero
energy or nonzero spatial norm and every zero-distance pair recombines to the original event.
At arbitrarily large cuts, all minimizing pairs below the cut must give the same recombined
state in every state reachable from the original event at that cut. -/
theorem durhamY23_smul_cons_one_sub_smul_cons_of_frequently_isMinPairMergeUnique
    {p : V} {s : Multiset V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      F.durhamDist Q2 c d = 0 → (c + d) ::ₘ r = p ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamY23 hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s) =
      F.durhamY23 hg hs Q2 hQ2 (p ::ₘ s) :=
  F.durhamMergeScale_smul_cons_one_sub_smul_cons_of_frequently_isMinPairMergeUnique
    hg hs Q2 hQ2 hp hz hmerge huniq 2

end EpsilonEridani.QFT.Jets.Frame
