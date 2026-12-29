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
in the split event recombines to the original event. For an interior split fraction, the parent
must have zero energy or nonzero spatial norm. The comparison uses
`Frame.durhamMergeScales_eq_of_clusterHistory`: at arbitrarily large cuts, minimizing pairs below
the cut must recombine identically in every reachable unsplit state. The single-scale result
requires this uniqueness only before the merge whose scale is reported, including for `y₂₃`.
The low-multiplicity result `Frame.durhamMergeScale_smul_cons_one_sub_smul_cons` also covers
events where the merge to the target jet count exists only after the split.
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Relation

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

/-- An exact collinear splitting in an event with at most `k` particles leaves the Durham
merge scale for positive `k` unchanged. At an interior split fraction the parent must have
zero energy or nonzero spatial norm. -/
theorem durhamMergeScale_smul_cons_one_sub_smul_cons {r : Multiset V} {k : ℕ}
    (hk : 0 < k) (h : r.card ≤ k - 1) {p : V}
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < z ∧ z < 1 → F.energy p = 0 ∨ F.spatialNorm p ≠ 0) :
    F.durhamMergeScale hg hs Q2 hQ2 k (z • p ::ₘ (1 - z) • p ::ₘ r) =
      F.durhamMergeScale hg hs Q2 hQ2 k (p ::ₘ r) := by
  have hcons : (p ::ₘ r).card ≤ k := by simp; omega
  rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hcons]
  by_cases hcard : r.card = k - 1
  · have hsplit : (z • p ::ₘ (1 - z) • p ::ₘ r).card = k + 1 := by
      simp only [Multiset.card_cons]
      omega
    exact le_antisymm ((F.isLeast_durhamMergeScale_of_card_eq_add_one hg hs Q2 hQ2 hk hsplit).2
      ⟨_, _, r, rfl, (F.durhamDist_smul_one_sub_smul Q2 hz hp).symm⟩)
      (F.durhamMergeScale_nonneg hg hs Q2 hQ2 k _)
  · have hsplit : (z • p ::ₘ (1 - z) • p ::ₘ r).card ≤ k := by
      simp only [Multiset.card_cons]
      omega
    exact F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hsplit

/-- An exact collinear splitting in an event with at most two particles leaves the Durham
three-to-two scale unchanged. At an interior split fraction the parent must have zero energy
or nonzero spatial norm. -/
theorem durhamY23_smul_cons_one_sub_smul_cons {r : Multiset V} (h : r.card ≤ 1) {p : V}
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < z ∧ z < 1 → F.energy p = 0 ∨ F.spatialNorm p ≠ 0) :
    F.durhamY23 hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ r) =
      F.durhamY23 hg hs Q2 hQ2 (p ::ₘ r) :=
  F.durhamMergeScale_smul_cons_one_sub_smul_cons hg hs Q2 hQ2 (by decide) h hz hp

/-- A collinear split prepends zero to the Durham merge scales if every zero-distance pair
recombines to the original event. At an interior split fraction the parent must have zero energy
or nonzero spatial norm. At arbitrarily large cuts, minimizing pairs below the cut must recombine
identically at every reachable unsplit state. -/
theorem durhamMergeScales_smul_cons_one_sub_smul_cons_eq_zero_cons {p : V} {s : Multiset V}
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < z ∧ z < 1 → F.energy p = 0 ∨ F.spatialNorm p ≠ 0)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      F.durhamDist Q2 c d = 0 → (c + d) ::ₘ r = p ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamMergeScales hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s) =
      0 :: F.durhamMergeScales hg hs Q2 hQ2 (p ::ₘ s) := by
  have hzero := F.durhamDist_smul_one_sub_smul Q2 hz hp
  simpa only [hzero, smul_add_one_sub_smul] using
    F.durhamMergeScales_cons_cons_of_minPair_of_mergeUnique_of_frequently_isMinPairMergeUnique
      hg hs Q2 hQ2 (a := z • p) (b := (1 - z) • p) (s := s)
      (fun c d _ _ => by rw [hzero]; exact F.durhamDist_nonneg hg hs hQ2 c d)
      (by simpa only [hzero, smul_add_one_sub_smul] using hmerge)
      (by simpa only [smul_add_one_sub_smul] using huniq)

/-- A collinear split preserves the Durham merge scale for `k` jets if all zero-distance pairs
recombine to the original event. For an interior split fraction, the parent must have zero energy
or nonzero spatial norm. At arbitrarily large cuts, minimizing pairs below the cut must recombine
identically in every reachable unsplit state with more than `k + 1` pseudojets. -/
theorem durhamMergeScale_smul_cons_one_sub_smul_cons_of_frequently_isMinPairMergeUnique
    {p : V} {s : Multiset V}
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < z ∧ z < 1 → F.energy p = 0 ∨ F.spatialNorm p ≠ 0)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      F.durhamDist Q2 c d = 0 → (c + d) ::ₘ r = p ::ₘ s)
    (k : ℕ) (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u → k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamMergeScale hg hs Q2 hQ2 k (z • p ::ₘ (1 - z) • p ::ₘ s) =
      F.durhamMergeScale hg hs Q2 hQ2 k (p ::ₘ s) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  by_cases hcard : s.card ≤ k - 1
  · exact F.durhamMergeScale_smul_cons_one_sub_smul_cons hg hs Q2 hQ2 hk hcard hz hp
  have hzero := F.durhamDist_smul_one_sub_smul Q2 hz hp
  let before := F.durhamMergeScales hg hs Q2 hQ2 (p ::ₘ s)
  let after := F.durhamMergeScales hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s)
  have hsplit := F.eventually_exists_clusterHistory_tail_durhamMergeScales_of_minPair_of_mergeUnique
    hg hs Q2 hQ2 (a := z • p) (b := (1 - z) • p)
    (fun c d _ _ => by rw [hzero]; exact F.durhamDist_nonneg hg hs hQ2 c d)
    (by simpa only [hzero, smul_add_one_sub_smul] using hmerge)
  simp only [hzero, smul_add_one_sub_smul] at hsplit
  have hbefore := F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 (p ::ₘ s)
  obtain ⟨cut, huniq', ⟨hscales, t, ht, hterm⟩, u, hu, hut, _⟩ :=
    (huniq.and_eventually (hsplit.and hbefore)).exists
  have hpre : after.tail.take ((p ::ₘ s).card - k) = before.take ((p ::ₘ s).card - k) := by
    simpa only [ClusterState.init_pseudojets] using
      ClusterHistory.take_scales_eq_of_isMinPairMergeUnique k (by simp) huniq' ht hterm hu hut
  have hcard' : k < (p ::ₘ s).card := by simp only [Multiset.card_cons]; omega
  have hcardSplit : (z • p ::ₘ (1 - z) • p ::ₘ s).card = (p ::ₘ s).card + 1 := by simp
  have hindex : (p ::ₘ s).card - (k + 1) < (p ::ₘ s).card - k := by omega
  have hentry := congrArg (fun l : List ℝ => l[(p ::ₘ s).card - (k + 1)]?) hpre
  simp only [List.getElem?_take_of_lt hindex] at hentry
  have hshift : (p ::ₘ s).card + 1 - (k + 1) = ((p ::ₘ s).card - (k + 1)) + 1 := by omega
  rw [durhamMergeScale_def, durhamMergeScale_def, hcardSplit,
    ite_eq_left ⟨hk, hcard'.trans (Nat.lt_succ_self _)⟩, ite_eq_left ⟨hk, hcard'⟩, hshift]
  have hafter : after = 0 :: after.tail := hscales
  rw [show F.durhamMergeScales hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s) = after from rfl,
    hafter, List.getElem?_cons_succ, hentry]

/-- A collinear split preserves the Durham three-to-two scale if all zero-distance pairs
recombine to the original event. For an interior split fraction, the parent must have zero energy
or nonzero spatial norm. At arbitrarily large cuts, minimizing pairs below the cut must recombine
identically in every reachable unsplit state with more than three pseudojets. -/
theorem durhamY23_smul_cons_one_sub_smul_cons_of_frequently_isMinPairMergeUnique
    {p : V} {s : Multiset V}
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < z ∧ z < 1 → F.energy p = 0 ∨ F.spatialNorm p ≠ 0)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      F.durhamDist Q2 c d = 0 → (c + d) ::ₘ r = p ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u → 3 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamY23 hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s) =
      F.durhamY23 hg hs Q2 hQ2 (p ::ₘ s) :=
  F.durhamMergeScale_smul_cons_one_sub_smul_cons_of_frequently_isMinPairMergeUnique
    hg hs Q2 hQ2 hz hp hmerge 2 huniq

end EpsilonEridani.QFT.Jets.Frame
