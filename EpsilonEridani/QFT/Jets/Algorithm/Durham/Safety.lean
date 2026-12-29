/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Durham.Basic

/-!
# Collinear safety of the Durham merge scales

A separated closest pair contributes the first scale of a complete Durham history. The rest of
the list is the complete history of the recombined state, provided its reachable pair distances
are untied. For an exact collinear split at zero distance, this prepends zero to the original
list and leaves the scale of the merge from `k + 1` to `k` jets, in particular `y₂₃`, unchanged.
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Relation

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

/-- Merging a strictly closest pair removes precisely the first scale from the complete Durham
history, if there are arbitrarily large cuts with no reachable pair ties from the recombined
state. -/
theorem durhamMergeScales_cons_cons_of_pairDist_lt {a b : V} {s : Multiset V}
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      s(c, d) ≠ s(a, b) → F.durhamDist Q2 a b < F.durhamDist Q2 c d)
    (hsep : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init ((a + b) ::ₘ s)) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 cut) (↑cut) u.pseudojets) :
    F.durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s) =
      F.durhamDist Q2 a b :: F.durhamMergeScales hg hs Q2 hQ2 ((a + b) ::ₘ s) := by
  have hsplit := F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s)
  have hmerged := F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 ((a + b) ::ₘ s)
  obtain ⟨cut, hsep', hcut, ⟨t, h, ht, _⟩, u, hu, hut, _⟩ :=
    (hsep.and_eventually ((eventually_gt_atTop (F.durhamDist Q2 a b)).and
      (hsplit.and hmerged))).exists
  rw [ClusterState.init_def] at h
  obtain ⟨tail, hscales, htail⟩ := h.exists_cons_of_pairDist_lt ht
    (by simpa only [durhamMeasure_pairDist] using hpair)
    (fun _ _ => by simpa only [durhamMeasure_pairDist, durhamMeasure_beamDist] using hcut)
    (by simpa only [durhamMeasure_pairDist, WithTop.coe_lt_coe] using hcut)
  rw [eScheme_merge, ← ClusterState.init_def] at htail
  rw [hscales, htail.scales_eq_of_isPairTieFree (by simp) hsep' ht hu hut, durhamMeasure_pairDist]

/-- An exact collinear split prepends a zero to the Durham merge scales if the fragments are
the only unordered pair at zero distance and there are arbitrarily large cuts with no reachable
pair ties in the unsplit event. The split momentum must have nonzero spatial norm or zero
energy. -/
theorem durhamMergeScales_smul_cons_one_sub_smul_cons {p : V} {s : Multiset V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      s(c, d) ≠ s(z • p, (1 - z) • p) → 0 < F.durhamDist Q2 c d)
    (hsep : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 cut) (↑cut) u.pseudojets) :
    F.durhamMergeScales hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ s) =
      0 :: F.durhamMergeScales hg hs Q2 hQ2 (p ::ₘ s) := by
  have hzero := F.durhamDist_smul_one_sub_smul Q2 hp hz
  simpa only [hzero, smul_add_one_sub_smul] using
    F.durhamMergeScales_cons_cons_of_pairDist_lt hg hs Q2 hQ2
      (a := z • p) (b := (1 - z) • p) (s := s)
      (by simpa only [hzero] using hpair) (by simpa only [smul_add_one_sub_smul] using hsep)

/-- The Durham scale for `k` jets is invariant under a collinear split whose fragments merge
first at zero distance, if there are arbitrarily large cuts with no reachable pair ties in the
unsplit event. Taking `k = 2` gives collinear invariance of `durhamY23`. -/
theorem durhamMergeScale_smul_cons_one_sub_smul_cons_of_separated {p : V} {s : Multiset V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      s(c, d) ≠ s(z • p, (1 - z) • p) → 0 < F.durhamDist Q2 c d)
    (hsep : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init (p ::ₘ s)) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 cut) (↑cut) u.pseudojets) (k : ℕ) :
    F.durhamMergeScale hg hs Q2 hQ2 k (z • p ::ₘ (1 - z) • p ::ₘ s) =
      F.durhamMergeScale hg hs Q2 hQ2 k (p ::ₘ s) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  by_cases hcard : (z • p ::ₘ (1 - z) • p ::ₘ s).card ≤ k
  · have hsmall : (p ::ₘ s).card ≤ k := by
      simp only [Multiset.card_cons] at hcard ⊢
      omega
    rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hcard,
      F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hsmall]
  rw [durhamMergeScale_def, durhamMergeScale_def,
    F.durhamMergeScales_smul_cons_one_sub_smul_cons hg hs Q2 hQ2 hp hz hpair hsep]
  simp only [Multiset.card_cons] at hcard ⊢
  rw [ite_eq_left ⟨hk, by omega⟩]
  by_cases h : k < s.card + 1
  · have hindex : s.card + 1 + 1 - (k + 1) = (s.card + 1 - (k + 1)) + 1 := by omega
    rw [ite_eq_left ⟨hk, h⟩, hindex, List.getElem?_cons_succ]
  · have hindex : s.card + 1 + 1 - (k + 1) = 0 := by omega
    simp [h, hindex]

end EpsilonEridani.QFT.Jets.Frame
