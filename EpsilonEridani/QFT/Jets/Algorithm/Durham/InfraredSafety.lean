/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Durham.Basic
import EpsilonEridani.Mathematics.Data.List.TakeWhile
import EpsilonEridani.Mathematics.Order.Filter.Finite
import EpsilonEridani.QFT.Jets.Algorithm.MergeScale.Continuity

/-!
# The soft limit of Durham merge scales

Adding a soft momentum leaves the Durham merge scale to `k` jets unchanged in the limit
if the added momentum's energy tends to zero, momentum addition is continuous, and the initial
hard pair distances are positive. At a cut with beam distance equal to the cut, the canonical scale
prefix through the merge to `k` jets must lie below the cut. Every reachable hard state
with more than `k` pseudojets must have continuous pair distances at each pair of entries.
Each with more than `k + 1` must have the same recombined state for all minimizing pairs
below the cut.

When frame energy is continuous at zero and the hard pair distances are positive, every
minimizing pair contains the soft momentum and a hard partner for sufficiently small momenta
(`Frame.eventually_exists_hard_partner_of_forall_durhamDist_le`). The energy estimate also gives
`Frame.durhamMergeScale_cons_le_four_mul_energy_sq_div` in the low-multiplicity case.
`ClusterHistory.eventually_dist_getElem_lt` gives stability of a subsequent scale at an index
both histories record. The minimum may tie at the merge from `k + 1` to `k` pseudojets.

The Durham distance and the momentum-sum recombination used here are those of Catani,
Dokshitzer, Olsson, Turnock and Webber, Phys. Lett. B **269** (1991), 432–438.
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Relation Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

private theorem tendsto_soft_energy_bound {L : Filter V} (he : Tendsto F.energy L (𝓝 0)) :
    Tendsto (fun x : V => 4 * F.energy x ^ 2 / Q2) L (𝓝 0) := by
  simpa using ((he.pow 2).const_mul 4).div_const Q2

/-- Adding a soft momentum to a state of at most `k` particles sends the merge scale for `k`
jets to its value on the original state when the added momentum's energy tends to zero. -/
theorem tendsto_durhamMergeScale_cons {L : Filter V}
    {s : Multiset V} {k : ℕ} (h : s.card ≤ k) (he : Tendsto F.energy L (𝓝 0)) :
    Tendsto (fun a => F.durhamMergeScale hg hs Q2 hQ2 k (a ::ₘ s)) L
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 h]
  exact squeeze_zero (fun a => F.durhamMergeScale_nonneg hg hs Q2 hQ2 k _)
    (F.durhamMergeScale_cons_le_four_mul_energy_sq_div hg hs Q2 hQ2 h)
    (F.tendsto_soft_energy_bound Q2 he)

/-- Adding a soft momentum to a state of at most two particles sends `y₂₃` to its value
on the original state when the added momentum's energy tends to zero. -/
theorem tendsto_durhamY23_cons {L : Filter V}
    {s : Multiset V} (h : s.card ≤ 2) (he : Tendsto F.energy L (𝓝 0)) :
    Tendsto (fun a => F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s)) L
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons hg hs Q2 hQ2 h he

open Classical in
include hg hs hQ2 in
/-- Removing the soft first merge leaves a history on the event with its hard partner
replaced by the sum of the two momenta. -/
private theorem exists_soft_merge_tail {s : Multiset V} {x : V} {B : ℝ} {l : List ℝ}
    {t : ClusterState V}
    (hu : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)
      (.init (x ::ₘ s)) l t) (hl : l ≠ [])
    (hx : ∀ a b r, a ::ₘ b ::ₘ r = x ::ₘ s →
      (∀ c d r', c ::ₘ d ::ₘ r' = x ::ₘ s → F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d) →
      ∃ p R, p ::ₘ R = s ∧ s(a, b) = s(x, p)) :
    ∃ p ∈ s, ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)
      ⟨(x + p) ::ₘ s.erase p, 0⟩ l.tail t := by
  obtain ⟨a, b, r, ys, hr, hmin, _, hys, hy⟩ :=
    hu.exists_first_merge_of_cut_le_beamDist_of_ne_nil (fun _ _ => by simp)
      hl
  simp only [ClusterState.init_pseudojets] at hr hmin
  obtain ⟨p, R, hR, hpair⟩ := hx a b r hr (by simpa only [durhamMeasure_pairDist] using hmin)
  have hmerge : (a + b) ::ₘ r = (x + p) ::ₘ R := by
    simpa only [eScheme_merge] using
      (eScheme V).merge_cons_eq_merge_cons_of_sym2_eq (hr.trans (by rw [hR])) hpair
  have hp : p ∈ s := hR ▸ Multiset.mem_cons_self _ _
  have hR' : R = s.erase p := by rw [← hR, Multiset.erase_cons_head]
  rw [eScheme_merge, hmerge, hR'] at hy
  exact ⟨p, hp, by simpa only [hys, List.tail_cons, ClusterState.init_jets] using hy⟩

private theorem eventually_soft_energy_bound_lt_durhamDist {L : Filter V} {s : Multiset V}
    (he : Tendsto F.energy L (𝓝 0))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b) :
    ∀ᶠ x in L, ∀ a b r, a ::ₘ b ::ₘ r = s →
      4 * F.energy x ^ 2 / Q2 < F.durhamDist Q2 a b := by
  exact eventually_all_multiset_cons_cons.2 fun a b r hr =>
    (F.tendsto_soft_energy_bound Q2 he).eventually_lt_const (hpos a b r hr)

include hg hs hQ2 in
/-- Eventually as the added momentum's energy tends to zero, every minimizing pair consists of
that momentum and a hard partner, provided all hard pair distances are positive.
Ties among soft–hard pairs are allowed. -/
theorem eventually_exists_hard_partner_of_forall_durhamDist_le {L : Filter V} {s : Multiset V}
    (he : Tendsto F.energy L (𝓝 0))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b) :
    ∀ᶠ x in L, ∀ a b r, a ::ₘ b ::ₘ r = x ::ₘ s →
      (∀ c d r', c ::ₘ d ::ₘ r' = x ::ₘ s → F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d) →
      ∃ p R, p ::ₘ R = s ∧ s(a, b) = s(x, p) := by
  filter_upwards [F.eventually_soft_energy_bound_lt_durhamDist Q2 he hpos] with x hx a b r hr hmin
  rcases exists_sym2_eq_or_exists_cons_cons_eq_of_cons_eq hr with hsoft | ⟨t, ht⟩
  · exact hsoft
  have hle := (hmin x a (b ::ₘ t) (congrArg (x ::ₘ ·) ht)).trans
    (F.durhamDist_le_four_mul_energy_sq_div_left hg hs hQ2 x a)
  exact ((hx a b t ht).not_ge hle).elim

variable [TopologicalSpace V] [ContinuousAdd V]

-- The stability argument uses the history comparison in
-- `ClusterHistory.eventually_dist_getElem_lt`.
open Classical in
include hg hs hQ2 in
/-- One neighbourhood controls the scale in all histories after merging the soft momentum with
any hard partner, whenever those histories record the requested scale. -/
private theorem eventually_dist_getElem_lt_after_soft_merge {s : Multiset V} {k n : ℕ} {B : ℝ}
    (hB : ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
          ContinuousAt (fun p : V × V => F.durhamDist Q2 p.1 p.2) (a, b)) ∧
          (k + 1 < u.pseudojets.card →
            IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B) u.pseudojets))
    {t : ClusterState V} {ls : List ℝ}
    (ht : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B) (.init s) ls t)
    (hn : n < ls.length)
    (hcard : n + k < (ClusterState.init s).pseudojets.card) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : V), ∀ p ∈ s,
      ∀ (b : ℝ) (J : Multiset V) (u : ClusterState V) (ys : List ℝ),
        ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)
          ⟨(x + p) ::ₘ s.erase p, J⟩ ys u →
        ∀ hys : n < ys.length, dist ys[n] ls[n] < ε := by
  classical
  have hR : Continuous (fun q : V × V => (eScheme V).merge q.1 q.2) := by
    simpa only [eScheme_merge] using (continuous_add : Continuous fun q : V × V => q.1 + q.2)
  have hpair (b : ℝ) :
      (F.durhamMeasure hg hs Q2 hQ2 b).pairDist = (F.durhamMeasure hg hs Q2 hQ2 B).pairDist := by
    ext a c
    simp only [durhamMeasure_pairDist]
  simp only [← Multiset.mem_toFinset]
  refine (Filter.eventually_all_finset _).2 fun p hp => ?_
  let P : Multiset (V → V) := (fun x => x + p) ::ₘ (s.erase p).map (fun q _ => q)
  have hmap (x : V) : P.map (fun a => a x) = (x + p) ::ₘ s.erase p := by
    simp [P, Multiset.map_map]
  have hP : P.map (fun a => a 0) = (ClusterState.init s).pseudojets := by
    rw [hmap, zero_add, Multiset.cons_erase (Multiset.mem_toFinset.1 hp),
      ClusterState.init_pseudojets]
  have hlim : ∀ a ∈ P, Tendsto a (𝓝 0) (𝓝 (a 0)) := by
    intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact (continuous_id.add continuous_const).tendsto 0
    · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 ha
      exact tendsto_const_nhds
  filter_upwards [ht.eventually_dist_getElem_lt (fun _ _ _ _ _ => by simp) hn hcard
      (fun _ _ _ _ _ _ _ _ _ => hR.continuousAt)
      (fun u hu _ huCard =>
        let hc := hB u hu (by omega)
        ⟨by simpa only [durhamMeasure_pairDist] using hc.1, fun huCard' => hc.2 (by omega)⟩)
      hP hlim hε]
    with x hx b J u ys hy hys
  rw [← hmap] at hy
  exact hx (hpair b) (fun _ _ _ _ _ => by simp) hy hys

/-- Adding a momentum tending to zero to `s` sends its Durham merge scale to `k` jets to the
value on `s`, provided the added energy tends to zero, addition is continuous, and
initial pair distances are positive. At cut `B` with beam distance `B`, every scale through
the merge to a positive `k` must be below `B`. In reachable hard states above `k` pseudojets,
the Durham pair distance must be continuous at every pair, as follows from
`Frame.continuousAt_durhamDist`
when the spatial norms are nonzero. Above `k + 1` pseudojets every minimizing pair below
the cut must give the same recombined state. A continuous bilinear pairing gives energy
convergence by `Frame.continuous_energy_of_continuous_bilin`. -/
theorem tendsto_durhamMergeScale_cons_of_continuousAt_and_isMinPairMergeUnique
    {s : Multiset V} {k : ℕ} {B : ℝ}
    (he : Tendsto F.energy (𝓝 (0 : V)) (𝓝 0))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hB : ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
          ContinuousAt (fun p : V × V => F.durhamDist Q2 p.1 p.2) (a, b)) ∧
          (k + 1 < u.pseudojets.card →
            IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B) u.pseudojets))
    (hbelow : 0 < k → ∀ y ∈ (F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k), y < B) :
    Tendsto (fun x => F.durhamMergeScale hg hs Q2 hQ2 k (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  classical
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa only [durhamMergeScale_zero] using tendsto_const_nhds
  by_cases hs' : s.card ≤ k
  · exact F.tendsto_durhamMergeScale_cons hg hs Q2 hQ2 hs' he
  have hc : k < s.card := Nat.lt_of_not_ge hs'
  let n := s.card - (k + 1)
  let scales := F.durhamMergeScales hg hs Q2 hQ2 s
  have hcard : n + k < (ClusterState.init s).pseudojets.card := by
    rw [ClusterState.init_pseudojets]
    dsimp [n]
    omega
  obtain ⟨_, ht, _⟩ := F.exists_clusterHistory_takeWhile_durhamMergeScales hg hs Q2 hQ2 s B
  have hnB : n < (scales.takeWhile (· < B)).length := by
    have hprefix := (length_take_le_length_takeWhile_iff
      (l := scales) (p := fun y => decide (y < B)) (n := s.card - k)).2
      (fun y hy => decide_eq_true (hbelow hk y hy))
    exact (F.card_sub_lt_length_take_durhamMergeScales hg hs Q2 hQ2 hk hc).trans_le hprefix
  have hscale := (List.takeWhile_prefix (l := scales) (· < B)).getElem hnB
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hnear := F.eventually_dist_getElem_lt_after_soft_merge hg hs Q2 hQ2 hB ht hnB hcard hε
  filter_upwards [F.eventually_exists_hard_partner_of_forall_durhamDist_le hg hs Q2 hQ2 he hpos,
    hnear]
    with x hx hnear'
  have hxcard : k < (x ::ₘ s).card := by simp; omega
  -- The extra merge shifts the index of the requested scale by one.
  have hindex : (x ::ₘ s).card - (k + 1) = n + 1 := by simp [n]; omega
  have hlen : n + 1 < (F.durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).length := by
    rw [← hindex]
    exact F.card_sub_lt_length_durhamMergeScales hg hs Q2 hQ2 hk hxcard
  obtain ⟨_, ⟨u, hu, _, _⟩⟩ :=
    (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).exists
  obtain ⟨p, hp, hy⟩ := F.exists_soft_merge_tail hg hs Q2 hQ2 hu
    (by intro hnil; simp [hnil] at hlen) hx
  have htail : n < (F.durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).tail.length := by
    rw [List.length_tail]
    omega
  rw [F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hc,
    F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hxcard]
  simp only [hindex]
  rw [← List.getElem_tail htail, ← hscale]
  exact hnear' p hp _ _ _ _ hy _

/-- Adding a momentum tending to zero to `s` sends its Durham merge scale to `k` jets to the
value on `s`, provided the added energy tends to zero, addition is continuous, and
initial pair distances are positive. At arbitrarily large cuts with beam distance equal to the
cut, reachable hard states above `k` pseudojets must have continuous Durham distances at every
pair, as follows from `Frame.continuousAt_durhamDist` when the spatial norms are nonzero. Above
`k + 1` pseudojets every minimizing pair below the cut must give the same recombined state.
For at most `k` hard particles, use `Frame.tendsto_durhamMergeScale_cons`. -/
theorem tendsto_durhamMergeScale_cons_of_frequently_continuousAt_and_isMinPairMergeUnique
    {s : Multiset V} {k : ℕ}
    (he : Tendsto F.energy (𝓝 (0 : V)) (𝓝 0))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hgood : ∃ᶠ B : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
          ContinuousAt (fun p : V × V => F.durhamDist Q2 p.1 p.2) (a, b)) ∧
          (k + 1 < u.pseudojets.card →
            IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B) u.pseudojets)) :
    Tendsto (fun x => F.durhamMergeScale hg hs Q2 hQ2 k (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  obtain ⟨B, hB, _, ht, _, _⟩ :=
    (hgood.and_eventually
      (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s)).exists
  exact F.tendsto_durhamMergeScale_cons_of_continuousAt_and_isMinPairMergeUnique
    hg hs Q2 hQ2 he hpos hB
    (fun _ y hy => WithTop.coe_lt_coe.1 (ht.lt_of_mem (List.mem_of_mem_take hy)))

/-- Adding a momentum tending to zero to `s` sends its Durham three-to-two scale to the
value on `s`, provided the added energy tends to zero, addition is continuous, and
initial pair distances are positive. At arbitrarily large cuts with beam distance equal to the
cut, reachable hard states above two pseudojets must have continuous Durham distances at every
pair, as follows from `Frame.continuousAt_durhamDist` when the spatial norms are nonzero. Above
three pseudojets every minimizing pair below the cut must give the same recombined state. -/
theorem tendsto_durhamY23_cons_of_frequently_continuousAt_and_isMinPairMergeUnique
    {s : Multiset V}
    (he : Tendsto F.energy (𝓝 (0 : V)) (𝓝 0))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hgood : ∃ᶠ B : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      2 < u.pseudojets.card →
        (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
          ContinuousAt (fun p : V × V => F.durhamDist Q2 p.1 p.2) (a, b)) ∧
          (3 < u.pseudojets.card →
            IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B) u.pseudojets)) :
    Tendsto (fun x => F.durhamY23 hg hs Q2 hQ2 (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons_of_frequently_continuousAt_and_isMinPairMergeUnique
    hg hs Q2 hQ2 he hpos hgood

end EpsilonEridani.QFT.Jets.Frame
