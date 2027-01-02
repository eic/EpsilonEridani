/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Durham.Basic
import EpsilonEridani.Mathematics.Order.Filter.Finite

/-!
# The soft limit of Durham merge scales

Adding a soft momentum leaves the Durham merge scale to `k` jets unchanged in the limit
if the pairing defined by `g` is continuous and the initial hard pair distances are positive.
At a cut whose hard history realizes `Frame.durhamMergeScales`, every reachable hard state
with more than `k` pseudojets must have nonzero spatial norms. Each with more than `k + 1`
has a unique minimizing pair whose endpoints are absent from the remainder.

For a nonempty hard event with positive pair distances, every minimizing pair contains the added
momentum and a hard partner once the added momentum is sufficiently small
(`Frame.eventually_exists_soft_partner_of_durham_min`). The energy estimate also gives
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

/-- On adding a particle to an event with at most `k` particles, the merge scale for `k` jets
is bounded by the added particle's energy squared times `4 / Q²`. -/
theorem durhamMergeScale_cons_le_four_mul_energy_sq_div {s : Multiset V} {k : ℕ}
    (h : s.card ≤ k) (a : V) :
    F.durhamMergeScale hg hs Q2 hQ2 k (a ::ₘ s) ≤ 4 * F.energy a ^ 2 / Q2 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [durhamMergeScale_zero]
    positivity
  by_cases hcard : s.card = k
  · have hcons : (a ::ₘ s).card = k + 1 := by simp [hcard]
    have hne : s ≠ 0 := by
      intro hz
      simp [hz] at hcard
      omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb
    exact ((F.isLeast_durhamMergeScale_of_card_eq_add_one hg hs Q2 hQ2 hk hcons).2
      ⟨a, b, r, rfl, rfl⟩).trans (F.durhamDist_le_four_mul_energy_sq_div_left hg hs hQ2 a b)
  · rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 (by simp; omega)]
    positivity

/-- On adding a particle to an event with at most two particles, the resulting three-to-two
scale is bounded by the added particle's energy squared times `4 / Q²`. -/
theorem durhamY23_cons_le_four_mul_energy_sq_div {s : Multiset V} (h : s.card ≤ 2) (a : V) :
    F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s) ≤ 4 * F.energy a ^ 2 / Q2 :=
  F.durhamMergeScale_cons_le_four_mul_energy_sq_div hg hs Q2 hQ2 h a

private theorem tendsto_soft_energy_bound [TopologicalSpace V]
    (he : ContinuousAt F.energy 0) :
    Tendsto (fun x : V => 4 * F.energy x ^ 2 / Q2) (𝓝 0) (𝓝 0) := by
  have hlim : Tendsto F.energy (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using he.tendsto
  simpa using ((hlim.pow 2).const_mul 4).div_const Q2

/-- Adding a soft momentum to a state of at most `k` particles sends the merge scale for `k`
jets to its value on the original state when the frame energy is continuous at zero. -/
theorem tendsto_durhamMergeScale_cons [TopologicalSpace V]
    {s : Multiset V} {k : ℕ} (h : s.card ≤ k) (he : ContinuousAt F.energy 0) :
    Tendsto (fun a => F.durhamMergeScale hg hs Q2 hQ2 k (a ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 h]
  exact squeeze_zero (fun a => F.durhamMergeScale_nonneg hg hs Q2 hQ2 k _)
    (F.durhamMergeScale_cons_le_four_mul_energy_sq_div hg hs Q2 hQ2 h)
    (F.tendsto_soft_energy_bound Q2 he)

/-- Adding a soft momentum to a state of at most two particles sends `y₂₃` to its value
on the original state when the frame energy is continuous at zero. -/
theorem tendsto_durhamY23_cons [TopologicalSpace V]
    {s : Multiset V} (h : s.card ≤ 2) (he : ContinuousAt F.energy 0) :
    Tendsto (fun a => F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons hg hs Q2 hQ2 h he

variable [TopologicalSpace V]

private theorem eventually_durhamDist_soft_lt {s : Multiset V}
    (he : ContinuousAt F.energy 0)
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b) :
    ∀ᶠ x in 𝓝 (0 : V), ∀ a b r, a ::ₘ b ::ₘ r = s →
      4 * F.energy x ^ 2 / Q2 < F.durhamDist Q2 a b := by
  exact eventually_forall_multisetOffDiag.2 fun a b r hr =>
    (F.tendsto_soft_energy_bound Q2 he).eventually_lt_const (hpos a b r hr)

include hg hs hQ2 in
/-- Near zero, every minimizing pair in the event with an added soft momentum consists of
that momentum and a hard partner, provided all hard pair distances are positive.
The frame energy must be continuous at zero. Ties among soft–hard pairs are allowed. -/
theorem eventually_exists_soft_partner_of_durham_min {s : Multiset V}
    (he : ContinuousAt F.energy 0)
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b) :
    ∀ᶠ x in 𝓝 (0 : V), ∀ a b r, a ::ₘ b ::ₘ r = x ::ₘ s →
      (∀ c d r', c ::ₘ d ::ₘ r' = x ::ₘ s → F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d) →
      ∃ p R, p ::ₘ R = s ∧ s(a, b) = s(x, p) := by
  filter_upwards [F.eventually_durhamDist_soft_lt Q2 he hpos] with x hx a b r hr hmin
  rcases exists_sym2_eq_or_exists_cons_cons_eq_of_cons_eq hr with hsoft | ⟨t, ht⟩
  · exact hsoft
  have hle := (hmin x a (b ::ₘ t) (congrArg (x ::ₘ ·) ht)).trans
    (F.durhamDist_le_four_mul_energy_sq_div_left hg hs hQ2 x a)
  exact ((hx a b t ht).not_ge hle).elim

variable [ContinuousAdd V]

-- The stability argument uses the history comparison in
-- `ClusterHistory.eventually_dist_getElem_lt`.
open Classical in
include hg hs hQ2 in
/-- One neighbourhood controls the scale in all histories after merging the soft momentum with
any hard partner, whenever those histories record the requested scale. -/
private theorem eventually_dist_getElem_lt_after_soft_merge {s : Multiset V} {k n : ℕ} {B : ℝ}
    (hgcont : Continuous (fun p : V × V => g p.1 p.2))
    (hB : ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (k + 1 < u.pseudojets.card →
            IsMinPairSeparated (F.durhamDist Q2) u.pseudojets))
    {t : ClusterState V}
    (ht : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)
      (.init s) (F.durhamMergeScales hg hs Q2 hQ2 s) t)
    (hn : n < (F.durhamMergeScales hg hs Q2 hQ2 s).length)
    (hcard : n + k < (ClusterState.init s).pseudojets.card) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : V), ∀ p ∈ s,
      ∀ (b : ℝ) (J : Multiset V) (u : ClusterState V) (ys : List ℝ),
        ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)
          ⟨(x + p) ::ₘ s.erase p, J⟩ ys u →
        ∀ hys : n < ys.length, dist ys[n] (F.durhamMergeScales hg hs Q2 hQ2 s)[n] < ε := by
  classical
  have hcont (u : ClusterState V)
      (hu : ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B))
        (.init s) u) (hku : k < u.pseudojets.card) :
      (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        ContinuousAt (fun p : V × V => (F.durhamMeasure hg hs Q2 hQ2 B).pairDist p.1 p.2)
          (a, b)) ∧
      (k + 1 < u.pseudojets.card →
        IsMinPairSeparated (F.durhamMeasure hg hs Q2 hQ2 B).pairDist u.pseudojets) := by
    simp only [durhamMeasure_pairDist]
    obtain ⟨hnorm, huniq⟩ := hB u hu hku
    refine ⟨?_, huniq⟩
    intro a b r hr
    have ha : a ∈ u.pseudojets := hr ▸ Multiset.mem_cons_self _ _
    have hb : b ∈ u.pseudojets := hr ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    exact F.continuousAt_durhamDist Q2 hgcont (hnorm a ha) (hnorm b hb)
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
      (fun _ _ _ _ _ _ _ _ => hR.continuousAt) hcont hP hlim hε]
    with x hx b J u ys hy hys
  rw [← hmap] at hy
  exact hx (hpair b) (fun _ _ _ _ _ => by simp) hy hys

/-- A hard history realizing the Durham scales at one cut suffices for infrared safety of
the merge scale to `k` jets. Initial hard pair distances must be positive, reachable states
above `k` pseudojets must have nonzero spatial norms, and minimizing pairs above `k + 1`
pseudojets must be separated. In finite dimensions with the canonical module topology, bilinear
continuity follows from `IsModuleTopology.continuous_bilinear_of_finite_left`. -/
theorem tendsto_durhamMergeScale_cons_of_isMinPairSeparated {s : Multiset V} {k : ℕ}
    {B : ℝ} {t : ClusterState V}
    (hgcont : Continuous (fun p : V × V => g p.1 p.2))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hB : ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (k + 1 < u.pseudojets.card →
            IsMinPairSeparated (F.durhamDist Q2) u.pseudojets))
    (ht : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)
      (.init s) (F.durhamMergeScales hg hs Q2 hQ2 s) t) :
    Tendsto (fun x => F.durhamMergeScale hg hs Q2 hQ2 k (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  classical
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa only [durhamMergeScale_zero] using tendsto_const_nhds
  have he := (F.continuous_energy_of_continuous_bilin hgcont).continuousAt (x := (0 : V))
  by_cases hs' : s.card ≤ k
  · exact F.tendsto_durhamMergeScale_cons hg hs Q2 hQ2 hs' he
  have hc : k < s.card := Nat.lt_of_not_ge hs'
  let n := s.card - (k + 1)
  have hn : n < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by
    rw [length_durhamMergeScales]
    dsimp [n]
    omega
  have hcard : n + k < (ClusterState.init s).pseudojets.card := by
    rw [ClusterState.init_pseudojets]
    dsimp [n]
    omega
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hnear := F.eventually_dist_getElem_lt_after_soft_merge hg hs Q2 hQ2 hgcont hB ht hn hcard hε
  filter_upwards [F.eventually_exists_soft_partner_of_durham_min hg hs Q2 hQ2 he hpos, hnear]
    with x hx hnear'
  have hxcard : k < (x ::ₘ s).card := by simp; omega
  -- The extra merge shifts the index of the requested scale by one.
  have hindex : (x ::ₘ s).card - (k + 1) = n + 1 := by simp [n]; omega
  have hlen : n + 1 < (F.durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).length := by
    rw [← hindex, length_durhamMergeScales]
    simp
    omega
  obtain ⟨_, ⟨u, hu, _, _⟩⟩ :=
    (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).exists
  obtain ⟨a, b, r, ys, hr, hmin, _, hys, hy⟩ :=
    hu.exists_first_merge_of_cut_le_beamDist_of_ne_nil (fun _ _ => by simp)
      (by intro hnil; simp [hnil] at hlen)
  simp only [ClusterState.init_pseudojets] at hr hmin
  obtain ⟨p, R, hR, hpair⟩ := hx a b r hr (by simpa only [durhamMeasure_pairDist] using hmin)
  have hmerge : (a + b) ::ₘ r = (x + p) ::ₘ R := by
    simpa only [eScheme_merge] using
      (eScheme V).merge_cons_eq_merge_cons_of_sym2_eq (hr.trans (by rw [hR])) hpair
  have hp : p ∈ s := hR ▸ Multiset.mem_cons_self _ _
  have hR' : R = s.erase p := by rw [← hR, Multiset.erase_cons_head]
  rw [eScheme_merge, hmerge, hR'] at hy
  rw [F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hc,
    F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hxcard]
  simp only [hindex, hys, List.getElem_cons_succ]
  exact hnear' p hp _ _ _ _ hy _

/-- The Durham three-to-two scale is infrared safe under the single-cut hypotheses
for the merge scale to two jets. -/
theorem tendsto_durhamY23_cons_of_isMinPairSeparated {s : Multiset V}
    {B : ℝ} {t : ClusterState V}
    (hgcont : Continuous (fun p : V × V => g p.1 p.2))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hB : ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      2 < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (3 < u.pseudojets.card →
            IsMinPairSeparated (F.durhamDist Q2) u.pseudojets))
    (ht : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)
      (.init s) (F.durhamMergeScales hg hs Q2 hQ2 s) t) :
    Tendsto (fun x => F.durhamY23 hg hs Q2 hQ2 (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons_of_isMinPairSeparated hg hs Q2 hQ2 hgcont hpos hB ht

/-- The Durham merge scale to `k` jets is infrared safe for events with positive initial
hard pair distances. At arbitrarily large cuts with beam distance equal to the cut, every
reachable hard state with more than `k` pseudojets must have nonzero spatial norms. Those
with more than `k + 1` must also have a unique minimizing pair whose endpoints are absent
from the remainder.
For at most `k` hard particles, use `Frame.tendsto_durhamMergeScale_cons`.
In finite dimensions with the canonical module topology, bilinear continuity follows from
`IsModuleTopology.continuous_bilinear_of_finite_left`. -/
theorem tendsto_durhamMergeScale_cons_of_frequently_isMinPairSeparated {s : Multiset V} {k : ℕ}
    (hgcont : Continuous (fun p : V × V => g p.1 p.2))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hgood : ∃ᶠ B : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (k + 1 < u.pseudojets.card →
            IsMinPairSeparated (F.durhamDist Q2) u.pseudojets)) :
    Tendsto (fun x => F.durhamMergeScale hg hs Q2 hQ2 k (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  obtain ⟨B, hB, t, ht, _, _⟩ :=
    (hgood.and_eventually
      (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s)).exists
  exact F.tendsto_durhamMergeScale_cons_of_isMinPairSeparated hg hs Q2 hQ2 hgcont hpos hB ht

/-- If the pairing defined by `g` is continuous, the Durham three-to-two scale is infrared safe
at hard events with positive initial pair distances. At arbitrarily large cuts with beam
distance equal to the cut, every reachable hard state with more than two pseudojets must
have nonzero spatial norms. Each with more than three must have a unique minimizing pair
whose endpoints are absent from the remainder. -/
theorem tendsto_durhamY23_cons_of_frequently_isMinPairSeparated {s : Multiset V}
    (hgcont : Continuous (fun p : V × V => g p.1 p.2))
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hgood : ∃ᶠ B : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      2 < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (3 < u.pseudojets.card →
            IsMinPairSeparated (F.durhamDist Q2) u.pseudojets)) :
    Tendsto (fun x => F.durhamY23 hg hs Q2 hQ2 (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons_of_frequently_isMinPairSeparated hg hs Q2 hQ2 hgcont hpos hgood

end EpsilonEridani.QFT.Jets.Frame
