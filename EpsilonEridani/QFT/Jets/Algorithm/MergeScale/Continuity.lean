/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale.Basic
import EpsilonEridani.Mathematics.Order.Filter.Finite
import EpsilonEridani.Mathematics.Topology.Constructions.Multiset

/-!
# Stability of clustering merge scales

Small changes of the input momenta change a recorded merge scale only slightly under the
conditions below. This lets one pass from perturbed events to soft limits of observables such
as the Durham merge scales.

* `ClusterHistory.eventually_dist_getElem_zero_lt`: when the trajectories evaluate to the
  reference pseudojets at the reference point and their indexed pair costs converge to the
  corresponding reference costs, the first recorded scale is stable. The histories must share
  the pair-distance function and each must leave its completed jets unchanged.
* `ClusterHistory.eventually_dist_getElem_lt`: the scale at index `n` is stable when both
  histories record it and the initial reference state `s` has more than `n + k` pseudojets.
  Both histories must use the same pair-distance function and
  recombination scheme. Each cut must be at most the beam distances in its reachable states
  above `k` pseudojets.
  The trajectories must converge to their values at the reference point, where those values
  form the initial reference pseudojets.
  Pair distances must be continuous in reference states reachable by at most `n` merges
  alone. For states reachable in fewer than `n` merges, recombination must be continuous at
  every minimizing pair, and all minimizing pairs below the cut must give the same recombined
  state.
-/

public section

namespace EpsilonEridani.QFT.Jets.ClusterHistory

open Filter Relation Topology

variable {V : Type*} {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}
  {s t : ClusterState V} {l : List ℝ}

/-- Suppose the trajectories evaluate to the reference pseudojets at `x₀` and every indexed pair
cost converges to the corresponding reference cost. The first recorded scale is then stable
for histories with the same pair-distance function that each leave their completed jets
unchanged. The recombination schemes may differ. -/
theorem eventually_dist_getElem_zero_lt {X : Type*} {L : Filter X}
    {P : Multiset (X → V)} {x₀ : X}
    (h : ClusterHistory m R yCut s l t)
    (hj : t.jets = s.jets)
    (hP : P.map (fun f => f x₀) = s.pseudojets) (hi : 0 < l.length)
    (hlim : ∀ a b r, a ::ₘ b ::ₘ r = P →
      Tendsto (fun x => m.pairDist (a x) (b x)) L (𝓝 (m.pairDist (a x₀) (b x₀))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in L, ∀ {m' : ClusteringMeasure V} {R' : RecombinationScheme V}
      {cut : WithTop ℝ} {J : Multiset V} {u : ClusterState V} {ys : List ℝ},
      m'.pairDist = m.pairDist → u.jets = J →
      ClusterHistory m' R' cut ⟨P.map (fun f => f x), J⟩ ys u →
      ∀ hy : 0 < ys.length, dist ys[0] l[0] < ε := by
  classical
  obtain ⟨hne, hscale⟩ := h.exists_getElem_zero_eq_inf'_offDiagFinset_of_map_eq hj hP hi
  have ht := Filter.Tendsto.finset_inf'_nhds_apply hne
    (f := fun p x => m.pairDist (p.1 x) (p.2 x)) (g := fun p => m.pairDist (p.1 x₀) (p.2 x₀))
    (fun p hp => (Multiset.mem_offDiagFinset.1 hp).elim (hlim p.1 p.2))
  filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with x hx m' R' cut J u ys hm hj' hy hylen
  obtain ⟨_, hscale'⟩ := hy.exists_getElem_zero_eq_inf'_offDiagFinset_of_map_eq hj' rfl hylen
  rw [hscale', hscale, hm]
  exact hx

/-- The scale at index `n` is stable when both histories record it.
The trajectories must converge to their values at
`x₀`, which form the initial reference pseudojets. Both histories must use the same pair-distance
function and recombination scheme. Each
history must have equal initial and final completed-jet multisets. For a history with later
beam steps, `exists_merge_prefix_of_cut_le_beamDist` supplies the prefix ending at merge `n`
when the cut is at most every beam distance in reachable states with more than `k` pseudojets
and `n + k < s.pseudojets.card` for its starting state `s`. Pair costs must be continuous
in reference states reached by at most `n` merges alone. In states reached by fewer than `n`
merges, recombination must be continuous at every minimizing pair, and all minimizing pairs
below the cut must give the same recombined state. -/
theorem eventually_dist_getElem_lt_of_jets_eq {X : Type*} {L : Filter X} [TopologicalSpace V]
    (h : ClusterHistory m R yCut s l t)
    {n : ℕ}
    (hj : t.jets = s.jets)
    (hi : n < l.length)
    (hR : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → u.jets = s.jets →
      s.pseudojets.card < u.pseudojets.card + n →
      ∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        (∀ c d r', c ::ₘ d ::ₘ r' = u.pseudojets → m.pairDist a b ≤ m.pairDist c d) →
        ContinuousAt (fun p : V × V => R.merge p.1 p.2) (a, b))
    (hgood : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → u.jets = s.jets →
      s.pseudojets.card ≤ u.pseudojets.card + n →
      (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        ContinuousAt (fun p : V × V => m.pairDist p.1 p.2) (a, b)) ∧
      (s.pseudojets.card < u.pseudojets.card + n → IsMinPairMergeUnique m R yCut u.pseudojets))
    {P : Multiset (X → V)} {x₀ : X} (hP : P.map (fun f => f x₀) = s.pseudojets)
    (ht : ∀ a ∈ P, Tendsto a L (𝓝 (a x₀))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in L, ∀ {m' : ClusteringMeasure V} {cut : WithTop ℝ} {J : Multiset V}
      {u : ClusterState V} {ys : List ℝ},
      m'.pairDist = m.pairDist →
      u.jets = J →
      ClusterHistory m' R cut ⟨P.map (fun f => f x), J⟩ ys u →
      ∀ hy : n < ys.length, dist ys[n] l[n] < ε := by
  induction n generalizing s l P with
  | zero =>
    filter_upwards [eventually_dist_getElem_zero_lt h hj hP hi
      (tendsto_pairCost_of_continuousAt ht (hP.symm ▸ (hgood s .refl rfl (by omega)).1)) hε]
      with x hx m' cut J u ys hm hj' hy hlen
    exact hx hm hj' hy hlen
  | succ n ih =>
    obtain ⟨a, b, r, tail, rfl, hmin, hstep, rfl, htail⟩ :=
      h.exists_first_merge_map_of_jets_eq_of_ne_nil hj hP
        (by rintro rfl; simp at hi)
    have hmore : s.pseudojets.card < s.pseudojets.card + (n + 1) := by omega
    obtain ⟨hc, huniq⟩ := hgood s .refl rfl (by omega)
    have hr₀ : a x₀ ::ₘ b x₀ ::ₘ r.map (fun f => f x₀) = s.pseudojets := by
      simpa only [Multiset.map_cons] using hP
    have hiTail : n < tail.length := by simpa using hi
    have hcut := h.lt_of_mem (List.mem_cons_self ..)
    have hlim := tendsto_pairCost_of_continuousAt ht (hP.symm ▸ hc)
    have hstepCard := hstep.card_pseudojets_add_one
    dsimp only at hstepCard
    -- Exclude pairs of strictly higher limiting cost. For each tied pair, apply the
    -- induction hypothesis to its recombined trajectories and the common reference tail.
    have hfollow : ∀ᶠ x in L, ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r →
        m.pairDist (c x) (d x) ≤ m.pairDist (a x) (b x) →
        ∀ {m' : ClusteringMeasure V} {cut : WithTop ℝ} {J : Multiset V}
          {u : ClusterState V} {ys : List ℝ},
          m'.pairDist = m.pairDist → u.jets = J →
          ClusterHistory m' R cut ⟨R.merge (c x) (d x) ::ₘ r'.map (fun f => f x), J⟩ ys u →
          ∀ hy : n < ys.length, dist ys[n] tail[n] < ε := by
      apply eventually_all_multiset_cons_cons.2
      intro c d r' hr'
      have hcd : c x₀ ::ₘ d x₀ ::ₘ r'.map (fun f => f x₀) = s.pseudojets := by
        simpa only [Multiset.map_cons] using (congrArg (Multiset.map (fun f => f x₀)) hr').trans hP
      by_cases heq : m.pairDist (c x₀) (d x₀) = m.pairDist (a x₀) (b x₀)
      · have hsame := isMinPairMergeUnique_def.1 (huniq hmore) _ _ _ hr₀ hcut hmin _ _ _ hcd heq
        have hmin' c' d' rest hrest := heq.le.trans (hmin c' d' rest hrest)
        have hnext := R.tendsto_mem_merge_cons
          (hR s .refl rfl hmore _ _ _ hcd hmin') (hr'.symm ▸ ht)
        have hfollow' := ih htail hj hiTail
          (fun u hu hju hn => by
            dsimp only at hn
            exact hR u (.head hstep hu) hju (by omega))
          (fun u hu hju hn => by
            dsimp only at hn
            obtain ⟨hcont, hunique⟩ := hgood u (.head hstep hu) hju (by omega)
            refine ⟨hcont, fun hlt => hunique ?_⟩
            dsimp only at hlt
            omega)
          (by simpa only [Multiset.map_cons] using hsame) hnext
        exact hfollow'.mono fun _ hx _ _ _ _ _ _ hm hj' hy hlen =>
          hx hm hj' (by simpa only [Multiset.map_cons] using hy) hlen
      · have hlt := lt_of_le_of_ne (hmin _ _ _ hcd) (Ne.symm heq)
        exact ((hlim a b r rfl).eventually_lt (hlim c d r' hr') hlt).mono
          fun _ hx hle => (hx.not_ge hle).elim
    filter_upwards [hfollow] with x hx m' cut J u ys hm hj' hy hlen
    obtain ⟨c, d, r', tail', hr', hmin', _, rfl, htail'⟩ :=
      hy.exists_first_merge_map_of_jets_eq_of_ne_nil hj' rfl (by rintro rfl; simp at hlen)
    have hle : m.pairDist (c x) (d x) ≤ m.pairDist (a x) (b x) := by
      rw [← hm]
      exact hmin' (a x) (b x) (r.map (fun f => f x)) (by simp)
    simpa only [List.getElem_cons_succ] using
      hx c d r' hr' hle hm hj' htail' (by simpa using hlen)

/-- When both histories record index `n` and the initial reference state `s` has more than
`n + k` pseudojets, the scale at that index is stable. The trajectories must converge to their
values at `x₀`, which form the initial reference pseudojets. Pair distances must be continuous
in reference states reached by at most `n` merges alone. In states reached by fewer than `n`
merges, recombination must be continuous at every minimizing pair, and all minimizing pairs
below the cut must give the same recombined state. Both histories use the same
pair-distance function and recombination scheme. Each cut
must be at most the beam distances in its reachable states with more than `k` pseudojets. -/
theorem eventually_dist_getElem_lt {X : Type*} {L : Filter X} [TopologicalSpace V]
    (h : ClusterHistory m R yCut s l t)
    {n k : ℕ}
    (hb : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → k < u.pseudojets.card →
      ∀ v ∈ u.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hi : n < l.length) (hcard : n + k < s.pseudojets.card)
    (hR : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → u.jets = s.jets →
      s.pseudojets.card < u.pseudojets.card + n →
      ∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        (∀ c d r', c ::ₘ d ::ₘ r' = u.pseudojets → m.pairDist a b ≤ m.pairDist c d) →
        ContinuousAt (fun p : V × V => R.merge p.1 p.2) (a, b))
    (hgood : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → u.jets = s.jets →
      s.pseudojets.card ≤ u.pseudojets.card + n →
      (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        ContinuousAt (fun p : V × V => m.pairDist p.1 p.2) (a, b)) ∧
      (s.pseudojets.card < u.pseudojets.card + n → IsMinPairMergeUnique m R yCut u.pseudojets))
    {P : Multiset (X → V)} {x₀ : X} (hP : P.map (fun f => f x₀) = s.pseudojets)
    (ht : ∀ a ∈ P, Tendsto a L (𝓝 (a x₀))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in L, ∀ {m' : ClusteringMeasure V} {cut : WithTop ℝ} {J : Multiset V}
      {u : ClusterState V} {ys : List ℝ},
      m'.pairDist = m.pairDist →
      (∀ w, ReflTransGen (ClusterStep m' R cut) ⟨P.map (fun f => f x), J⟩ w →
        k < w.pseudojets.card → ∀ v ∈ w.pseudojets, cut ≤ (m'.beamDist v : WithTop ℝ)) →
      ClusterHistory m' R cut ⟨P.map (fun f => f x), J⟩ ys u →
      ∀ hy : n < ys.length, dist ys[n] l[n] < ε := by
  obtain ⟨v, href, hj, _⟩ := h.exists_merge_prefix_of_cut_le_beamDist hi hcard hb
  have hi' : n < (l.take (n + 1)).length := by simp [List.length_take]; omega
  filter_upwards [href.eventually_dist_getElem_lt_of_jets_eq hj hi' hR hgood hP ht hε]
    with x hx m' cut J u ys hm hbeam hy hlen
  have hcard' : n + k < (P.map (fun f => f x)).card := by
    simpa only [← hP, Multiset.card_map] using hcard
  obtain ⟨w, hpert, hj', _⟩ := hy.exists_merge_prefix_of_cut_le_beamDist hlen hcard' hbeam
  have hlen' : n < (ys.take (n + 1)).length := by simp [List.length_take]; omega
  simpa only [List.getElem_take] using hx hm hj' hpert hlen'

end EpsilonEridani.QFT.Jets.ClusterHistory
