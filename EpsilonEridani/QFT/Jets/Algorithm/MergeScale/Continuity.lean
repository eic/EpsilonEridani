/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Data.Multiset.OffDiag
public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale.Basic
import EpsilonEridani.Mathematics.Topology.Order.MinPair

/-!
# Stability of clustering merge scales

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
  alone. For states reachable in fewer than `n` merges, minimizing pairs must be unique,
  absent from the remainder at both endpoints, and admit continuous recombination.
-/

public section

namespace EpsilonEridani.QFT.Jets.ClusterHistory

open Filter Relation Topology

variable {V : Type*} {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}
  {s t : ClusterState V} {l : List ℝ}

/-- The first minimizing merge of a history on mapped pseudojets lifts to two entries and
a remainder in the original multiset. -/
private theorem exists_first_merge_map_of_jets_eq_of_ne_nil
    {A : Type*} {P : Multiset A} {f : A → V} (h : ClusterHistory m R yCut s l t)
    (hj : t.jets = s.jets)
    (hP : P.map f = s.pseudojets) (hl : l ≠ []) :
    ∃ (a b : A) (r : Multiset A) (tail : List ℝ), a ::ₘ b ::ₘ r = P ∧
      (∀ c d r', c ::ₘ d ::ₘ r' = s.pseudojets → m.pairDist (f a) (f b) ≤ m.pairDist c d) ∧
      ClusterStep m R yCut s ⟨R.merge (f a) (f b) ::ₘ r.map f, s.jets⟩ ∧
      l = m.pairDist (f a) (f b) :: tail ∧
      ClusterHistory m R yCut ⟨R.merge (f a) (f b) ::ₘ r.map f, s.jets⟩ tail t := by
  obtain ⟨c, d, rest, tail, hr, hmin, hstep, hl, htail⟩ :=
    h.exists_first_merge_of_jets_eq_of_ne_nil hj hl
  obtain ⟨a, b, r, hr', rfl, rfl, rfl⟩ :=
    Multiset.exists_cons_cons_eq_of_cons_cons_eq_map (hr.trans hP.symm)
  exact ⟨a, b, r, tail, hr', hmin, hstep, hl, htail⟩

/-- The first scale of a history with unchanged completed jets is the finite minimum of pair
distances indexed by the off-diagonal pairs of any multiset mapping to its initial pseudojets. -/
theorem getElem_zero_eq_inf'_offDiagFinset_of_map_eq {A : Type*} [DecidableEq A]
    {P : Multiset A} {f : A → V}
    (h : ClusterHistory m R yCut s l t)
    (hj : t.jets = s.jets)
    (hP : P.map f = s.pseudojets) (hi : 0 < l.length) :
    ∃ hne : P.offDiagFinset.Nonempty,
      l[0] = P.offDiagFinset.inf' hne (fun p => m.pairDist (f p.1) (f p.2)) := by
  obtain ⟨a, b, r, tail, hr, hmin, _, rfl, _⟩ :=
    h.exists_first_merge_map_of_jets_eq_of_ne_nil hj hP (by rintro rfl; simp at hi)
  have hab : (a, b) ∈ P.offDiagFinset := Multiset.mem_offDiagFinset.2 ⟨r, hr⟩
  have hne : P.offDiagFinset.Nonempty := ⟨(a, b), hab⟩
  refine ⟨hne, le_antisymm ((Finset.le_inf'_iff hne _).2 ?_) (Finset.inf'_le _ hab)⟩
  rintro ⟨c, d⟩ hcd
  obtain ⟨r', hr'⟩ := Multiset.mem_offDiagFinset.1 hcd
  exact hmin (f c) (f d) (r'.map f) (by rw [← Multiset.map_cons, ← Multiset.map_cons, hr', hP])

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
  obtain ⟨hne, hscale⟩ := h.getElem_zero_eq_inf'_offDiagFinset_of_map_eq hj hP hi
  have ht := Filter.Tendsto.finset_inf'_nhds_apply hne
    (f := fun p x => m.pairDist (p.1 x) (p.2 x)) (g := fun p => m.pairDist (p.1 x₀) (p.2 x₀))
    (fun p hp => (Multiset.mem_offDiagFinset.1 hp).elim (hlim p.1 p.2))
  filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with x hx m' R' cut J u ys hm hj' hy hylen
  obtain ⟨_, hscale'⟩ := hy.getElem_zero_eq_inf'_offDiagFinset_of_map_eq hj' rfl hylen
  rw [hscale', hscale, hm]
  exact hx

/-- Strict comparisons between trajectories identify the first merge of a history that
starts with a merge. -/
private theorem exists_cons_of_pairDist_lt_other {A : Type*} {f : A → V}
    {a b : A} {r : Multiset A} {J : Multiset V}
    (h : ClusterHistory m R yCut ⟨(a ::ₘ b ::ₘ r).map f, J⟩ l t)
    (hj : t.jets = J)
    (hne : l ≠ [])
    (hcmp : ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r → s(a, b) ≠ s(c, d) →
      m.pairDist (f a) (f b) < m.pairDist (f c) (f d)) :
    ∃ ys, l = m.pairDist (f a) (f b) :: ys ∧
      ClusterStep m R yCut ⟨(a ::ₘ b ::ₘ r).map f, J⟩
        ⟨R.merge (f a) (f b) ::ₘ r.map f, J⟩ ∧
      ClusterHistory m R yCut ⟨R.merge (f a) (f b) ::ₘ r.map f, J⟩ ys t := by
  obtain ⟨c', d', rest, ys, hrest, hmin, hstep, hl, htail⟩ :=
    h.exists_first_merge_map_of_jets_eq_of_ne_nil hj rfl hne
  have hpair : s(c', d') = s(a, b) := by
    by_contra hn
    exact (hcmp c' d' rest hrest (Ne.symm hn)).not_ge
      (hmin (f a) (f b) (r.map f) (by simp))
  have hpair' : s(f c', f d') = s(f a, f b) := by
    simpa only [Sym2.map_mk] using congrArg (Sym2.map f) hpair
  have hrest' : R.merge (f c') (f d') ::ₘ rest.map f = R.merge (f a) (f b) ::ₘ r.map f :=
    R.merge_cons_eq_merge_cons_of_sym2_eq (by simp only [← Multiset.map_cons, hrest]) hpair'
  exact ⟨ys, hl.trans (congrArg (· :: ys) (m.pairDist_eq_of_sym2_eq hpair')),
    hrest' ▸ hstep, hrest' ▸ htail⟩

/-- The scale at index `n` is stable when both histories record it.
The trajectories must converge to their values at
`x₀`, which form the initial reference pseudojets. Both histories must use the same pair-distance
function and recombination scheme. Each
history must have equal initial and final completed-jet multisets. For a history with later
beam steps, `exists_merge_prefix_of_cut_le_beamDist` supplies the prefix ending at merge `n`
when the cut is at most every beam distance in reachable states with more than `k` pseudojets
and `n + k < s.pseudojets.card` for its starting state `s`. Pair costs must be continuous
in reference states reached by at most `n` merges alone. In states reached by fewer than `n`
merges, minimizing pairs must be separated and recombination continuous at them. -/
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
      (s.pseudojets.card < u.pseudojets.card + n → IsMinPairSeparated m.pairDist u.pseudojets))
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
      (tendsto_pairCost_of_map ht (hP.symm ▸ (hgood s .refl rfl (by omega)).1)) hε]
      with x hx m' cut J u ys hm hj' hy hlen
    exact hx hm hj' hy hlen
  | succ n ih =>
    obtain ⟨a, b, r, tail, rfl, hmin, hstep, rfl, htail⟩ :=
      h.exists_first_merge_map_of_jets_eq_of_ne_nil hj hP
        (by rintro rfl; simp at hi)
    have hmore : s.pseudojets.card < s.pseudojets.card + (n + 1) := by omega
    obtain ⟨hc, huniq⟩ := hgood s .refl rfl (by omega)
    have hsep := huniq hmore
    have hr₀ : a x₀ ::ₘ b x₀ ::ₘ r.map (fun f => f x₀) = s.pseudojets := by
      simpa only [Multiset.map_cons] using hP
    obtain ⟨ha, hb'⟩ := hsep.notMem_remainder _ _ _ hr₀ hmin
    have hcmp := hsep.unique.eventually_lt_of_map_eq_of_ne hP ha hb' hmin
      (tendsto_pairCost_of_map ht (hP.symm ▸ hc))
    let ab : X → V := fun x => R.merge (a x) (b x)
    have hnext := R.tendsto_mem_merge_cons
      (hR s .refl rfl hmore _ _ _ hr₀ hmin) ht
    have hstepCard := hstep.card_pseudojets_add_one
    dsimp only at hstepCard
    have hfollow := ih htail hj (by simpa using hi)
      (fun u hu hju hn => by
        dsimp only at hn
        exact hR u (.head hstep hu) hju (by omega))
      (fun u hu hju hn => by
        dsimp only at hn
        obtain ⟨hc, hsep⟩ := hgood u (.head hstep hu) hju (by omega)
        refine ⟨hc, fun hlt => hsep ?_⟩
        dsimp only at hlt
        omega)
      (P := ab ::ₘ r) (by simp [ab]) hnext
    filter_upwards [hcmp, hfollow] with x hx hrec m' cut J u ys hm hj' hy hlen
    obtain ⟨tail', hys, _, htail'⟩ := exists_cons_of_pairDist_lt_other hy
      hj' (by rintro rfl; simp at hlen) (by simpa only [hm] using hx)
    have htail'' : ClusterHistory m' R cut ⟨(ab ::ₘ r).map (fun f => f x), J⟩ tail' u := by
      simpa only [ab, Multiset.map_cons] using htail'
    subst ys
    simpa only [List.getElem_cons_succ] using
      hrec hm hj' htail'' (by simpa using hlen)

/-- When both histories record index `n` and the initial reference state `s` has more than
`n + k` pseudojets, the scale at that index is stable. The trajectories must converge to their
values at `x₀`, which form the initial reference pseudojets. Pair distances must be continuous
in reference states reached by at most `n` merges alone. In states reached by fewer than `n`
merges, the minimizing pair must be unique, neither of its endpoints can occur in the
remainder, and recombination must be continuous at that pair. Both histories use the same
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
      (s.pseudojets.card < u.pseudojets.card + n → IsMinPairSeparated m.pairDist u.pseudojets))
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
