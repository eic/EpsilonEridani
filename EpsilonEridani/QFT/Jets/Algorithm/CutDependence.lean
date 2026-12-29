/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Data.List.TakeWhile
public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale

/-!
# Dependence of an exclusive clustering on its cut

An exclusive sequential-recombination algorithm, such as the exclusive Durham algorithm, merges
the closest pair of pseudojets while its pair distance is below the cut `yCut`, and then keeps the
pseudojets left as the jets. In the clustering specification `ClusterStep` this is the regime in
which every beam distance is at least the cut: a pseudojet is then completed as a jet only once
every pair distance is at least the cut (`ClusterStep.le_pairDist_of_beam`), so a history first
merges and then completes the pseudojets left, one by one.

This file compares the clusterings of one final state at two cuts `yCut ≤ yCut'`, with every beam
distance at least the smaller cut `yCut`, so that the clustering at `yCut` is exclusive; the
clustering at `yCut'` need not be. If a terminal history at `yCut'` merges, in order, at the merge
scales `l`, then some terminal history at `yCut` merges at the scales of the longest initial
segment `l.takeWhile (· < yCut)` of `l` below the cut: it stops at the first merge scale at or
above `yCut`, even when a later merge scale is again below the cut. If all minimizing pairs
below `yCut` give the same recombined state at every reachable state, the resulting merge scales
determine the number of jets of the clustering at `yCut`.
In particular the merge scales are not assumed non-decreasing, which they need not be in the `E`
scheme, where the Durham distance is not merge-monotone
(`Frame.Witness.not_isMergeMonotone_durhamDist_eScheme_restFrameFour`).

The jet multiplicity at a cut with every beam distance at least the cut is therefore at least the
jet multiplicity at any larger cut, and on such cuts it is a non-increasing step function of the
cut, which can jump only at a merge scale of the clustering at the larger cut. Under the same
recombination uniqueness premise, this is a statement about `jetMultiplicity`.

## Main statements

* `ClusterHistory.exists_clusterHistory_takeWhile`: for `yCut ≤ yCut'` and every beam distance at
  least `yCut`, a terminal history at the cut `yCut'` with merge scales `l` gives a terminal
  history at the cut `yCut` with merge scales `l.takeWhile (· < yCut)`.
* `jetMultiplicity_eq_card_sub_length_takeWhile`: the jet multiplicity at the smaller cut is the
  number of particles minus the length of that initial segment, with unique recombination of
  minimizing pairs at the smaller cut.
* `jetMultiplicity_le_jetMultiplicity_of_le` and `antitoneOn_jetMultiplicity`: the jet multiplicity
  does not increase with the cut, from a cut at most every beam distance, with unique
  recombination of minimizing pairs at the smaller cut.
* `jetMultiplicity_eq_jetMultiplicity_of_forall_mem`: two cuts between which no merge scale of the
  clustering at the larger cut lies give the same jet multiplicity, with unique recombination
  of minimizing pairs at both cuts.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

variable {V : Type*} {m : ClusteringMeasure V} {R : RecombinationScheme V}
  {yCut yCut' : WithTop ℝ}

namespace ClusterHistory

variable {s t : ClusterState V} {l : List ℝ}

/-- Some terminal history at a smaller cut has as merge scales the initial segment of those of a
terminal history at a larger cut below the smaller cut. For cuts `yCut ≤ yCut'` with every beam
distance at least `yCut`, a terminal history at the cut `yCut'` with merge scales `l` gives a
terminal history at the cut `yCut`, from the same state, with merge scales
`l.takeWhile (· < yCut)`. -/
theorem exists_clusterHistory_takeWhile (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hle : yCut ≤ yCut') (h : ClusterHistory m R yCut' s l t) (ht : t.IsTerminal) :
    ∃ u, ClusterHistory m R yCut s (l.takeWhile fun y : ℝ => (y : WithTop ℝ) < yCut) u ∧
      u.IsTerminal := by
  induction h with
  | refl s => exact ⟨s, .refl s, ht⟩
  | merge a b rest jets hpair hbeam _ _ ih =>
    by_cases hcut : (m.pairDist a b : WithTop ℝ) < yCut
    · -- the merge happens below the smaller cut, so it is also a step at that cut
      obtain ⟨u, hu, hut⟩ := ih ht
      rw [List.takeWhile_cons_of_pos (by simpa using hcut)]
      exact ⟨u, .merge a b rest jets hpair hbeam hcut hu, hut⟩
    · -- every pair distance is at least the merge scale, which is at least the smaller cut
      rw [List.takeWhile_cons_of_neg (by simpa using hcut)]
      exact exists_clusterHistory_nil_isTerminal_of_le_pairDist m R fun c d r hr =>
        (not_lt.1 hcut).trans (WithTop.coe_le_coe.2 (hpair c d r hr))
  | beam a rest jets hstep h _ =>
    -- the history at the larger cut completes a jet, so every pair distance is at least
    -- the smaller cut: the history at the smaller cut merges no more, and the first merge
    -- scale, if any, of the history at the larger cut is at least the smaller cut
    have hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ rest →
        yCut ≤ (m.pairDist c d : WithTop ℝ) := fun _ _ _ hr =>
      hstep.le_pairDist_of_beam (hb a) hle hr
    rw [(ClusterHistory.beam a rest jets hstep h).takeWhile_eq_nil_of_le_pairDist hpair]
    exact exists_clusterHistory_nil_isTerminal_of_le_pairDist m R hpair

/-- The jet count equals the input cardinality minus the number of scales in any terminal
history at an exclusive cut if the minimizing pairs recombine identically at every reachable
state. -/
theorem jetMultiplicity_eq_card_sub_length {P : Multiset V}
    (h : ClusterHistory m R yCut (.init P) l t)
    (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (huniq : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init P) u →
      IsMinPairMergeUnique m R yCut u.pseudojets)
    (ht : t.IsTerminal) : jetMultiplicity m R yCut P = P.card - l.length := by
  obtain ⟨scales, hchosen⟩ := exists_clusterHistory_of_reflTransGen
    (reflTransGen_clusterStep_init_jets m R yCut P)
  have hterm : ClusterState.IsTerminal ⟨0, jets m R yCut P⟩ := ClusterState.isTerminal_def.2 rfl
  have hcount := hchosen.length_add_card_jets hterm
  rw [hchosen.scales_eq_of_isMinPairMergeUnique hb huniq hterm h ht] at hcount
  rw [jetMultiplicity_def, ← hcount, Nat.add_sub_cancel_left]

end ClusterHistory

/-- The jet multiplicity of an exclusive clustering at a cut `yCut` at most every beam distance,
with unique recombination of minimizing pairs in all reachable states, is the number of
particles minus the length of the longest initial segment of merge scales below `yCut` in
any terminal history at a larger cut `yCut'`. Merges stop at the first scale at or above `yCut`. -/
theorem jetMultiplicity_eq_card_sub_length_takeWhile {s : Multiset V} {l : List ℝ}
    {t : ClusterState V} (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ)) (hle : yCut ≤ yCut')
    (huniq : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init s) u →
      IsMinPairMergeUnique m R yCut u.pseudojets)
    (h : ClusterHistory m R yCut' (.init s) l t) (ht : t.IsTerminal) :
    jetMultiplicity m R yCut s =
      s.card - (l.takeWhile fun y : ℝ => (y : WithTop ℝ) < yCut).length := by
  obtain ⟨u, hu, hut⟩ := h.exists_clusterHistory_takeWhile hb hle ht
  exact hu.jetMultiplicity_eq_card_sub_length hb huniq hut

/-- The jet multiplicity does not increase with the cut, from a cut at most every beam distance:
for cuts `yCut ≤ yCut'` with every beam distance at least `yCut`, the clustering at `yCut'` has at
most as many jets as the clustering at `yCut`, provided minimizing pairs below `yCut`
give the same recombined state along the way. The larger cut `yCut'` may be `⊤`. -/
theorem jetMultiplicity_le_jetMultiplicity_of_le (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hle : yCut ≤ yCut') {s : Multiset V}
    (huniq : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init s) u →
      IsMinPairMergeUnique m R yCut u.pseudojets) :
    jetMultiplicity m R yCut' s ≤ jetMultiplicity m R yCut s := by
  obtain ⟨l, hl⟩ := exists_clusterHistory_of_reflTransGen
    (reflTransGen_clusterStep_init_jets m R yCut' s)
  have hterm : ClusterState.IsTerminal ⟨0, jets m R yCut' s⟩ := ClusterState.isTerminal_def.2 rfl
  have hcard : l.length + (jets m R yCut' s).card = s.card := hl.length_add_card_jets hterm
  have hpre :=
    (List.takeWhile_prefix (l := l) fun y : ℝ => decide ((y : WithTop ℝ) < yCut)).length_le
  rw [jetMultiplicity_eq_card_sub_length_takeWhile hb hle huniq hl hterm, jetMultiplicity_def]
  omega

/-- The jet multiplicity of an exclusive clustering is a non-increasing function of the cut on the
cuts at most every beam distance, when minimizing pairs below each such cut
give the same recombined state along the way. -/
theorem antitoneOn_jetMultiplicity {s : Multiset V}
    (huniq : ∀ y, (∀ v, y ≤ (m.beamDist v : WithTop ℝ)) → ∀ u,
      ReflTransGen (ClusterStep m R y) (.init s) u → IsMinPairMergeUnique m R y u.pseudojets) :
    AntitoneOn (fun y => jetMultiplicity m R y s) {y | ∀ v, y ≤ (m.beamDist v : WithTop ℝ)} :=
  fun _ hy₁ _ _ h₁₂ => jetMultiplicity_le_jetMultiplicity_of_le hy₁ h₁₂ (huniq _ hy₁)

/-- The jet multiplicity of an exclusive clustering is a step function of the cut, which can jump
only at a merge scale: two cuts `yCut₁`, `yCut₂` up to `yCut'`, each at most every beam distance,
give the same jet multiplicity when every merge scale of a terminal history at `yCut'`
lies on the same side of both, provided minimizing pairs below each cut
give the same recombined state along the way. -/
theorem jetMultiplicity_eq_jetMultiplicity_of_forall_mem {yCut₁ yCut₂ : WithTop ℝ}
    {s : Multiset V} {l : List ℝ} {t : ClusterState V}
    (hb₁ : ∀ v, yCut₁ ≤ (m.beamDist v : WithTop ℝ)) (hb₂ : ∀ v, yCut₂ ≤ (m.beamDist v : WithTop ℝ))
    (hle₁ : yCut₁ ≤ yCut') (hle₂ : yCut₂ ≤ yCut')
    (huniq₁ : ∀ u, ReflTransGen (ClusterStep m R yCut₁) (.init s) u →
      IsMinPairMergeUnique m R yCut₁ u.pseudojets)
    (huniq₂ : ∀ u, ReflTransGen (ClusterStep m R yCut₂) (.init s) u →
      IsMinPairMergeUnique m R yCut₂ u.pseudojets)
    (h : ClusterHistory m R yCut' (.init s) l t) (ht : t.IsTerminal)
    (hl : ∀ y ∈ l, (y : WithTop ℝ) < yCut₁ ↔ (y : WithTop ℝ) < yCut₂) :
    jetMultiplicity m R yCut₁ s = jetMultiplicity m R yCut₂ s := by
  rw [jetMultiplicity_eq_card_sub_length_takeWhile hb₁ hle₁ huniq₁ h ht,
    jetMultiplicity_eq_card_sub_length_takeWhile hb₂ hle₂ huniq₂ h ht]
  exact congrArg (s.card - List.length ·)
    (List.takeWhile_congr fun y hy => decide_eq_decide.2 (hl y hy))

end EpsilonEridani.QFT.Jets
