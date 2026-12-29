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
above `yCut`, even when a later merge scale is again below the cut. Where no pair distance below
`yCut` is tied, every terminal history at `yCut` has the same jets (`jets_eq_of_isPairTieFree`), so
this fixes the number of jets of the clustering at `yCut`. No assumption on the recombination
scheme is needed.
In particular the merge scales are not assumed non-decreasing, which they need not be in the `E`
scheme, where the Durham distance is not merge-monotone
(`Frame.Witness.not_isMergeMonotone_durhamDist_eScheme_restFrameFour`).

The jet multiplicity at a cut with every beam distance at least the cut is therefore at least the
jet multiplicity at any larger cut, and on such cuts it is a non-increasing step function of the
cut, which can jump only at a merge scale of the clustering at the larger cut. Where the jets are a
function of the input, that is where no pair distance below the cut is tied along the way
(`jets_eq_of_isPairTieFree`), this is a statement about `jetMultiplicity`.

## Main statements

* `ClusterHistory.exists_clusterHistory_takeWhile`: for `yCut ≤ yCut'` and every beam distance at
  least `yCut`, a terminal history at the cut `yCut'` with merge scales `l` gives a terminal
  history at the cut `yCut` with merge scales `l.takeWhile (· < yCut)`.
* `ClusterHistory.scales_eq_of_isMinPairMergeUnique` and
  `ClusterHistory.scales_eq_of_isPairTieFree`: at an exclusive cut, terminal histories have
  the same merge scales if all minimizing pairs below the cut lead to the same recombined state
  at every reachable state. Pair tie-freeness is sufficient.
* `jetMultiplicity_eq_card_sub_length_takeWhile`: the jet multiplicity at the smaller cut is the
  number of particles minus the length of that initial segment, where no pair distance below the
  smaller cut is tied.
* `jetMultiplicity_le_jetMultiplicity_of_le` and `antitoneOn_jetMultiplicity`: the jet multiplicity
  does not increase with the cut, from a cut at most every beam distance, where no pair distance
  below the smaller cut is tied along the way.
* `jetMultiplicity_eq_jetMultiplicity_of_forall_mem`: two cuts between which no merge scale of the
  clustering at the larger cut lies give the same jet multiplicity, where no pair distance below
  either cut is tied along the way.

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

/-- All pairs attaining the minimum pair distance below the cut produce the same multiset
after recombination. Ties at larger distances do not affect the choice of merge. -/
def IsMinPairMergeUnique (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (P : Multiset V) : Prop :=
  ∀ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = P → (m.pairDist a b : WithTop ℝ) < yCut →
    (∀ (c d : V) (r' : Multiset V), c ::ₘ d ::ₘ r' = P → m.pairDist a b ≤ m.pairDist c d) →
    ∀ (c d : V) (r' : Multiset V), c ::ₘ d ::ₘ r' = P → m.pairDist c d = m.pairDist a b →
      R.merge c d ::ₘ r' = R.merge a b ::ₘ r

/-- Pair tie-freeness implies uniqueness of the recombined state for a minimizing pair. -/
theorem IsPairTieFree.isMinPairMergeUnique {P : Multiset V} (h : IsPairTieFree m yCut P) :
    IsMinPairMergeUnique m R yCut P :=
  fun a b r hr hcut _ c d r' hr' heq =>
    R.merge_cons_eq_merge_cons_of_sym2_eq (hr'.trans hr.symm)
      (h.eq_of_pairDist_eq a b c d r r' hr hr' hcut heq.symm).symm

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

/-- At a cut at most every beam distance, terminal histories from the same state record the
same scales if, at every reachable state, all minimizing pairs below the cut give the same
recombined pseudojets. -/
theorem scales_eq_of_isMinPairMergeUnique {l' : List ℝ} {t' : ClusterState V}
    (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (huniq : ∀ u, ReflTransGen (ClusterStep m R yCut) s u →
      IsMinPairMergeUnique m R yCut u.pseudojets)
    (h : ClusterHistory m R yCut s l t) (ht : t.IsTerminal)
    (h' : ClusterHistory m R yCut s l' t') (ht' : t'.IsTerminal) : l = l' := by
  induction h generalizing l' t' with
  | refl s =>
    exact (h'.eq_nil_of_le_pairDist fun a b r hr => by
      simp [ClusterState.isTerminal_def.1 ht] at hr).symm
  | beam a rest jets hstep h _ =>
    have hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ rest →
        yCut ≤ (m.pairDist c d : WithTop ℝ) :=
      fun _ _ _ hr => hstep.le_pairDist_of_beam (hb a) le_rfl hr
    exact ((ClusterHistory.beam a rest jets hstep h).eq_nil_of_le_pairDist hpair).trans
      (h'.eq_nil_of_le_pairDist hpair).symm
  | merge a b rest jets hpair hbeam hcut h ih =>
    have hstep := ClusterStep.merge (R := R) a b rest jets hpair hbeam hcut
    obtain ⟨tail, rfl, htail⟩ := h'.exists_cons_of_minPair ht' hpair
      (huniq _ .refl a b rest rfl hcut hpair)
      (fun c _ => WithTop.coe_lt_coe.1 (hcut.trans_le (hb c))) hcut
    rw [ih (fun u hu => huniq u (.head hstep hu)) ht htail ht']

/-- Pair tie-freeness in the reachable states of an exclusive clustering suffices for terminal
histories from the same state to record the same merge scales. -/
theorem scales_eq_of_isPairTieFree {l' : List ℝ} {t' : ClusterState V}
    (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → IsPairTieFree m yCut u.pseudojets)
    (h : ClusterHistory m R yCut s l t) (ht : t.IsTerminal)
    (h' : ClusterHistory m R yCut s l' t') (ht' : t'.IsTerminal) : l = l' :=
  h.scales_eq_of_isMinPairMergeUnique hb (fun u hu => (hsep u hu).isMinPairMergeUnique) ht h' ht'

end ClusterHistory

/-- The jet multiplicity of an exclusive clustering at the cut `yCut`, where no pair distance below
`yCut` is tied and every beam distance is at least `yCut`, is the number of particles minus the
length of the longest initial segment of the merge scales of any terminal history at a larger cut
`yCut'` that lies below `yCut`: the merges stop at the first merge scale at or above `yCut`. -/
theorem jetMultiplicity_eq_card_sub_length_takeWhile {s : Multiset V} {l : List ℝ}
    {t : ClusterState V} (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ)) (hle : yCut ≤ yCut')
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init s) u →
      IsPairTieFree m yCut u.pseudojets)
    (h : ClusterHistory m R yCut' (.init s) l t) (ht : t.IsTerminal) :
    jetMultiplicity m R yCut s =
      s.card - (l.takeWhile fun y : ℝ => (y : WithTop ℝ) < yCut).length := by
  obtain ⟨u, hu, hut⟩ := h.exists_clusterHistory_takeWhile hb hle ht
  rw [jetMultiplicity_def, jets_eq_of_isPairTieFree hsep hu.reflTransGen hut,
    ← hu.length_add_card_jets hut, Nat.add_sub_cancel_left]

/-- The jet multiplicity does not increase with the cut, from a cut at most every beam distance:
for cuts `yCut ≤ yCut'` with every beam distance at least `yCut`, the clustering at `yCut'` has at
most as many jets as the clustering at `yCut`, provided no pair distance below `yCut` is tied along
the way. No assumption is needed at `yCut'`, which may be `⊤`. -/
theorem jetMultiplicity_le_jetMultiplicity_of_le (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hle : yCut ≤ yCut') {s : Multiset V}
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init s) u →
      IsPairTieFree m yCut u.pseudojets) :
    jetMultiplicity m R yCut' s ≤ jetMultiplicity m R yCut s := by
  obtain ⟨l, hl⟩ := exists_clusterHistory_of_reflTransGen
    (reflTransGen_clusterStep_init_jets m R yCut' s)
  have hterm : ClusterState.IsTerminal ⟨0, jets m R yCut' s⟩ := ClusterState.isTerminal_def.2 rfl
  have hcard : l.length + (jets m R yCut' s).card = s.card := hl.length_add_card_jets hterm
  have hpre :=
    (List.takeWhile_prefix (l := l) fun y : ℝ => decide ((y : WithTop ℝ) < yCut)).length_le
  rw [jetMultiplicity_eq_card_sub_length_takeWhile hb hle hsep hl hterm, jetMultiplicity_def]
  omega

/-- The jet multiplicity of an exclusive clustering is a non-increasing function of the cut on the
cuts at most every beam distance, when no pair distance below any of these cuts is tied along the
way. -/
theorem antitoneOn_jetMultiplicity {s : Multiset V}
    (hsep : ∀ y, (∀ v, y ≤ (m.beamDist v : WithTop ℝ)) → ∀ u,
      ReflTransGen (ClusterStep m R y) (.init s) u → IsPairTieFree m y u.pseudojets) :
    AntitoneOn (fun y => jetMultiplicity m R y s) {y | ∀ v, y ≤ (m.beamDist v : WithTop ℝ)} :=
  fun _ hy₁ _ _ h₁₂ => jetMultiplicity_le_jetMultiplicity_of_le hy₁ h₁₂ (hsep _ hy₁)

/-- The jet multiplicity of an exclusive clustering is a step function of the cut, which can jump
only at a merge scale: two cuts `yCut₁`, `yCut₂` up to `yCut'`, each at most every beam distance,
give the same jet multiplicity when every merge scale of a terminal history at `yCut'`
lies on the same side of both, provided no pair distance below either cut is tied along the
way. -/
theorem jetMultiplicity_eq_jetMultiplicity_of_forall_mem {yCut₁ yCut₂ : WithTop ℝ}
    {s : Multiset V} {l : List ℝ} {t : ClusterState V}
    (hb₁ : ∀ v, yCut₁ ≤ (m.beamDist v : WithTop ℝ)) (hb₂ : ∀ v, yCut₂ ≤ (m.beamDist v : WithTop ℝ))
    (hle₁ : yCut₁ ≤ yCut') (hle₂ : yCut₂ ≤ yCut')
    (hsep₁ : ∀ u, ReflTransGen (ClusterStep m R yCut₁) (.init s) u →
      IsPairTieFree m yCut₁ u.pseudojets)
    (hsep₂ : ∀ u, ReflTransGen (ClusterStep m R yCut₂) (.init s) u →
      IsPairTieFree m yCut₂ u.pseudojets)
    (h : ClusterHistory m R yCut' (.init s) l t) (ht : t.IsTerminal)
    (hl : ∀ y ∈ l, (y : WithTop ℝ) < yCut₁ ↔ (y : WithTop ℝ) < yCut₂) :
    jetMultiplicity m R yCut₁ s = jetMultiplicity m R yCut₂ s := by
  rw [jetMultiplicity_eq_card_sub_length_takeWhile hb₁ hle₁ hsep₁ h ht,
    jetMultiplicity_eq_card_sub_length_takeWhile hb₂ hle₂ hsep₂ h ht]
  exact congrArg (s.card - List.length ·)
    (List.takeWhile_congr fun y hy => decide_eq_decide.2 (hl y hy))

end EpsilonEridani.QFT.Jets
