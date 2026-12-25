/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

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
distance at least `yCut'`. The merges a clustering at `yCut'` performs, in order, at the merge
scales `l`, are those of the clustering at `yCut` as long as they occur below `yCut`: the clustering
at `yCut` performs exactly the merges of the longest initial segment
`l.takeWhile (· < yCut)` of `l` below the cut, and stops at the first merge scale at or above it,
even when a later merge scale is again below the cut. No assumption on the recombination scheme is
needed, so this holds in the `E` scheme, where the merge scales themselves need not be
non-decreasing (`Frame.Witness.exists_clusterHistory_genKtMeasure_eScheme_not_sortedLE`).

The jet multiplicity of an exclusive clustering is therefore a non-increasing step function of the
cut, which can jump only at a merge scale of the clustering at the larger cut. Where the jets are a
function of the input, that is where no pair distance below the cut is tied along the way
(`jets_eq_of_isPairTieFree`), this is a statement about `jetMultiplicity`.

## Main statements

* `ClusterStep.le_pairDist_of_beam`: when the beam distance of a pseudojet is at least the cut, a
  step completing it as a jet applies only once every pair distance is at least the cut.
* `ClusterHistory.eq_nil_of_le_pairDist`: from a state at which every pair distance is at least the
  cut, a history performs no merge.
* `ClusterHistory.exists_clusterHistory_takeWhile`: for `yCut ≤ yCut'` and every beam distance at
  least `yCut'`, a terminal history at the cut `yCut'` with merge scales `l` gives a terminal
  history at the cut `yCut` with merge scales `l.takeWhile (· < yCut)`.
* `jetMultiplicity_eq_card_sub_length_takeWhile`: the jet multiplicity at the smaller cut is the
  number of particles minus the length of that initial segment, where no pair distance below the
  smaller cut is tied.
* `jetMultiplicity_le_jetMultiplicity_of_le` and `antitoneOn_jetMultiplicity`: the jet multiplicity
  does not increase with the cut.
* `jetMultiplicity_eq_jetMultiplicity_of_forall_mem`: two cuts between which no merge scale of the
  clustering at the larger cut lies give the same jet multiplicity.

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

/-- When the beam distance of `a` is at least the cut, a step completing the jet `a` applies only
once every pair distance of the pseudojets is at least the cut: a pair below the cut is below the
beam distance of `a`, and is merged first. -/
theorem ClusterStep.le_pairDist_of_beam {a : V} (hb : yCut ≤ (m.beamDist a : WithTop ℝ))
    {rest jets : Multiset V} (h : ClusterStep m R yCut ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩)
    {c d : V} {r : Multiset V} (hr : c ::ₘ d ::ₘ r = a ::ₘ rest) :
    yCut ≤ (m.pairDist c d : WithTop ℝ) := by
  generalize hs : (⟨a ::ₘ rest, jets⟩ : ClusterState V) = s at h
  generalize ht : (⟨rest, a ::ₘ jets⟩ : ClusterState V) = t at h
  cases h with
  | merge a' b' rest' jets' =>
    -- a merge keeps the completed jets, which a step completing `a` does not
    simp only [ClusterState.mk.injEq] at hs ht
    obtain ⟨-, rfl⟩ := hs
    exact absurd (congrArg Multiset.card ht.2) (by simp)
  | beam a' rest' jets' _ hpair =>
    simp only [ClusterState.mk.injEq] at hs ht
    obtain ⟨hs, rfl⟩ := hs
    obtain ⟨rfl, hj⟩ := ht
    obtain rfl := (Multiset.cons_inj_left jets).1 hj
    rcases hpair c d r (hr.trans hs) with h | h
    · exact hb.trans (WithTop.coe_le_coe.2 h)
    · exact h

namespace ClusterHistory

variable {s t : ClusterState V} {l : List ℝ}

/-- From a state at which every pair distance of the pseudojets is at least the cut, a history
performs no merge: removing pseudojets keeps every pair distance at least the cut. -/
theorem eq_nil_of_le_pairDist (h : ClusterHistory m R yCut s l t)
    (hs : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = s.pseudojets →
      yCut ≤ (m.pairDist c d : WithTop ℝ)) : l = [] := by
  induction h with
  | refl => rfl
  | merge a b rest jets _ _ hcut _ _ => exact absurd (hs a b rest rfl) hcut.not_ge
  | beam a rest jets _ _ ih =>
    refine ih fun c d r hr => hs c d (a ::ₘ r) ?_
    simp only at hr ⊢
    rw [← hr, Multiset.cons_swap d a, Multiset.cons_swap c a]

end ClusterHistory

/-- From a state at which every pair distance of the pseudojets is at least the cut, a history with
no merge reaches a terminal state. -/
theorem exists_clusterHistory_nil_isTerminal_of_le_pairDist (m : ClusteringMeasure V)
    (R : RecombinationScheme V) {s : ClusterState V}
    (hs : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = s.pseudojets →
      yCut ≤ (m.pairDist c d : WithTop ℝ)) :
    ∃ u, ClusterHistory m R yCut s [] u ∧ u.IsTerminal := by
  obtain ⟨u, hsu, hu⟩ := exists_reflTransGen_clusterStep_isTerminal m R yCut s
  obtain ⟨l, hl⟩ := exists_clusterHistory_of_reflTransGen hsu
  exact ⟨u, hl.eq_nil_of_le_pairDist hs ▸ hl, hu⟩

namespace ClusterHistory

variable {s t : ClusterState V} {l : List ℝ}

/-- The clustering at a smaller cut performs the merges of the clustering at a larger cut up to the
first merge scale at or above the smaller cut. For cuts `yCut ≤ yCut'` with every beam distance at
least `yCut'`, a terminal history at the cut `yCut'` with merge scales `l` gives a terminal history
at the cut `yCut`, from the same state, with merge scales `l.takeWhile (· < yCut)`. -/
theorem exists_clusterHistory_takeWhile (hb : ∀ v, yCut' ≤ (m.beamDist v : WithTop ℝ))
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
    -- the larger cut, and neither history merges again
    have hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ rest →
        yCut' ≤ (m.pairDist c d : WithTop ℝ) := fun _ _ _ hr => hstep.le_pairDist_of_beam (hb a) hr
    rw [(ClusterHistory.beam a rest jets hstep h).eq_nil_of_le_pairDist hpair]
    exact exists_clusterHistory_nil_isTerminal_of_le_pairDist m R fun c d r hr =>
      hle.trans (hpair c d r hr)

end ClusterHistory

/-- The jet multiplicity of an exclusive clustering at the cut `yCut`, where no pair distance below
`yCut` is tied, is the number of particles minus the number of merge scales, in order, below `yCut`
of any terminal history at a larger cut `yCut'` with every beam distance at least `yCut'`: the
merges stop at the first merge scale at or above `yCut`. -/
theorem jetMultiplicity_eq_card_sub_length_takeWhile {s : Multiset V} {l : List ℝ}
    {t : ClusterState V} (hb : ∀ v, yCut' ≤ (m.beamDist v : WithTop ℝ)) (hle : yCut ≤ yCut')
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init s) u →
      IsPairTieFree m yCut u.pseudojets)
    (h : ClusterHistory m R yCut' (.init s) l t) (ht : t.IsTerminal) :
    jetMultiplicity m R yCut s =
      s.card - (l.takeWhile fun y : ℝ => (y : WithTop ℝ) < yCut).length := by
  obtain ⟨u, hu, hut⟩ := h.exists_clusterHistory_takeWhile hb hle ht
  rw [jetMultiplicity_def, jets_eq_of_isPairTieFree hsep hu.reflTransGen hut,
    ← hu.length_add_card_jets hut, Nat.add_sub_cancel_left]

/-- The jet multiplicity of an exclusive clustering does not increase with the cut: for cuts
`yCut ≤ yCut'` with every beam distance at least `yCut'`, the clustering at `yCut'` has at most as
many jets as the clustering at `yCut`, provided no pair distance below `yCut` is tied along the
way. No tie-freeness is needed at `yCut'`: every terminal history at `yCut'` has at most as many
jets as the clustering at `yCut`. -/
theorem jetMultiplicity_le_jetMultiplicity_of_le (hb : ∀ v, yCut' ≤ (m.beamDist v : WithTop ℝ))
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
cuts up to `yCut'`, when every beam distance is at least `yCut'` and no pair distance below any of
these cuts is tied along the way. -/
theorem antitoneOn_jetMultiplicity (hb : ∀ v, yCut' ≤ (m.beamDist v : WithTop ℝ)) {s : Multiset V}
    (hsep : ∀ y ≤ yCut', ∀ u, ReflTransGen (ClusterStep m R y) (.init s) u →
      IsPairTieFree m y u.pseudojets) :
    AntitoneOn (fun y => jetMultiplicity m R y s) (Set.Iic yCut') :=
  fun _ hy₁ _ hy₂ h₁₂ => jetMultiplicity_le_jetMultiplicity_of_le
    (fun v => (Set.mem_Iic.1 hy₂).trans (hb v)) h₁₂ (hsep _ hy₁)

/-- The jet multiplicity of an exclusive clustering is a step function of the cut, which can jump
only at a merge scale: two cuts `yCut₁`, `yCut₂` up to `yCut'`, with every beam distance at least
`yCut'`, give the same jet multiplicity when every merge scale of a terminal history at `yCut'`
lies on the same side of both, provided no pair distance below either cut is tied along the
way. -/
theorem jetMultiplicity_eq_jetMultiplicity_of_forall_mem {yCut₁ yCut₂ : WithTop ℝ}
    {s : Multiset V} {l : List ℝ} {t : ClusterState V}
    (hb : ∀ v, yCut' ≤ (m.beamDist v : WithTop ℝ)) (hle₁ : yCut₁ ≤ yCut') (hle₂ : yCut₂ ≤ yCut')
    (hsep₁ : ∀ u, ReflTransGen (ClusterStep m R yCut₁) (.init s) u →
      IsPairTieFree m yCut₁ u.pseudojets)
    (hsep₂ : ∀ u, ReflTransGen (ClusterStep m R yCut₂) (.init s) u →
      IsPairTieFree m yCut₂ u.pseudojets)
    (h : ClusterHistory m R yCut' (.init s) l t) (ht : t.IsTerminal)
    (hl : ∀ y ∈ l, (y : WithTop ℝ) < yCut₁ ↔ (y : WithTop ℝ) < yCut₂) :
    jetMultiplicity m R yCut₁ s = jetMultiplicity m R yCut₂ s := by
  rw [jetMultiplicity_eq_card_sub_length_takeWhile hb hle₁ hsep₁ h ht,
    jetMultiplicity_eq_card_sub_length_takeWhile hb hle₂ hsep₂ h ht]
  congr 2
  clear h ht
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.takeWhile_cons, hl y List.mem_cons_self]
    split_ifs
    · exact congrArg (y :: ·) (ih fun z hz => hl z (List.mem_cons_of_mem y hz))
    · rfl

end EpsilonEridani.QFT.Jets
