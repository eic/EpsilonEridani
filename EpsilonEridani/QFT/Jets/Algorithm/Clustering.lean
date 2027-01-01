/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Data.Multiset.AddSub
public import EpsilonEridani.Mathematics.Data.Sym.Sym2
public import EpsilonEridani.QFT.Jets.Algorithm.Distance
public import EpsilonEridani.QFT.Jets.Observable.Recombination
import EpsilonEridani.Mathematics.Data.Multiset.OffDiag

/-!
# The clustering specification of a sequential-recombination jet algorithm

A sequential-recombination jet algorithm is specified here as a relation, one step at a time,
rather than as a recursive function, so that termination and existence of its output, and its
uniqueness when no pair distance below the cut is tied, are theorems about the specification and
hold for every implementation meeting it.

* `ClusterState V` is the state of the algorithm: the pseudojets still to be clustered and the
  jets already completed. `ClusterState.init s` starts from a final state `s`, every particle a
  pseudojet and no jet completed.
* `ClusterStep m R yCut` is one step, for a clustering measure `m`, a recombination scheme `R`
  and a cut `yCut : WithTop ℝ`. Either the pair of pseudojets of smallest pair distance is merged
  by `R`, when that distance is at most every beam distance and below the cut, or the pseudojet
  of smallest beam distance is declared a completed jet, when every pair distance below the cut
  is at least its beam distance; at a tie between the two both steps apply. The cut `⊤`
  is the inclusive algorithm, in which every pseudojet ends as a jet against the beam. An
  exclusive algorithm with no beam distance, such as the exclusive Durham algorithm with a real
  cut, is a constant beam distance at least the cut: pseudojets are merged while some pair
  distance is below the cut, and the pseudojets left are then completed as jets one by one. With
  a real cut and a varying beam distance, such as that of `Frame.genKtMeasure`, every pseudojet
  completed against the beam is still kept as a jet, even when its beam distance is below the cut,
  so the specification is then not the exclusive algorithm of Catani–Dokshitzer–Seymour–Webber,
  which assigns such pseudojets to beam jets and drops them; only the inclusive case and the case
  of a constant beam distance are the standard algorithms.
* `ClusterState.IsTerminal` holds for the states with no pseudojet left, the outputs of the
  clustering.
* `jets m R yCut s` is the multiset of jets of the final state `s`: the completed jets of a
  terminal state reached from `ClusterState.init s`, chosen among them when several are reached.

The minimality of a pair is a condition on pairs at two distinct positions of the multiset, which
is phrased as a decomposition `c ::ₘ d ::ₘ rest'` of the same multiset, equivalently as
`c ::ₘ {d} ≤ P` (`Multiset.exists_cons_cons_eq_iff`); a momentum occurring once is therefore
never paired with itself.

## Main statements

* `ClusterStep.card_pseudojets_add_one`: every step removes exactly one pseudojet, so the
  clustering terminates (`wellFounded_swap_clusterStep`).
* `exists_clusterStep` and `isTerminal_iff_forall_not_clusterStep`: a step applies exactly when a
  pseudojet remains, so the states on which no step applies are the terminal ones.
* `exists_reflTransGen_clusterStep_isTerminal`: from every state a history of steps reaches a
  terminal state.
* `ClusterStep.le_pairDist_of_beam`: for `y` at most the cut and at most the beam distance of a
  pseudojet, a step completing it as a jet applies only once every pair distance is at least `y`.
* `IsMinPairMergeUnique`: all minimizing pairs below the cut give the same recombined state.
* `clusterStep_cons_cons_iff_of_pairDist_le_of_merge_cons_eq`: a minimizing pair below the cut
  and every beam distance determines the first step if all tied pairs recombine identically.
* `ClusterStep.eq_or_join_of_isPairTieFree`, `join_reflTransGen_clusterStep_of_isPairTieFree` and
  `eq_of_reflTransGen_clusterStep_of_isPairTieFree`: when no pair distance below the cut is tied
  with another pair distance or with a beam distance (`IsPairTieFree`) at every state a history
  passes through, two steps from a state agree or are joined by one further step each, any two
  histories can be continued to a common state, and the terminal state is unique. Ties between
  beam distances are allowed, so this covers a constant beam distance, as in the exclusive
  algorithms above and the Cambridge–Aachen algorithm.
* `reflTransGen_clusterStep_absSub_tie` and `exists_reflTransGen_clusterStep_jets_card_ne`: with a
  tie between two pair distances the terminal state is not unique, even in its number of jets; the
  tie decides which pair is merged first, and the two choices end with one and with two jets.
* `jets_sum_eq_of_reflTransGen_clusterStep_eScheme`: in the `E` scheme the completed jets of a
  terminal state reached from `ClusterState.init s` add up to the total momentum `s.sum` of the
  input, so `(jets m (eScheme V) yCut s).sum = s.sum` (`jets_sum_eScheme`).
* `jets_eq_of_isPairTieFree`: when no pair distance below the cut is tied along the way, every
  history ending in a terminal state ends with the jets `jets m R yCut s`, which are then a
  function of the input; `jets_congr`: two final states whose clusterings reach the same terminal
  states have the same jets.
* `jetMultiplicity m R yCut s` is the number of jets, at most the number of particles of `s`
  (`jetMultiplicity_le`).

## References

* S. Catani, Yu. L. Dokshitzer, M. H. Seymour and B. R. Webber, *Longitudinally-invariant
  `k_⊥`-clustering algorithms for hadron-hadron collisions*, Nucl. Phys. B 406 (1993) 187.
* S. D. Ellis and D. E. Soper, *Successive combination jet algorithm for hadron collisions*,
  Phys. Rev. D 48 (1993) 3160.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

variable {V : Type*}

/-- The state of a sequential-recombination jet algorithm: the pseudojets still to be clustered
and the jets already completed. -/
@[ext]
structure ClusterState (V : Type*) where
  /-- The pseudojets still to be clustered. -/
  pseudojets : Multiset V
  /-- The jets already completed. -/
  jets : Multiset V

namespace ClusterState

/-- The state at the start of clustering the final state `s`: every particle is a pseudojet, and
no jet has been completed. -/
def init (s : Multiset V) : ClusterState V :=
  ⟨s, 0⟩

theorem init_def (s : Multiset V) : init s = ⟨s, 0⟩ :=
  (rfl)

@[simp]
theorem init_pseudojets (s : Multiset V) : (init s).pseudojets = s :=
  (rfl)

@[simp]
theorem init_jets (s : Multiset V) : (init s).jets = 0 :=
  (rfl)

/-- A state is *terminal* if no pseudojet is left: all of them have been completed into jets, and
the jets of a terminal state are the output of the clustering. -/
def IsTerminal (s : ClusterState V) : Prop :=
  s.pseudojets = 0

@[simp]
theorem isTerminal_def {s : ClusterState V} : s.IsTerminal ↔ s.pseudojets = 0 :=
  Iff.rfl

end ClusterState

/-- One step of a sequential-recombination jet algorithm with clustering measure `m`,
recombination scheme `R` and cut `yCut`.

* `merge`: the pair `a`, `b` at two distinct positions of the pseudojets, whose pair distance is
  the smallest pair distance, at most every beam distance and below the cut, is replaced by the
  merged pseudojet `R.merge a b`.
* `beam`: the pseudojet `a`, whose beam distance is the smallest, is declared a completed jet,
  provided every pair distance is at least the beam distance of `a` or at least the cut.

At a tie between the smallest pair distance, when it is below the cut, and the smallest beam
distance, both steps apply. -/
inductive ClusterStep (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ) :
    ClusterState V → ClusterState V → Prop
  /-- Merge the closest pair of pseudojets. -/
  | merge (a b : V) (rest jets : Multiset V)
      (hpair : ∀ (c d : V) (rest' : Multiset V), c ::ₘ d ::ₘ rest' = a ::ₘ b ::ₘ rest →
        m.pairDist a b ≤ m.pairDist c d)
      (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b ≤ m.beamDist c)
      (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
      ClusterStep m R yCut ⟨a ::ₘ b ::ₘ rest, jets⟩ ⟨R.merge a b ::ₘ rest, jets⟩
  /-- Declare the pseudojet closest to the beam a completed jet. -/
  | beam (a : V) (rest jets : Multiset V)
      (hbeam : ∀ c ∈ a ::ₘ rest, m.beamDist a ≤ m.beamDist c)
      (hpair : ∀ (c d : V) (rest' : Multiset V), c ::ₘ d ::ₘ rest' = a ::ₘ rest →
        m.beamDist a ≤ m.pairDist c d ∨ yCut ≤ (m.pairDist c d : WithTop ℝ)) :
      ClusterStep m R yCut ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩

variable {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}
  {s t t₁ t₂ : ClusterState V}

namespace ClusterStep

/-- Every step removes exactly one pseudojet. -/
theorem card_pseudojets_add_one (h : ClusterStep m R yCut s t) :
    t.pseudojets.card + 1 = s.pseudojets.card := by
  cases h <;> simp

/-- Every step decreases the number of pseudojets, the measure of the termination argument. -/
theorem card_pseudojets_lt (h : ClusterStep m R yCut s t) :
    t.pseudojets.card < s.pseudojets.card := by
  simp [← h.card_pseudojets_add_one]

/-- A step applies only while a pseudojet remains. -/
theorem pseudojets_ne_zero (h : ClusterStep m R yCut s t) : s.pseudojets ≠ 0 := by
  rw [← Multiset.card_pos]
  exact (Nat.zero_le _).trans_lt h.card_pseudojets_lt

/-- No step applies to a terminal state. -/
theorem not_isTerminal (h : ClusterStep m R yCut s t) : ¬ s.IsTerminal :=
  h.pseudojets_ne_zero

/-- A step does not increase the number of pseudojets and jets together, so a clustering never
produces more jets than its input has particles. -/
theorem card_add_card_le (h : ClusterStep m R yCut s t) :
    t.pseudojets.card + t.jets.card ≤ s.pseudojets.card + s.jets.card := by
  cases h <;> grind [Multiset.card_cons]

/-- In the `E` scheme a step conserves the total momentum of the pseudojets and jets together. -/
theorem sum_add_sum_eScheme [AddCommMonoid V]
    (h : ClusterStep m (eScheme V) yCut s t) :
    t.pseudojets.sum + t.jets.sum = s.pseudojets.sum + s.jets.sum := by
  cases h <;> simp [eScheme_merge, add_assoc, add_left_comm]

end ClusterStep

/-- Termination of the clustering: there is no infinite sequence of steps, since every step
removes a pseudojet. -/
theorem wellFounded_swap_clusterStep (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) : WellFounded (Function.swap (ClusterStep m R yCut)) :=
  Subrelation.wf (fun h => h.card_pseudojets_lt)
    (InvImage.wf (fun s : ClusterState V => s.pseudojets.card) wellFounded_lt)

/-- A step applies to every state with a pseudojet left. -/
theorem exists_clusterStep (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (h : s.pseudojets ≠ 0) : ∃ t, ClusterStep m R yCut s t := by
  classical
  rcases s with ⟨P, J⟩
  -- a pseudojet `a` of smallest beam distance
  obtain ⟨a, ha, hamin⟩ := P.toFinset.exists_min_image m.beamDist (Multiset.toFinset_nonempty.2 h)
  simp only [Multiset.mem_toFinset] at ha hamin
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem ha
  by_cases hp : ∀ (c d : V) (rest' : Multiset V), c ::ₘ d ::ₘ rest' = a ::ₘ rest →
      m.beamDist a ≤ m.pairDist c d ∨ yCut ≤ (m.pairDist c d : WithTop ℝ)
  · exact ⟨_, .beam a rest J hamin hp⟩
  push Not at hp
  obtain ⟨c, d, r, hcd, hcb, hcc⟩ := hp
  -- some pair calls for a merge, so a pair of smallest pair distance does
  obtain ⟨⟨a', b'⟩, hx, hmin⟩ := (multisetOffDiagFinset (a ::ₘ rest)).exists_min_image
    (fun p => m.pairDist p.1 p.2) ⟨(c, d), mem_multisetOffDiagFinset.2 ⟨r, hcd⟩⟩
  have hmem : ∀ (e f : V) (r'' : Multiset V), e ::ₘ f ::ₘ r'' = a ::ₘ rest →
      m.pairDist a' b' ≤ m.pairDist e f := fun e f r'' he =>
    hmin (e, f) (mem_multisetOffDiagFinset.2 ⟨r'', he⟩)
  obtain ⟨r', hx⟩ := mem_multisetOffDiagFinset.1 hx
  have hle : m.pairDist a' b' ≤ m.pairDist c d := hmem c d r hcd
  rw [← hx]
  refine ⟨_, .merge a' b' r' J (fun e f r'' he => hmem e f r'' (he.trans hx))
    (fun e he => (hle.trans hcb.le).trans (hamin e (hx ▸ he))) ?_⟩
  exact (WithTop.coe_le_coe.2 hle).trans_lt hcc

/-- A state is terminal exactly when no step applies to it. -/
theorem isTerminal_iff_forall_not_clusterStep :
    s.IsTerminal ↔ ∀ t, ¬ ClusterStep m R yCut s t := by
  refine ⟨fun h t ht => ht.not_isTerminal h, fun h => ?_⟩
  by_contra hs
  obtain ⟨t, ht⟩ := exists_clusterStep m R yCut hs
  exact h t ht

/-- Existence of an output: from every state a finite history of steps reaches a terminal
state. -/
theorem exists_reflTransGen_clusterStep_isTerminal (m : ClusteringMeasure V)
    (R : RecombinationScheme V) (yCut : WithTop ℝ) (s : ClusterState V) :
    ∃ t, ReflTransGen (ClusterStep m R yCut) s t ∧ t.IsTerminal := by
  induction s using (wellFounded_swap_clusterStep m R yCut).induction with
  | _ s ih =>
    by_cases hs : s.IsTerminal
    · exact ⟨s, .refl, hs⟩
    obtain ⟨t, hst⟩ := exists_clusterStep m R yCut hs
    obtain ⟨u, htu, hu⟩ := ih t hst
    exact ⟨u, .head hst htu, hu⟩

/-- Along a history the number of pseudojets does not increase. -/
theorem card_pseudojets_le_of_reflTransGen_clusterStep
    (h : ReflTransGen (ClusterStep m R yCut) s t) : t.pseudojets.card ≤ s.pseudojets.card := by
  simpa [reflTransGen_eq_self] using h.lift (p := (· ≥ ·))
    (fun u => u.pseudojets.card) fun _ _ h => h.card_pseudojets_lt.le

/-- Along a history the number of pseudojets and jets together does not increase. -/
theorem card_add_card_le_of_reflTransGen_clusterStep (h : ReflTransGen (ClusterStep m R yCut) s t) :
    t.pseudojets.card + t.jets.card ≤ s.pseudojets.card + s.jets.card := by
  simpa [reflTransGen_eq_self] using h.lift (p := (· ≥ ·))
    (fun u => u.pseudojets.card + u.jets.card) fun _ _ h => h.card_add_card_le

/-- A clustering of the final state `s` completes at most as many jets as `s` has particles. -/
theorem card_jets_le_of_reflTransGen_clusterStep_init {s : Multiset V}
    (h : ReflTransGen (ClusterStep m R yCut) (.init s) t) : t.jets.card ≤ s.card := by
  simpa using (card_add_card_le_of_reflTransGen_clusterStep h).trans' (Nat.le_add_left _ _)

/-- In the `E` scheme a history conserves the total momentum of the pseudojets and jets
together. -/
theorem sum_add_sum_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V]
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) s t) :
    t.pseudojets.sum + t.jets.sum = s.pseudojets.sum + s.jets.sum := by
  simpa [reflTransGen_eq_self, eq_comm] using h.lift (p := Eq)
    (fun u => u.pseudojets.sum + u.jets.sum) fun _ _ h => h.sum_add_sum_eScheme.symm

/-- Conservation of momentum in the `E` scheme: the completed jets of a terminal state reached by
clustering the final state `s` add up to the total momentum of `s`. -/
theorem jets_sum_eq_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V] {s : Multiset V}
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init s) t)
    (ht : t.IsTerminal) : t.jets.sum = s.sum := by
  simpa [ClusterState.isTerminal_def.1 ht] using sum_add_sum_of_reflTransGen_clusterStep_eScheme h

/-! ### Uniqueness when no pair distance is tied -/

/-- No pair distance below the cut `yCut` of a multiset `P` of pseudojets is *tied*: a pair at
distinct positions of `P` whose pair distance is below the cut has the pair distance of another
pair only if they are the same unordered pair of momenta, and its pair distance equals no beam
distance. Ties between beam distances, and ties among pair distances at or above the cut, which
never cause a merge, are allowed. -/
structure IsPairTieFree (m : ClusteringMeasure V) (yCut : WithTop ℝ) (P : Multiset V) : Prop where
  /-- Equal pair distances below the cut come from the same unordered pair of momenta. -/
  eq_of_pairDist_eq : ∀ (a b c d : V) (r r' : Multiset V), a ::ₘ b ::ₘ r = P →
    c ::ₘ d ::ₘ r' = P → (m.pairDist a b : WithTop ℝ) < yCut →
    m.pairDist a b = m.pairDist c d → s(a, b) = s(c, d)
  /-- No pair distance below the cut equals a beam distance. -/
  pairDist_ne_beamDist : ∀ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = P →
    (m.pairDist a b : WithTop ℝ) < yCut → ∀ c ∈ P, m.pairDist a b ≠ m.beamDist c

/-- At most two pseudojets form at most one unordered pair, so no two pair distances can be tied
and only a tie of a pair distance below the cut with a beam distance remains to be excluded. -/
theorem isPairTieFree_of_card_le_two {P : Multiset V} (hP : P.card ≤ 2)
    (h : ∀ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = P → (m.pairDist a b : WithTop ℝ) < yCut →
      ∀ c ∈ P, m.pairDist a b ≠ m.beamDist c) :
    IsPairTieFree m yCut P :=
  ⟨fun _ _ _ _ _ _ hr hr' _ _ => sym2_eq_of_cons_cons_eq_of_card_le_two hP hr hr', h⟩

/-- The only pair at two distinct positions of a two-element multiset `a ::ₘ {b}` is `a`, `b` in
one order or the other, so its pair distance is `m.pairDist a b`. -/
theorem ClusteringMeasure.pairDist_eq_of_cons_cons_eq_cons_singleton (m : ClusteringMeasure V)
    {a b c d : V} {r : Multiset V} (h : c ::ₘ d ::ₘ r = a ::ₘ {b}) :
    m.pairDist c d = m.pairDist a b :=
  m.pairDist_eq_of_sym2_eq (Multiset.cons_cons_eq_cons_singleton_iff.1 h).2

/-- When no pair distance is tied and the pair `a`, `b` meets the merge conditions, the beam
condition of a member `c` fails on that pair, so a merge of `a` with `b` and a beam step on `c` do
not both apply. -/
private theorem IsPairTieFree.not_beamDist_le_pairDist_or_le_pairDist {a b c : V}
    {rest : Multiset V} (hP : IsPairTieFree m yCut (a ::ₘ b ::ₘ rest))
    (hb : ∀ e ∈ a ::ₘ b ::ₘ rest, m.pairDist a b ≤ m.beamDist e)
    (hc : (m.pairDist a b : WithTop ℝ) < yCut) (hcP : c ∈ a ::ₘ b ::ₘ rest) :
    ¬ (m.beamDist c ≤ m.pairDist a b ∨ yCut ≤ (m.pairDist a b : WithTop ℝ)) := by
  rintro (h | h)
  · exact hP.pairDist_ne_beamDist a b rest rfl hc c hcP (le_antisymm (hb c hcP) h)
  · exact absurd hc (not_lt.2 h)

/-- Beam steps on two pseudojets of equal smallest beam distance commute: if `a` meets the beam
conditions in `a ::ₘ c ::ₘ rest` and `c` has the beam distance of `a`, then once `a` is completed,
`c` meets them in `c ::ₘ rest`. -/
theorem ClusterStep.beam_of_beamDist_eq {a c : V} {rest : Multiset V} (jets : Multiset V)
    (hbeam : ∀ e ∈ a ::ₘ c ::ₘ rest, m.beamDist a ≤ m.beamDist e)
    (hpair : ∀ (e f : V) (rest' : Multiset V), e ::ₘ f ::ₘ rest' = a ::ₘ c ::ₘ rest →
      m.beamDist a ≤ m.pairDist e f ∨ yCut ≤ (m.pairDist e f : WithTop ℝ))
    (hac : m.beamDist a = m.beamDist c) :
    ClusterStep m R yCut ⟨c ::ₘ rest, jets⟩ ⟨rest, c ::ₘ jets⟩ := by
  rw [hac] at hbeam hpair
  exact .beam c rest jets (fun e he => hbeam e (Multiset.mem_cons_of_mem he))
    (Multiset.forall_cons_cons_eq_of_le (Multiset.le_cons_self _ _) hpair)

/-- For `y` at most the cut and at most the beam distance of `a`, a step completing the jet `a`
applies only once every pair distance of the pseudojets is at least `y`: a pair below `y` is below
both the cut and the beam distance of `a`, and is merged first. -/
theorem ClusterStep.le_pairDist_of_beam {a : V} {y : WithTop ℝ}
    (hb : y ≤ (m.beamDist a : WithTop ℝ)) (hy : y ≤ yCut)
    {rest jets : Multiset V} (h : ClusterStep m R yCut ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩)
    {c d : V} {r : Multiset V} (hr : c ::ₘ d ::ₘ r = a ::ₘ rest) :
    y ≤ (m.pairDist c d : WithTop ℝ) := by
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
    · exact hy.trans h

/-- A single remaining pseudojet `a` is declared a completed jet: there is no other pseudojet to
compare its beam distance with and no pair to merge. -/
theorem ClusterStep.beam_singleton (a : V) (jets : Multiset V) :
    ClusterStep m R yCut ⟨a ::ₘ 0, jets⟩ ⟨0, a ::ₘ jets⟩ :=
  .beam a 0 jets (fun _ _ => by simp_all) fun _ _ _ h => by
    have := congrArg Multiset.card h
    simp at this

/-- Merging the same unordered pair of two decompositions `a ::ₘ b ::ₘ rest = c ::ₘ d ::ₘ rest'`
of a multiset of pseudojets gives the same pseudojets. -/
theorem RecombinationScheme.merge_cons_eq_merge_cons_of_sym2_eq (R : RecombinationScheme V)
    {a b c d : V} {rest rest' : Multiset V} (hs : a ::ₘ b ::ₘ rest = c ::ₘ d ::ₘ rest')
    (h : s(a, b) = s(c, d)) : R.merge a b ::ₘ rest = R.merge c d ::ₘ rest' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
    rw [hs]
  · rw [Multiset.cons_swap, Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
    rw [hs, R.merge_comm]

/-- Pairs attaining the minimum distance are equal as unordered pairs. Distances above the
minimum may tie. -/
def IsMinPairUnique (d : V → V → ℝ) (P : Multiset V) : Prop :=
  ∀ a b r, a ::ₘ b ::ₘ r = P →
    (∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e) →
    ∀ c e r', c ::ₘ e ::ₘ r' = P → d a b = d c e → s(a, b) = s(c, e)

/-- Uniqueness means that a minimizing pair agrees as an unordered pair with every pair at the
same distance. -/
theorem isMinPairUnique_def {d : V → V → ℝ} {P : Multiset V} :
    IsMinPairUnique d P ↔
      ∀ a b r, a ::ₘ b ::ₘ r = P →
        (∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e) →
        ∀ c e r', c ::ₘ e ::ₘ r' = P → d a b = d c e → s(a, b) = s(c, e) :=
  Iff.rfl

/-- A unique minimizing pair is strictly closer than every other unordered pair. -/
theorem IsMinPairUnique.lt_of_ne {d : V → V → ℝ} {P : Multiset V} (h : IsMinPairUnique d P)
    {a b c e : V} {r r' : Multiset V} (hr : a ::ₘ b ::ₘ r = P) (hr' : c ::ₘ e ::ₘ r' = P)
    (hmin : ∀ f j t, f ::ₘ j ::ₘ t = P → d a b ≤ d f j) (hne : s(a, b) ≠ s(c, e)) :
    d a b < d c e :=
  lt_of_le_of_ne (hmin c e r' hr') fun heq =>
    hne (isMinPairUnique_def.1 h a b r hr hmin c e r' hr' heq)

/-- A minimizing pair that is strictly closer than all other unordered pairs is unique. -/
theorem isMinPairUnique_of_lt_of_ne {d : V → V → ℝ} {P : Multiset V}
    {a b : V} {r : Multiset V} (hr : a ::ₘ b ::ₘ r = P)
    (hlt : ∀ c e r', c ::ₘ e ::ₘ r' = P → s(a, b) ≠ s(c, e) → d a b < d c e) :
    IsMinPairUnique d P := by
  intro c e r' hr' hmin f j t ht heq
  have he : s(a, b) = s(c, e) :=
    not_not.1 fun hne => (hlt c e r' hr' hne).not_ge (hmin a b r hr)
  have hj : s(a, b) = s(f, j) :=
    not_not.1 fun hne => (hlt f j t ht hne).not_ge (heq ▸ hmin a b r hr)
  exact he.symm.trans hj

/-- A multiset with at most two entries has at most one unordered pair at distinct positions. -/
theorem isMinPairUnique_of_card_le_two {d : V → V → ℝ} {P : Multiset V} (hP : P.card ≤ 2) :
    IsMinPairUnique d P :=
  fun _ _ _ hr _ _ _ _ hr' _ => sym2_eq_of_cons_cons_eq_of_card_le_two hP hr hr'

/-- When neither minimizing endpoint occurs in the mapped remainder, the minimizing pair in
the image is strictly closer than the image of every other unordered pair of source entries. -/
theorem IsMinPairUnique.lt_of_ne_map {A : Type*} {f : A → V} {dist : V → V → ℝ}
    {a b : A} {r : Multiset A} {P : Multiset V}
    (huniq : IsMinPairUnique dist P) (hP : (a ::ₘ b ::ₘ r).map f = P)
    (ha : f a ∉ r.map f) (hb : f b ∉ r.map f)
    (hmin : ∀ c d r', c ::ₘ d ::ₘ r' = P → dist (f a) (f b) ≤ dist c d)
    {c d : A} {r' : Multiset A} (hr : c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r)
    (hne : s(a, b) ≠ s(c, d)) : dist (f a) (f b) < dist (f c) (f d) := by
  classical
  have hcd : f c ::ₘ f d ::ₘ r'.map f = P := by
    simpa only [Multiset.map_cons] using (congrArg (Multiset.map f) hr).trans hP
  refine huniq.lt_of_ne (by simpa only [Multiset.map_cons] using hP) hcd hmin fun heq => hne ?_
  let p (x : A) := f x ∈ s(f a, f b)
  have hfilter : r.filter p = 0 := by
    refine Multiset.filter_eq_nil.2 fun x hx hpx => ?_
    have hfx := Multiset.mem_map_of_mem f hx
    rcases Sym2.mem_iff.1 hpx with h | h
    · exact ha (h ▸ hfx)
    · exact hb (h ▸ hfx)
  have hc : p c := by
    change f c ∈ s(f a, f b)
    rw [heq]
    exact Sym2.mem_mk_left _ _
  have hd : p d := by
    change f d ∈ s(f a, f b)
    rw [heq]
    exact Sym2.mem_mk_right _ _
  have h := congrArg (Multiset.filter p) hr
  rw [Multiset.filter_cons_of_pos _ hc, Multiset.filter_cons_of_pos _ hd,
    Multiset.filter_cons_of_pos _ (show p a from Sym2.mem_mk_left _ _),
    Multiset.filter_cons_of_pos _ (show p b from Sym2.mem_mk_right _ _), hfilter,
    Multiset.cons_zero] at h
  exact (Multiset.cons_cons_eq_cons_singleton_iff.1 h).2.symm

/-- All pairs attaining the minimum pair distance below the cut produce the same multiset
after recombination. Ties at larger distances do not affect the choice of merge. -/
def IsMinPairMergeUnique (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (P : Multiset V) : Prop :=
  ∀ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = P → (m.pairDist a b : WithTop ℝ) < yCut →
    (∀ (c d : V) (r' : Multiset V), c ::ₘ d ::ₘ r' = P → m.pairDist a b ≤ m.pairDist c d) →
    ∀ (c d : V) (r' : Multiset V), c ::ₘ d ::ₘ r' = P → m.pairDist c d = m.pairDist a b →
      R.merge c d ::ₘ r' = R.merge a b ::ₘ r

theorem isMinPairMergeUnique_def {P : Multiset V} :
    IsMinPairMergeUnique m R yCut P ↔
    ∀ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = P → (m.pairDist a b : WithTop ℝ) < yCut →
      (∀ (c d : V) (r' : Multiset V), c ::ₘ d ::ₘ r' = P → m.pairDist a b ≤ m.pairDist c d) →
      ∀ (c d : V) (r' : Multiset V), c ::ₘ d ::ₘ r' = P → m.pairDist c d = m.pairDist a b →
        R.merge c d ::ₘ r' = R.merge a b ::ₘ r :=
  Iff.rfl

/-- A unique minimizing pair gives a unique recombined state below the cut. -/
theorem IsMinPairUnique.isMinPairMergeUnique {P : Multiset V} (h : IsMinPairUnique m.pairDist P) :
    IsMinPairMergeUnique m R yCut P :=
  isMinPairMergeUnique_def.2 fun a b r hr _ hmin c d r' hr' heq =>
    R.merge_cons_eq_merge_cons_of_sym2_eq (hr'.trans hr.symm)
      (isMinPairUnique_def.1 h a b r hr hmin c d r' hr' heq.symm).symm

/-- With at most two pseudojets, any minimizing pair is the same unordered pair, so its
recombination is unique. -/
theorem isMinPairMergeUnique_of_card_le_two {P : Multiset V} (hP : P.card ≤ 2) :
    IsMinPairMergeUnique m R yCut P :=
  (isMinPairUnique_of_card_le_two hP).isMinPairMergeUnique

/-- Pair tie-freeness implies uniqueness of the recombined state for a minimizing pair. -/
theorem IsPairTieFree.isMinPairMergeUnique {P : Multiset V} (h : IsPairTieFree m yCut P) :
    IsMinPairMergeUnique m R yCut P :=
  isMinPairMergeUnique_def.2 fun a b r hr hcut _ c d r' hr' heq =>
    R.merge_cons_eq_merge_cons_of_sym2_eq (hr'.trans hr.symm)
      (h.eq_of_pairDist_eq a b c d r r' hr hr' hcut heq.symm).symm

-- This generalizes the strict closest-pair proof `clusterStep_cons_cons_iff_of_pairDist_lt`
-- from the previous `CollinearSafety.lean`.
-- https://github.com/eic/EpsilonEridani/blob/77453a27094999af741aeffc1f61b65e3130ea9e/EpsilonEridani/QFT/Jets/Algorithm/CollinearSafety.lean#L62-L88
/-- If the designated pair is minimal, every pair tied with it gives the same recombined
pseudojets, and the distance is below every beam distance and the cut, the only possible first
step goes to that recombined state. -/
theorem clusterStep_cons_cons_iff_of_pairDist_le_of_merge_cons_eq
    {a b : V} {rest jets : Multiset V}
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist a b ≤ m.pairDist c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist c d = m.pairDist a b → R.merge c d ::ₘ r = R.merge a b ::ₘ rest)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
    ClusterStep m R yCut ⟨a ::ₘ b ::ₘ rest, jets⟩ t ↔ t = ⟨R.merge a b ::ₘ rest, jets⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro rfl
    exact .merge a b rest jets hmin (fun c hc => (hbeam c hc).le) hcut
  generalize hs : (⟨a ::ₘ b ::ₘ rest, jets⟩ : ClusterState V) = start at h
  cases h with
  | merge c d r J hp _ _ =>
    obtain ⟨hpseudo, rfl⟩ := ClusterState.mk.inj hs
    rw [hmerge c d r hpseudo.symm (le_antisymm (hp a b rest hpseudo) (hmin c d r hpseudo.symm))]
  | beam c r J _ hp =>
    have hpseudo : a ::ₘ b ::ₘ rest = c ::ₘ r := congrArg ClusterState.pseudojets hs
    rcases hp a b rest hpseudo with h | h
    · exact ((hbeam c (hpseudo.symm ▸ Multiset.mem_cons_self c r)).not_ge h).elim
    · exact (hcut.not_ge h).elim

/-- The local confluence of the clustering when no pair distance below the cut is tied: two steps
from a state whose pair distances below the cut are not tied either agree or are joined by one
further step each. -/
theorem ClusterStep.eq_or_join_of_isPairTieFree (hP : IsPairTieFree m yCut s.pseudojets)
    (h₁ : ClusterStep m R yCut s t₁) (h₂ : ClusterStep m R yCut s t₂) :
    t₁ = t₂ ∨ Join (ClusterStep m R yCut) t₁ t₂ := by
  generalize hs : s = s' at h₂
  cases h₁ <;> cases h₂ <;> injection hs with hs hjets <;> subst hjets
  case merge.merge a b rest jets hp hb hc c d rest' hp' hb' hc' =>
    have heq := le_antisymm (hp c d rest' hs.symm) (hp' a b rest hs)
    left
    rw [R.merge_cons_eq_merge_cons_of_sym2_eq hs
      (hP.eq_of_pairDist_eq a b c d rest rest' rfl hs.symm hc heq)]
  case merge.beam a b rest jets hp hb hc c rest' hb' hp' =>
    have hcP : c ∈ a ::ₘ b ::ₘ rest := hs ▸ Multiset.mem_cons_self c rest'
    exact absurd (hp' a b rest hs) (hP.not_beamDist_le_pairDist_or_le_pairDist hb hc hcP)
  case beam.merge a rest jets hb hp c d rest' hp' hb' hc' =>
    have haP : a ∈ c ::ₘ d ::ₘ rest' := hs ▸ Multiset.mem_cons_self a rest
    exact absurd (hp c d rest' hs.symm)
      ((hs ▸ hP).not_beamDist_le_pairDist_or_le_pairDist hb' hc' haP)
  case beam.beam a rest jets hb hp c rest' hb' hp' =>
    have hac : m.beamDist a = m.beamDist c :=
      le_antisymm (hb c (hs ▸ Multiset.mem_cons_self c rest'))
        (hb' a (hs ▸ Multiset.mem_cons_self a rest))
    rcases Multiset.cons_eq_cons.1 hs with ⟨rfl, rfl⟩ | ⟨hne, r, rfl, rfl⟩
    · exact .inl rfl
    refine .inr ⟨⟨r, c ::ₘ a ::ₘ jets⟩, .beam_of_beamDist_eq _ hb hp hac, ?_⟩
    rw [Multiset.cons_swap c a]
    exact .beam_of_beamDist_eq _ hb' hp' hac.symm

/-- Confluence of the clustering when no pair distance below the cut is tied: if no pair
distance below the cut is tied at any state a history from `s` passes through, then any two
histories from `s`, finished or not, can be continued to a common state. -/
theorem join_reflTransGen_clusterStep_of_isPairTieFree
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → IsPairTieFree m yCut u.pseudojets)
    (h₁ : ReflTransGen (ClusterStep m R yCut) s t₁)
    (h₂ : ReflTransGen (ClusterStep m R yCut) s t₂) :
    Join (ReflTransGen (ClusterStep m R yCut)) t₁ t₂ := by
  -- the steps out of the states reachable from `s`, all of which are tie-free
  let r (u v : ClusterState V) : Prop := ReflTransGen (ClusterStep m R yCut) s u ∧
    ClusterStep m R yCut u v
  have hr {t} (h : ReflTransGen (ClusterStep m R yCut) s t) : ReflTransGen r s t := by
    induction h with
    | refl => exact .refl
    | tail hsu huv ih => exact ih.tail ⟨hsu, huv⟩
  obtain ⟨w, hw₁, hw₂⟩ := church_rosser (r := r) (fun u v₁ v₂ ⟨hu, h₁⟩ ⟨_, h₂⟩ => by
    rcases h₁.eq_or_join_of_isPairTieFree (hsep u hu) h₂ with rfl | ⟨w, hw₁, hw₂⟩
    · exact ⟨v₁, .refl, .refl⟩
    · exact ⟨w, .single ⟨hu.tail h₁, hw₁⟩, .single ⟨hu.tail h₂, hw₂⟩⟩) (hr h₁) (hr h₂)
  have hmono : ReflTransGen r ≤ ReflTransGen (ClusterStep m R yCut) :=
    ReflTransGen.mono fun _ _ h => h.2
  exact ⟨w, hmono _ _ hw₁, hmono _ _ hw₂⟩

/-- Uniqueness of the output: if no pair distance below the cut is tied at any state a history
from `s` passes through, then any two histories from `s` that end in a terminal state end in the
same state. -/
theorem eq_of_reflTransGen_clusterStep_of_isPairTieFree
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → IsPairTieFree m yCut u.pseudojets)
    (h₁ : ReflTransGen (ClusterStep m R yCut) s t₁) (ht₁ : t₁.IsTerminal)
    (h₂ : ReflTransGen (ClusterStep m R yCut) s t₂) (ht₂ : t₂.IsTerminal) : t₁ = t₂ := by
  obtain ⟨w, hw₁, hw₂⟩ := join_reflTransGen_clusterStep_of_isPairTieFree hsep h₁ h₂
  rcases hw₁.cases_head with rfl | ⟨_, h, -⟩
  · rcases hw₂.cases_head with h | ⟨_, h, -⟩
    · exact h.symm
    · exact absurd ht₂ h.not_isTerminal
  · exact absurd ht₁ h.not_isTerminal

/-! ### The jets of a clustering -/

/-- The jets of the final state `s` clustered with the measure `m`, the scheme `R` and the cut
`yCut`: the completed jets of a terminal state reached by a history from `ClusterState.init s`,
chosen among all such histories. When no pair distance below the cut is tied along the way, every
history ends with these jets (`jets_eq_of_isPairTieFree`); at a tie different histories may end
with different jets (`exists_reflTransGen_clusterStep_jets_card_ne`), and `jets` is one of them.
The choice depends only on the terminal states reachable from `s`, so two final states whose
clusterings reach the same terminal states have the same jets (`jets_congr`). The jet multiplicity
is `jetMultiplicity m R yCut s`. -/
noncomputable def jets (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (s : Multiset V) : Multiset V :=
  Classical.epsilon fun J => ReflTransGen (ClusterStep m R yCut) (.init s) ⟨0, J⟩

/-- The jets of a clustering of `s` are the completed jets of a terminal state reached by a
history from `ClusterState.init s`. -/
theorem reflTransGen_clusterStep_init_jets (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset V) :
    ReflTransGen (ClusterStep m R yCut) (.init s) ⟨0, jets m R yCut s⟩ := by
  obtain ⟨t, ht, hterm⟩ := exists_reflTransGen_clusterStep_isTerminal m R yCut (.init s)
  refine Classical.epsilon_spec (p := fun J => ReflTransGen (ClusterStep m R yCut) (.init s) ⟨0, J⟩)
    ⟨t.jets, ?_⟩
  rwa [← ClusterState.isTerminal_def.1 hterm]

/-- Two final states whose clusterings reach the same terminal states have the same jets. -/
theorem jets_congr {s s' : Multiset V}
    (h : ∀ t : ClusterState V, t.IsTerminal → (ReflTransGen (ClusterStep m R yCut) (.init s) t ↔
      ReflTransGen (ClusterStep m R yCut) (.init s') t)) :
    jets m R yCut s = jets m R yCut s' := by
  unfold jets
  congr 1
  funext J
  exact propext (h ⟨0, J⟩ (ClusterState.isTerminal_def.2 rfl))

/-- The jets are a function of the input when no pair distance below the cut is tied: if no pair
distance below the cut is tied at any state a history from `ClusterState.init s` passes through,
every history from `ClusterState.init s` ending in a terminal state ends with the jets
`jets m R yCut s`. -/
theorem jets_eq_of_isPairTieFree {s : Multiset V}
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init s) u →
      IsPairTieFree m yCut u.pseudojets)
    (h : ReflTransGen (ClusterStep m R yCut) (.init s) t) (ht : t.IsTerminal) :
    jets m R yCut s = t.jets := by
  rw [eq_of_reflTransGen_clusterStep_of_isPairTieFree hsep h ht
    (reflTransGen_clusterStep_init_jets m R yCut s) (ClusterState.isTerminal_def.2 rfl)]

/-- A clustering of `s` has at most as many jets as `s` has particles. -/
theorem card_jets_le (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (s : Multiset V) : (jets m R yCut s).card ≤ s.card :=
  card_jets_le_of_reflTransGen_clusterStep_init (reflTransGen_clusterStep_init_jets m R yCut s)

/-- The empty final state has no jets. -/
@[simp]
theorem jets_zero (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ) :
    jets m R yCut 0 = 0 :=
  Multiset.card_eq_zero.1 (Nat.le_zero.1 (card_jets_le m R yCut 0))

/-- Conservation of momentum in the `E` scheme: the jets of a clustering of `s` add up to the
total momentum of `s`. -/
@[simp]
theorem jets_sum_eScheme [AddCommMonoid V] (m : ClusteringMeasure V) (yCut : WithTop ℝ)
    (s : Multiset V) : (jets m (eScheme V) yCut s).sum = s.sum :=
  jets_sum_eq_of_reflTransGen_clusterStep_eScheme (reflTransGen_clusterStep_init_jets m _ yCut s)
    (ClusterState.isTerminal_def.2 rfl)

/-- The jet multiplicity of the final state `s` clustered with the measure `m`, the scheme `R` and
the cut `yCut`: the number of jets `(jets m R yCut s).card`. -/
noncomputable def jetMultiplicity (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset V) : ℕ :=
  (jets m R yCut s).card

theorem jetMultiplicity_def (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset V) : jetMultiplicity m R yCut s = (jets m R yCut s).card :=
  (rfl)

/-- The empty final state has jet multiplicity `0`. -/
@[simp]
theorem jetMultiplicity_zero (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) : jetMultiplicity m R yCut 0 = 0 := by
  rw [jetMultiplicity_def, jets_zero, Multiset.card_zero]

/-- The jet multiplicity of a clustering of `s` is at most the number of particles of `s`. -/
theorem jetMultiplicity_le (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset V) : jetMultiplicity m R yCut s ≤ s.card :=
  card_jets_le m R yCut s

/-! ### An explicit tie -/

/-- Two members at distinct positions of a multiset `X ⊆ {0, 1, 2, 3}` without repetitions are at
pair distance at least `1`. -/
private theorem one_le_abs_sub_of_cons_cons_eq {X : Multiset ℝ} {c d : ℝ} {r : Multiset ℝ}
    (h : c ::ₘ d ::ₘ r = X) (hX : X.Nodup) (hX' : ∀ x ∈ X, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) :
    1 ≤ |c - d| := by
  subst h
  have hne := Multiset.ne_of_nodup_cons_cons hX
  rcases hX' c (by simp) with rfl | rfl | rfl | rfl <;>
    rcases hX' d (by simp) with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

/-- In a multiset `a ::ₘ rest ⊆ {0, 3}` without repetitions the pseudojet `a` is completed. -/
private theorem clusterStep_absSub_beam (a : ℝ) (rest jets : Multiset ℝ) (hX : (a ::ₘ rest).Nodup)
    (hX' : ∀ x ∈ a ::ₘ rest, x = 0 ∨ x = 3) :
    ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩ := by
  refine .beam a rest jets (fun _ _ => by simp) fun c d r h => Or.inr ?_
  rw [← h] at hX hX'
  have hne := Multiset.ne_of_nodup_cons_cons hX
  rcases hX' c (by simp) with rfl | rfl <;> rcases hX' d (by simp) with rfl | rfl <;>
    first | exact absurd rfl hne | exact WithTop.coe_le_coe.2 (by norm_num)

/-- For the measure `ClusteringMeasure.absSub d` and the `E` scheme, a pair `a`, `b` at the
smallest pair distance `|a - b|`, at most the beam distance `d` and below the cut, is merged into
`c = a + b`. -/
theorem ClusterStep.merge_absSub {d : ℝ} {a b c : ℝ} {rest jets : Multiset ℝ}
    (hpair : ∀ (a' b' : ℝ) (rest' : Multiset ℝ), a' ::ₘ b' ::ₘ rest' = a ::ₘ b ::ₘ rest →
      |a - b| ≤ |a' - b'|)
    (hbeam : |a - b| ≤ d) (hcut : ((|a - b| : ℝ) : WithTop ℝ) < yCut) (hc : a + b = c) :
    ClusterStep (.absSub d) (eScheme ℝ) yCut ⟨a ::ₘ b ::ₘ rest, jets⟩ ⟨c ::ₘ rest, jets⟩ := by
  rw [← hc, ← eScheme_merge]
  exact .merge a b rest jets (by simpa using hpair)
    (fun _ _ => by simpa using hbeam) (by simpa using hcut)

/-- In a multiset `a ::ₘ b ::ₘ rest ⊆ {0, 1, 2, 3}` without repetitions, the pair `a`, `b` at pair
distance `1` is merged into `c = a + b`. -/
private theorem clusterStep_absSub_merge (a b c : ℝ) (rest : Multiset ℝ)
    (hX : (a ::ₘ b ::ₘ rest).Nodup) (hX' : ∀ x ∈ a ::ₘ b ::ₘ rest, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)
    (hab : |a - b| = 1) (hc : a + b = c) :
    ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨a ::ₘ b ::ₘ rest, 0⟩ ⟨c ::ₘ rest, 0⟩ :=
  .merge_absSub (fun _ _ _ h => by rw [hab]; exact one_le_abs_sub_of_cons_cons_eq h hX hX')
    (by rw [hab]; norm_num) (WithTop.coe_lt_coe.2 (by rw [hab]; norm_num)) hc

/-- An explicit tie: for the measure `ClusteringMeasure.absSub 10`, the `E` scheme and the cut
`3 / 2`, the final state `{0, 1, 2}` has a tie between its pair distances `|0 - 1|` and `|1 - 2|`.
Merging `0` with `1` first ends with the single jet `3`, while merging `1` with `2` first ends with
the two jets `0` and `3`. -/
theorem reflTransGen_clusterStep_absSub_tie :
    ReflTransGen (ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ))
        (.init (0 ::ₘ 1 ::ₘ 2 ::ₘ 0)) ⟨0, 3 ::ₘ 0⟩ ∧
      ReflTransGen (ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ))
        (.init (0 ::ₘ 1 ::ₘ 2 ::ₘ 0)) ⟨0, 0 ::ₘ 3 ::ₘ 0⟩ := by
  rw [ClusterState.init_def]
  constructor
  · -- merge `0` with `1`, then `1` with `2`, and complete the jet `3`
    have h₁ := clusterStep_absSub_merge 0 1 1 (2 ::ₘ 0) (by norm_num) (by simp) (by norm_num)
      (by norm_num)
    have h₂ := clusterStep_absSub_merge 1 2 3 0 (by norm_num) (by simp) (by norm_num) (by norm_num)
    exact .head h₁ (.head h₂ (.single (.beam_singleton 3 0)))
  · -- merge `1` with `2`, and complete the jets `3` and `0`
    have h₁ := clusterStep_absSub_merge 1 2 3 (0 ::ₘ 0) (by norm_num) (by simp) (by norm_num)
      (by norm_num)
    have h₂ := clusterStep_absSub_beam 3 (0 ::ₘ 0) 0 (by norm_num) (by simp)
    rw [Multiset.cons_swap 0 1, Multiset.cons_swap 0 2]
    exact .head h₁ (.head h₂ (.single (.beam_singleton 0 (3 ::ₘ 0))))

/-- The hypothesis of `eq_of_reflTransGen_clusterStep_of_isPairTieFree` cannot be dropped: in the
tie `reflTransGen_clusterStep_absSub_tie`, where only two pair distances are tied, the two merge
orders end with different numbers of jets. -/
theorem exists_reflTransGen_clusterStep_jets_card_ne :
    ∃ (m : ClusteringMeasure ℝ) (yCut : WithTop ℝ) (s : Multiset ℝ) (t₁ t₂ : ClusterState ℝ),
      ReflTransGen (ClusterStep m (eScheme ℝ) yCut) (.init s) t₁ ∧ t₁.IsTerminal ∧
      ReflTransGen (ClusterStep m (eScheme ℝ) yCut) (.init s) t₂ ∧ t₂.IsTerminal ∧
      t₁.jets.card ≠ t₂.jets.card :=
  ⟨_, _, _, _, _, reflTransGen_clusterStep_absSub_tie.1, ClusterState.isTerminal_def.2 rfl,
    reflTransGen_clusterStep_absSub_tie.2, ClusterState.isTerminal_def.2 rfl, by simp⟩

end EpsilonEridani.QFT.Jets
