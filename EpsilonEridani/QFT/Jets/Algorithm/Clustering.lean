/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Distance
public import EpsilonEridani.QFT.Jets.Observable.Recombination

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
  of smallest beam distance is declared a completed jet, when no merge is called for. The cut `⊤`
  is the inclusive algorithm, in which every pseudojet ends as a jet against the beam. An
  exclusive algorithm with no beam distance, such as the exclusive Durham algorithm with a real
  cut, is a constant beam distance at least the cut: pseudojets are merged while some pair
  distance is below the cut, and the pseudojets left are then completed as jets one by one.

The minimality of a pair is a condition on pairs at two distinct positions of the multiset, which
is phrased as a decomposition `c ::ₘ d ::ₘ rest'` of the same multiset; a momentum occurring once
is therefore never paired with itself.

## Main statements

* `ClusterStep.card_pseudojets_add_one`: every step removes exactly one pseudojet, so the
  clustering terminates (`wellFounded_swap_clusterStep`).
* `exists_clusterStep` and `forall_not_clusterStep_iff`: a step applies exactly when a pseudojet
  remains, so the states on which no step applies are those with no pseudojets left.
* `exists_reflTransGen_clusterStep`: from every state a history of steps reaches such a terminal
  state.
* `ClusterStep.eq_or_join_of_isPairTieFree` and `eq_of_reflTransGen_clusterStep_of_isPairTieFree`:
  when no pair distance below the cut is tied with another pair distance or with a beam distance
  (`IsPairTieFree`) at every state a history passes through, two steps from a state agree or are
  joined by one further step each, and the terminal state is unique. Ties between beam distances
  are allowed, so this covers a constant beam distance, as in the exclusive algorithms above and
  the Cambridge–Aachen algorithm.
* `reflTransGen_clusterStep_absSub_tie` and `exists_reflTransGen_clusterStep_jets_card_ne`: with a
  tie between two pair distances the terminal state is not unique, even in its number of jets; the
  tie decides which pair is merged first, and the two choices end with one and with two jets.
* `jets_sum_eq_of_reflTransGen_clusterStep_eScheme`: in the `E` scheme the completed jets of a
  terminal state reached from `ClusterState.init s` add up to the total momentum `s.sum` of the
  input.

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

@[simp]
theorem init_pseudojets (s : Multiset V) : (init s).pseudojets = s :=
  (rfl)

@[simp]
theorem init_jets (s : Multiset V) : (init s).jets = 0 :=
  (rfl)

end ClusterState

/-- One step of a sequential-recombination jet algorithm with clustering measure `m`,
recombination scheme `R` and cut `yCut`.

* `merge`: the pair `a`, `b` at two distinct positions of the pseudojets, whose pair distance is
  the smallest pair distance, at most every beam distance and below the cut, is replaced by the
  merged pseudojet `R.merge a b`.
* `beam`: the pseudojet `a`, whose beam distance is the smallest, is declared a completed jet,
  provided every pair distance is at least the beam distance of `a` or at least the cut, that is,
  provided no merge is called for.

At a tie between the smallest pair distance and the smallest beam distance both steps apply. -/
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
  obtain ⟨⟨a', b'⟩, hx, hmin⟩ := ((a ::ₘ rest).toFinset ×ˢ (a ::ₘ rest).toFinset |>.filter
      fun x : V × V => ∃ r', x.1 ::ₘ x.2 ::ₘ r' = a ::ₘ rest).exists_min_image
    (fun x : V × V => m.pairDist x.1 x.2) ⟨(c, d), by simp [← hcd]⟩
  have hmem : ∀ (e f : V) (r'' : Multiset V), e ::ₘ f ::ₘ r'' = a ::ₘ rest →
      m.pairDist a' b' ≤ m.pairDist e f := fun e f r'' he => hmin (e, f) (by simp [← he])
  obtain ⟨r', hx⟩ := (Finset.mem_filter.1 hx).2
  have hle : m.pairDist a' b' ≤ m.pairDist c d := hmem c d r hcd
  rw [← hx]
  refine ⟨_, .merge a' b' r' J (fun e f r'' he => hmem e f r'' (he.trans hx))
    (fun e he => (hle.trans hcb.le).trans (hamin e (hx ▸ he))) ?_⟩
  exact (WithTop.coe_le_coe.2 hle).trans_lt hcc

/-- No step applies exactly when no pseudojet is left: the terminal states of the clustering are
those whose pseudojets have all been completed into jets. -/
theorem forall_not_clusterStep_iff : (∀ t, ¬ ClusterStep m R yCut s t) ↔ s.pseudojets = 0 := by
  refine ⟨fun h => ?_, fun h t ht => ht.pseudojets_ne_zero h⟩
  by_contra hs
  obtain ⟨t, ht⟩ := exists_clusterStep m R yCut hs
  exact h t ht

/-- Existence of an output: from every state a finite history of steps reaches a state with no
pseudojet left. -/
theorem exists_reflTransGen_clusterStep (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : ClusterState V) :
    ∃ t, ReflTransGen (ClusterStep m R yCut) s t ∧ t.pseudojets = 0 := by
  induction s using (wellFounded_swap_clusterStep m R yCut).induction with
  | _ s ih =>
    by_cases hs : s.pseudojets = 0
    · exact ⟨s, .refl, hs⟩
    obtain ⟨t, hst⟩ := exists_clusterStep m R yCut hs
    obtain ⟨u, htu, hu⟩ := ih t hst
    exact ⟨u, .head hst htu, hu⟩

/-- Along a history the number of pseudojets and jets together does not increase. -/
theorem card_add_card_le_of_reflTransGen_clusterStep (h : ReflTransGen (ClusterStep m R yCut) s t) :
    t.pseudojets.card + t.jets.card ≤ s.pseudojets.card + s.jets.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ hst ih => exact hst.card_add_card_le.trans ih

/-- A clustering of the final state `s` completes at most as many jets as `s` has particles. -/
theorem card_jets_le_of_reflTransGen_clusterStep_init {s : Multiset V}
    (h : ReflTransGen (ClusterStep m R yCut) (.init s) t) : t.jets.card ≤ s.card := by
  simpa using (card_add_card_le_of_reflTransGen_clusterStep h).trans' (Nat.le_add_left _ _)

/-- In the `E` scheme a history conserves the total momentum of the pseudojets and jets
together. -/
theorem sum_add_sum_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V]
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) s t) :
    t.pseudojets.sum + t.jets.sum = s.pseudojets.sum + s.jets.sum := by
  induction h with
  | refl => rfl
  | tail _ hst ih => exact hst.sum_add_sum_eScheme.trans ih

/-- Conservation of momentum in the `E` scheme: the completed jets of a terminal state reached by
clustering the final state `s` add up to the total momentum of `s`. -/
theorem jets_sum_eq_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V] {s : Multiset V}
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init s) t)
    (ht : t.pseudojets = 0) : t.jets.sum = s.sum := by
  simpa [ht] using sum_add_sum_of_reflTransGen_clusterStep_eScheme h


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
  refine .beam c rest jets (fun e he => hbeam e (Multiset.mem_cons_of_mem he))
    fun e f r he => hpair e f (a ::ₘ r) ?_
  rw [← he]
  simp only [Multiset.cons_swap a]

/-- The local confluence of the clustering when no pair distance below the cut is tied: two steps
from a state whose pair distances below the cut are not tied either agree or are joined by one
further step each. -/
theorem ClusterStep.eq_or_join_of_isPairTieFree (hP : IsPairTieFree m yCut s.pseudojets)
    (h₁ : ClusterStep m R yCut s t₁) (h₂ : ClusterStep m R yCut s t₂) :
    t₁ = t₂ ∨ Join (ClusterStep m R yCut) t₁ t₂ := by
  cases h₁ with
  | merge a b rest jets hp hb hc =>
    generalize hs : (⟨a ::ₘ b ::ₘ rest, jets⟩ : ClusterState V) = s' at h₂ hP
    cases h₂ with
    | merge c d rest' jets' hp' hb' hc' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have heq := le_antisymm (hp c d rest' hs.symm) (hp' a b rest hs)
      left
      rcases Sym2.eq_iff.1 (hP.eq_of_pairDist_eq a b c d rest rest' hs rfl hc heq) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
        rw [hs]
      · rw [Multiset.cons_swap, Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
        rw [hs, R.merge_comm]
    | beam c rest' jets' hb' hp' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have hcP : c ∈ a ::ₘ b ::ₘ rest := hs ▸ Multiset.mem_cons_self c rest'
      exact absurd (hp' a b rest hs) ((hs ▸ hP).not_beamDist_le_pairDist_or_le_pairDist hb hc hcP)
  | beam a rest jets hb hp =>
    generalize hs : (⟨a ::ₘ rest, jets⟩ : ClusterState V) = s' at h₂ hP
    cases h₂ with
    | merge c d rest' jets' hp' hb' hc' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have haP : a ∈ c ::ₘ d ::ₘ rest' := hs ▸ Multiset.mem_cons_self a rest
      exact absurd (hp c d rest' hs.symm) (hP.not_beamDist_le_pairDist_or_le_pairDist hb' hc' haP)
    | beam c rest' jets' hb' hp' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have hac : m.beamDist a = m.beamDist c :=
        le_antisymm (hb c (hs ▸ Multiset.mem_cons_self c rest'))
          (hb' a (hs ▸ Multiset.mem_cons_self a rest))
      rcases Multiset.cons_eq_cons.1 hs with ⟨rfl, rfl⟩ | ⟨hne, r, rfl, rfl⟩
      · exact .inl rfl
      refine .inr ⟨⟨r, c ::ₘ a ::ₘ jets⟩, .beam_of_beamDist_eq _ hb hp hac, ?_⟩
      rw [Multiset.cons_swap c a]
      exact .beam_of_beamDist_eq _ hb' hp' hac.symm

/-- Uniqueness of the output: if no pair distance below the cut is tied at any state a history
from `s` passes through, then any two histories from `s` that leave no pseudojet end in the same
state. -/
theorem eq_of_reflTransGen_clusterStep_of_isPairTieFree
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → IsPairTieFree m yCut u.pseudojets)
    (h₁ : ReflTransGen (ClusterStep m R yCut) s t₁) (ht₁ : t₁.pseudojets = 0)
    (h₂ : ReflTransGen (ClusterStep m R yCut) s t₂) (ht₂ : t₂.pseudojets = 0) : t₁ = t₂ := by
  induction s using (wellFounded_swap_clusterStep m R yCut).induction generalizing t₁ t₂ with
  | _ s ih =>
    rcases h₁.cases_head with rfl | ⟨u₁, hsu₁, hu₁⟩
    · rcases h₂.cases_head with rfl | ⟨u, hu, -⟩
      · rfl
      · exact absurd ht₁ hu.pseudojets_ne_zero
    rcases h₂.cases_head with rfl | ⟨u₂, hsu₂, hu₂⟩
    · exact absurd ht₂ hsu₁.pseudojets_ne_zero
    have hsep' {u} (hsu : ClusterStep m R yCut s u) :
        ∀ v, ReflTransGen (ClusterStep m R yCut) u v → IsPairTieFree m yCut v.pseudojets :=
      fun v hv => hsep v (.head hsu hv)
    rcases hsu₁.eq_or_join_of_isPairTieFree (hsep _ .refl) hsu₂ with rfl | ⟨w, hw₁, hw₂⟩
    · exact ih u₁ hsu₁ (hsep' hsu₁) hu₁ ht₁ hu₂ ht₂
    obtain ⟨t, hwt, ht⟩ := exists_reflTransGen_clusterStep m R yCut w
    exact (ih u₁ hsu₁ (hsep' hsu₁) hu₁ ht₁ (.head hw₁ hwt) ht).trans
      (ih u₂ hsu₂ (hsep' hsu₂) hu₂ ht₂ (.head hw₂ hwt) ht).symm

/-! ### An explicit tie -/

/-- The clustering measure on momenta in `ℝ` with pair distance `|a - b|` and the constant beam
distance `d`. -/
def ClusteringMeasure.absSub (d : ℝ) : ClusteringMeasure ℝ where
  pairDist a b := |a - b|
  beamDist _ := d
  pairDist_comm := abs_sub_comm
  pairDist_nonneg _ _ := abs_nonneg _

@[simp]
theorem ClusteringMeasure.absSub_pairDist (d a b : ℝ) :
    (ClusteringMeasure.absSub d).pairDist a b = |a - b| :=
  (rfl)

@[simp]
theorem ClusteringMeasure.absSub_beamDist (d a : ℝ) : (ClusteringMeasure.absSub d).beamDist a = d :=
  (rfl)

/-- Two members at distinct positions of a multiset `X ⊆ {0, 1, 2, 3}` without repetitions are at
pair distance at least `1`. -/
private theorem one_le_abs_sub_of_cons_cons_eq {X : Multiset ℝ} {c d : ℝ} {r : Multiset ℝ}
    (h : c ::ₘ d ::ₘ r = X) (hX : X.Nodup) (hX' : ∀ x ∈ X, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) :
    1 ≤ |c - d| := by
  subst h
  have hne : c ≠ d := fun h => Multiset.nodup_iff_ne_cons_cons.1 hX c r (by rw [h])
  rcases hX' c (by simp) with rfl | rfl | rfl | rfl <;>
    rcases hX' d (by simp) with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

/-- In a multiset `a ::ₘ rest ⊆ {0, 3}` without repetitions the pseudojet `a` is completed. -/
private theorem clusterStep_absSub_beam (a : ℝ) (rest jets : Multiset ℝ) (hX : (a ::ₘ rest).Nodup)
    (hX' : ∀ x ∈ a ::ₘ rest, x = 0 ∨ x = 3) :
    ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩ := by
  refine .beam a rest jets (fun _ _ => le_rfl) fun c d r h => Or.inr ?_
  rw [← h] at hX hX'
  have hne : c ≠ d := fun h => Multiset.nodup_iff_ne_cons_cons.1 hX c r (by rw [h])
  rcases hX' c (by simp) with rfl | rfl <;> rcases hX' d (by simp) with rfl | rfl <;>
    first | exact absurd rfl hne | exact WithTop.coe_le_coe.2 (by norm_num)

/-- In a multiset `a ::ₘ b ::ₘ rest ⊆ {0, 1, 2, 3}` without repetitions, the pair `a`, `b` at pair
distance `1` is merged into `c = a + b`. -/
private theorem clusterStep_absSub_merge (a b c : ℝ) (rest : Multiset ℝ)
    (hX : (a ::ₘ b ::ₘ rest).Nodup) (hX' : ∀ x ∈ a ::ₘ b ::ₘ rest, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)
    (hab : |a - b| = 1) (hc : a + b = c) :
    ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨a ::ₘ b ::ₘ rest, 0⟩ ⟨c ::ₘ rest, 0⟩ := by
  rw [← hc, ← eScheme_merge]
  refine .merge a b rest 0 (fun c d r h => ?_) (fun _ _ => ?_) ?_ <;>
    simp only [ClusteringMeasure.absSub_pairDist, ClusteringMeasure.absSub_beamDist, hab]
  · exact one_le_abs_sub_of_cons_cons_eq h hX hX'
  · norm_num
  · exact WithTop.coe_lt_coe.2 (by norm_num)

/-- An explicit tie: for the measure `ClusteringMeasure.absSub 10`, the `E` scheme and the cut
`3 / 2`, the final state `{0, 1, 2}` has a tie between its pair distances `|0 - 1|` and `|1 - 2|`.
Merging `0` with `1` first ends with the single jet `3`, while merging `1` with `2` first ends with
the two jets `0` and `3`. -/
theorem reflTransGen_clusterStep_absSub_tie :
    ReflTransGen (ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ))
        (.init (0 ::ₘ 1 ::ₘ 2 ::ₘ 0)) ⟨0, 3 ::ₘ 0⟩ ∧
      ReflTransGen (ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ))
        (.init (0 ::ₘ 1 ::ₘ 2 ::ₘ 0)) ⟨0, 0 ::ₘ 3 ::ₘ 0⟩ := by
  have hs (P : Multiset ℝ) : ClusterState.init P = ⟨P, 0⟩ :=
    ClusterState.ext (ClusterState.init_pseudojets P) (ClusterState.init_jets P)
  rw [hs]
  constructor
  · -- merge `0` with `1`, then `1` with `2`, and complete the jet `3`
    have h₁ := clusterStep_absSub_merge 0 1 1 (2 ::ₘ 0) (by norm_num) (by simp) (by norm_num)
      (by norm_num)
    have h₂ := clusterStep_absSub_merge 1 2 3 0 (by norm_num) (by simp) (by norm_num) (by norm_num)
    have h₃ := clusterStep_absSub_beam 3 0 0 (by simp) (by simp)
    exact .head h₁ (.head h₂ (.single h₃))
  · -- merge `1` with `2`, and complete the jets `3` and `0`
    have h₁ := clusterStep_absSub_merge 1 2 3 (0 ::ₘ 0) (by norm_num) (by simp) (by norm_num)
      (by norm_num)
    have h₂ := clusterStep_absSub_beam 3 (0 ::ₘ 0) 0 (by norm_num) (by simp)
    have h₃ := clusterStep_absSub_beam 0 0 (3 ::ₘ 0) (by simp) (by simp)
    rw [Multiset.cons_swap 0 1, Multiset.cons_swap 0 2]
    exact .head h₁ (.head h₂ (.single h₃))

/-- The hypothesis of `eq_of_reflTransGen_clusterStep_of_isPairTieFree` cannot be dropped: in the
tie `reflTransGen_clusterStep_absSub_tie`, where only two pair distances are tied, the two merge
orders end with different numbers of jets. -/
theorem exists_reflTransGen_clusterStep_jets_card_ne :
    ∃ (m : ClusteringMeasure ℝ) (yCut : WithTop ℝ) (s : Multiset ℝ) (t₁ t₂ : ClusterState ℝ),
      ReflTransGen (ClusterStep m (eScheme ℝ) yCut) (.init s) t₁ ∧ t₁.pseudojets = 0 ∧
      ReflTransGen (ClusterStep m (eScheme ℝ) yCut) (.init s) t₂ ∧ t₂.pseudojets = 0 ∧
      t₁.jets.card ≠ t₂.jets.card :=
  ⟨_, _, _, _, _, reflTransGen_clusterStep_absSub_tie.1, rfl,
    reflTransGen_clusterStep_absSub_tie.2, rfl, by simp⟩

end EpsilonEridani.QFT.Jets
