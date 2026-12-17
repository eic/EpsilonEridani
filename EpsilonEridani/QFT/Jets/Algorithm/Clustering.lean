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
rather than as a recursive function, so that termination, existence and uniqueness of its output
are theorems about the specification and hold for every implementation meeting it.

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

* `ClusterStep.card_pseudojets`: every step removes exactly one pseudojet, so the clustering
  terminates (`wellFounded_swap_clusterStep`).
* `exists_clusterStep` and `forall_not_clusterStep_iff`: a step applies exactly when a pseudojet
  remains, so the states on which no step applies are those with no pseudojets left.
* `exists_reflTransGen_clusterStep`: from every state a history of steps reaches such a terminal
  state.
* `ClusterStep.eq_of_isSeparated` and `eq_of_reflTransGen_of_isSeparated`: when the pair and beam
  distances are pairwise distinct (`IsSeparated`) at every state a history passes through, the step
  is unique and so is the terminal state.
* `exists_reflTransGen_clusterStep_jets_card_ne`: without the separation hypothesis the terminal
  state is not unique, even in its number of jets; a tie between two pair distances decides which
  pair is merged first, and the two choices end with one and with two jets.
* `jets_sum_eq_of_reflTransGen_eScheme`: in the `E` scheme the completed jets of a terminal state
  reached from `ClusterState.init s` add up to the total momentum `s.sum` of the input.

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
theorem card_pseudojets (h : ClusterStep m R yCut s t) :
    t.pseudojets.card + 1 = s.pseudojets.card := by
  cases h <;> simp

/-- Every step decreases the number of pseudojets, the measure of the termination argument. -/
theorem card_pseudojets_lt (h : ClusterStep m R yCut s t) :
    t.pseudojets.card < s.pseudojets.card := by
  simp [← h.card_pseudojets]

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
theorem exists_clusterStep (h : s.pseudojets ≠ 0) : ∃ t, ClusterStep m R yCut s t := by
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
  have hfin : {x : V × V × Multiset V | x.1 ::ₘ x.2.1 ::ₘ x.2.2 = a ::ₘ rest}.Finite := by
    refine (((a ::ₘ rest).toFinset ×ˢ (a ::ₘ rest).toFinset).finite_toSet.image
      fun x : V × V => (x.1, x.2, ((a ::ₘ rest).erase x.1).erase x.2)).subset ?_
    rintro ⟨e, f, r'⟩ (he : e ::ₘ f ::ₘ r' = a ::ₘ rest)
    refine ⟨(e, f), ?_, ?_⟩ <;> simp [← he]
  obtain ⟨⟨a', b', r'⟩, hx, hmin⟩ := Set.exists_min_image _
    (fun x : V × V × Multiset V => m.pairDist x.1 x.2.1) hfin ⟨(c, d, r), hcd⟩
  simp only [Set.mem_ofPred_eq] at hx hmin
  have hle : m.pairDist a' b' ≤ m.pairDist c d := hmin (c, d, r) hcd
  rw [← hx]
  refine ⟨_, .merge a' b' r' J (fun e f r'' he => hmin (e, f, r'') (he.trans hx))
    (fun e he => (hle.trans hcb.le).trans (hamin e (hx ▸ he))) ?_⟩
  exact (WithTop.coe_le_coe.2 hle).trans_lt hcc

/-- No step applies exactly when no pseudojet is left: the terminal states of the clustering are
those whose pseudojets have all been completed into jets. -/
theorem forall_not_clusterStep_iff : (∀ t, ¬ ClusterStep m R yCut s t) ↔ s.pseudojets = 0 := by
  refine ⟨fun h => ?_, fun h t ht => ht.pseudojets_ne_zero h⟩
  by_contra hs
  obtain ⟨t, ht⟩ := exists_clusterStep (m := m) (R := R) (yCut := yCut) hs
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
    obtain ⟨t, hst⟩ := exists_clusterStep (m := m) (R := R) (yCut := yCut) hs
    obtain ⟨u, htu, hu⟩ := ih t hst
    exact ⟨u, .head hst htu, hu⟩

/-- Along a history the number of pseudojets and jets together does not increase. -/
theorem card_add_card_le_of_reflTransGen (h : ReflTransGen (ClusterStep m R yCut) s t) :
    t.pseudojets.card + t.jets.card ≤ s.pseudojets.card + s.jets.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ hst ih => exact hst.card_add_card_le.trans ih

/-- A clustering of the final state `s` completes at most as many jets as `s` has particles. -/
theorem card_jets_le_of_reflTransGen_init {s : Multiset V}
    (h : ReflTransGen (ClusterStep m R yCut) (.init s) t) : t.jets.card ≤ s.card := by
  simpa using (card_add_card_le_of_reflTransGen h).trans' (Nat.le_add_left _ _)

/-- In the `E` scheme a history conserves the total momentum of the pseudojets and jets
together. -/
theorem sum_add_sum_of_reflTransGen_eScheme [AddCommMonoid V]
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) s t) :
    t.pseudojets.sum + t.jets.sum = s.pseudojets.sum + s.jets.sum := by
  induction h with
  | refl => rfl
  | tail _ hst ih => exact hst.sum_add_sum_eScheme.trans ih

/-- Conservation of momentum in the `E` scheme: the completed jets of a terminal state reached by
clustering the final state `s` add up to the total momentum of `s`. -/
theorem jets_sum_eq_of_reflTransGen_eScheme [AddCommMonoid V] {s : Multiset V}
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init s) t)
    (ht : t.pseudojets = 0) : t.jets.sum = s.sum := by
  simpa [ht] using sum_add_sum_of_reflTransGen_eScheme h

/-! ### Uniqueness under separated distances -/

/-- The pair and beam distances of a multiset `P` of pseudojets are *separated*: two pairs at
distinct positions of `P` have equal pair distances only if they are the same pair of momenta,
two members of `P` have equal beam distances only if they are equal, and no pair distance equals
a beam distance. -/
structure IsSeparated (m : ClusteringMeasure V) (P : Multiset V) : Prop where
  /-- Equal pair distances come from the same pair of momenta. -/
  pairDist_inj : ∀ (a b c d : V) (r r' : Multiset V), a ::ₘ b ::ₘ r = P → c ::ₘ d ::ₘ r' = P →
    m.pairDist a b = m.pairDist c d → a = c ∧ b = d ∨ a = d ∧ b = c
  /-- Equal beam distances come from the same momentum. -/
  beamDist_inj : ∀ a ∈ P, ∀ c ∈ P, m.beamDist a = m.beamDist c → a = c
  /-- No pair distance equals a beam distance. -/
  pairDist_ne_beamDist : ∀ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = P → ∀ c ∈ P,
    m.pairDist a b ≠ m.beamDist c

/-- Determinism of the clustering at separated distances: at a state whose pseudojets have
separated pair and beam distances, at most one step applies. -/
theorem ClusterStep.eq_of_isSeparated (hP : IsSeparated m s.pseudojets)
    (h₁ : ClusterStep m R yCut s t₁) (h₂ : ClusterStep m R yCut s t₂) : t₁ = t₂ := by
  cases h₁ with
  | merge a b rest jets hp hb hc =>
    generalize hs : (⟨a ::ₘ b ::ₘ rest, jets⟩ : ClusterState V) = s' at h₂ hP
    cases h₂ with
    | merge c d rest' jets' hp' hb' hc' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have heq := le_antisymm (hp c d rest' hs.symm) (hp' a b rest hs)
      rcases hP.pairDist_inj a b c d rest rest' hs rfl heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
        rw [hs]
      · rw [Multiset.cons_swap, Multiset.cons_inj_right, Multiset.cons_inj_right] at hs
        rw [hs, R.merge_comm]
    | beam c rest' jets' hb' hp' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have hcP : c ∈ a ::ₘ b ::ₘ rest := hs ▸ Multiset.mem_cons_self c rest'
      refine absurd ?_ (hP.pairDist_ne_beamDist a b rest hs c (hs ▸ hcP))
      rcases hp' a b rest hs with h | h
      · exact le_antisymm (hb c hcP) h
      · exact absurd hc (not_lt.2 h)
  | beam a rest jets hb hp =>
    generalize hs : (⟨a ::ₘ rest, jets⟩ : ClusterState V) = s' at h₂ hP
    cases h₂ with
    | merge c d rest' jets' hp' hb' hc' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have haP : a ∈ c ::ₘ d ::ₘ rest' := hs ▸ Multiset.mem_cons_self a rest
      refine absurd ?_ (hP.pairDist_ne_beamDist c d rest' rfl a haP)
      rcases hp c d rest' hs.symm with h | h
      · exact le_antisymm (hb' a haP) h
      · exact absurd hc' (not_lt.2 h)
    | beam c rest' jets' hb' hp' =>
      simp only [ClusterState.mk.injEq] at hs hP
      obtain ⟨hs, rfl⟩ := hs
      have haP : a ∈ c ::ₘ rest' := hs ▸ Multiset.mem_cons_self a rest
      have hcP : c ∈ c ::ₘ rest' := Multiset.mem_cons_self c rest'
      obtain rfl := hP.beamDist_inj a haP c hcP
        (le_antisymm (hb c (hs ▸ hcP)) (hb' a haP))
      rw [Multiset.cons_inj_right] at hs
      rw [hs]

/-- Uniqueness of the output: if the pair and beam distances are separated at every state a
history from `s` passes through, then any two histories from `s` that leave no pseudojet end in
the same state. -/
theorem eq_of_reflTransGen_of_isSeparated
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → IsSeparated m u.pseudojets)
    (h₁ : ReflTransGen (ClusterStep m R yCut) s t₁) (ht₁ : t₁.pseudojets = 0)
    (h₂ : ReflTransGen (ClusterStep m R yCut) s t₂) (ht₂ : t₂.pseudojets = 0) : t₁ = t₂ := by
  revert hsep h₂
  induction h₁ using ReflTransGen.head_induction_on with
  | refl =>
    intro _ h₂
    rcases h₂.cases_head with rfl | ⟨u, hu, -⟩
    · rfl
    · exact absurd ht₁ hu.pseudojets_ne_zero
  | head hsu _ ih =>
    intro hsep h₂
    rcases h₂.cases_head with rfl | ⟨u, hu, hut⟩
    · exact absurd ht₂ hsu.pseudojets_ne_zero
    · obtain rfl := hsu.eq_of_isSeparated (hsep _ .refl) hu
      exact ih (fun v hv => hsep v (.head hsu hv)) hut

/-- The separation hypothesis of `eq_of_reflTransGen_of_isSeparated` cannot be dropped: for the
pair distance `|a - b|` on momenta in `ℝ`, a constant beam distance and the `E` scheme, the final
state `{0, 1, 2}` has a tie between its pair distances `|0 - 1|` and `|1 - 2|`, and with the cut
`3 / 2` merging `0` with `1` first ends with the single jet `3`, while merging `1` with `2` first
ends with the two jets `0` and `3`. -/
theorem exists_reflTransGen_clusterStep_jets_card_ne :
    ∃ (m : ClusteringMeasure ℝ) (yCut : WithTop ℝ) (s : Multiset ℝ) (t₁ t₂ : ClusterState ℝ),
      ReflTransGen (ClusterStep m (eScheme ℝ) yCut) (.init s) t₁ ∧ t₁.pseudojets = 0 ∧
      ReflTransGen (ClusterStep m (eScheme ℝ) yCut) (.init s) t₂ ∧ t₂.pseudojets = 0 ∧
      t₁.jets.card ≠ t₂.jets.card := by
  let m : ClusteringMeasure ℝ :=
    { pairDist := fun a b => |a - b|
      beamDist := fun _ => 10
      pairDist_comm := abs_sub_comm
      pairDist_nonneg := fun _ _ => abs_nonneg _ }
  let y : WithTop ℝ := ((3 / 2 : ℝ) : WithTop ℝ)
  -- two members at distinct positions of `X ⊆ {0, 1, 2, 3}` without repetitions are at pair
  -- distance at least `1`
  have hpair : ∀ (X : Multiset ℝ) (c d : ℝ) (r : Multiset ℝ), c ::ₘ d ::ₘ r = X → X.Nodup →
      (∀ x ∈ X, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) → 1 ≤ m.pairDist c d := by
    rintro X c d r rfl hX hX'
    have hne : c ≠ d := fun h => (Multiset.nodup_cons.1 hX).1 (by simp [h])
    have hc := hX' c (by simp)
    have hd := hX' d (by simp)
    simp only [m]
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  -- a pseudojet alone, or with partners at pair distance at least the cut, is completed
  have hbeam : ∀ (a : ℝ) (rest jets : Multiset ℝ), (a ::ₘ rest).Nodup →
      (∀ x ∈ a ::ₘ rest, x = 0 ∨ x = 3) →
      ClusterStep m (eScheme ℝ) y ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩ := by
    refine fun a rest jets hX hX' => .beam a rest jets (fun _ _ => le_rfl) fun c d r h => Or.inr ?_
    rw [← h] at hX hX'
    have hne : c ≠ d := fun h => (Multiset.nodup_cons.1 hX).1 (by simp [h])
    have hc := hX' c (by simp)
    have hd := hX' d (by simp)
    simp only [m, y]
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first | exact absurd rfl hne | exact WithTop.coe_le_coe.2 (by norm_num)
  -- the merge of `a` and `b`, at pair distance `1`, in a multiset `X ⊆ {0, 1, 2, 3}` without
  -- repetitions
  have hmerge : ∀ (a b : ℝ) (rest : Multiset ℝ), (a ::ₘ b ::ₘ rest).Nodup →
      (∀ x ∈ a ::ₘ b ::ₘ rest, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) → m.pairDist a b = 1 →
      ClusterStep m (eScheme ℝ) y ⟨a ::ₘ b ::ₘ rest, 0⟩ ⟨(a + b) ::ₘ rest, 0⟩ := by
    intro a b rest hX hX' hab
    rw [← eScheme_merge]
    refine .merge a b rest 0 (fun c d r h => hab ▸ hpair _ c d r h hX hX') (fun _ _ => ?_) ?_
    · rw [hab]
      norm_num [m]
    · rw [hab]
      norm_num [y]
  refine ⟨m, y, 0 ::ₘ 1 ::ₘ 2 ::ₘ 0, ⟨0, 3 ::ₘ 0⟩, ⟨0, 0 ::ₘ 3 ::ₘ 0⟩, ?_, rfl, ?_, rfl,
    by simp⟩
  · -- merge `0` with `1`, then `1` with `2`, and complete the jet `3`
    have h₁ := hmerge 0 1 (2 ::ₘ 0) (by norm_num) (by simp) (by norm_num [m])
    have h₂ := hmerge 1 2 0 (by norm_num) (by simp) (by norm_num [m])
    have h₃ := hbeam 3 0 0 (by simp) (by simp)
    norm_num only at h₁ h₂
    exact .head h₁ (.head h₂ (.single h₃))
  · -- merge `1` with `2`, and complete the jets `3` and `0`
    have h₁ := hmerge 1 2 (0 ::ₘ 0) (by norm_num) (by simp) (by norm_num [m])
    have h₂ := hbeam 3 (0 ::ₘ 0) 0 (by norm_num) (by simp)
    have h₃ := hbeam 0 0 (3 ::ₘ 0) (by simp) (by simp)
    norm_num only at h₁
    rw [ClusterState.init, Multiset.cons_swap 0 1, Multiset.cons_swap 0 2]
    exact .head h₁ (.head h₂ (.single h₃))

end EpsilonEridani.QFT.Jets
