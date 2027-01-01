/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering
import EpsilonEridani.Mathematics.Data.Multiset.OffDiag
import EpsilonEridani.Mathematics.Order.Filter.Finite
import Mathlib.Data.List.TakeWhile

/-!
# The merge scales of a sequential-recombination clustering

A merge step of a sequential-recombination jet algorithm (`ClusterStep.merge`) happens at the pair
distance of the merged pair, its *merge scale*. This file records the merge scales of a history of
steps, in the order in which the merges occur, and proves that they are non-decreasing under a
hypothesis on the recombination scheme.

A merge removes the closest pair `a`, `b` and adds the merged pseudojet `R.merge a b`. Every pair
distance between the remaining pseudojets is at least the merge scale, because `a`, `b` was the
closest pair; the merge scales can decrease only if the merged pseudojet is closer to some
remaining pseudojet `c` than `a` was to `b`. `RecombinationScheme.IsMergeMonotone R d` excludes
this: whenever `d a b` is at most `d a c` and `d b c`, it is at most `d (R.merge a b) c`. This
three-point condition suffices for the merge scales of every history to be non-decreasing; it is
not automatic, and it fails for the Durham and generalised-`k_T` distances in the `E` scheme, where
the momentum of a merged pair can point closer to a third momentum than either of its constituents
does (`Frame.Witness.not_isMergeMonotone_durhamDist_eScheme_restFrameFour`,
`Frame.Witness.exists_clusterHistory_genKtMeasure_eScheme_not_sortedLE`).

## Main definitions

* `RecombinationScheme.IsMergeMonotone R d`: merging a pair with the scheme `R` never brings the
  merged pseudojet closer, in the distance `d`, to a third pseudojet than the pair was to each
  other, provided the pair was the closest of the three.
* `ClusterHistory m R yCut s l t`: a history of clustering steps from the state `s` to the state
  `t` whose merges occur, in order, at the pair distances listed in `l`.

## Main statements

* `reflTransGen_clusterStep_iff_exists_clusterHistory`, with directions
  `exists_clusterHistory_of_reflTransGen` and `ClusterHistory.reflTransGen`: the histories are the
  finite sequences of `ClusterStep`, each carrying its list of merge scales.
* `ClusterHistory.trans`: two histories joined end to end form a history, with the concatenated
  list of merge scales.
* `ClusterHistory.length_add_card_add_card`, `ClusterHistory.length_add_card_jets`: every merge
  removes one pseudojet and every other step completes one jet, so a terminal history from
  `ClusterState.init s` merges `s.card` minus the number of jets times.
* `ClusterHistory.nonneg_of_mem`, `ClusterHistory.lt_of_mem`: every merge scale is nonnegative and
  below the cut.
* `ClusterHistory.exists_cons_of_pairDist_le_of_merge_cons_eq`: a terminal history begins at the
  minimum pair distance and continues from the designated recombination if that distance is
  strictly below the cut and all beam distances and the minimizing pairs recombine identically.
* `ClusterHistory.takeWhile_eq_nil_of_le_pairDist`: from a state at which every pair distance is at
  least `y`, the first merge scale of a history, if any, is at least `y`.
* `ClusterHistory.eq_nil_of_le_pairDist`: from a state at which every pair distance is at least the
  cut, a history performs no merge, and `exists_clusterHistory_nil_isTerminal_of_le_pairDist`: from
  such a state some history with no merge reaches a terminal state.
* `ClusterHistory.take_scales_eq_of_isMinPairMergeUnique`: at an exclusive cut, the prefix through
  the merge to `k` pseudojets is determined if minimizing pairs recombine identically in all
  reachable states with more than `k + 1` pseudojets.
* `ClusterHistory.exists_first_merge_of_cut_le_beamDist_of_ne_nil`: if a history records
  a merge at a cut at most every initial beam distance, its first step merges a minimizing pair.
  Its tail history starts from the recombined state and records the remaining scales.
* `ClusterHistory.isLeast_getElem_zero`: under the same beam bound the first recorded scale
  is the least pair distance.
* `ClusterHistory.eventually_dist_getElem_lt`: the scale at index `n` is stable when both
  histories record it and the reference state at that index still has more than `k` pseudojets
  (`n + k < s.pseudojets.card`). Pair distances must be continuous, and the preceding
  minimizing pairs must be unique, absent from the remainder at both endpoints, and admit
  continuous recombination. The minimum at the reported merge may be tied.
* `ClusterHistory.scales_eq_of_isMinPairMergeUnique`: the complete scale list is determined
  if that uniqueness holds in every reachable state.
* `RecombinationScheme.not_isMergeMonotone_of_lt`: a strict decrease at a closest pair of three
  pseudojets refutes merge-monotonicity.
* `RecombinationScheme.IsMergeMonotone.le_pairDist_merge_cons`: after a merge of the closest pair,
  under a merge-monotone scheme, every pair distance is at least the merge scale.
* `ClusterHistory.sortedLE_of_isMergeMonotone`: under a merge-monotone scheme the merge scales of
  every history are non-decreasing.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Filter Relation Topology

variable {V : Type*}

/-- A recombination scheme `R` is *merge-monotone* for the distance `d` if merging a pair never
brings the merged pseudojet closer to a third pseudojet than the pair was to each other, whenever
the pair was the closest of the three: `d a b ≤ d a c` and `d a b ≤ d b c` imply
`d a b ≤ d (R.merge a b) c`. -/
def RecombinationScheme.IsMergeMonotone (R : RecombinationScheme V) (d : V → V → ℝ) : Prop :=
  ∀ a b c : V, d a b ≤ d a c → d a b ≤ d b c → d a b ≤ d (R.merge a b) c

theorem RecombinationScheme.isMergeMonotone_def {R : RecombinationScheme V} {d : V → V → ℝ} :
    R.IsMergeMonotone d ↔ ∀ a b c : V, d a b ≤ d a c → d a b ≤ d b c → d a b ≤ d (R.merge a b) c :=
  Iff.rfl

/-- A scheme is not merge-monotone as soon as merging the closest pair `a`, `b` of three
pseudojets brings the merged pseudojet strictly closer to the third than `a` was to `b`. -/
theorem RecombinationScheme.not_isMergeMonotone_of_lt {R : RecombinationScheme V}
    {d : V → V → ℝ} {a b c : V} (hac : d a b ≤ d a c) (hbc : d a b ≤ d b c)
    (hlt : d (R.merge a b) c < d a b) : ¬ R.IsMergeMonotone d :=
  fun h => hlt.not_ge (h a b c hac hbc)

variable {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}

/-- After a merge of the closest pair `a`, `b` of `a ::ₘ b ::ₘ rest`, under a scheme merge-monotone
for the pair distance, every pair distance of `R.merge a b ::ₘ rest` is at least the merge scale
`m.pairDist a b`. -/
theorem RecombinationScheme.IsMergeMonotone.le_pairDist_merge_cons
    (hR : R.IsMergeMonotone m.pairDist) {a b : V} {rest : Multiset V}
    (hpair : ∀ (c d : V) (rest' : Multiset V), c ::ₘ d ::ₘ rest' = a ::ₘ b ::ₘ rest →
      m.pairDist a b ≤ m.pairDist c d)
    {c d : V} {r : Multiset V} (h : c ::ₘ d ::ₘ r = R.merge a b ::ₘ rest) :
    m.pairDist a b ≤ m.pairDist c d := by
  -- the merged pseudojet against a remaining pseudojet `e`, where `rest = e ::ₘ r'`
  have hmerged (e : V) (r' : Multiset V) (he : e ::ₘ r' = rest) :
      m.pairDist a b ≤ m.pairDist (R.merge a b) e := by
    subst he
    refine hR a b e (hpair a e (b ::ₘ r') ?_) (hpair b e (a ::ₘ r') ?_) <;>
      simp only [Multiset.cons_swap]
  rcases exists_sym2_eq_or_exists_cons_cons_eq_of_cons_eq h with
    ⟨e, r', he, heq⟩ | ⟨r', hr'⟩
  · rw [m.pairDist_eq_of_sym2_eq heq]
    exact hmerged e r' he
  · exact hpair c d (a ::ₘ b ::ₘ r') (by rw [← hr']; simp only [Multiset.cons_swap])

/-- A history of steps of the clustering with measure `m`, scheme `R` and cut `yCut`, from the
state `s` to the state `t`, together with the list `l` of its *merge scales*: the pair distances of
the merged pairs, in the order in which the merges occur. A step that completes a jet adds no
scale. The merge constructor carries the conditions of `ClusterStep.merge`, so that its scale is
the pair distance of the pair the step actually merges. -/
inductive ClusterHistory (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ) :
    ClusterState V → List ℝ → ClusterState V → Prop
  /-- The empty history, with no merge scale. -/
  | refl (s : ClusterState V) : ClusterHistory m R yCut s [] s
  /-- A merge of the closest pair `a`, `b`, at the scale `m.pairDist a b`, followed by a
  history. -/
  | merge (a b : V) (rest jets : Multiset V) {l : List ℝ} {t : ClusterState V}
      (hpair : ∀ (c d : V) (rest' : Multiset V), c ::ₘ d ::ₘ rest' = a ::ₘ b ::ₘ rest →
        m.pairDist a b ≤ m.pairDist c d)
      (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b ≤ m.beamDist c)
      (hcut : (m.pairDist a b : WithTop ℝ) < yCut)
      (h : ClusterHistory m R yCut ⟨R.merge a b ::ₘ rest, jets⟩ l t) :
      ClusterHistory m R yCut ⟨a ::ₘ b ::ₘ rest, jets⟩ (m.pairDist a b :: l) t
  /-- A step completing the jet `a`, followed by a history. -/
  | beam (a : V) (rest jets : Multiset V) {l : List ℝ} {t : ClusterState V}
      (hstep : ClusterStep m R yCut ⟨a ::ₘ rest, jets⟩ ⟨rest, a ::ₘ jets⟩)
      (h : ClusterHistory m R yCut ⟨rest, a ::ₘ jets⟩ l t) :
      ClusterHistory m R yCut ⟨a ::ₘ rest, jets⟩ l t

namespace ClusterHistory

variable {s t : ClusterState V} {l : List ℝ}

/-- A terminal history must begin with a merge at the minimum pair distance when that distance
is strictly below the cut and all beam distances. -/
private theorem exists_merge_of_pairDist_le {a b : V} {rest jets : Multiset V}
    (h : ClusterHistory m R yCut ⟨a ::ₘ b ::ₘ rest, jets⟩ l t) (ht : t.IsTerminal)
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist a b ≤ m.pairDist c d)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
    ∃ (c d : V) (r : Multiset V) (tail : List ℝ), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest ∧
      m.pairDist c d = m.pairDist a b ∧ l = m.pairDist a b :: tail ∧
      ClusterHistory m R yCut ⟨R.merge c d ::ₘ r, jets⟩ tail t := by
  generalize hs : (⟨a ::ₘ b ::ₘ rest, jets⟩ : ClusterState V) = start at h
  cases h with
  | refl => simp [← hs] at ht
  | beam c r J hstep _ =>
    have hp : a ::ₘ b ::ₘ rest = c ::ₘ r := congrArg ClusterState.pseudojets hs
    have hc : c ∈ a ::ₘ b ::ₘ rest := hp.symm ▸ Multiset.mem_cons_self c r
    exact ((lt_min (WithTop.coe_lt_coe.2 (hbeam c hc)) hcut).not_ge
      (hstep.le_pairDist_of_beam (min_le_left _ _) (min_le_right _ _) hp)).elim
  | merge c d r J hmin' _ _ htail =>
    obtain ⟨hp, rfl⟩ := ClusterState.mk.inj hs
    have hd := le_antisymm (hmin' a b rest hp) (hmin c d r hp.symm)
    exact ⟨c, d, r, _, hp.symm, hd, by rw [hd], htail⟩

/-- A terminal history records the designated minimizing pair's distance first if it is
strictly below every beam distance and the cut, and every tied minimizing pair produces the
same recombined pseudojets. The remaining history starts at that recombination. -/
theorem exists_cons_of_pairDist_le_of_merge_cons_eq {a b : V} {rest jets : Multiset V}
    (h : ClusterHistory m R yCut ⟨a ::ₘ b ::ₘ rest, jets⟩ l t) (ht : t.IsTerminal)
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist a b ≤ m.pairDist c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist c d = m.pairDist a b → R.merge c d ::ₘ r = R.merge a b ::ₘ rest)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
    ∃ tail, l = m.pairDist a b :: tail ∧
      ClusterHistory m R yCut ⟨R.merge a b ::ₘ rest, jets⟩ tail t := by
  obtain ⟨c, d, r, tail, hp, hd, hl, htail⟩ := h.exists_merge_of_pairDist_le ht hmin hbeam hcut
  rw [hmerge c d r hp hd] at htail
  exact ⟨tail, hl, htail⟩

/-- A history is a finite sequence of clustering steps. -/
theorem reflTransGen (h : ClusterHistory m R yCut s l t) :
    ReflTransGen (ClusterStep m R yCut) s t := by
  induction h with
  | refl => exact .refl
  | merge a b rest jets hpair hbeam hcut _ ih =>
    exact .head (.merge a b rest jets hpair hbeam hcut) ih
  | beam a rest jets hstep _ ih => exact .head hstep ih

/-- Two histories joined end to end form a history, whose merge scales are those of the first
followed by those of the second. -/
theorem trans {u : ClusterState V} {l₁ l₂ : List ℝ} (h₁ : ClusterHistory m R yCut s l₁ t)
    (h₂ : ClusterHistory m R yCut t l₂ u) : ClusterHistory m R yCut s (l₁ ++ l₂) u := by
  induction h₁ with
  | refl => exact h₂
  | merge a b rest jets hpair hbeam hcut _ ih => exact .merge a b rest jets hpair hbeam hcut (ih h₂)
  | beam a rest jets hstep _ ih => exact .beam a rest jets hstep (ih h₂)

/-- Every merge removes one pseudojet and every other step completes one jet: the number of merges
plus the number of pseudojets and jets left is the number of pseudojets and jets at the start. -/
theorem length_add_card_add_card (h : ClusterHistory m R yCut s l t) :
    l.length + t.pseudojets.card + t.jets.card = s.pseudojets.card + s.jets.card := by
  induction h with
  | refl => simp
  | merge => grind [Multiset.card_cons, List.length_cons]
  | beam => grind [Multiset.card_cons]

/-- A terminal history from `ClusterState.init s` merges `s.card` minus the number of jets
times. -/
theorem length_add_card_jets {s : Multiset V} (h : ClusterHistory m R yCut (.init s) l t)
    (ht : t.IsTerminal) : l.length + t.jets.card = s.card := by
  simpa [ClusterState.isTerminal_def.1 ht] using h.length_add_card_add_card

/-- Every merge scale is nonnegative. -/
theorem nonneg_of_mem (h : ClusterHistory m R yCut s l t) {y : ℝ} (hy : y ∈ l) : 0 ≤ y := by
  induction h with
  | refl => simp at hy
  | merge a b _ _ _ _ _ _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [m.pairDist_nonneg a b, ih hy]
  | beam _ _ _ _ _ ih => exact ih hy

/-- Every merge scale is below the cut. -/
theorem lt_of_mem (h : ClusterHistory m R yCut s l t) {y : ℝ} (hy : y ∈ l) :
    (y : WithTop ℝ) < yCut := by
  induction h with
  | refl => simp at hy
  | merge _ _ _ _ _ _ hcut _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hcut, ih hy]
  | beam _ _ _ _ _ ih => exact ih hy

/-- From a state at which every pair distance of the pseudojets is at least `y`, the merge scales
of a history start at or above `y`: its first merge is of a pair of these pseudojets, since
removing pseudojets keeps every pair distance at least `y`. -/
theorem takeWhile_eq_nil_of_le_pairDist (h : ClusterHistory m R yCut s l t) {y : WithTop ℝ}
    (hs : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = s.pseudojets →
      y ≤ (m.pairDist c d : WithTop ℝ)) :
    l.takeWhile (fun z : ℝ => (z : WithTop ℝ) < y) = [] := by
  induction h with
  | refl => rfl
  | merge a b rest jets _ _ _ _ _ =>
    exact List.takeWhile_cons_of_neg (by simpa using hs a b rest rfl)
  | beam a rest jets _ _ ih =>
    exact ih (Multiset.forall_cons_cons_eq_of_le (Multiset.le_cons_self _ _) hs)

/-- From a state at which every pair distance of the pseudojets is at least the cut, a history
performs no merge: every merge scale is below the cut. -/
theorem eq_nil_of_le_pairDist (h : ClusterHistory m R yCut s l t)
    (hs : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = s.pseudojets →
      yCut ≤ (m.pairDist c d : WithTop ℝ)) : l = [] := by
  rw [← h.takeWhile_eq_nil_of_le_pairDist hs,
    List.takeWhile_eq_self_iff.2 fun y hy => by simpa using h.lt_of_mem hy]

-- The beam-step argument follows `ClusterHistory.take_scales_eq_of_isMinPairMergeUnique`.
/-- If the cut is at most every initial beam distance, any history that records a scale starts
by merging a minimizing pair. The tail history starts from the recombined state and records
the remaining scales. -/
theorem exists_first_merge_of_cut_le_beamDist_of_ne_nil (h : ClusterHistory m R yCut s l t)
    (hb : ∀ v ∈ s.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ)) (hl : l ≠ []) :
    ∃ (a b : V) (r : Multiset V) (tail : List ℝ), a ::ₘ b ::ₘ r = s.pseudojets ∧
      (∀ c d r', c ::ₘ d ::ₘ r' = s.pseudojets → m.pairDist a b ≤ m.pairDist c d) ∧
      ClusterStep m R yCut s ⟨R.merge a b ::ₘ r, s.jets⟩ ∧ l = m.pairDist a b :: tail ∧
      ClusterHistory m R yCut ⟨R.merge a b ::ₘ r, s.jets⟩ tail t := by
  cases h with
  | refl => exact (hl rfl).elim
  | beam a r J hstep h =>
    exact (hl ((ClusterHistory.beam a r J hstep h).eq_nil_of_le_pairDist
      fun _ _ _ hr => hstep.le_pairDist_of_beam (hb a (Multiset.mem_cons_self _ _)) le_rfl hr)).elim
  | merge a b r J hmin hbeam hcut h =>
    exact ⟨a, b, r, _, rfl, hmin, .merge a b r J hmin hbeam hcut, rfl, h⟩

/-- If the cut is at most every initial beam distance, the first recorded scale is the least
pair distance between entries at distinct positions in the initial state. -/
theorem isLeast_getElem_zero (h : ClusterHistory m R yCut s l t)
    (hb : ∀ v ∈ s.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ)) (hi : 0 < l.length) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V),
      a ::ₘ b ::ₘ r = s.pseudojets ∧ y = m.pairDist a b} l[0] := by
  obtain ⟨a, b, r, tail, hr, hmin, _, rfl, _⟩ :=
    h.exists_first_merge_of_cut_le_beamDist_of_ne_nil hb (by rintro rfl; simp at hi)
  simp only [List.getElem_cons_zero]
  refine ⟨⟨a, b, r, hr, rfl⟩, ?_⟩
  rintro y ⟨c, d, r', hcd, rfl⟩
  exact hmin c d r' hcd

/-- At a cut at most every beam distance, two terminal histories from the same state
agree on the first `s.pseudojets.card - k` merge scales if minimizing pairs recombine identically
at each reachable state with more than `k + 1` pseudojets. This includes the scale of the merge
to `k` pseudojets when it occurs. -/
theorem take_scales_eq_of_isMinPairMergeUnique {l' : List ℝ} {t' : ClusterState V} (k : ℕ)
    (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (huniq : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique m R yCut u.pseudojets)
    (h : ClusterHistory m R yCut s l t) (ht : t.IsTerminal)
    (h' : ClusterHistory m R yCut s l' t') (ht' : t'.IsTerminal) :
    l.take (s.pseudojets.card - k) = l'.take (s.pseudojets.card - k) := by
  induction h generalizing l' t' with
  | refl s =>
    rw [h'.eq_nil_of_le_pairDist fun a b r hr => by simp [ClusterState.isTerminal_def.1 ht] at hr]
  | beam a rest jets hstep h _ =>
    have hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ rest →
        yCut ≤ (m.pairDist c d : WithTop ℝ) :=
      fun _ _ _ hr => hstep.le_pairDist_of_beam (hb a) le_rfl hr
    rw [h'.eq_nil_of_le_pairDist hpair,
      (ClusterHistory.beam a rest jets hstep h).eq_nil_of_le_pairDist hpair]
  | merge a b rest jets hpair hbeam hcut h ih =>
    have hb' (c : V) : m.pairDist a b < m.beamDist c := WithTop.coe_lt_coe.1 (hcut.trans_le (hb c))
    simp only [Multiset.card_cons]
    by_cases hmore : k + 1 < rest.card + 2
    · have hstep := ClusterStep.merge (R := R) a b rest jets hpair hbeam hcut
      have hsame := isMinPairMergeUnique_def.1 (huniq _ .refl (by simpa using hmore))
        a b rest rfl hcut hpair
      obtain ⟨tail, rfl, htail⟩ := h'.exists_cons_of_pairDist_le_of_merge_cons_eq ht' hpair hsame
        (fun c _ => hb' c) hcut
      have hindex : rest.card + 1 + 1 - k = (rest.card + 1 - k) + 1 := by omega
      rw [hindex, List.take_succ_cons, List.take_succ_cons]
      simpa only [Multiset.card_cons] using congrArg (m.pairDist a b :: ·)
        (ih (fun u hu => huniq u (.head hstep hu)) ht htail ht')
    by_cases hlast : rest.card + 2 = k + 1
    · have hindex : rest.card + 1 + 1 - k = 1 := by omega
      obtain ⟨_, _, _, _, _, _, rfl, _⟩ :=
        h'.exists_merge_of_pairDist_le ht' hpair (fun c _ => hb' c) hcut
      simp [hindex]
    · have hindex : rest.card + 1 + 1 - k = 0 := by omega
      simp [hindex]

/-- The first minimizing merge of a history on mapped pseudojets lifts to two entries and
a remainder in the original multiset. -/
private theorem exists_first_merge_map_of_cut_le_beamDist_of_ne_nil
    {A : Type*} {P : Multiset A} {f : A → V} (h : ClusterHistory m R yCut s l t)
    (hb : ∀ v ∈ s.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hP : P.map f = s.pseudojets) (hl : l ≠ []) :
    ∃ (a b : A) (r : Multiset A) (tail : List ℝ), a ::ₘ b ::ₘ r = P ∧
      (∀ c d r', c ::ₘ d ::ₘ r' = s.pseudojets → m.pairDist (f a) (f b) ≤ m.pairDist c d) ∧
      ClusterStep m R yCut s ⟨R.merge (f a) (f b) ::ₘ r.map f, s.jets⟩ ∧
      l = m.pairDist (f a) (f b) :: tail ∧
      ClusterHistory m R yCut ⟨R.merge (f a) (f b) ::ₘ r.map f, s.jets⟩ tail t := by
  obtain ⟨c, d, rest, tail, hr, hmin, hstep, hl, htail⟩ :=
    h.exists_first_merge_of_cut_le_beamDist_of_ne_nil hb hl
  obtain ⟨a, b, r, hr', rfl, rfl, rfl⟩ :=
    Multiset.exists_cons_cons_eq_of_cons_cons_eq_map (hr.trans hP.symm)
  exact ⟨a, b, r, tail, hr', hmin, hstep, hl, htail⟩

private theorem getElem_zero_eq_inf'_multisetOffDiagFinset_map {A : Type*} [DecidableEq A]
    {P : Multiset A} {f : A → V}
    (h : ClusterHistory m R yCut s l t)
    (hb : ∀ v ∈ s.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hP : P.map f = s.pseudojets) (hi : 0 < l.length) :
    ∃ hne : (multisetOffDiagFinset P).Nonempty,
      l[0] = (multisetOffDiagFinset P).inf' hne (fun p => m.pairDist (f p.1) (f p.2)) := by
  classical
  have hleast := h.isLeast_getElem_zero hb hi
  obtain ⟨a, b, r, hr, heq⟩ := hleast.1
  have han : (multisetOffDiagFinset s.pseudojets).Nonempty :=
    ⟨(a, b), mem_multisetOffDiagFinset.2 ⟨r, hr⟩⟩
  have hscale : l[0] = (multisetOffDiagFinset s.pseudojets).inf' han
      (fun p => m.pairDist p.1 p.2) := by
    refine le_antisymm (Finset.le_inf' _ _ fun p hp => ?_) ?_
    · obtain ⟨r', hr'⟩ := mem_multisetOffDiagFinset.1 hp
      exact hleast.2 ⟨p.1, p.2, r', hr', rfl⟩
    · rw [heq]
      exact Finset.inf'_le _ ((mem_multisetOffDiagFinset (p := (a, b))).2 ⟨r, hr⟩)
  revert hscale han
  rw [← hP, multisetOffDiagFinset_map]
  intro han hscale
  exact ⟨han.of_image, hscale.trans (Finset.inf'_image han _)⟩

private theorem eventually_dist_getElem_zero_lt {X : Type*} {L : Filter X}
    {P : Multiset (X → V)} {x₀ : X}
    (h : ClusterHistory m R yCut s l t)
    (hb : ∀ v ∈ s.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hP : P.map (fun f => f x₀) = s.pseudojets) (hi : 0 < l.length)
    (hlim : ∀ a b r, a ::ₘ b ::ₘ r = P →
      Tendsto (fun x => m.pairDist (a x) (b x)) L (𝓝 (m.pairDist (a x₀) (b x₀))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in L, ∀ {m' : ClusteringMeasure V} {cut : WithTop ℝ} {J : Multiset V}
      {u : ClusterState V} {ys : List ℝ},
      m'.pairDist = m.pairDist → (∀ v ∈ P.map (fun f => f x), cut ≤ (m'.beamDist v : WithTop ℝ)) →
      ClusterHistory m' R cut ⟨P.map (fun f => f x), J⟩ ys u →
      ∀ hy : 0 < ys.length, dist ys[0] l[0] < ε := by
  classical
  obtain ⟨hne, hscale⟩ := h.getElem_zero_eq_inf'_multisetOffDiagFinset_map hb hP hi
  have ht := Filter.Tendsto.finset_inf'_nhds_apply hne
    (f := fun p x => m.pairDist (p.1 x) (p.2 x)) (g := fun p => m.pairDist (p.1 x₀) (p.2 x₀))
    (fun p hp => (mem_multisetOffDiagFinset.1 hp).elim (hlim p.1 p.2))
  filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with x hx m' cut J u ys hm hc hy hylen
  obtain ⟨_, hscale'⟩ := hy.getElem_zero_eq_inf'_multisetOffDiagFinset_map hc rfl hylen
  rw [hscale', hscale, hm]
  exact hx

/-- Strict comparisons between trajectories identify the first merge of a history that
records a scale, at any cut at most the beam distances. -/
private theorem exists_cons_of_pairDist_lt_other {A : Type*} {f : A → V}
    {a b : A} {r : Multiset A} {J : Multiset V}
    (h : ClusterHistory m R yCut ⟨(a ::ₘ b ::ₘ r).map f, J⟩ l t)
    (hb : ∀ v ∈ (a ::ₘ b ::ₘ r).map f, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hne : l ≠ [])
    (hcmp : ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r → s(a, b) ≠ s(c, d) →
      m.pairDist (f a) (f b) < m.pairDist (f c) (f d)) :
    ∃ ys, l = m.pairDist (f a) (f b) :: ys ∧
      ClusterStep m R yCut ⟨(a ::ₘ b ::ₘ r).map f, J⟩
        ⟨R.merge (f a) (f b) ::ₘ r.map f, J⟩ ∧
      ClusterHistory m R yCut ⟨R.merge (f a) (f b) ::ₘ r.map f, J⟩ ys t := by
  obtain ⟨c', d', rest, ys, hrest, hmin, hstep, hl, htail⟩ :=
    h.exists_first_merge_map_of_cut_le_beamDist_of_ne_nil hb rfl hne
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

private theorem eventually_pairDist_lt_other {X : Type*} {L : Filter X} {x₀ : X}
    {a b : X → V} {r : Multiset (X → V)} {P : Multiset V}
    (hP : (a ::ₘ b ::ₘ r).map (fun f => f x₀) = P)
    (huniq : IsMinPairUnique m.pairDist P)
    (ha : a x₀ ∉ r.map (fun f => f x₀)) (hb : b x₀ ∉ r.map (fun f => f x₀))
    (hmin : ∀ c d r', c ::ₘ d ::ₘ r' = P → m.pairDist (a x₀) (b x₀) ≤ m.pairDist c d)
    (hlim : ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r →
      Tendsto (fun x => m.pairDist (c x) (d x)) L (𝓝 (m.pairDist (c x₀) (d x₀)))) :
    ∀ᶠ x in L, ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r → s(a, b) ≠ s(c, d) →
      m.pairDist (a x) (b x) < m.pairDist (c x) (d x) := by
  apply eventually_forall_multisetOffDiag.2
  intro c d r' hr
  by_cases he : s(a, b) = s(c, d)
  · exact .of_forall fun _ hne => (hne he).elim
  exact ((hlim a b r rfl).eventually_lt (hlim c d r' hr)
    (huniq.lt_of_ne_map hP ha hb hmin hr he)).mono fun _ hx _ => hx

/-- When both histories record index `n` and `n + k < s.pseudojets.card`, the scale at that
index is stable under convergence of the initial pseudojets. Pair distances must be continuous
at pairs in reachable reference states with more than `k` pseudojets. With more than `k + 1`
pseudojets, the minimum pair must be unique, neither of its endpoints can occur in the
remainder, and recombination must be continuous at the pair. The reported minimum may tie in
a state with `k + 1` pseudojets. The perturbed histories use the same pair distance. Each cut
must be at most the beam distances in its reachable states with more than `k` pseudojets. -/
theorem eventually_dist_getElem_lt {X : Type*} {L : Filter X} [TopologicalSpace V]
    (h : ClusterHistory m R yCut s l t)
    {n k : ℕ}
    (hb : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → k < u.pseudojets.card →
      ∀ v ∈ u.pseudojets, yCut ≤ (m.beamDist v : WithTop ℝ))
    (hi : n < l.length) (hcard : n + k < s.pseudojets.card)
    (hR : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → k + 1 < u.pseudojets.card →
      ∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        (∀ c d r', c ::ₘ d ::ₘ r' = u.pseudojets → m.pairDist a b ≤ m.pairDist c d) →
        ContinuousAt (fun p : V × V => R.merge p.1 p.2) (a, b))
    (hgood : ∀ u, ReflTransGen (ClusterStep m R yCut) s u → k < u.pseudojets.card →
      (∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
        ContinuousAt (fun p : V × V => m.pairDist p.1 p.2) (a, b)) ∧
      (k + 1 < u.pseudojets.card → IsMinPairUnique m.pairDist u.pseudojets ∧
        ∀ a b r, a ::ₘ b ::ₘ r = u.pseudojets →
          (∀ c d r', c ::ₘ d ::ₘ r' = u.pseudojets → m.pairDist a b ≤ m.pairDist c d) →
          a ∉ r ∧ b ∉ r))
    {P : Multiset (X → V)} {x₀ : X} (hP : P.map (fun f => f x₀) = s.pseudojets)
    (ht : ∀ a ∈ P, Tendsto a L (𝓝 (a x₀))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in L, ∀ {m' : ClusteringMeasure V} {cut : WithTop ℝ} {J : Multiset V}
      {u : ClusterState V} {ys : List ℝ},
      m'.pairDist = m.pairDist →
      (∀ w, ReflTransGen (ClusterStep m' R cut) ⟨P.map (fun f => f x), J⟩ w →
        k < w.pseudojets.card → ∀ v ∈ w.pseudojets, cut ≤ (m'.beamDist v : WithTop ℝ)) →
      ClusterHistory m' R cut ⟨P.map (fun f => f x), J⟩ ys u →
      ∀ hy : n < ys.length, dist ys[n] l[n] < ε := by
  have pairLimits {P : Multiset (X → V)} {s : ClusterState V}
      (hP : P.map (fun f => f x₀) = s.pseudojets)
      (ht : ∀ a ∈ P, Tendsto a L (𝓝 (a x₀)))
      (hc : ∀ a b r, a ::ₘ b ::ₘ r = s.pseudojets →
        ContinuousAt (fun p : V × V => m.pairDist p.1 p.2) (a, b)) :
      ∀ a b r, a ::ₘ b ::ₘ r = P →
        Tendsto (fun x => m.pairDist (a x) (b x)) L (𝓝 (m.pairDist (a x₀) (b x₀))) := by
    intro a b r hr
    have ha : a ∈ P := hr ▸ Multiset.mem_cons_self _ _
    have hb' : b ∈ P := hr ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hr₀ : a x₀ ::ₘ b x₀ ::ₘ r.map (fun f => f x₀) = s.pseudojets := by
      simpa only [Multiset.map_cons] using
        (congrArg (Multiset.map (fun f => f x₀)) hr).trans hP
    exact (hc _ _ _ hr₀).tendsto.comp ((ht a ha).prodMk_nhds (ht b hb'))
  have mapCard {P : Multiset (X → V)} {s : ClusterState V}
      (hP : P.map (fun f => f x₀) = s.pseudojets) (x : X) :
      (P.map (fun f => f x)).card = s.pseudojets.card := by
    rw [← hP, Multiset.card_map, Multiset.card_map]
  induction n generalizing s l P with
  | zero =>
    have hk : k < s.pseudojets.card := by omega
    filter_upwards [eventually_dist_getElem_zero_lt h (hb s .refl hk) hP hi
      (pairLimits hP ht (hgood s .refl hk).1) hε] with x hx m' cut J u ys hm hbeam hy hlen
    exact hx hm (hbeam _ .refl (by simpa only [mapCard hP x] using hk)) hy hlen
  | succ n ih =>
    have hk : k < s.pseudojets.card := by omega
    obtain ⟨a, b, r, tail, rfl, hmin, hstep, rfl, htail⟩ :=
      h.exists_first_merge_map_of_cut_le_beamDist_of_ne_nil (hb s .refl hk) hP
        (by rintro rfl; simp at hi)
    have hmore : k + 1 < s.pseudojets.card := by omega
    obtain ⟨hc, huniq⟩ := hgood s .refl hk
    obtain ⟨hsep, hend⟩ := huniq hmore
    have hr₀ : a x₀ ::ₘ b x₀ ::ₘ r.map (fun f => f x₀) = s.pseudojets := by
      simpa only [Multiset.map_cons] using hP
    obtain ⟨ha, hb'⟩ := hend _ _ _ hr₀ hmin
    have hcmp := eventually_pairDist_lt_other hP hsep ha hb' hmin (pairLimits hP ht hc)
    let ab : X → V := fun x => R.merge (a x) (b x)
    have hnext : ∀ c ∈ ab ::ₘ r, Tendsto c L (𝓝 (c x₀)) := by
      intro c hc'
      rcases Multiset.mem_cons.1 hc' with rfl | hc'
      · exact (hR s .refl hmore _ _ _ hr₀ hmin).tendsto.comp
          ((ht a (by simp)).prodMk_nhds (ht b (by simp)))
      · exact ht c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc'))
    have hcard' : n + k < (R.merge (a x₀) (b x₀) ::ₘ r.map (fun f => f x₀)).card := by
      have hstepCard := hstep.card_pseudojets_add_one
      dsimp only at hstepCard
      omega
    have hfollow := ih htail (fun u hu => hb u (.head hstep hu)) (by simpa using hi) hcard'
      (fun u hu => hR u (.head hstep hu)) (fun u hu => hgood u (.head hstep hu))
      (P := ab ::ₘ r) (by simp [ab]) hnext
    filter_upwards [hcmp, hfollow] with x hx hrec m' cut J u ys hm hbeam hy hlen
    have hk' : k < ((a ::ₘ b ::ₘ r).map (fun f => f x)).card := by
      simpa only [mapCard hP x] using hk
    obtain ⟨tail', hys, hstep', htail'⟩ := exists_cons_of_pairDist_lt_other hy
      (hbeam _ .refl hk') (by rintro rfl; simp at hlen) (by simpa only [hm] using hx)
    have htail'' : ClusterHistory m' R cut ⟨(ab ::ₘ r).map (fun f => f x), J⟩ tail' u := by
      simpa only [ab, Multiset.map_cons] using htail'
    subst ys
    have hstep'' : ClusterStep m' R cut ⟨(a ::ₘ b ::ₘ r).map (fun f => f x), J⟩
        ⟨(ab ::ₘ r).map (fun f => f x), J⟩ := by
      simpa only [ab, Multiset.map_cons] using hstep'
    simpa only [List.getElem_cons_succ] using
      hrec hm (fun w hw => hbeam w (.head hstep'' hw)) htail'' (by simpa using hlen)

private theorem length_le_card_pseudojets (h : ClusterHistory m R yCut s l t) :
    l.length ≤ s.pseudojets.card := by
  induction h with
  | refl => simp
  | merge a b rest jets _ _ _ _ ih =>
    simpa only [List.length_cons, Multiset.card_cons] using Nat.succ_le_succ ih
  | beam a rest jets _ _ ih => exact ih.trans (by simp)

/-- At a cut at most every beam distance, terminal histories from the same state record the
same scales if, at every reachable state, all minimizing pairs below the cut give the same
recombined pseudojets. -/
theorem scales_eq_of_isMinPairMergeUnique {l' : List ℝ} {t' : ClusterState V}
    (hb : ∀ v, yCut ≤ (m.beamDist v : WithTop ℝ))
    (huniq : ∀ u, ReflTransGen (ClusterStep m R yCut) s u →
      IsMinPairMergeUnique m R yCut u.pseudojets)
    (h : ClusterHistory m R yCut s l t) (ht : t.IsTerminal)
    (h' : ClusterHistory m R yCut s l' t') (ht' : t'.IsTerminal) : l = l' := by
  simpa only [Nat.sub_zero, List.take_of_length_le h.length_le_card_pseudojets,
    List.take_of_length_le h'.length_le_card_pseudojets] using
    take_scales_eq_of_isMinPairMergeUnique 0 hb (fun u hu _ => huniq u hu) h ht h' ht'

/-- Under a scheme merge-monotone for the pair distance, if every pair distance of the pseudojets
of `s` is at least `y`, then `y` followed by the merge scales of a history from `s` is a
non-decreasing list. -/
theorem isChain_cons_of_isMergeMonotone (hR : R.IsMergeMonotone m.pairDist)
    (h : ClusterHistory m R yCut s l t) {y : ℝ}
    (hy : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = s.pseudojets → y ≤ m.pairDist c d) :
    List.IsChain (· ≤ ·) (y :: l) := by
  induction h generalizing y with
  | refl => exact .singleton y
  | merge a b rest jets hpair _ _ _ ih =>
    exact .cons_cons (hy a b rest rfl) (ih fun c d r hr => hR.le_pairDist_merge_cons hpair hr)
  | beam a rest jets _ _ ih =>
    exact ih (Multiset.forall_cons_cons_eq_of_le (Multiset.le_cons_self _ _) hy)

/-- Under a scheme merge-monotone for the pair distance, the merge scales of every history are
non-decreasing. -/
theorem sortedLE_of_isMergeMonotone (hR : R.IsMergeMonotone m.pairDist)
    (h : ClusterHistory m R yCut s l t) : l.SortedLE := by
  have hc := h.isChain_cons_of_isMergeMonotone hR fun c d _ _ => m.pairDist_nonneg c d
  exact List.sortedLE_iff_isChain.2 hc.tail

end ClusterHistory

/-- Every finite sequence of clustering steps is a history, with the merge scales of its merge
steps. -/
theorem exists_clusterHistory_of_reflTransGen {s t : ClusterState V}
    (h : ReflTransGen (ClusterStep m R yCut) s t) : ∃ l, ClusterHistory m R yCut s l t := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .refl t⟩
  | head hstep _ ih =>
    obtain ⟨l, hl⟩ := ih
    cases hstep with
    | merge a b rest jets hpair hbeam hcut => exact ⟨_, .merge a b rest jets hpair hbeam hcut hl⟩
    | beam a rest jets hbeam hpair =>
      exact ⟨l, .beam a rest jets (.beam a rest jets hbeam hpair) hl⟩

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

/-- The finite sequences of clustering steps are exactly the histories, each with the merge scales
of its merge steps. -/
theorem reflTransGen_clusterStep_iff_exists_clusterHistory {s t : ClusterState V} :
    ReflTransGen (ClusterStep m R yCut) s t ↔ ∃ l, ClusterHistory m R yCut s l t :=
  ⟨exists_clusterHistory_of_reflTransGen, fun ⟨_, h⟩ => h.reflTransGen⟩

end EpsilonEridani.QFT.Jets
