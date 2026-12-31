/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering
public import EpsilonEridani.Mathematics.Algebra.Free
public import EpsilonEridani.Mathematics.Order.Partition.Finpartition

/-!
# Constituents of sequential-recombination jets

Every completed jet is the result of a binary tree of recombinations. The leaves of all the
output trees together are exactly the input multiset, including repeated momenta. Labelling
particles before clustering makes it possible to distinguish occurrences of equal momenta.
In the `E` scheme each output momentum is the sum of its constituents, and for a finite set of
labels the constituents form a `Finpartition` of that set. At an intermediate state the pseudojets
are the sums over the blocks of a `Finpartition` of a subset of the labels, and the completed jets
those over the blocks of a `Finpartition` of its complement
(`exists_finpartition_pseudojets_jets_of_reflTransGen_clusterStep_eScheme`).

The trees use Mathlib's `FreeAddMagma` to retain the order of recombinations even for schemes
whose merge operation is not associative. The construction follows the merge and beam steps
of `ClusterStep`, keeping the constituent labels attached to each pseudojet.
-/

public section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani Relation
open FreeAddMagma (treeConstituents)

variable {α W V : Type*}

namespace RecombinationScheme

/-- Evaluate a binary recombination tree whose leaves are particles labelled in `α`, with
momentum `p i` at each leaf labelled `i`. -/
def evalTree (R : RecombinationScheme V) (p : α → V) (T : FreeAddMagma α) : V :=
  letI : Add V := ⟨R.merge⟩
  FreeAddMagma.lift p T

@[simp]
theorem evalTree_of (R : RecombinationScheme V) (p : α → V) (i : α) :
    R.evalTree p (.of i) = p i := (rfl)

@[simp]
theorem evalTree_add (R : RecombinationScheme V) (p : α → V) (A B : FreeAddMagma α) :
    R.evalTree p (A + B) = R.merge (R.evalTree p A) (R.evalTree p B) := (rfl)

end RecombinationScheme

/-- In the `E` scheme recombination of a tree gives the sum of its leaf momenta. -/
@[simp]
theorem RecombinationScheme.evalTree_eScheme [AddCommMonoid V] (p : α → V)
    (T : FreeAddMagma α) : (eScheme V).evalTree p T = (T.treeConstituents.map p).sum := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA hB => simp [hA, hB]

/-- Evaluating a recombination tree in a product scheme evaluates it in each component. -/
@[simp]
theorem RecombinationScheme.evalTree_prod (R₁ : RecombinationScheme W)
    (R₂ : RecombinationScheme V) (p : α → W × V) (T : FreeAddMagma α) :
    (R₁.prod R₂).evalTree p T =
      (R₁.evalTree (fun i => (p i).1) T, R₂.evalTree (fun i => (p i).2) T) := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA hB => simp [hA, hB]

variable {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}
  {s t : ClusterState V}

/-- A clustering step can be lifted to trees representing pseudojets and completed jets,
conserving the multiset of their leaf labels. -/
private theorem ClusterStep.exists_evalTree (h : ClusterStep m R yCut s t) (p : α → V)
    (P J : Multiset (FreeAddMagma α))
    (hP : P.map (R.evalTree p) = s.pseudojets) (hJ : J.map (R.evalTree p) = s.jets) :
    ∃ P' J' : Multiset (FreeAddMagma α),
      P'.map (R.evalTree p) = t.pseudojets ∧ J'.map (R.evalTree p) = t.jets ∧
      P'.bind treeConstituents + J'.bind treeConstituents =
        P.bind treeConstituents + J.bind treeConstituents := by
  classical
  cases h with
  | merge a b rest jets hpair hbeam hcut =>
    obtain ⟨A, B, T, rfl, hAa, hBb, hrest⟩ :=
      Multiset.exists_cons_cons_eq_of_cons_cons_eq_map hP.symm
    refine ⟨(A + B) ::ₘ T, J, ?_, hJ, ?_⟩
    · simp [hAa, hBb, hrest]
    · simp [add_assoc]
  | beam a rest jets hbeam hpair =>
    obtain ⟨A, hA, hAa, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).2 hP
    refine ⟨P.erase A, A ::ₘ J, hrest, ?_, ?_⟩
    · simp [hAa, hJ]
    · conv_rhs => rw [← Multiset.cons_erase hA]
      simp [add_assoc, add_left_comm, add_comm]

/-- Every reachable clustering state has a family of recombination trees for its pseudojets
and completed jets, with exactly the original particle labels as leaves. -/
theorem exists_recombinationTrees_of_reflTransGen_clusterStep {I : Multiset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m R yCut) (.init (I.map p)) t) :
    ∃ P J : Multiset (FreeAddMagma α),
      P.map (R.evalTree p) = t.pseudojets ∧ J.map (R.evalTree p) = t.jets ∧
      P.bind treeConstituents + J.bind treeConstituents = I := by
  induction h with
  | refl =>
    refine ⟨I.map FreeAddMagma.of, 0, ?_, by simp, ?_⟩
    · simp [Multiset.map_map]
    · simpa [Multiset.bind_map] using (Multiset.bind_singleton I id).trans (Multiset.map_id I)
  | tail h ht ih =>
    obtain ⟨P, J, hP, hJ, hI⟩ := ih
    obtain ⟨P', J', hP', hJ', heq⟩ := ht.exists_evalTree p P J hP hJ
    exact ⟨P', J', hP', hJ', heq.trans hI⟩

open Classical in
/-- Recombination trees whose leaves together are the elements of a finite set, each once, give a
partition of this set, and their `E`-scheme values are the sums over its blocks. -/
private theorem exists_finpartition_map_sum_eq_map_evalTree_eScheme [AddCommMonoid V] {I : Finset α}
    (p : α → V) {T : Multiset (FreeAddMagma α)} (hT : T.bind treeConstituents = I.val) :
    ∃ P : Finpartition I,
      P.parts.val.map (fun B => ∑ i ∈ B, p i) = T.map ((eScheme V).evalTree p) := by
  obtain ⟨P, hP, hN⟩ :=
    Multiset.exists_finpartition_of_bind hT (fun A _ => A.treeConstituents_ne_zero)
  refine ⟨P, ?_⟩
  rw [hP, Multiset.map_map]
  refine Multiset.map_congr rfl fun A hA => ?_
  simp only [Function.comp_apply, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.2 (hN A hA), RecombinationScheme.evalTree_eScheme]

open Classical in
/-- In the `E` scheme the pseudojets and the completed jets of every reachable state are the sums
over the blocks of two partitions, one of a subset of the input labels and one of its complement. -/
theorem exists_finpartition_pseudojets_jets_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V]
    {I : Finset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (I.val.map p)) t) :
    ∃ I' ⊆ I, ∃ (P : Finpartition I') (Q : Finpartition (I \ I')),
      P.parts.val.map (fun B => ∑ i ∈ B, p i) = t.pseudojets ∧
      Q.parts.val.map (fun B => ∑ i ∈ B, p i) = t.jets := by
  obtain ⟨T, J, hT, hJ, hI⟩ := exists_recombinationTrees_of_reflTransGen_clusterStep p h
  have hle : T.bind treeConstituents ≤ I.val := hI ▸ Multiset.le_add_right _ _
  let I' : Finset α := ⟨T.bind treeConstituents, Multiset.nodup_of_le hle I.nodup⟩
  have hJ' : J.bind treeConstituents = (I \ I').val := by
    rw [Finset.sdiff_val, ← hI, add_tsub_cancel_left]
  obtain ⟨P, hP⟩ := exists_finpartition_map_sum_eq_map_evalTree_eScheme p (I := I') rfl
  obtain ⟨Q, hQ⟩ := exists_finpartition_map_sum_eq_map_evalTree_eScheme p hJ'
  exact ⟨I', Finset.val_le_iff.1 hle, P, Q, hP.trans hT, hQ.trans hJ⟩

/-- The partition property for an arbitrary recombination scheme: the completed output jets
are evaluations of recombination trees whose leaves, counted with multiplicity, are exactly
the particles of the input. -/
theorem exists_jetTrees_of_reflTransGen_clusterStep {I : Multiset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m R yCut) (.init (I.map p)) t) (ht : t.IsTerminal) :
    ∃ J : Multiset (FreeAddMagma α),
      J.map (R.evalTree p) = t.jets ∧ J.bind treeConstituents = I := by
  obtain ⟨P, J, hP, hJ, hI⟩ := exists_recombinationTrees_of_reflTransGen_clusterStep p h
  have hzero : P = 0 := Multiset.map_eq_zero.1 (hP.trans (ClusterState.isTerminal_def.1 ht))
  exact ⟨J, hJ, by simpa [hzero] using hI⟩

/-- If the momentum of each recombination tree is determined by the multiset of its leaf
momenta, a terminal history partitions the input labels into nonempty blocks whose jet
momenta are given by that same multiset function. -/
theorem exists_constituents_of_reflTransGen_clusterStep_of_evalTree_eq
    {I : Multiset α} (p : α → V) (f : Multiset V → V)
    (hf : ∀ T, R.evalTree p T = f (T.treeConstituents.map p))
    (h : ReflTransGen (ClusterStep m R yCut) (.init (I.map p)) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset α), (∀ B ∈ C, B ≠ 0) ∧ C.sum = I ∧
      C.map (fun B => f (B.map p)) = t.jets := by
  obtain ⟨J, hJ, hI⟩ := exists_jetTrees_of_reflTransGen_clusterStep p h ht
  refine ⟨J.map treeConstituents, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨T, _, rfl⟩ := Multiset.mem_map.1 hB
    exact T.treeConstituents_ne_zero
  · -- Multiset bind sums the multiset of constituent blocks.
    rw [Multiset.bind, Multiset.join] at hI
    exact hI
  · rw [Multiset.map_map, ← hJ]
    exact Multiset.map_congr rfl fun T _ => (hf T).symm

/-- In the `E` scheme the output jets are sums over nonempty submultisets whose multiset sum
is the input, allowing repeated momenta in the input and repeated momenta in the output. -/
theorem exists_constituents_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V]
    {I : Multiset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (I.map p)) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset α), (∀ B ∈ C, B ≠ 0) ∧ C.sum = I ∧
      C.map (fun B => (B.map p).sum) = t.jets :=
  exists_constituents_of_reflTransGen_clusterStep_of_evalTree_eq p Multiset.sum
    (RecombinationScheme.evalTree_eScheme p) h ht

open Classical in
/-- For distinct input labels every terminal clustering history produces a `Finpartition` with
one block for each completed jet. The map `Finpartition.part` assigns each input label to its
jet's block, even when two output momenta happen to coincide. Its fibres are the blocks by
`Finpartition.part_eq_iff_mem`. -/
theorem exists_finpartition_of_reflTransGen_clusterStep {I : Finset α}
    (p : α → V) (h : ReflTransGen (ClusterStep m R yCut) (.init (I.val.map p)) t)
    (ht : t.IsTerminal) :
    ∃ (J : Multiset (FreeAddMagma α)) (P : Finpartition I),
      J.map (R.evalTree p) = t.jets ∧
      P.parts.val = J.map (fun T => T.treeConstituents.toFinset) ∧
      ∀ T ∈ J, T.treeConstituents.Nodup := by
  classical
  obtain ⟨J, hJ, hI⟩ := exists_jetTrees_of_reflTransGen_clusterStep p h ht
  obtain ⟨P, hP, hN⟩ :=
    Multiset.exists_finpartition_of_bind hI (fun T _ => T.treeConstituents_ne_zero)
  exact ⟨J, P, hJ, hP, hN⟩

open Classical in
/-- In the `E` scheme the jet momenta are the sums over the blocks of the input partition. -/
theorem exists_finpartition_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V]
    {I : Finset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (I.val.map p)) t)
    (ht : t.IsTerminal) :
    ∃ P : Finpartition I, P.parts.val.map (fun B => ∑ i ∈ B, p i) = t.jets := by
  obtain ⟨I', -, P, Q, hP, hQ⟩ :=
    exists_finpartition_pseudojets_jets_of_reflTransGen_clusterStep_eScheme p h
  -- a terminal state has no pseudojets, so all labels belong to completed jets
  have hP0 : P.parts = ∅ :=
    Finset.val_eq_zero.1 (Multiset.map_eq_zero.1 (hP.trans (ClusterState.isTerminal_def.1 ht)))
  have hI' : I \ I' = I := by
    rw [P.parts_eq_empty_iff.1 hP0, Finset.bot_eq_empty, Finset.sdiff_empty]
  exact hI' ▸ ⟨Q, hQ⟩

end EpsilonEridani.QFT.Jets
