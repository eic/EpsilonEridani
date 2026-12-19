/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering
public import Mathlib.Algebra.Free
public import Mathlib.Order.Partition.Finpartition

/-!
# Constituents of sequential-recombination jets

Every completed jet is the result of a binary tree of recombinations. The leaves of all the
output trees together are exactly the input multiset, including repeated momenta. Labelling
particles before clustering makes it possible to distinguish occurrences of equal momenta.
In the `E` scheme each output momentum is the sum of its constituents, and for a finite set of
labels the constituents form a `Finpartition` of that set.

The trees use Mathlib's `FreeAddMagma` to retain the order of recombinations even for schemes
whose merge operation is not associative. The construction follows the merge and beam steps
of `ClusterStep`, keeping the constituent labels attached to each pseudojet.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

variable {α V : Type*}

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

/-- The constituent labels of a recombination tree, counted with their multiplicities. -/
def treeConstituents (T : FreeAddMagma α) : Multiset α :=
  (eScheme (Multiset α)).evalTree (fun i => {i}) T

@[simp]
theorem treeConstituents_of (i : α) : treeConstituents (.of i) = {i} := (rfl)

@[simp]
theorem treeConstituents_add (A B : FreeAddMagma α) :
    treeConstituents (A + B) = treeConstituents A + treeConstituents B := by
  simp [treeConstituents]

/-- A recombination tree has at least one constituent. -/
@[simp]
theorem treeConstituents_ne_zero (T : FreeAddMagma α) : treeConstituents T ≠ 0 := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA hB => simp [hA, hB]

/-- In the `E` scheme recombination of a tree gives the sum of its leaf momenta. -/
theorem RecombinationScheme.evalTree_eScheme [AddCommMonoid V] (p : α → V)
    (T : FreeAddMagma α) : (eScheme V).evalTree p T = ((treeConstituents T).map p).sum := by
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
    obtain ⟨A, hA, hAa, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).2 hP
    obtain ⟨B, hB, hBb, hrest'⟩ := (Multiset.map_eq_cons _ _ _ _).2 hrest
    have hsplit : A ::ₘ B ::ₘ ((P.erase A).erase B) = P := by
      rw [Multiset.cons_erase hB, Multiset.cons_erase hA]
    refine ⟨(A + B) ::ₘ ((P.erase A).erase B), J, ?_, hJ, ?_⟩
    · simp [hAa, hBb, hrest']
    · conv_rhs => rw [← hsplit]
      simp [add_assoc]
  | beam a rest jets hbeam hpair =>
    obtain ⟨A, hA, hAa, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).2 hP
    refine ⟨P.erase A, A ::ₘ J, hrest, ?_, ?_⟩
    · simp [hAa, hJ]
    · conv_rhs => rw [← Multiset.cons_erase hA]
      simp [add_left_comm, add_comm]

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

/-- In the `E` scheme the output jets are sums over nonempty submultisets whose multiset sum
is the input, allowing repeated momenta in the input and repeated momenta in the output. -/
theorem exists_constituents_of_reflTransGen_clusterStep_eScheme [AddCommMonoid V]
    {I : Multiset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (I.map p)) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset α), (∀ B ∈ C, B ≠ 0) ∧ C.sum = I ∧
      C.map (fun B => (B.map p).sum) = t.jets := by
  obtain ⟨J, hJ, hI⟩ := exists_jetTrees_of_reflTransGen_clusterStep p h ht
  refine ⟨J.map treeConstituents, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨T, _, rfl⟩ := Multiset.mem_map.1 hB
    exact treeConstituents_ne_zero T
  · simpa [Multiset.bind, Multiset.join] using hI
  · simpa [Multiset.map_map, Function.comp_def, RecombinationScheme.evalTree_eScheme] using hJ

/-- A family of recombination trees whose leaves are exactly the distinct particles of a
finite set induces a partition into the leaf sets of the trees. The equality of multisets
ensures that there is exactly one block per tree. -/
theorem exists_finpartition_of_bind_treeConstituents [DecidableEq α] {I : Finset α}
    {J : Multiset (FreeAddMagma α)} (hI : J.bind treeConstituents = I.val) :
    ∃ P : Finpartition I, P.parts.val = J.map (fun T => (treeConstituents T).toFinset) ∧
      ∀ T ∈ J, (treeConstituents T).Nodup := by
  have hnodup : (J.bind treeConstituents).Nodup := hI ▸ I.nodup
  obtain ⟨hleaves, L, hL, hpair⟩ := Multiset.nodup_bind.1 hnodup
  let block (T : FreeAddMagma α) : Finset α := (treeConstituents T).toFinset
  have hblocks : (L.map block).Pairwise Disjoint := by
    apply hpair.map
    intro A B h
    apply Finset.disjoint_left.2
    intro i hiA hiB
    exact Multiset.disjoint_left.1 h (Multiset.mem_toFinset.1 hiA) (Multiset.mem_toFinset.1 hiB)
  have hne : ∀ T, block T ≠ ∅ := fun T h =>
    treeConstituents_ne_zero T (Multiset.toFinset_eq_empty.1 h)
  have hN : (J.map block).Nodup := by
    rw [hL, Multiset.map_coe, Multiset.coe_nodup]
    apply List.Pairwise.imp_of_mem (R := Disjoint) _ hblocks
    intro A B hA _ hAB heq
    obtain ⟨T, _, rfl⟩ := List.mem_map.1 hA
    exact hne T (disjoint_self.1 (heq ▸ hAB))
  let parts := (J.map block).toFinset
  have hval : parts.val = J.map block := Multiset.dedup_eq_self.2 hN
  have hp : (parts : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    have hmem {B : Finset α} (hb : B ∈ parts) : B ∈ L.map block := by
      simpa [parts, hL] using hb
    exact hblocks.forall (hmem hA) (hmem hB) hAB
  have hsup : parts.sup id = I := by
    ext i
    rw [Finset.mem_sup]
    have hi : i ∈ I ↔ ∃ T ∈ J, i ∈ treeConstituents T := by
      rw [← Finset.mem_val, ← hI, Multiset.mem_bind]
    rw [hi]
    simp [parts, block]
  have hbot : ∅ ∉ parts := by
    intro h
    obtain ⟨T, _, hT⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
    exact hne T hT
  let P : Finpartition I := ⟨parts, hp.supIndep, hsup, hbot⟩
  exact ⟨P, hval, hleaves⟩

/-- For distinct input labels every clustering produces a `Finpartition` with one block for
each completed jet. The map `Finpartition.part` assigns each input label to its jet's block,
even when two output momenta happen to coincide. Its fibres are the blocks by
`Finpartition.part_eq_iff_mem`. -/
theorem exists_finpartition_of_reflTransGen_clusterStep [DecidableEq α] {I : Finset α}
    (p : α → V) (h : ReflTransGen (ClusterStep m R yCut) (.init (I.val.map p)) t)
    (ht : t.IsTerminal) :
    ∃ (J : Multiset (FreeAddMagma α)) (P : Finpartition I),
      J.map (R.evalTree p) = t.jets ∧
      P.parts.val = J.map (fun T => (treeConstituents T).toFinset) ∧
      ∀ T ∈ J, (treeConstituents T).Nodup := by
  obtain ⟨J, hJ, hI⟩ := exists_jetTrees_of_reflTransGen_clusterStep p h ht
  obtain ⟨P, hP, hN⟩ := exists_finpartition_of_bind_treeConstituents hI
  exact ⟨J, P, hJ, hP, hN⟩

/-- In the `E` scheme the jet momenta are the sums over the blocks of the input partition. -/
theorem exists_finpartition_of_reflTransGen_clusterStep_eScheme [DecidableEq α] [AddCommMonoid V]
    {I : Finset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (I.val.map p)) t)
    (ht : t.IsTerminal) :
    ∃ P : Finpartition I, P.parts.val.map (fun B => ∑ i ∈ B, p i) = t.jets := by
  obtain ⟨J, P, hJ, hP, hN⟩ := exists_finpartition_of_reflTransGen_clusterStep p h ht
  refine ⟨P, ?_⟩
  rw [hP, Multiset.map_map, ← hJ]
  apply Multiset.map_congr rfl
  intro T hT
  simp only [Function.comp_apply, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.2 (hN T hT),
    RecombinationScheme.evalTree_eScheme]

end EpsilonEridani.QFT.Jets
