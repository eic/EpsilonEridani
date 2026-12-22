/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Partition
public import EpsilonEridani.QFT.Jets.Frame.Recombination

/-!
# Momentum defect of the `p` recombination scheme

The `p` scheme conserves spatial momentum relative to the chosen frame but replaces the energy
of a merged pseudojet by the magnitude of its spatial momentum. Consequently, a completed jet
with at least two constituents has a momentum determined by the sum of its constituents,
independently of the bracketing of the recombinations. A singleton jet retains its input energy,
including for massive particles.

For every terminal clustering history we identify the constituent multiset partition and
express the exact four-momentum defect as a multiple of the frame vector. For a symmetric form
nonpositive on spatial momenta and inputs with energy at least their spatial magnitude,
each constituent block has a nonnegative energy loss. In particular these hypotheses include
future-directed massless inputs in a Minkowski frame.

The `p` scheme follows S. Bethke, Z. Kunszt, D. E. Soper and W. J. Stirling,
*New jet cluster algorithms: next-to-leading order QCD and hadronization corrections*,
Nucl. Phys. B 370 (1992) 310, and the constituent trees are those of `RecombinationScheme.evalTree`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Relation
open FreeAddMagma (treeConstituents)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

namespace Frame

variable (F : Frame g)

/-- The momentum of a `p`-scheme jet with constituent multiset `B`. A singleton is unchanged,
whereas a merged jet carries the spatial sum and its magnitude as energy. The empty multiset
is assigned zero. -/
def pSchemeConstituentMomentum (B : Multiset V) : V :=
  if 1 < B.card then F.pScheme.merge B.sum 0 else B.sum

@[simp]
theorem pSchemeConstituentMomentum_zero : F.pSchemeConstituentMomentum 0 = 0 := by
  simp [pSchemeConstituentMomentum]

@[simp]
theorem pSchemeConstituentMomentum_singleton (a : V) :
    F.pSchemeConstituentMomentum {a} = a := by
  simp [pSchemeConstituentMomentum]

/-- The `p`-scheme constituent momentum of a merged jet is obtained by projecting the total
constituent momentum onto the massless energy convention. -/
theorem pSchemeConstituentMomentum_of_one_lt_card {B : Multiset V} (hB : 1 < B.card) :
    F.pSchemeConstituentMomentum B = F.pScheme.merge B.sum 0 := by
  simp [pSchemeConstituentMomentum, hB]

/-- A constituent block retains its full momentum exactly when, if it has been merged, the
energy of its sum already equals the spatial magnitude. -/
theorem pSchemeConstituentMomentum_eq_sum_iff (B : Multiset V) :
    F.pSchemeConstituentMomentum B = B.sum ↔
      (1 < B.card → F.spatialNorm B.sum = F.energy B.sum) := by
  by_cases hB : 1 < B.card
  · simpa [pSchemeConstituentMomentum, hB] using
      (F.pScheme_merge_eq_add_iff (a := B.sum) (b := 0))
  · simp [pSchemeConstituentMomentum, hB]

/-- A jet retains the spatial sum of its constituents. -/
@[simp]
theorem spatialPart_pSchemeConstituentMomentum (B : Multiset V) :
    F.spatialPart (F.pSchemeConstituentMomentum B) = F.spatialPart B.sum := by
  by_cases hB : 1 < B.card <;> simp [pSchemeConstituentMomentum, hB]

/-- A merged jet has energy equal to the spatial magnitude of its constituent sum. A jet with
at most one constituent retains the input energy. -/
theorem energy_pSchemeConstituentMomentum (B : Multiset V) :
    F.energy (F.pSchemeConstituentMomentum B) =
      if 1 < B.card then F.spatialNorm B.sum else F.energy B.sum := by
  by_cases hB : 1 < B.card <;> simp [pSchemeConstituentMomentum, hB]

/-- Every recombination tree preserves the spatial sum of its leaf momenta in the `p` scheme. -/
theorem spatialPart_evalTree_pScheme {α : Type*} (p : α → V) (T : FreeAddMagma α) :
    F.spatialPart (F.pScheme.evalTree p T) = F.spatialPart (T.treeConstituents.map p).sum := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA hB => simp [hA, hB]

/-- With the `p` scheme, the constituent multiset determines the momentum of a jet regardless
of the order of its recombinations. -/
@[simp]
theorem evalTree_pScheme {α : Type*} (p : α → V) (T : FreeAddMagma α) :
    F.pScheme.evalTree p T = F.pSchemeConstituentMomentum (T.treeConstituents.map p) := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B _ _ =>
    have hcard : 1 < ((A + B).treeConstituents.map p).card := by
      have ha := Multiset.card_pos.2 A.treeConstituents_ne_zero
      have hb := Multiset.card_pos.2 B.treeConstituents_ne_zero
      simp only [FreeAddMagma.treeConstituents_add, Multiset.card_map, Multiset.card_add]
      omega
    rw [F.pSchemeConstituentMomentum_of_one_lt_card hcard]
    apply F.eq_of_energy_eq_of_spatialPart_eq
    · simp only [RecombinationScheme.evalTree_add, F.energy_pScheme_merge, add_zero,
        ← F.spatialNorm_spatialPart (F.pScheme.evalTree p A + F.pScheme.evalTree p B),
        map_add, F.spatialPart_evalTree_pScheme, FreeAddMagma.treeConstituents_add,
        Multiset.map_add, Multiset.sum_add]
      rw [← map_add, F.spatialNorm_spatialPart]
    · simp [F.spatialPart_evalTree_pScheme]

/-- The energy lost by a constituent block is nonnegative whenever every constituent has
energy at least its spatial magnitude and the spatial form is negative semidefinite. -/
theorem energy_pSchemeConstituentMomentum_le (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {B : Multiset V}
    (hB : ∀ a ∈ B, F.spatialNorm a ≤ F.energy a) :
    F.energy (F.pSchemeConstituentMomentum B) ≤ F.energy B.sum := by
  rw [energy_pSchemeConstituentMomentum]
  split_ifs with h
  · calc
      F.spatialNorm B.sum ≤ (B.map F.spatialNorm).sum :=
        Multiset.le_sum_of_subadditive F.spatialNorm (by simp) (F.spatialNorm_add_le hg hs) B
      _ ≤ (B.map F.energy).sum := Multiset.sum_map_le_sum_map _ _ hB
      _ = F.energy B.sum := (map_multiset_sum F.energy B).symm
  · rfl

end Frame

variable {F : Frame g} {m : ClusteringMeasure V} {yCut : WithTop ℝ}
  {s : Multiset V} {t : ClusterState V}

/-- For every terminal `p`-scheme history there is a multiset partition into nonempty
constituent blocks. Each jet is the `p`-scheme momentum of its block. -/
theorem exists_constituents_of_reflTransGen_clusterStep_pScheme
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset V), (∀ B ∈ C, B ≠ 0) ∧ C.sum = s ∧
      C.map F.pSchemeConstituentMomentum = t.jets := by
  obtain ⟨J, hJ, hI⟩ := exists_jetTrees_of_reflTransGen_clusterStep id
    (by simpa using h) ht
  refine ⟨J.map treeConstituents, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨T, _, rfl⟩ := Multiset.mem_map.1 hB
    exact T.treeConstituents_ne_zero
  · simpa [Multiset.bind, Multiset.join] using hI
  · simpa [Multiset.map_map, Function.comp_def] using hJ

/-- Spatial momentum is conserved in any terminal `p`-scheme clustering history. -/
theorem spatialPart_jets_sum_eq_of_reflTransGen_clusterStep_pScheme
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    F.spatialPart t.jets.sum = F.spatialPart s.sum := by
  obtain ⟨C, _, hC, hJ⟩ := exists_constituents_of_reflTransGen_clusterStep_pScheme h ht
  rw [← hJ, ← hC, ← Multiset.join, Multiset.sum_join,
    map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  simp

/-- The momentum defect for a terminal `p`-scheme history is purely along the frame vector,
with coefficient given by the total input energy minus the total output energy divided by
`sqrt (g n n)`. This holds also for massive inputs and arbitrary clustering measures. -/
theorem momentum_defect_of_reflTransGen_clusterStep_pScheme
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    s.sum - t.jets.sum = ((F.energy s.sum - F.energy t.jets.sum) /
      Real.sqrt (g F.n F.n)) • F.n := by
  have hs := spatialPart_jets_sum_eq_of_reflTransGen_clusterStep_pScheme h ht
  rw [← F.energy_div_smul_add_spatialPart_eq (s.sum - t.jets.sum), map_sub, map_sub, hs,
    sub_self, add_zero]

/-- The energy defect equals the sum over the constituent blocks of the losses incurred by
replacing the energy of each merged block by its spatial momentum magnitude. Singleton blocks
contribute zero. -/
theorem exists_constituents_energy_defect_of_reflTransGen_clusterStep_pScheme
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset V), (∀ B ∈ C, B ≠ 0) ∧ C.sum = s ∧
      C.map F.pSchemeConstituentMomentum = t.jets ∧
      F.energy s.sum - F.energy t.jets.sum =
        (C.map fun B => if 1 < B.card then F.energy B.sum - F.spatialNorm B.sum else 0).sum := by
  obtain ⟨C, hne, hC, hJ⟩ := exists_constituents_of_reflTransGen_clusterStep_pScheme h ht
  refine ⟨C, hne, hC, hJ, ?_⟩
  rw [← hJ, ← hC, ← Multiset.join, Multiset.sum_join,
    map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_sub]
  congr 1
  apply Multiset.map_congr rfl
  intro B hB
  simp only [Function.comp_apply, F.energy_pSchemeConstituentMomentum]
  split_ifs <;> simp

/-- The total output energy is at most the initial energy in a terminal `p`-scheme clustering
of inputs whose energies are at least their spatial momentum magnitudes, in a frame with
negative semidefinite spatial form. -/
theorem energy_jets_sum_le_of_reflTransGen_clusterStep_pScheme (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (hphys : ∀ a ∈ s, F.spatialNorm a ≤ F.energy a)
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    F.energy t.jets.sum ≤ F.energy s.sum := by
  obtain ⟨C, _, hC, hJ⟩ := exists_constituents_of_reflTransGen_clusterStep_pScheme h ht
  rw [← hJ, ← hC, ← Multiset.join, Multiset.sum_join,
    map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  apply Multiset.sum_map_le_sum_map
  intro B hB
  apply F.energy_pSchemeConstituentMomentum_le hg hs
  intro a ha
  apply hphys a
  rw [← hC]
  exact Multiset.mem_of_le (Multiset.le_sum_of_mem hB) ha

end EpsilonEridani.QFT.Jets
