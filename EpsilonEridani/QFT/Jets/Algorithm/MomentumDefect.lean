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

In every clustering history the total spatial momentum of pseudojets and jets is conserved,
and the exact four-momentum defect is a multiple of the frame vector. For every terminal
history we identify the constituent multiset partition. For a symmetric form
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
def pSchemeJetMomentum (B : Multiset V) : V :=
  if 1 < B.card then F.pScheme.merge B.sum 0 else B.sum

theorem pSchemeJetMomentum_def (B : Multiset V) :
    F.pSchemeJetMomentum B = if 1 < B.card then F.pScheme.merge B.sum 0 else B.sum := (rfl)

@[simp]
theorem pSchemeJetMomentum_zero : F.pSchemeJetMomentum 0 = 0 := by
  simp [pSchemeJetMomentum]

@[simp]
theorem pSchemeJetMomentum_singleton (a : V) :
    F.pSchemeJetMomentum {a} = a := by
  simp [pSchemeJetMomentum]

/-- The `p`-scheme momentum of a merged jet is obtained by projecting the total
constituent momentum onto the massless energy convention. -/
theorem pSchemeJetMomentum_of_one_lt_card {B : Multiset V} (hB : 1 < B.card) :
    F.pSchemeJetMomentum B = F.pScheme.merge B.sum 0 := by
  simp [pSchemeJetMomentum, hB]

/-- A constituent block retains its full momentum exactly when, if it has been merged, the
energy of its sum already equals the spatial magnitude. -/
theorem pSchemeJetMomentum_eq_sum_iff (B : Multiset V) :
    F.pSchemeJetMomentum B = B.sum ↔
      (1 < B.card → F.spatialNorm B.sum = F.energy B.sum) := by
  by_cases hB : 1 < B.card
  · simpa [pSchemeJetMomentum, hB] using
      (F.pScheme_merge_eq_add_iff (a := B.sum) (b := 0))
  · simp [pSchemeJetMomentum, hB]

/-- A jet retains the spatial sum of its constituents. -/
@[simp]
theorem spatialPart_pSchemeJetMomentum (B : Multiset V) :
    F.spatialPart (F.pSchemeJetMomentum B) = F.spatialPart B.sum := by
  by_cases hB : 1 < B.card <;> simp [pSchemeJetMomentum, hB]

/-- A merged jet has energy equal to the spatial magnitude of its constituent sum. A jet with
at most one constituent retains the input energy. -/
theorem energy_pSchemeJetMomentum (B : Multiset V) :
    F.energy (F.pSchemeJetMomentum B) =
      if 1 < B.card then F.spatialNorm B.sum else F.energy B.sum := by
  by_cases hB : 1 < B.card <;> simp [pSchemeJetMomentum, hB]

/-- Every recombination tree preserves the spatial sum of its leaf momenta in the `p` scheme. -/
theorem spatialPart_evalTree_pScheme {α : Type*} (p : α → V) (T : FreeAddMagma α) :
    F.spatialPart (F.pScheme.evalTree p T) = F.spatialPart (T.treeConstituents.map p).sum := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA hB => simp [hA, hB]

/-- With the `p` scheme, the constituent multiset determines the momentum of a jet regardless
of the order of its recombinations. -/
theorem evalTree_pScheme {α : Type*} (p : α → V) (T : FreeAddMagma α) :
    F.pScheme.evalTree p T = F.pSchemeJetMomentum (T.treeConstituents.map p) := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B _ _ =>
    have hcard : 1 < ((A + B).treeConstituents.map p).card := by
      have ha := Multiset.card_pos.2 A.treeConstituents_ne_zero
      have hb := Multiset.card_pos.2 B.treeConstituents_ne_zero
      simp only [FreeAddMagma.treeConstituents_add, Multiset.card_map, Multiset.card_add]
      omega
    have hsp : F.spatialPart (F.pScheme.evalTree p A + F.pScheme.evalTree p B) =
        F.spatialPart ((A + B).treeConstituents.map p).sum := by
      simp [F.spatialPart_evalTree_pScheme]
    rw [F.pSchemeJetMomentum_of_one_lt_card hcard, RecombinationScheme.evalTree_add]
    apply F.eq_of_energy_eq_of_spatialPart_eq
    · simp only [F.energy_pScheme_merge, add_zero]
      rw [← F.spatialNorm_spatialPart (F.pScheme.evalTree p A + F.pScheme.evalTree p B),
        hsp, F.spatialNorm_spatialPart]
    · simpa only [F.spatialPart_pScheme_merge, add_zero] using hsp

/-- The energy lost by a constituent block is nonnegative whenever every constituent has
energy at least its spatial magnitude and the spatial form is negative semidefinite. -/
theorem energy_pSchemeJetMomentum_le (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {B : Multiset V}
    (hB : ∀ a ∈ B, F.spatialNorm a ≤ F.energy a) :
    F.energy (F.pSchemeJetMomentum B) ≤ F.energy B.sum := by
  rw [energy_pSchemeJetMomentum]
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

/-- In the `p` scheme a step conserves the total spatial momentum of the pseudojets and jets
together. -/
theorem ClusterStep.spatialPart_sum_add_sum_pScheme {s : ClusterState V}
    (h : ClusterStep m F.pScheme yCut s t) :
    F.spatialPart (t.pseudojets.sum + t.jets.sum) =
      F.spatialPart (s.pseudojets.sum + s.jets.sum) := by
  cases h <;> simp [add_assoc, add_left_comm]

/-- In the `p` scheme a history conserves the total spatial momentum of the pseudojets and jets
together. -/
theorem spatialPart_sum_add_sum_of_reflTransGen_clusterStep_pScheme {s : ClusterState V}
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) s t) :
    F.spatialPart (t.pseudojets.sum + t.jets.sum) =
      F.spatialPart (s.pseudojets.sum + s.jets.sum) := by
  simpa [reflTransGen_eq_self, eq_comm] using h.lift (p := Eq)
    (fun u => F.spatialPart (u.pseudojets.sum + u.jets.sum)) fun _ _ h =>
      h.spatialPart_sum_add_sum_pScheme.symm

/-- Spatial momentum is conserved in any terminal `p`-scheme clustering history. -/
theorem spatialPart_jets_sum_eq_of_reflTransGen_clusterStep_pScheme
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    F.spatialPart t.jets.sum = F.spatialPart s.sum := by
  simpa [ClusterState.isTerminal_def.1 ht] using
    spatialPart_sum_add_sum_of_reflTransGen_clusterStep_pScheme h

/-- The initial total momentum minus the final total momentum along a `p`-scheme clustering
history is purely along the frame vector, with coefficient given by the initial energy minus
the final energy divided by `sqrt (g n n)`.
This holds also for massive inputs and arbitrary clustering measures. -/
theorem sum_add_sum_sub_sum_add_sum_eq_smul_n_of_reflTransGen_clusterStep_pScheme
    {s : ClusterState V} (h : ReflTransGen (ClusterStep m F.pScheme yCut) s t) :
    (s.pseudojets.sum + s.jets.sum) - (t.pseudojets.sum + t.jets.sum) =
      ((F.energy (s.pseudojets.sum + s.jets.sum) - F.energy (t.pseudojets.sum + t.jets.sum)) /
        Real.sqrt (g F.n F.n)) • F.n := by
  have hs := spatialPart_sum_add_sum_of_reflTransGen_clusterStep_pScheme h
  rw [← F.energy_div_smul_add_spatialPart_eq
    ((s.pseudojets.sum + s.jets.sum) - (t.pseudojets.sum + t.jets.sum)),
    map_sub, map_sub, hs, sub_self, add_zero]

/-- The momentum defect for a terminal `p`-scheme history is purely along the frame vector,
with coefficient given by the total input energy minus the total output energy divided by
`sqrt (g n n)`. -/
theorem sum_sub_jets_sum_eq_smul_n_of_reflTransGen_clusterStep_pScheme
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    s.sum - t.jets.sum = ((F.energy s.sum - F.energy t.jets.sum) /
      Real.sqrt (g F.n F.n)) • F.n := by
  simpa [ClusterState.isTerminal_def.1 ht] using
    sum_add_sum_sub_sum_add_sum_eq_smul_n_of_reflTransGen_clusterStep_pScheme h

/-- For every terminal `p`-scheme history there is a multiset partition of the input labels
into nonempty constituent blocks. Each jet is the `p`-scheme momentum of its block. -/
theorem exists_constituents_of_reflTransGen_clusterStep_pScheme {α : Type*}
    {I : Multiset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init (I.map p)) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset α), (∀ B ∈ C, B ≠ 0) ∧ C.sum = I ∧
      C.map (fun B => F.pSchemeJetMomentum (B.map p)) = t.jets :=
  exists_constituents_of_reflTransGen_clusterStep_of_evalTree_eq p F.pSchemeJetMomentum
    (F.evalTree_pScheme p) h ht

/-- An additive map of total input or output momentum is the sum of its values on the
constituent block sums or the corresponding `p`-scheme jet momenta, respectively. -/
private theorem map_sums_of_constituents_pScheme {α W H : Type*} [AddCommMonoid W]
    [FunLike H V W] [AddMonoidHomClass H V W] (p : α → V) (φ : H)
    {I : Multiset α} {C : Multiset (Multiset α)} (hC : C.sum = I)
    (hJ : C.map (fun B => F.pSchemeJetMomentum (B.map p)) = t.jets) :
    φ (I.map p).sum = (C.map fun B => φ (B.map p).sum).sum ∧
      φ t.jets.sum = (C.map fun B => φ (F.pSchemeJetMomentum (B.map p))).sum := by
  constructor
  · have hmap : I.map p = (C.map (Multiset.map p)).join := by
      rw [← hC]
      exact Multiset.map_join p C
    rw [hmap, Multiset.sum_join, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def]
  · rw [← hJ, map_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def]

/-- The energy defect equals the sum over the constituent blocks of the losses incurred by
replacing the energy of each merged block by its spatial momentum magnitude. Singleton blocks
contribute zero. -/
theorem exists_constituents_energy_sum_sub_energy_jets_sum_eq_of_reflTransGen_clusterStep_pScheme
    {α : Type*} {I : Multiset α} (p : α → V)
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init (I.map p)) t) (ht : t.IsTerminal) :
    ∃ C : Multiset (Multiset α), (∀ B ∈ C, B ≠ 0) ∧ C.sum = I ∧
      C.map (fun B => F.pSchemeJetMomentum (B.map p)) = t.jets ∧
      F.energy (I.map p).sum - F.energy t.jets.sum =
        (C.map fun B => if 1 < B.card then
          F.energy (B.map p).sum - F.spatialNorm (B.map p).sum else 0).sum := by
  obtain ⟨C, hne, hC, hJ⟩ := exists_constituents_of_reflTransGen_clusterStep_pScheme p h ht
  refine ⟨C, hne, hC, hJ, ?_⟩
  obtain ⟨hin, hout⟩ := map_sums_of_constituents_pScheme p F.energy hC hJ
  rw [hin, hout, ← Multiset.sum_map_sub]
  congr 1
  apply Multiset.map_congr rfl
  intro B hB
  simp only [F.energy_pSchemeJetMomentum, Multiset.card_map]
  split_ifs <;> simp

/-- The total output energy is at most the initial energy in a terminal `p`-scheme clustering
of inputs whose energies are at least their spatial momentum magnitudes, in a frame with
negative semidefinite spatial form. -/
theorem energy_jets_sum_le_of_reflTransGen_clusterStep_pScheme (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (hphys : ∀ a ∈ s, F.spatialNorm a ≤ F.energy a)
    (h : ReflTransGen (ClusterStep m F.pScheme yCut) (.init s) t) (ht : t.IsTerminal) :
    F.energy t.jets.sum ≤ F.energy s.sum := by
  obtain ⟨C, _, hC, hJ⟩ := exists_constituents_of_reflTransGen_clusterStep_pScheme id
    (I := s) ((Multiset.map_id s).symm ▸ h) ht
  obtain ⟨hin, hout⟩ := map_sums_of_constituents_pScheme id F.energy hC hJ
  simp only [Multiset.map_id] at hin hout
  rw [hin, hout]
  apply Multiset.sum_map_le_sum_map
  intro B hB
  apply F.energy_pSchemeJetMomentum_le hg hs
  intro a ha
  apply hphys a
  rw [← hC]
  exact Multiset.mem_of_le (Multiset.le_sum_of_mem hB) ha

end EpsilonEridani.QFT.Jets
