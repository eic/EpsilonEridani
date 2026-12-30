/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Partition

/-!
# Clustering pseudojets that carry additional labels

A pseudojet often carries more than its momentum: a flavour, a charge, a list of constituents. If
the distances do not see the additional label, clustering the labelled pseudojets is clustering
their momenta, with the labels carried along. This file makes that precise for a map `f : W → V`
sending a labelled pseudojet to its momentum.

* `ClusteringMeasure.comap m f` is the clustering measure on `W` whose distances are those of the
  images under `f`.
* `RecombinationScheme.prod R₁ R₂` recombines pairs componentwise, for a label recombined by `R₁`
  and a momentum recombined by `R₂`.
* `ClusterStep.map` and `reflTransGen_clusterStep_map`: if `f` intertwines the recombination
  schemes, it carries the steps and histories of the labelled clustering to those of the
  unlabelled one.
* `map_jets_comap_of_isPairTieFree`: when no pair distance below the cut is tied, the momenta of
  the labelled jets are the jets of the momenta.

## References

* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

variable {W V : Type*}

/-- The clustering measure on `W` whose distances are those of the images in `V` under `f`. -/
def ClusteringMeasure.comap (m : ClusteringMeasure V) (f : W → V) : ClusteringMeasure W where
  pairDist a b := m.pairDist (f a) (f b)
  beamDist a := m.beamDist (f a)
  pairDist_comm _ _ := m.pairDist_comm _ _
  pairDist_nonneg _ _ := m.pairDist_nonneg _ _

@[simp]
theorem ClusteringMeasure.comap_pairDist (m : ClusteringMeasure V) (f : W → V) (a b : W) :
    (m.comap f).pairDist a b = m.pairDist (f a) (f b) :=
  (rfl)

@[simp]
theorem ClusteringMeasure.comap_beamDist (m : ClusteringMeasure V) (f : W → V) (a : W) :
    (m.comap f).beamDist a = m.beamDist (f a) :=
  (rfl)

/-- The recombination scheme on pairs that recombines the first components by `R₁` and the second
components by `R₂`. -/
def RecombinationScheme.prod (R₁ : RecombinationScheme W) (R₂ : RecombinationScheme V) :
    RecombinationScheme (W × V) where
  merge a b := (R₁.merge a.1 b.1, R₂.merge a.2 b.2)
  merge_comm _ _ := Prod.ext (R₁.merge_comm _ _) (R₂.merge_comm _ _)

@[simp]
theorem RecombinationScheme.prod_merge (R₁ : RecombinationScheme W) (R₂ : RecombinationScheme V)
    (a b : W × V) : (R₁.prod R₂).merge a b = (R₁.merge a.1 b.1, R₂.merge a.2 b.2) :=
  (rfl)

/-- The componentwise `E` scheme is the `E` scheme of the product. -/
@[simp]
theorem eScheme_prod_eScheme [AddCommMonoid W] [AddCommMonoid V] :
    (eScheme W).prod (eScheme V) = eScheme (W × V) := by
  ext a b <;> simp

/-- Evaluating a recombination tree in a product scheme evaluates it in each component. -/
@[simp]
theorem RecombinationScheme.evalTree_prod {α : Type*} (R₁ : RecombinationScheme W)
    (R₂ : RecombinationScheme V) (p : α → W × V) (T : FreeAddMagma α) :
    (R₁.prod R₂).evalTree p T =
      (R₁.evalTree (fun i => (p i).1) T, R₂.evalTree (fun i => (p i).2) T) := by
  induction T using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 A B hA hB => simp [hA, hB]

/-- The image of a clustering state under a map of pseudojets. -/
def ClusterState.map (f : W → V) (s : ClusterState W) : ClusterState V :=
  ⟨s.pseudojets.map f, s.jets.map f⟩

@[simp]
theorem ClusterState.map_mk (f : W → V) (P J : Multiset W) :
    ClusterState.map f ⟨P, J⟩ = ⟨P.map f, J.map f⟩ :=
  (rfl)

@[simp]
theorem ClusterState.map_pseudojets (f : W → V) (s : ClusterState W) :
    (s.map f).pseudojets = s.pseudojets.map f :=
  (rfl)

@[simp]
theorem ClusterState.map_jets (f : W → V) (s : ClusterState W) :
    (s.map f).jets = s.jets.map f :=
  (rfl)

@[simp]
theorem ClusterState.map_init (f : W → V) (s : Multiset W) :
    (ClusterState.init s).map f = .init (s.map f) :=
  ClusterState.ext (by simp) (by simp)

/-- A property of the images of every pair at two distinct positions of `P` holds of every pair at
two distinct positions of `P.map f`. -/
private theorem forall_cons_cons_eq_map {f : W → V} {P : Multiset W} {Q : V → V → Prop}
    (h : ∀ (c d : W) (r : Multiset W), c ::ₘ d ::ₘ r = P → Q (f c) (f d)) :
    ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = P.map f → Q c d := by
  classical
  intro c d r hr
  obtain ⟨c, hc, rfl, hr₁⟩ := (Multiset.map_eq_cons _ _ _ _).2 hr.symm
  obtain ⟨d, hd, rfl, -⟩ := (Multiset.map_eq_cons _ _ _ _).2 hr₁
  exact h c d _ (by rw [Multiset.cons_erase hd, Multiset.cons_erase hc])

variable {m : ClusteringMeasure V} {R' : RecombinationScheme W} {R : RecombinationScheme V}
  {yCut : WithTop ℝ} {f : W → V} {s t : ClusterState W}

/-- A map intertwining the recombination schemes carries a clustering step for the pulled back
measure to a clustering step. -/
theorem ClusterStep.map (hf : ∀ a b, f (R'.merge a b) = R.merge (f a) (f b))
    (h : ClusterStep (m.comap f) R' yCut s t) : ClusterStep m R yCut (s.map f) (t.map f) := by
  cases h with
  | merge a b rest jets hpair hbeam hcut =>
    simp only [ClusterState.map_mk, Multiset.map_cons, hf]
    refine .merge _ _ _ _ ?_ ?_ hcut
    · simpa only [Multiset.map_cons] using
        forall_cons_cons_eq_map (Q := fun c d => m.pairDist (f a) (f b) ≤ m.pairDist c d) hpair
    · simpa using hbeam
  | beam a rest jets hbeam hpair =>
    simp only [ClusterState.map_mk, Multiset.map_cons]
    refine .beam _ _ _ ?_ ?_
    · simpa using hbeam
    · simpa only [Multiset.map_cons] using forall_cons_cons_eq_map
        (Q := fun c d => m.beamDist (f a) ≤ m.pairDist c d ∨ yCut ≤ (m.pairDist c d : WithTop ℝ))
        hpair

/-- A map intertwining the recombination schemes carries a clustering history for the pulled back
measure to a clustering history. -/
theorem reflTransGen_clusterStep_map (hf : ∀ a b, f (R'.merge a b) = R.merge (f a) (f b))
    (h : ReflTransGen (ClusterStep (m.comap f) R' yCut) s t) :
    ReflTransGen (ClusterStep m R yCut) (s.map f) (t.map f) :=
  ReflTransGen.lift (ClusterState.map f) (fun _ _ => ClusterStep.map hf) _ _ h

/-- The images of the jets of the pulled back clustering are the completed jets of a history of
the images. -/
theorem reflTransGen_clusterStep_init_map_jets_comap
    (hf : ∀ a b, f (R'.merge a b) = R.merge (f a) (f b)) (s : Multiset W) :
    ReflTransGen (ClusterStep m R yCut) (.init (s.map f))
      ⟨0, (jets (m.comap f) R' yCut s).map f⟩ := by
  have h := reflTransGen_clusterStep_map hf
    (reflTransGen_clusterStep_init_jets (m.comap f) R' yCut s)
  rwa [ClusterState.map_init, ClusterState.map_mk, Multiset.map_zero] at h

/-- When no pair distance below the cut is tied along the clustering of the images, the images of
the jets of the pulled back clustering are the jets of the images. -/
theorem map_jets_comap_of_isPairTieFree (hf : ∀ a b, f (R'.merge a b) = R.merge (f a) (f b))
    {s : Multiset W}
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init (s.map f)) u →
      IsPairTieFree m yCut u.pseudojets) :
    (jets (m.comap f) R' yCut s).map f = jets m R yCut (s.map f) :=
  (jets_eq_of_isPairTieFree hsep (reflTransGen_clusterStep_init_map_jets_comap hf s)
    (ClusterState.isTerminal_def.2 rfl)).symm

end EpsilonEridani.QFT.Jets
