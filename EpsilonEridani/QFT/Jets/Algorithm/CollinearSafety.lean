/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering

/-!
# Collinear safety of sequential-recombination jets

A collinear splitting replaces a momentum `p` by the pair `z • p`, `(1 - z) • p`. A
sequential-recombination algorithm undoes it if the fragment distance is minimal and below every
beam distance and the cut, every tied pair gives the same recombined pseudojets, and the scheme
recombines the fragments to `p`. The jets then agree with those of the unsplit event. For the
generalised-`k_T` measure an exact split with `0 < z < 1` of a momentum of nonzero spatial norm has
minimal distance zero. The first recombined event is then determined if every zero-distance pair
gives the same recombination and every beam distance and the cut are positive.

## Main statements

* `reflTransGen_clusterStep_cons_cons_iff_of_pairDist_le_of_merge_cons_eq` and
  `jets_cons_cons_of_pairDist_le_of_merge_cons_eq` identify the terminal states and jets with those
  obtained after the first recombination.
* `RecombinationScheme.IsCollinearExactOn.jets_smul_cons_one_sub_smul_cons`: collinear safety of
  the jets, for a scheme collinear exact on a set containing the split momentum (the `E` scheme
  on every momentum, the `p` and `E₀` schemes on massless momenta of nonnegative (for `E₀`,
  positive) energy (`Frame.isCollinearExactOn_pScheme`, `Frame.isCollinearExactOn_e0Scheme`)).
  The jet momenta and every function of them are therefore unchanged, in particular the jet
  multiplicity
  (`RecombinationScheme.IsCollinearExactOn.jetMultiplicity_smul_cons_one_sub_smul_cons`).
* `Frame.jets_genKtMeasure_smul_cons_one_sub_smul_cons` and
  `Frame.jetMultiplicity_genKtMeasure_smul_cons_one_sub_smul_cons`: for the generalised-`k_T`
  measure, a scheme collinear exact on a set containing the split momentum and an exact splitting
  with `0 < z < 1` of a momentum of nonzero spatial norm, it suffices that every zero-distance
  pair recombines to the original event and the beam distances and cut are positive.

## References

* S. Catani, Yu. L. Dokshitzer, M. H. Seymour and B. R. Webber, *Longitudinally-invariant
  `k_⊥`-clustering algorithms for hadron-hadron collisions*, Nucl. Phys. B 406 (1993) 187.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.1 and §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

section FirstMerge

variable {V : Type*} {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}
  {a b : V} {rest J : Multiset V} {t : ClusterState V}

/-- If a minimizing pair is below every beam distance and the cut, and every tied pair gives the
same recombined pseudojets, the initial and recombined states reach the same terminal states. -/
theorem reflTransGen_clusterStep_cons_cons_iff_of_pairDist_le_of_merge_cons_eq
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist a b ≤ m.pairDist c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist c d = m.pairDist a b → R.merge c d ::ₘ r = R.merge a b ::ₘ rest)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) (ht : t.IsTerminal) :
    ReflTransGen (ClusterStep m R yCut) ⟨a ::ₘ b ::ₘ rest, J⟩ t ↔
      ReflTransGen (ClusterStep m R yCut) ⟨R.merge a b ::ₘ rest, J⟩ t := by
  have hstep (u : ClusterState V) :=
    clusterStep_cons_cons_iff_of_pairDist_le_of_merge_cons_eq (jets := J) (t := u)
      hmin hmerge hbeam hcut
  refine ⟨fun h => ?_, fun h => .head ((hstep _).2 rfl) h⟩
  rcases h.cases_head with rfl | ⟨u, hu, hut⟩
  · simp at ht
  · rwa [(hstep u).1 hu] at hut

/-- If a minimizing pair is below every beam distance and the cut, and every tied pair gives the
same recombined pseudojets, the initial and recombined events give the same jets. -/
theorem jets_cons_cons_of_pairDist_le_of_merge_cons_eq
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist a b ≤ m.pairDist c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest →
      m.pairDist c d = m.pairDist a b → R.merge c d ::ₘ r = R.merge a b ::ₘ rest)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
    jets m R yCut (a ::ₘ b ::ₘ rest) = jets m R yCut (R.merge a b ::ₘ rest) :=
  jets_congr fun _ ht => by
    simpa only [ClusterState.init_def] using
      reflTransGen_clusterStep_cons_cons_iff_of_pairDist_le_of_merge_cons_eq
        hmin hmerge hbeam hcut ht

end FirstMerge

section Collinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ClusteringMeasure V}
  {R : RecombinationScheme V} {yCut : WithTop ℝ}

/-- Collinear safety of the jets: for a scheme collinear exact on a set `S` containing `p`,
splitting `p` into the collinear pair `z • p`, `(1 - z) • p` does not change the jets, provided
the fragment distance is minimal and below every beam distance and the cut, and all tied pairs
give the same recombined pseudojets. -/
theorem RecombinationScheme.IsCollinearExactOn.jets_smul_cons_one_sub_smul_cons {S : Set V}
    (hR : R.IsCollinearExactOn S) {p : V} (hp : p ∈ S) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {s : Multiset V}
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      m.pairDist (z • p) ((1 - z) • p) ≤ m.pairDist c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      m.pairDist c d = m.pairDist (z • p) ((1 - z) • p) →
      R.merge c d ::ₘ r = R.merge (z • p) ((1 - z) • p) ::ₘ s)
    (hbeam : ∀ c ∈ z • p ::ₘ (1 - z) • p ::ₘ s, m.pairDist (z • p) ((1 - z) • p) < m.beamDist c)
    (hcut : (m.pairDist (z • p) ((1 - z) • p) : WithTop ℝ) < yCut) :
    jets m R yCut (z • p ::ₘ (1 - z) • p ::ₘ s) = jets m R yCut (p ::ₘ s) := by
  rw [jets_cons_cons_of_pairDist_le_of_merge_cons_eq hmin hmerge hbeam hcut,
    hR.merge_smul_one_sub_smul hp z hz]

/-- Collinear safety of the jet multiplicity: for a scheme collinear exact on a set `S` containing
`p`, splitting `p` into the collinear pair `z • p`, `(1 - z) • p` does not change the jet
multiplicity, provided the fragment distance is minimal and below every beam distance and the
cut, and all tied pairs give the same recombined pseudojets. -/
theorem RecombinationScheme.IsCollinearExactOn.jetMultiplicity_smul_cons_one_sub_smul_cons
    {S : Set V} (hR : R.IsCollinearExactOn S) {p : V} (hp : p ∈ S) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) {s : Multiset V}
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      m.pairDist (z • p) ((1 - z) • p) ≤ m.pairDist c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      m.pairDist c d = m.pairDist (z • p) ((1 - z) • p) →
      R.merge c d ::ₘ r = R.merge (z • p) ((1 - z) • p) ::ₘ s)
    (hbeam : ∀ c ∈ z • p ::ₘ (1 - z) • p ::ₘ s, m.pairDist (z • p) ((1 - z) • p) < m.beamDist c)
    (hcut : (m.pairDist (z • p) ((1 - z) • p) : WithTop ℝ) < yCut) :
    jetMultiplicity m R yCut (z • p ::ₘ (1 - z) • p ::ₘ s) =
      jetMultiplicity m R yCut (p ::ₘ s) := by
  rw [jetMultiplicity_def, jetMultiplicity_def,
    hR.jets_smul_cons_one_sub_smul_cons hp hz hmin hmerge hbeam hcut]

end Collinear

section GenKt

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)
  {R : RecombinationScheme V} {yCut : WithTop ℝ}

/-- Collinear safety of the generalised-`k_T` jets: the two fragments `z • k`, `(1 - z) • k` of an
exact collinear splitting of a momentum `k` of nonzero spatial norm, with `0 < z < 1`, are at pair
distance `0`, so for a scheme collinear exact on a set containing `k` the splitting does not
change the jets if every zero-distance pair recombines to the unsplit event and every beam
distance and the cut are positive. -/
theorem Frame.jets_genKtMeasure_smul_cons_one_sub_smul_cons
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm) (p ρ : ℝ) {S : Set V}
    (hR : R.IsCollinearExactOn S) {k : V} (hkS : k ∈ S) (hk : F.spatialNorm k ≠ 0) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) {s : Multiset V}
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • k ::ₘ (1 - z) • k ::ₘ s →
      F.genKtDist p ρ c d = 0 → R.merge c d ::ₘ r = k ::ₘ s)
    (hbeam : ∀ c ∈ z • k ::ₘ (1 - z) • k ::ₘ s, 0 < F.genKtBeamDist p c)
    (hcut : (0 : WithTop ℝ) < yCut) :
    jets (F.genKtMeasure hg p ρ) R yCut (z • k ::ₘ (1 - z) • k ::ₘ s) =
      jets (F.genKtMeasure hg p ρ) R yCut (k ::ₘ s) := by
  have h0 : F.genKtDist p ρ (z • k) ((1 - z) • k) = 0 :=
    F.genKtDist_smul_smul_self p ρ hk hz.1 (sub_pos.2 hz.2)
  have hz' := Set.Ioo_subset_Icc_self hz
  refine hR.jets_smul_cons_one_sub_smul_cons hkS hz' ?_ ?_ ?_ ?_ <;>
    simp only [genKtMeasure_pairDist, genKtMeasure_beamDist, h0, WithTop.coe_zero]
  · exact fun c d _ _ => F.genKtDist_nonneg p ρ c d
  · simpa only [hR.merge_smul_one_sub_smul hkS z hz'] using hmerge
  · exact hbeam
  · exact hcut

/-- Collinear safety of the generalised-`k_T` jet multiplicity: for a scheme collinear exact on a
set containing a momentum `k` of nonzero spatial norm, the exact collinear splitting of `k` into
`z • k`, `(1 - z) • k` with `0 < z < 1` preserves the jet multiplicity if every zero-distance
pair recombines to the unsplit event and every beam distance and the cut are positive. -/
theorem Frame.jetMultiplicity_genKtMeasure_smul_cons_one_sub_smul_cons
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (p ρ : ℝ) {S : Set V} (hR : R.IsCollinearExactOn S) {k : V} (hkS : k ∈ S)
    (hk : F.spatialNorm k ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) {s : Multiset V}
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • k ::ₘ (1 - z) • k ::ₘ s →
      F.genKtDist p ρ c d = 0 → R.merge c d ::ₘ r = k ::ₘ s)
    (hbeam : ∀ c ∈ z • k ::ₘ (1 - z) • k ::ₘ s, 0 < F.genKtBeamDist p c)
    (hcut : (0 : WithTop ℝ) < yCut) :
    jetMultiplicity (F.genKtMeasure hg p ρ) R yCut (z • k ::ₘ (1 - z) • k ::ₘ s) =
      jetMultiplicity (F.genKtMeasure hg p ρ) R yCut (k ::ₘ s) := by
  rw [jetMultiplicity_def, jetMultiplicity_def,
    F.jets_genKtMeasure_smul_cons_one_sub_smul_cons hg p ρ hR hkS hk hz hmerge hbeam hcut]

end GenKt

end EpsilonEridani.QFT.Jets
