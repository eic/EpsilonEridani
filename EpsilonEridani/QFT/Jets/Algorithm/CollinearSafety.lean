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
sequential-recombination algorithm undoes it when it merges that pair before anything else and
its recombination scheme returns `p`; the jets are then the jets of the unsplit final state. This
file proves that, with the separation of the split pair as a stated hypothesis: the pair distance
of the two fragments is strictly below the pair distance of every other pair, every beam distance
and the cut. Under the generalised-`k_T` measure it holds for an exact splitting with `0 < z < 1`
of a momentum of nonzero spatial norm, where the two fragments are at pair distance `0`, as soon
as every other distance and the cut are positive.

## Main statements

* `clusterStep_cons_cons_iff_of_pairDist_lt`: a pair whose pair distance is strictly below every
  other pair distance, every beam distance and the cut is merged by the only step that applies.
* `reflTransGen_clusterStep_cons_cons_iff_of_pairDist_lt` and `jets_cons_cons_of_pairDist_lt`:
  merging such a pair first changes neither the terminal states reached nor the jets.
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
  with `0 < z < 1` of a momentum of nonzero spatial norm, the separation hypothesis reduces to the
  positivity of the remaining distances and of the cut.

## References

* S. Catani, Yu. L. Dokshitzer, M. H. Seymour and B. R. Webber, *Longitudinally-invariant
  `k_⊥`-clustering algorithms for hadron-hadron collisions*, Nucl. Phys. B 406 (1993) 187.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.1 and §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

section Separated

variable {V : Type*} {m : ClusteringMeasure V} {R : RecombinationScheme V} {yCut : WithTop ℝ}
  {a b : V} {rest J : Multiset V} {t : ClusterState V}

/-- A pair of pseudojets at a pair distance strictly below that of every other pair, every beam
distance and the cut is merged first: the only step from `⟨a ::ₘ b ::ₘ rest, J⟩` merges `a` with
`b`. -/
theorem clusterStep_cons_cons_iff_of_pairDist_lt
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest → s(c, d) ≠ s(a, b) →
      m.pairDist a b < m.pairDist c d)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
    ClusterStep m R yCut ⟨a ::ₘ b ::ₘ rest, J⟩ t ↔ t = ⟨R.merge a b ::ₘ rest, J⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · generalize hs : (⟨a ::ₘ b ::ₘ rest, J⟩ : ClusterState V) = s at h
    cases h with
    | merge c d rest' J' hp hb hc =>
      injection hs with hs hJ
      subst hJ
      by_cases hcd : s(c, d) = s(a, b)
      · rw [R.merge_cons_eq_merge_cons_of_sym2_eq hs.symm hcd]
      · exact absurd (hp a b rest hs) (not_le.2 (hpair c d rest' hs.symm hcd))
    | beam c rest' J' hb hp =>
      injection hs with hs
      rcases hp a b rest hs with h | h
      · exact absurd h (not_le.2 (hbeam c (hs ▸ Multiset.mem_cons_self c rest')))
      · exact absurd h (not_le.2 hcut)
  · rintro rfl
    refine .merge a b rest J (fun c d r h => ?_) (fun c hc => (hbeam c hc).le) hcut
    by_cases hcd : s(c, d) = s(a, b)
    · rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · exact (m.pairDist_comm _ _).le
    · exact (hpair c d r h hcd).le

/-- Merging a pair at a pair distance strictly below that of every other pair, every beam distance
and the cut changes none of the terminal states reached: a history from `⟨a ::ₘ b ::ₘ rest, J⟩`
ends in a terminal state `t` exactly when a history from `⟨R.merge a b ::ₘ rest, J⟩` does. -/
theorem reflTransGen_clusterStep_cons_cons_iff_of_pairDist_lt
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest → s(c, d) ≠ s(a, b) →
      m.pairDist a b < m.pairDist c d)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) (ht : t.IsTerminal) :
    ReflTransGen (ClusterStep m R yCut) ⟨a ::ₘ b ::ₘ rest, J⟩ t ↔
      ReflTransGen (ClusterStep m R yCut) ⟨R.merge a b ::ₘ rest, J⟩ t := by
  have hstep (u : ClusterState V) :=
    clusterStep_cons_cons_iff_of_pairDist_lt (R := R) (J := J) (t := u) hpair hbeam hcut
  refine ⟨fun h => ?_, fun h => .head ((hstep _).2 rfl) h⟩
  rcases h.cases_head with rfl | ⟨u, hu, hut⟩
  · simp at ht
  · rwa [(hstep u).1 hu] at hut

/-- Merging a pair at a pair distance strictly below that of every other pair, every beam distance
and the cut does not change the jets. -/
theorem jets_cons_cons_of_pairDist_lt
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ rest → s(c, d) ≠ s(a, b) →
      m.pairDist a b < m.pairDist c d)
    (hbeam : ∀ c ∈ a ::ₘ b ::ₘ rest, m.pairDist a b < m.beamDist c)
    (hcut : (m.pairDist a b : WithTop ℝ) < yCut) :
    jets m R yCut (a ::ₘ b ::ₘ rest) = jets m R yCut (R.merge a b ::ₘ rest) :=
  jets_congr fun _ ht => by
    simpa only [ClusterState.init_def] using
      reflTransGen_clusterStep_cons_cons_iff_of_pairDist_lt hpair hbeam hcut ht

end Separated

section Collinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ClusteringMeasure V}
  {R : RecombinationScheme V} {yCut : WithTop ℝ}

/-- Collinear safety of the jets: for a scheme collinear exact on a set `S` containing `p`,
splitting `p` into the collinear pair `z • p`, `(1 - z) • p` does not change the jets, provided
the pair distance of the two fragments is strictly below that of every other pair, every beam
distance and the cut. -/
theorem RecombinationScheme.IsCollinearExactOn.jets_smul_cons_one_sub_smul_cons {S : Set V}
    (hR : R.IsCollinearExactOn S) {p : V} (hp : p ∈ S) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {s : Multiset V}
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      s(c, d) ≠ s(z • p, (1 - z) • p) → m.pairDist (z • p) ((1 - z) • p) < m.pairDist c d)
    (hbeam : ∀ c ∈ z • p ::ₘ (1 - z) • p ::ₘ s, m.pairDist (z • p) ((1 - z) • p) < m.beamDist c)
    (hcut : (m.pairDist (z • p) ((1 - z) • p) : WithTop ℝ) < yCut) :
    jets m R yCut (z • p ::ₘ (1 - z) • p ::ₘ s) = jets m R yCut (p ::ₘ s) := by
  rw [jets_cons_cons_of_pairDist_lt hpair hbeam hcut, hR.merge_smul_one_sub_smul hp z hz]

/-- Collinear safety of the jet multiplicity: for a scheme collinear exact on a set `S` containing
`p`, splitting `p` into the collinear pair `z • p`, `(1 - z) • p` does not change the jet
multiplicity, provided the pair distance of the two fragments is strictly below that of every
other pair, every beam distance and the cut. -/
theorem RecombinationScheme.IsCollinearExactOn.jetMultiplicity_smul_cons_one_sub_smul_cons
    {S : Set V} (hR : R.IsCollinearExactOn S) {p : V} (hp : p ∈ S) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) {s : Multiset V}
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • p ::ₘ (1 - z) • p ::ₘ s →
      s(c, d) ≠ s(z • p, (1 - z) • p) → m.pairDist (z • p) ((1 - z) • p) < m.pairDist c d)
    (hbeam : ∀ c ∈ z • p ::ₘ (1 - z) • p ::ₘ s, m.pairDist (z • p) ((1 - z) • p) < m.beamDist c)
    (hcut : (m.pairDist (z • p) ((1 - z) • p) : WithTop ℝ) < yCut) :
    jetMultiplicity m R yCut (z • p ::ₘ (1 - z) • p ::ₘ s) =
      jetMultiplicity m R yCut (p ::ₘ s) := by
  rw [jetMultiplicity_def, jetMultiplicity_def,
    hR.jets_smul_cons_one_sub_smul_cons hp hz hpair hbeam hcut]

end Collinear

section GenKt

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)
  {R : RecombinationScheme V} {yCut : WithTop ℝ}

/-- Collinear safety of the generalised-`k_T` jets: the two fragments `z • k`, `(1 - z) • k` of an
exact collinear splitting of a momentum `k` of nonzero spatial norm, with `0 < z < 1`, are at pair
distance `0`, so for a scheme collinear exact on a set containing `k` the splitting does not
change the jets as soon as every other pair distance, every beam distance and the cut are
positive. -/
theorem Frame.jets_genKtMeasure_smul_cons_one_sub_smul_cons (hg : g.IsSymm) (p ρ : ℝ) {S : Set V}
    (hR : R.IsCollinearExactOn S) {k : V} (hkS : k ∈ S) (hk : F.spatialNorm k ≠ 0) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) {s : Multiset V}
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • k ::ₘ (1 - z) • k ::ₘ s →
      s(c, d) ≠ s(z • k, (1 - z) • k) → 0 < F.genKtDist p ρ c d)
    (hbeam : ∀ c ∈ z • k ::ₘ (1 - z) • k ::ₘ s, 0 < F.genKtBeamDist p c)
    (hcut : (0 : WithTop ℝ) < yCut) :
    jets (F.genKtMeasure hg p ρ) R yCut (z • k ::ₘ (1 - z) • k ::ₘ s) =
      jets (F.genKtMeasure hg p ρ) R yCut (k ::ₘ s) := by
  have h0 : F.genKtDist p ρ (z • k) ((1 - z) • k) = 0 :=
    F.genKtDist_smul_smul_self p ρ hk hz.1 (sub_pos.2 hz.2)
  refine hR.jets_smul_cons_one_sub_smul_cons hkS (Set.Ioo_subset_Icc_self hz) ?_ ?_ ?_ <;>
    simp only [genKtMeasure_pairDist, genKtMeasure_beamDist, h0, WithTop.coe_zero]
  · exact hpair
  · exact hbeam
  · exact hcut

/-- Collinear safety of the generalised-`k_T` jet multiplicity: for a scheme collinear exact on a
set containing a momentum `k` of nonzero spatial norm, the exact collinear splitting of `k` into
`z • k`, `(1 - z) • k` with `0 < z < 1` does not change the jet multiplicity as soon as every other
pair distance, every beam distance and the cut are positive. -/
theorem Frame.jetMultiplicity_genKtMeasure_smul_cons_one_sub_smul_cons (hg : g.IsSymm)
    (p ρ : ℝ) {S : Set V} (hR : R.IsCollinearExactOn S) {k : V} (hkS : k ∈ S)
    (hk : F.spatialNorm k ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) {s : Multiset V}
    (hpair : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = z • k ::ₘ (1 - z) • k ::ₘ s →
      s(c, d) ≠ s(z • k, (1 - z) • k) → 0 < F.genKtDist p ρ c d)
    (hbeam : ∀ c ∈ z • k ::ₘ (1 - z) • k ::ₘ s, 0 < F.genKtBeamDist p c)
    (hcut : (0 : WithTop ℝ) < yCut) :
    jetMultiplicity (F.genKtMeasure hg p ρ) R yCut (z • k ::ₘ (1 - z) • k ::ₘ s) =
      jetMultiplicity (F.genKtMeasure hg p ρ) R yCut (k ::ₘ s) := by
  rw [jetMultiplicity_def, jetMultiplicity_def,
    F.jets_genKtMeasure_smul_cons_one_sub_smul_cons hg p ρ hR hkS hk hz hpair hbeam hcut]

end GenKt

end EpsilonEridani.QFT.Jets
