/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Bundles
public import EpsilonEridani.QFT.Jets.Flavour.Basic

/-!
# Post-hoc jet flavour is not infrared safe

The simplest flavour of a jet is assigned after the clustering: the particles are clustered by an
algorithm that sees only their momenta, and each jet is given the net flavour of its constituents.
This file defines the jets with this **post-hoc flavour** and proves that the assignment is not
infrared safe.

`postHocFlavorJets m R yCut s` clusters the pairs of net flavour and momentum with the distances of
the momenta, adding up the flavours at each merge. That this is the assignment described above is
proved, not assumed: each jet carries the net flavour of the leaves of its recombination tree
(`exists_jetTrees_postHocFlavorJets`), and the momenta are the jets of a clustering of the momenta
alone (`reflTransGen_clusterStep_init_map_snd_postHocFlavorJets`), equal to `jets` of the momenta
when no pair distance is tied (`map_snd_postHocFlavorJets_of_isPairTieFree`).

## The failure

Two hard gluons are separated by more than the jet radius, and a soft gluon splits into a quark and
an antiquark of one flavour. When the quark is along one hard gluon and the antiquark along the
other, each of the two jets absorbs one of them. The jet momenta tend to those of the hard gluons
as the pair becomes soft, but one jet carries the flavour of the quark and the other that of the
antiquark, however soft the pair is (`Frame.postHocFlavorJets_genKtMeasure_soft_pair`). When both
are along the same hard gluon the flavours cancel
(`Frame.postHocFlavorJets_genKtMeasure_soft_collinear_pair`). The number of flavoured jets
`postHocFlavorMultiplicity` therefore has no limit as the pair becomes soft
(`Frame.not_tendsto_postHocFlavorMultiplicity_genKtMeasure`), and is not infrared safe
(`Frame.not_isFlavorInfraredSafe_postHocFlavorMultiplicity_genKtMeasure`). This holds for the
inclusive generalised-`k_T` algorithm with every exponent, the `k_T`, Cambridge–Aachen and
anti-`k_T` algorithms among them, and every radius below `π`.

The damage is confined to the assignment of flavour to individual jets: the flavours of all jets
add up to the net flavour of the final state (`sum_map_fst_postHocFlavorJets`), which is infrared
and collinear safe (`isFlavorInfraredSafe_sum_map_fst_postHocFlavorJets`,
`isFlavorCollinearSafe_sum_map_fst_postHocFlavorJets`).

## References

* A. Banfi, G. P. Salam and G. Zanderighi, *Infrared safe definition of jet flavor*, Eur. Phys. J.
  C 47 (2006) 113; arXiv:hep-ph/0601139, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.Particles.Parton Filter Topology Relation
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open FreeAddMagma (treeConstituents)

section Definition

variable {Flavor : Type} [DecidableEq Flavor] {V : Type*} {m : ClusteringMeasure V}
  {R : RecombinationScheme V} {yCut : WithTop ℝ}

/-- The jets of a flavoured final state with **post-hoc flavour**: the momenta are clustered with
the measure `m`, which does not see the flavour, the scheme `R` and the cut `yCut`, and each jet
is paired with the net flavour of its constituents. -/
def postHocFlavorJets (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ)
    (s : Multiset (Species Flavor × V)) : Multiset ((Flavor → ℤ) × V) :=
  jets (m.comap Prod.snd) ((eScheme (Flavor → ℤ)).prod R) yCut
    (s.map (Prod.map Species.netFlavor id))

theorem postHocFlavorJets_def (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    postHocFlavorJets m R yCut s = jets (m.comap Prod.snd) ((eScheme (Flavor → ℤ)).prod R) yCut
      (s.map (Prod.map Species.netFlavor id)) :=
  (rfl)

@[simp]
theorem postHocFlavorJets_zero (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) : postHocFlavorJets m R yCut (0 : Multiset (Species Flavor × V)) = 0 := by
  simp [postHocFlavorJets_def]

/-- There are at most as many jets with post-hoc flavour as partons. -/
theorem card_postHocFlavorJets_le (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    (postHocFlavorJets m R yCut s).card ≤ s.card := by
  simpa [postHocFlavorJets_def] using card_jets_le (m.comap Prod.snd)
    ((eScheme (Flavor → ℤ)).prod R) yCut (s.map (Prod.map Species.netFlavor id))

/-- The post-hoc flavour of a jet is the net flavour of its constituents: the jets are the
evaluations of recombination trees whose leaves together are the partons of the final state, and
each is paired with the net flavour of the leaves of its tree. -/
theorem exists_jetTrees_postHocFlavorJets (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    ∃ J : Multiset (FreeAddMagma (Species Flavor × V)), J.bind treeConstituents = s ∧
      postHocFlavorJets m R yCut s =
        J.map fun T => (netFlavor T.treeConstituents, R.evalTree Prod.snd T) := by
  obtain ⟨J, hJ, hs⟩ := exists_jetTrees_of_reflTransGen_clusterStep _
    (reflTransGen_clusterStep_init_jets (m.comap Prod.snd) ((eScheme (Flavor → ℤ)).prod R) yCut
      (s.map (Prod.map Species.netFlavor id))) (ClusterState.isTerminal_def.2 rfl)
  exact ⟨J, hs, (postHocFlavorJets_def m R yCut s).trans <| hJ.symm.trans <|
    Multiset.map_congr rfl fun T _ => by simp [netFlavor_def]⟩

/-- The momenta of the jets with post-hoc flavour are the completed jets of a clustering history
of the momenta alone. -/
theorem reflTransGen_clusterStep_init_map_snd_postHocFlavorJets (m : ClusteringMeasure V)
    (R : RecombinationScheme V) (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    ReflTransGen (ClusterStep m R yCut) (.init (s.map Prod.snd))
      ⟨0, (postHocFlavorJets m R yCut s).map Prod.snd⟩ := by
  simpa [postHocFlavorJets_def, Multiset.map_map, Function.comp_def] using
    reflTransGen_clusterStep_init_map_jets_comap (m := m) (R := R) (yCut := yCut)
      (R' := (eScheme (Flavor → ℤ)).prod R) (f := Prod.snd) (fun _ _ => by simp)
      (s.map (Prod.map Species.netFlavor id))

/-- When no pair distance below the cut is tied along the clustering of the momenta, the momenta of
the jets with post-hoc flavour are the jets of the momenta: the assignment of flavour does not
change the kinematics. -/
theorem map_snd_postHocFlavorJets_of_isPairTieFree {s : Multiset (Species Flavor × V)}
    (hsep : ∀ u, ReflTransGen (ClusterStep m R yCut) (.init (s.map Prod.snd)) u →
      IsPairTieFree m yCut u.pseudojets) :
    (postHocFlavorJets m R yCut s).map Prod.snd = jets m R yCut (s.map Prod.snd) := by
  simpa [postHocFlavorJets_def, Multiset.map_map, Function.comp_def] using
    map_jets_comap_of_isPairTieFree (m := m) (R := R) (yCut := yCut)
      (R' := (eScheme (Flavor → ℤ)).prod R) (f := Prod.snd) (fun _ _ => by simp)
      (s := s.map (Prod.map Species.netFlavor id))
      (by simpa [Multiset.map_map, Function.comp_def] using hsep)

/-- The post-hoc flavours of the jets add up to the net flavour of the final state. -/
@[simp]
theorem sum_map_fst_postHocFlavorJets (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    ((postHocFlavorJets m R yCut s).map Prod.fst).sum = netFlavor s := by
  obtain ⟨J, rfl, hJ⟩ := exists_jetTrees_postHocFlavorJets m R yCut s
  simp [hJ, Multiset.map_map]

/-- The sum of the post-hoc flavours of all jets is collinear safe. -/
theorem isFlavorCollinearSafe_sum_map_fst_postHocFlavorJets [AddCommGroup V] [Module ℝ V]
    (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ) :
    IsFlavorCollinearSafe fun s : Multiset (Species Flavor × V) =>
      ((postHocFlavorJets m R yCut s).map Prod.fst).sum := by
  simpa using isFlavorCollinearSafe_netFlavor

/-- The sum of the post-hoc flavours of all jets is infrared safe. -/
theorem isFlavorInfraredSafe_sum_map_fst_postHocFlavorJets [Zero V] [TopologicalSpace V]
    (m : ClusteringMeasure V) (R : RecombinationScheme V) (yCut : WithTop ℝ) :
    IsFlavorInfraredSafe fun s : Multiset (Species Flavor × V) =>
      ((postHocFlavorJets m R yCut s).map Prod.fst).sum := by
  simpa using isFlavorInfraredSafe_netFlavor

open Classical in
/-- The number of flavoured jets: the jets whose post-hoc flavour is nonzero. -/
def postHocFlavorMultiplicity (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) : ℕ :=
  (postHocFlavorJets m R yCut s).countP (·.1 ≠ 0)

open Classical in
theorem postHocFlavorMultiplicity_def (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    postHocFlavorMultiplicity m R yCut s = (postHocFlavorJets m R yCut s).countP (·.1 ≠ 0) :=
  (rfl)

@[simp]
theorem postHocFlavorMultiplicity_zero (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) :
    postHocFlavorMultiplicity m R yCut (0 : Multiset (Species Flavor × V)) = 0 := by
  simp [postHocFlavorMultiplicity_def]

/-- There are at most as many flavoured jets as partons. -/
theorem postHocFlavorMultiplicity_le (m : ClusteringMeasure V) (R : RecombinationScheme V)
    (yCut : WithTop ℝ) (s : Multiset (Species Flavor × V)) :
    postHocFlavorMultiplicity m R yCut s ≤ s.card := by
  classical
  rw [postHocFlavorMultiplicity_def]
  exact (Multiset.countP_le_card _ _).trans (card_postHocFlavorJets_le m R yCut s)

/-- There is no flavoured jet exactly when every jet has zero post-hoc flavour. -/
theorem postHocFlavorMultiplicity_eq_zero_iff {s : Multiset (Species Flavor × V)} :
    postHocFlavorMultiplicity m R yCut s = 0 ↔ ∀ j ∈ postHocFlavorJets m R yCut s, j.1 = 0 := by
  simp [postHocFlavorMultiplicity_def, Multiset.countP_eq_zero]

end Definition

section Unsafe

variable {Flavor : Type} [DecidableEq Flavor] {V : Type} [AddCommGroup V] [Module ℝ V]
  {g : Bilin V} (F : Frame g) (hg : g.IsSymm) (p : ℝ) {ρ : ℝ} {a b : V}

/-- Let the momenta of `u` be positive multiples of `a` and those of `v` positive multiples of `b`,
for nonempty bundles `u` and `v` and momenta `a` and `b` of nonzero energy and spatial norm. If the
opening angle of `a` and `b` exceeds the jet radius, there are exactly two jets, one for each
bundle, with the net flavour and the total momentum of its bundle. -/
theorem Frame.postHocFlavorJets_genKtMeasure_add (hρ : 0 < ρ) (ha : F.energy a ≠ 0)
    (hb : F.energy b ≠ 0) (ha' : F.spatialNorm a ≠ 0) (hb' : F.spatialNorm b ≠ 0)
    (hab : ρ < F.angle a b) {u v : Multiset (Species Flavor × V)} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ x ∈ u, ∃ c : ℝ, 0 < c ∧ x.2 = c • a) (hv : ∀ x ∈ v, ∃ c : ℝ, 0 < c ∧ x.2 = c • b) :
    postHocFlavorJets (F.genKtMeasure hg p ρ) (eScheme V) ⊤ (u + v) =
      (netFlavor u, (u.map Prod.snd).sum) ::ₘ {(netFlavor v, (v.map Prod.snd).sum)} := by
  have hsum (w : Multiset (Species Flavor × V)) :
      (w.map (Prod.map Species.netFlavor id)).sum = (netFlavor w, (w.map Prod.snd).sum) :=
    Prod.ext (by simp [Multiset.fst_sum, netFlavor_def]) (by simp [Multiset.snd_sum])
  rw [postHocFlavorJets_def, eScheme_prod_eScheme, Multiset.map_add,
    F.jets_comap_genKtMeasure_add hg p hρ ha hb ha' hb' hab Prod.snd_add
      (u := u.map (Prod.map Species.netFlavor id)) (v := v.map (Prod.map Species.netFlavor id))
      (by simpa using hu0) (by simpa using hv0) (Multiset.forall_mem_map_iff.2 hu)
      (Multiset.forall_mem_map_iff.2 hv), hsum, hsum]

/-- **A soft quark–antiquark pair flavours two gluon jets.** Two hard gluons of momenta `a` and
`b` separated by more than the jet radius are accompanied by a soft quark along `a` and a soft
antiquark along `b`. The momenta `(1 + t) • a` and `(1 + t) • b` of the two jets tend to `a` and `b`
as the soft momenta vanish, but for every `t > 0` one jet has the flavour of the quark and the
other that of the antiquark. -/
theorem Frame.postHocFlavorJets_genKtMeasure_soft_pair (hρ : 0 < ρ) (ha : F.energy a ≠ 0)
    (hb : F.energy b ≠ 0) (ha' : F.spatialNorm a ≠ 0) (hb' : F.spatialNorm b ≠ 0)
    (hab : ρ < F.angle a b) (i : Flavor) {t : ℝ} (ht : 0 < t) :
    postHocFlavorJets (F.genKtMeasure hg p ρ) (eScheme V) ⊤
        ((.quark i, t • a) ::ₘ (.antiquark i, t • b) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}) =
      (Pi.single i 1, (1 + t) • a) ::ₘ {(-Pi.single i 1, (1 + t) • b)} := by
  have h := F.postHocFlavorJets_genKtMeasure_add hg p hρ ha hb ha' hb' hab
    (u := (.quark i, t • a) ::ₘ {(.gluon, a)}) (v := (.antiquark i, t • b) ::ₘ {(.gluon, b)})
    (by simp) (by simp) (by simpa using ⟨⟨t, ht, rfl⟩, 1, one_pos, (one_smul ℝ a).symm⟩)
    (by simpa using ⟨⟨t, ht, rfl⟩, 1, one_pos, (one_smul ℝ b).symm⟩)
  convert h using 2
  · simp only [← Multiset.singleton_add]
    abel
  · simp [add_smul, add_comm]
  · simp [add_smul, add_comm]

/-- If the soft quark and antiquark are both along `a`, their flavours cancel in the jet along
`a`. -/
theorem Frame.postHocFlavorJets_genKtMeasure_soft_collinear_pair (hρ : 0 < ρ)
    (ha : F.energy a ≠ 0) (hb : F.energy b ≠ 0) (ha' : F.spatialNorm a ≠ 0)
    (hb' : F.spatialNorm b ≠ 0) (hab : ρ < F.angle a b) (i : Flavor) {t : ℝ} (ht : 0 < t) :
    postHocFlavorJets (F.genKtMeasure hg p ρ) (eScheme V) ⊤
        ((.quark i, t • a) ::ₘ (.antiquark i, t • a) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}) =
      (0, (1 + 2 * t) • a) ::ₘ {(0, b)} := by
  have h := F.postHocFlavorJets_genKtMeasure_add hg p hρ ha hb ha' hb' hab
    (u := (.quark i, t • a) ::ₘ (.antiquark i, t • a) ::ₘ {(.gluon, a)}) (v := {(.gluon, b)})
    (by simp) (by simp) (by simpa using ⟨⟨t, ht, rfl⟩, 1, one_pos, (one_smul ℝ a).symm⟩)
    (by simpa using ⟨1, one_pos, (one_smul ℝ b).symm⟩)
  convert h using 2
  · simp
  · simp only [netFlavor_cons, netFlavor_singleton, Species.netFlavor_quark,
      Species.netFlavor_antiquark, Species.netFlavor_gluon, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Prod.mk.injEq]
    exact ⟨by simp, by module⟩
  · simp

/-- **The number of flavoured jets has no soft limit.** For two hard gluons separated by more than
the jet radius, the number of jets of nonzero post-hoc flavour does not converge as the momenta of
an added quark–antiquark pair tend to zero: it is `2` along pairs aligned with the two gluons and
`0` along pairs aligned with one of them. -/
theorem Frame.not_tendsto_postHocFlavorMultiplicity_genKtMeasure [TopologicalSpace V]
    [ContinuousSMul ℝ V] (hρ : 0 < ρ) (ha : F.energy a ≠ 0) (hb : F.energy b ≠ 0)
    (ha' : F.spatialNorm a ≠ 0) (hb' : F.spatialNorm b ≠ 0) (hab : ρ < F.angle a b)
    (i : Flavor) (L : ℕ) :
    ¬ Tendsto (fun k : V × V => postHocFlavorMultiplicity (F.genKtMeasure hg p ρ) (eScheme V) ⊤
      ((.quark i, k.1) ::ₘ (.antiquark i, k.2) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}))
      (𝓝 0) (𝓝 L) := by
  intro h
  have hsoft (c d : V) : Tendsto (fun t : ℝ => (t • c, t • d)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by simp))
    fun_prop
  have h2 : L = 2 := tendsto_nhds_unique (h.comp (hsoft a b)) <|
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [postHocFlavorMultiplicity_def, Multiset.countP_eq_card_filter,
        Multiset.filter_singleton,
        F.postHocFlavorJets_genKtMeasure_soft_pair hg p hρ ha hb ha' hb' hab i ht]
  have h0 : L = 0 := tendsto_nhds_unique (h.comp (hsoft a a)) <|
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [postHocFlavorMultiplicity_def, Multiset.countP_eq_card_filter,
        Multiset.filter_singleton,
        F.postHocFlavorJets_genKtMeasure_soft_collinear_pair hg p hρ ha hb ha' hb' hab i ht]
  omega

/-- **Post-hoc flavour assignment is not infrared safe.** For the inclusive generalised-`k_T`
algorithm with any exponent `p` and radius `0 < ρ < π`, in any frame with a momentum of nonzero
spatial norm, the number of jets of nonzero post-hoc flavour is not infrared safe. -/
theorem Frame.not_isFlavorInfraredSafe_postHocFlavorMultiplicity_genKtMeasure [Nonempty Flavor]
    [TopologicalSpace V] [ContinuousSMul ℝ V] (hρ : 0 < ρ) (hπ : ρ < Real.pi) {v : V}
    (hv : F.spatialNorm v ≠ 0) :
    ¬ IsFlavorInfraredSafe fun s : Multiset (Species Flavor × V) =>
      postHocFlavorMultiplicity (F.genKtMeasure hg p ρ) (eScheme V) ⊤ s := by
  intro h
  obtain ⟨a, haE, hav⟩ := F.exists_energy_eq_spatialPart_eq 1 v
  obtain ⟨b, hbE, hbv⟩ := F.exists_energy_eq_spatialPart_eq 1 (-v)
  have hab : F.angle a b = Real.pi := by
    rw [F.angle_congr hav hbv]
    simp [F.angle_self hv]
  exact F.not_tendsto_postHocFlavorMultiplicity_genKtMeasure hg p hρ (by simp [haE]) (by simp [hbE])
    (by rwa [F.spatialNorm_congr hav]) (by rwa [F.spatialNorm_congr hbv, F.spatialNorm_neg])
    (hab ▸ hπ) (Classical.arbitrary Flavor) _ (h.tendsto_quarkPair _ _)

end Unsafe

end EpsilonEridani.QFT.Jets
