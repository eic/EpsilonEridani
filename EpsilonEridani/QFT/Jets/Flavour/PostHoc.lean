/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Bundles
public import EpsilonEridani.QFT.Jets.Algorithm.Partition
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
an antiquark of one flavour. The quark is emitted at a nonzero angle below the jet radius from one
hard gluon, and the antiquark likewise from the other. Each of the two jets absorbs one of them. The
jet momenta tend to those of the hard gluons as the pair becomes soft, but one jet carries the
flavour of the quark and the other that of the antiquark, however soft the pair is
(`Frame.eventually_postHocFlavorJets_genKtMeasure_soft_pair`). When both are near the same hard
gluon the flavours cancel
(`Frame.eventually_postHocFlavorJets_genKtMeasure_soft_collinear_pair`). The number of flavoured
jets `postHocFlavorMultiplicity` therefore has no limit as the pair becomes soft, even if its
directions are kept away from those of the hard gluons
(`Frame.not_tendsto_postHocFlavorMultiplicity_genKtMeasure`), and is not infrared safe
(`Frame.not_isFlavorInfraredSafe_postHocFlavorMultiplicity_genKtMeasure`). This holds for the
inclusive generalised-`k_T` algorithm with every exponent, the `k_T`, Cambridge–Aachen and
anti-`k_T` algorithms among them, and every radius `0 < ρ < π`, as soon as there are two orthogonal
spatial directions.

No momentum of the pair is collinear to a hard gluon, so the failure is that of the assignment and
not of a simultaneous soft and collinear limit. A distance between flavoured and unflavoured
particles that stays away from zero in the soft limit, as that of the flavour-`k_T` algorithm, is
not covered by the argument, which uses that the generalised-`k_T` distance of a soft particle from
a hard one within the radius is below its beam distance.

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
theorem isFlavorInfraredSafe_sum_map_fst_postHocFlavorJets {V : Type} [AddCommGroup V] [Module ℝ V]
    {g : Bilin V} (F : Frame g) [TopologicalSpace V] (m : ClusteringMeasure V)
    (R : RecombinationScheme V) (yCut : WithTop ℝ) :
    IsFlavorInfraredSafe F fun s : Multiset (Species Flavor × V) =>
      ((postHocFlavorJets m R yCut s).map Prod.fst).sum := by
  simpa using isFlavorInfraredSafe_netFlavor F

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
  {g : Bilin V} (F : Frame g)
  (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm) (p : ℝ) {ρ : ℝ} {a b u v : V}

section Configuration

variable (hE : ∀ x ∈ ({a, b, u, v} : Set V), F.energy x ≠ 0)
  (hN : ∀ x ∈ ({a, b, u, v} : Set V), F.spatialNorm x ≠ 0)
  (hau : F.angle a u < ρ) (hbv : F.angle b v < ρ)
  (hsep : ∀ x ∈ ({a, u} : Set V), ∀ y ∈ ({b, v} : Set V), ρ < F.angle x y)

include hE hN hau hbv hsep

/-- Let `a` and `b` be the momenta of two hard partons, `u` a direction at an angle below the jet
radius from `a`, and `v` one at an angle below it from `b`, while `a` and `u` are further than the
radius from `b` and `v`, all four of nonzero energy and spatial norm. Add at most `N` partons of
momentum `t • u` and at most `N` of momentum `t • v`. For all sufficiently small `t > 0` there are
exactly two jets, each with the net flavour and the total momentum of a hard parton and its soft
companions. -/
theorem Frame.eventually_postHocFlavorJets_genKtMeasure_add (N : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c d : Species Flavor) (P Q : Multiset (Species Flavor)),
      P.card ≤ N → Q.card ≤ N →
      postHocFlavorJets (F.genKtMeasure hg p ρ) (eScheme V) ⊤
          (((c, a) ::ₘ P.map (·, t • u)) + ((d, b) ::ₘ Q.map (·, t • v))) =
        (c.netFlavor + (P.map Species.netFlavor).sum, a + ((P.card : ℝ) * t) • u) ::ₘ
          {(d.netFlavor + (Q.map Species.netFlavor).sum, b + ((Q.card : ℝ) * t) • v)} := by
  have hsum (w : V) (t : ℝ) (P : Multiset (Species Flavor)) :
      (P.map fun x => (x.netFlavor, t • w)).sum =
        ((P.map Species.netFlavor).sum, (P.card * t) • w) :=
    Prod.ext (by simp [Multiset.fst_sum, Multiset.map_map])
      (by simp [Multiset.snd_sum, Multiset.map_map, mul_smul, Nat.cast_smul_eq_nsmul])
  filter_upwards [F.eventually_jets_comap_genKtMeasure_add hg p hE hN hau hbv hsep
    (AddMonoidHom.snd (Flavor → ℤ) V) N] with t ht c d P Q hP hQ
  have h := ht (c.netFlavor, a) (d.netFlavor, b) (P.map fun x => (x.netFlavor, t • u))
    (Q.map fun x => (x.netFlavor, t • v)) rfl rfl (by simp) (by simp) (by simpa) (by simpa)
  rw [hsum, hsum] at h
  simpa [postHocFlavorJets_def, Multiset.map_map, Function.comp_def] using h

/-- **A soft quark–antiquark pair flavours two gluon jets.** Two hard gluons of momenta `a` and `b`
are accompanied by a soft quark of momentum `t • u`, within the jet radius of `a`, and a soft
antiquark of momentum `t • v`, within the jet radius of `b`, while `a` and `u` are further than the
radius from `b` and `v`, all four of nonzero energy and spatial norm. The momenta `a + t • u` and
`b + t • v` of the two jets tend to `a` and `b` as `t → 0⁺`, but for all sufficiently small `t > 0`
one jet has the flavour of the quark and the other that of the antiquark. -/
theorem Frame.eventually_postHocFlavorJets_genKtMeasure_soft_pair (i : Flavor) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), postHocFlavorJets (F.genKtMeasure hg p ρ) (eScheme V) ⊤
        ((.quark i, t • u) ::ₘ (.antiquark i, t • v) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}) =
      (Pi.single i 1, a + t • u) ::ₘ {(-Pi.single i 1, b + t • v)} := by
  filter_upwards [F.eventually_postHocFlavorJets_genKtMeasure_add (Flavor := Flavor) hg p hE hN hau
    hbv hsep 1] with t ht
  convert ht .gluon .gluon {.quark i} {.antiquark i} (by simp) (by simp) using 2
  · simp only [Multiset.map_singleton, ← Multiset.singleton_add]
    abel
  · simp
  · simp

/-- In the configuration of `Frame.eventually_postHocFlavorJets_genKtMeasure_soft_pair`, with the
soft quark near one hard gluon and the soft antiquark near the other, there are exactly two
flavoured jets for all sufficiently small `t > 0`. -/
theorem Frame.eventually_postHocFlavorMultiplicity_genKtMeasure_soft_pair (i : Flavor) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), postHocFlavorMultiplicity (F.genKtMeasure hg p ρ) (eScheme V) ⊤
      ((.quark i, t • u) ::ₘ (.antiquark i, t • v) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}) = 2 := by
  filter_upwards [F.eventually_postHocFlavorJets_genKtMeasure_soft_pair hg p hE hN hau hbv hsep i]
    with t ht
  simp [postHocFlavorMultiplicity_def, ht, Multiset.countP_eq_card_filter,
    Multiset.filter_singleton]

end Configuration

/-- If the soft quark and antiquark are both along `u`, within the jet radius of `a`, while `a` and
`u` are further than the radius from `b`, all three of nonzero energy and spatial norm, then their
flavours cancel in the jet of `a` for all sufficiently small `t > 0`. -/
theorem Frame.eventually_postHocFlavorJets_genKtMeasure_soft_collinear_pair
    (hE : ∀ x ∈ ({a, b, u} : Set V), F.energy x ≠ 0)
    (hN : ∀ x ∈ ({a, b, u} : Set V), F.spatialNorm x ≠ 0)
    (hau : F.angle a u < ρ) (hab : ρ < F.angle a b) (hub : ρ < F.angle u b) (i : Flavor) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), postHocFlavorJets (F.genKtMeasure hg p ρ) (eScheme V) ⊤
        ((.quark i, t • u) ::ₘ (.antiquark i, t • u) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}) =
      (0, a + (2 * t) • u) ::ₘ {(0, b)} := by
  have hbb : F.angle b b < ρ := by
    simpa [F.angle_self (hN b (by simp))] using (F.angle_nonneg a u).trans_lt hau
  -- no parton is added near `b`, so `b` itself serves as the second soft direction
  filter_upwards [F.eventually_postHocFlavorJets_genKtMeasure_add (Flavor := Flavor) (v := b) hg p
    (fun x hx => hE x (by aesop)) (fun x hx => hN x (by aesop)) hau hbb (by simp [hab, hub]) 2]
    with t ht
  convert ht .gluon .gluon (.quark i ::ₘ {.antiquark i}) 0 (by simp) (by simp) using 2
  · simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero]
    simp only [← Multiset.singleton_add]
    abel
  · simp
  · simp

/-- In the configuration of
`Frame.eventually_postHocFlavorJets_genKtMeasure_soft_collinear_pair`, with the soft quark and
antiquark both near the same hard gluon, there is no flavoured jet for all sufficiently small
`t > 0`. -/
theorem Frame.eventually_postHocFlavorMultiplicity_genKtMeasure_soft_collinear_pair
    (hE : ∀ x ∈ ({a, b, u} : Set V), F.energy x ≠ 0)
    (hN : ∀ x ∈ ({a, b, u} : Set V), F.spatialNorm x ≠ 0)
    (hau : F.angle a u < ρ) (hab : ρ < F.angle a b) (hub : ρ < F.angle u b) (i : Flavor) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), postHocFlavorMultiplicity (F.genKtMeasure hg p ρ) (eScheme V) ⊤
      ((.quark i, t • u) ::ₘ (.antiquark i, t • u) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}) = 0 := by
  filter_upwards [F.eventually_postHocFlavorJets_genKtMeasure_soft_collinear_pair hg p hE hN hau hab
    hub i] with t ht
  simp [postHocFlavorMultiplicity_eq_zero_iff, ht]

/-- **The number of flavoured jets has no soft limit.** Let `a` and `b` be the momenta of two hard
gluons, and suppose there are directions `u` within the jet radius `ρ` of `a` and `v` within `ρ` of
`b`, with `a` and `u` further than `ρ` from `b` and `v`, all four of nonzero energy and spatial
norm. Let `δ` be at most the angle of `u` from `a` and at most that of `v` from `b`. Then the number
of jets of nonzero post-hoc flavour does not converge as the momenta of an added quark–antiquark
pair tend to zero, even if both are kept at angles at least `δ` from the two gluons. It is `2` for a
soft pair along `u` and `v`, and `0` for one with both momenta along `u`. -/
theorem Frame.not_tendsto_postHocFlavorMultiplicity_genKtMeasure [TopologicalSpace V]
    [ContinuousSMul ℝ V] (hE : ∀ x ∈ ({a, b, u, v} : Set V), F.energy x ≠ 0)
    (hN : ∀ x ∈ ({a, b, u, v} : Set V), F.spatialNorm x ≠ 0)
    (hau : F.angle a u < ρ) (hbv : F.angle b v < ρ)
    (hsep : ∀ x ∈ ({a, u} : Set V), ∀ y ∈ ({b, v} : Set V), ρ < F.angle x y)
    {δ : ℝ} (hδu : δ ≤ F.angle a u) (hδv : δ ≤ F.angle b v) (i : Flavor) (L : ℕ) :
    ¬ Tendsto (fun k : V × V => postHocFlavorMultiplicity (F.genKtMeasure hg p ρ) (eScheme V) ⊤
      ((.quark i, k.1) ::ₘ (.antiquark i, k.2) ::ₘ (.gluon, a) ::ₘ {(.gluon, b)}))
      (𝓝[{k | ∀ x ∈ ({a, b} : Set V), δ ≤ F.angle x k.1 ∧ δ ≤ F.angle x k.2}] 0) (𝓝 L) := by
  intro h
  have hbu : δ ≤ F.angle b u := by
    rw [F.angle_comm hg]
    exact (hδu.trans_lt hau).le.trans (hsep u (by simp) b (by simp)).le
  have hav : δ ≤ F.angle a v := (hδu.trans_lt hau).le.trans (hsep a (by simp) v (by simp)).le
  have hsoft {c d : V} (hc : δ ≤ F.angle a c ∧ δ ≤ F.angle b c)
      (hd : δ ≤ F.angle a d ∧ δ ≤ F.angle b d) : Tendsto (fun t : ℝ => (t • c, t • d)) (𝓝[>] 0)
        (𝓝[{k | ∀ x ∈ ({a, b} : Set V), δ ≤ F.angle x k.1 ∧ δ ≤ F.angle x k.2}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [F.angle_smul_right_of_pos ht, hc, hd]
  have h2 : L = 2 := tendsto_nhds_unique (h.comp (hsoft ⟨hδu, hbu⟩ ⟨hav, hδv⟩)) <|
    tendsto_const_nhds.congr' <| EventuallyEq.symm <|
      F.eventually_postHocFlavorMultiplicity_genKtMeasure_soft_pair hg p hE hN hau hbv hsep i
  have h0 : L = 0 := tendsto_nhds_unique (h.comp (hsoft ⟨hδu, hbu⟩ ⟨hδu, hbu⟩)) <|
    tendsto_const_nhds.congr' <| EventuallyEq.symm <|
      F.eventually_postHocFlavorMultiplicity_genKtMeasure_soft_collinear_pair hg p
        (fun x hx => hE x (by aesop)) (fun x hx => hN x (by aesop)) hau
        (hsep a (by simp) b (by simp)) (hsep u (by simp) b (by simp)) i
  omega

/-- **Post-hoc flavour assignment is not infrared safe.** For the inclusive generalised-`k_T`
algorithm with any exponent `p` and radius `0 < ρ < π`, in any frame with two orthogonal spatial
directions `e₁` and `e₂`, the number of jets of nonzero post-hoc flavour is not infrared safe. The
soft quark and antiquark of the counterexample are at nonzero angles from the hard gluons. -/
theorem Frame.not_isFlavorInfraredSafe_postHocFlavorMultiplicity_genKtMeasure [Nonempty Flavor]
    [TopologicalSpace V] (hρ : 0 < ρ) (hπ : ρ < Real.pi) {e₁ e₂ : V} (h₁ : F.spatialNorm e₁ ≠ 0)
    (h₂ : F.spatialNorm e₂ ≠ 0) (h₁₂ : g (F.spatialPart e₁) (F.spatialPart e₂) = 0) :
    ¬ IsFlavorInfraredSafe F fun s : Multiset (Species Flavor × V) =>
      postHocFlavorMultiplicity (F.genKtMeasure hg p ρ) (eScheme V) ⊤ s := by
  intro h
  obtain ⟨x, hxE, hxN, hx⟩ := F.exists_forall_angle_eq_arccos_cos_sub h₁ h₂ h₁₂
    (by rw [F.apply_spatialPart_comm hg, h₁₂])
  -- gluons at `0` and `π`, the quark at `δ` and the antiquark at `π - δ`
  obtain ⟨δ, hδ, hδρ, hδπ⟩ : ∃ δ, 0 < δ ∧ δ < ρ ∧ ρ < Real.pi - 2 * δ := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min hρ (half_pos (sub_pos.2 hπ)))
    exact ⟨δ, hδ, h.trans_le (min_le_left _ _), by linarith [h.trans_le (min_le_right _ _)]⟩
  have hangle {φ ψ : ℝ} (h0 : φ ≤ ψ) (h1 : ψ - φ ≤ Real.pi) : F.angle (x φ) (x ψ) = ψ - φ := by
    rw [hx, ← neg_sub, Real.cos_neg, Real.arccos_cos (sub_nonneg.2 h0) h1]
  have hau : F.angle (x 0) (x δ) = δ := by rw [hangle] <;> linarith
  have hbv : F.angle (x Real.pi) (x (Real.pi - δ)) = δ := by
    rw [F.angle_comm hg, hangle] <;> linarith
  have hab : F.angle (x 0) (x Real.pi) = Real.pi := by rw [hangle] <;> linarith
  have hav : F.angle (x 0) (x (Real.pi - δ)) = Real.pi - δ := by rw [hangle] <;> linarith
  have hub : F.angle (x δ) (x Real.pi) = Real.pi - δ := by rw [hangle] <;> linarith
  have huv : F.angle (x δ) (x (Real.pi - δ)) = Real.pi - 2 * δ := by rw [hangle] <;> linarith
  have hE : ∀ y ∈ ({x 0, x Real.pi, x δ, x (Real.pi - δ)} : Set V), F.energy y ≠ 0 := by
    simp [hxE]
  have hN : ∀ y ∈ ({x 0, x Real.pi, x δ, x (Real.pi - δ)} : Set V), F.spatialNorm y ≠ 0 := by
    simp [hxN]
  have hsep : ∀ y ∈ ({x 0, x δ} : Set V), ∀ z ∈ ({x Real.pi, x (Real.pi - δ)} : Set V),
      ρ < F.angle y z := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, hab, hav,
      hub, huv]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  let i : Flavor := Classical.arbitrary Flavor
  have hu : ∀ y ∈ ((.gluon, x 0) ::ₘ {(.gluon, x Real.pi)} : Multiset (Species Flavor × V)),
      F.angle y.2 (x δ) ≠ 0 := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp, forall_eq, hau,
      F.angle_comm hg (x Real.pi), hub]
    constructor <;> linarith
  have hv : ∀ y ∈ ((.gluon, x 0) ::ₘ {(.gluon, x Real.pi)} : Multiset (Species Flavor × V)),
      F.angle y.2 (x (Real.pi - δ)) ≠ 0 := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp, forall_eq, hav, hbv]
    constructor <;> linarith
  have h2 := tendsto_nhds_unique (h.tendsto_quarkPair i _ _ _ hu hv) <|
    tendsto_const_nhds.congr' <| EventuallyEq.symm <|
      F.eventually_postHocFlavorMultiplicity_genKtMeasure_soft_pair hg p hE hN (hau.trans_lt hδρ)
        (hbv.trans_lt hδρ) hsep i
  have h0 := tendsto_nhds_unique (h.tendsto_quarkPair i _ _ _ hu hu) <|
    tendsto_const_nhds.congr' <| EventuallyEq.symm <|
      F.eventually_postHocFlavorMultiplicity_genKtMeasure_soft_collinear_pair hg p (by simp [hxE])
        (by simp [hxN]) (hau.trans_lt hδρ) (by rwa [hab]) (by rw [hub]; linarith) i
  omega

end Unsafe

end EpsilonEridani.QFT.Jets
