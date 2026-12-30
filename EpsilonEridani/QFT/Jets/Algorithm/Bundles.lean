/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Map

/-!
# The jets of separated collinear bundles

An event made of bundles of exactly collinear particles has one jet for each bundle, the sum of
its members, provided the bundle sums are resolved from each other. This is the jet configuration
of a hard process after any number of exactly collinear emissions, soft ones included.

The bundles are the fibres of a labelling `κ` of the pseudojets. Pseudojets of one bundle are at
distance zero, pseudojets of different bundles at positive distance. Several pairs are then tied
at distance zero, so the uniqueness theorem for tie-free clusterings
(`jets_eq_of_isPairTieFree`) does not apply. The order of the merges is ambiguous but the outcome
is not: in the `E` scheme every history ends with the bundle sums
(`jets_eq_of_reflTransGen_clusterStep_of_bundles`, `jets_eq_of_bundles`). For two bundles this is
`jets_add_of_bundles`, and for the inclusive generalised-`k_T` algorithm it applies to any two
collinear bundles whose opening angle exceeds the jet radius
(`Frame.jets_comap_genKtMeasure_add`).

## References

* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.1 and §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Relation

variable {V ι : Type*} [AddCommMonoid V] [DecidableEq ι] {m : ClusteringMeasure V}
  {yCut : WithTop ℝ} {κ : V → ι} {S : Set V} {s : Multiset V}

/-- If no two positions of `P` carry the same label, then `P` consists of the sums of its
fibres. -/
private theorem eq_map_sum_filter_of_nodup {P : Multiset V} (h : (P.map κ).Nodup) :
    P = (P.map κ).toFinset.val.map fun i => (P.filter (κ · = i)).sum := by
  rw [Multiset.toFinset_val, h.dedup, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id P]
  refine Multiset.map_congr rfl fun x hx => ?_
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons, Multiset.nodup_cons] at h
  have hr : r.filter (κ · = κ x) = 0 :=
    Multiset.filter_eq_nil.2 fun y hy hyx => h.1 (hyx ▸ Multiset.mem_map_of_mem κ hy)
  simp [hr]

omit [AddCommMonoid V] [DecidableEq ι] in
/-- A multiset with a repeated label has two positions carrying the same label. -/
private theorem exists_cons_cons_eq_of_not_nodup {P : Multiset V} (h : ¬ (P.map κ).Nodup) :
    ∃ c d r, c ::ₘ d ::ₘ r = P ∧ κ c = κ d := by
  classical
  rw [Multiset.nodup_iff_ne_cons_cons] at h
  push Not at h
  obtain ⟨i, r, hr⟩ := h
  obtain ⟨c, hc, hci, hr₁⟩ := (Multiset.map_eq_cons _ _ _ _).2 hr
  obtain ⟨d, hd, hdi, -⟩ := (Multiset.map_eq_cons _ _ _ _).2 hr₁
  exact ⟨c, d, _, by rw [Multiset.cons_erase hd, Multiset.cons_erase hc], hci.trans hdi.symm⟩

/-- The states a clustering of separated bundles passes through: either no jet is completed and
the bundles are partly merged, or the pseudojets and jets together are the bundle sums. -/
private def BundleInvariant (κ : V → ι) (S : Set V) (s : Multiset V) (u : ClusterState V) : Prop :=
  (u.jets = 0 ∧ (∀ x ∈ u.pseudojets, x ∈ S) ∧
    (∀ i, (u.pseudojets.filter (κ · = i)).sum = (s.filter (κ · = i)).sum) ∧
    (u.pseudojets.map κ).toFinset = (s.map κ).toFinset) ∨
  u.pseudojets + u.jets = (s.map κ).toFinset.val.map fun i => (s.filter (κ · = i)).sum

/-- A state of partly merged bundles in which no two pseudojets share a label consists of the
bundle sums. -/
private theorem BundleInvariant.add_eq_of_nodup {u : ClusterState V}
    (hu : BundleInvariant κ S s u) (hn : (u.pseudojets.map κ).Nodup) :
    u.pseudojets + u.jets =
      (s.map κ).toFinset.val.map fun i => (s.filter (κ · = i)).sum := by
  rcases hu with ⟨hJ, -, hsum, hlab⟩ | hu
  · rw [hJ, add_zero]
    conv_lhs => rw [eq_map_sum_filter_of_nodup hn]
    simp only [hsum, hlab]
  · exact hu

section Bundles

variable
  (hadd : ∀ a ∈ S, ∀ b ∈ S, κ a = κ b → a + b ∈ S ∧ κ (a + b) = κ a)
  (hzero : ∀ a ∈ S, ∀ b ∈ S, κ a = κ b → m.pairDist a b = 0)
  (hpos : ∀ a ∈ S, ∀ b ∈ S, κ a ≠ κ b → 0 < m.pairDist a b)
  (hbeam : ∀ a ∈ S, 0 < m.beamDist a) (hcut : 0 < yCut)
  (hsep : ∀ i ∈ s.map κ, ∀ j ∈ s.map κ, i ≠ j →
    yCut ≤ (m.pairDist (s.filter (κ · = i)).sum (s.filter (κ · = j)).sum : WithTop ℝ) ∨
      min (m.beamDist (s.filter (κ · = i)).sum) (m.beamDist (s.filter (κ · = j)).sum) <
        m.pairDist (s.filter (κ · = i)).sum (s.filter (κ · = j)).sum)

include hadd hzero hpos hbeam hcut hsep

/-- Every clustering step preserves the bundle invariant. -/
private theorem BundleInvariant.step {u v : ClusterState V} (hu : BundleInvariant κ S s u)
    (h : ClusterStep m (eScheme V) yCut u v) : BundleInvariant κ S s v := by
  classical
  cases h with
  | merge a b r J hmin hb hc =>
    -- two bundle sums are never merged
    have hno : (a ::ₘ b ::ₘ r) + J ≠
        (s.map κ).toFinset.val.map fun i => (s.filter (κ · = i)).sum := by
      intro h
      rw [Multiset.cons_add, Multiset.cons_add] at h
      obtain ⟨i, hi, rfl, h₁⟩ := (Multiset.map_eq_cons _ _ _ _).2 h.symm
      obtain ⟨j, hj, rfl, -⟩ := (Multiset.map_eq_cons _ _ _ _).2 h₁
      obtain ⟨hji, hj⟩ := (Multiset.Nodup.mem_erase_iff (Finset.nodup _)).1 hj
      rcases hsep i (by simpa using hi) j (by simpa using hj) hji.symm with h | h
      · exact h.not_gt hc
      · exact (le_min (hb _ (by simp)) (hb _ (by simp))).not_gt h
    by_cases hn : ((a ::ₘ b ::ₘ r).map κ).Nodup
    · exact absurd (hu.add_eq_of_nodup hn) hno
    rcases hu with ⟨hJ, hS, hsum, hlab⟩ | hu
    swap
    · exact absurd hu hno
    obtain ⟨c, d, r', hr', hcd⟩ := exists_cons_cons_eq_of_not_nodup hn
    have ha := hS a (by simp)
    have hb' := hS b (by simp)
    -- a pair at distance zero is available, so the merged pair lies in one bundle
    have hab : κ a = κ b := by
      by_contra hne
      have h0 := hmin c d r' hr'
      rw [hzero c (hS c (by simp [← hr'])) d (hS d (by simp [← hr'])) hcd] at h0
      exact (hpos a ha b hb' hne).not_ge h0
    obtain ⟨habS, habκ⟩ := hadd a ha b hb' hab
    refine .inl ⟨hJ, ?_, fun i => ?_, ?_⟩
    · simp only [eScheme_merge, Multiset.mem_cons, forall_eq_or_imp]
      exact ⟨habS, fun x hx => hS x (by simp [hx])⟩
    · rw [← hsum i]
      by_cases hi : κ b = i <;> simp [habκ, hab, hi, add_assoc]
    · rw [← hlab]
      simp [habκ, hab]
  | beam a r J hb hp =>
    refine .inr ?_
    have hn : ((a ::ₘ r).map κ).Nodup ∨ (a ::ₘ r) + J =
        (s.map κ).toFinset.val.map fun i => (s.filter (κ · = i)).sum := by
      by_contra! hn
      rcases hu with ⟨-, hS, -, -⟩ | hu
      swap
      · exact hn.2 hu
      -- a pair at distance zero would be merged before a jet is completed
      obtain ⟨c, d, r', hr', hcd⟩ := exists_cons_cons_eq_of_not_nodup hn.1
      have h := hp c d r' hr'
      rw [hzero c (hS c (by simp [← hr'])) d (hS d (by simp [← hr'])) hcd] at h
      exact h.elim (hbeam a (hS a (by simp))).not_ge hcut.not_ge
    simpa [Multiset.add_cons] using hn.elim hu.add_eq_of_nodup id

/-- **One jet for each bundle, in every history.** Let `κ` label the pseudojets of a set `S` by
bundles, with members of one bundle at distance zero and closed under addition, members of
different bundles at positive distance, and positive beam distances and cut. If the sums of any
two bundles of the final state `s` are at a distance at least the cut or above one of their beam
distances, then every history of the `E` scheme from `s` ends with the bundle sums as jets. -/
theorem jets_eq_of_reflTransGen_clusterStep_of_bundles (hs : ∀ x ∈ s, x ∈ S) {t : ClusterState V}
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init s) t) (ht : t.IsTerminal) :
    t.jets = (s.map κ).toFinset.val.map fun i => (s.filter (κ · = i)).sum := by
  have hinv : BundleInvariant κ S s t := by
    clear ht
    induction h with
    | refl => exact .inl ⟨by simp, by simpa using hs, by simp, by simp⟩
    | tail _ hstep ih => exact ih.step hadd hzero hpos hbeam hcut hsep hstep
  have h0 := ClusterState.isTerminal_def.1 ht
  simpa [h0] using hinv.add_eq_of_nodup (by simp [h0])

/-- **One jet for each bundle.** Under the hypotheses of
`jets_eq_of_reflTransGen_clusterStep_of_bundles` the jets of `s` are the bundle sums. -/
theorem jets_eq_of_bundles (hs : ∀ x ∈ s, x ∈ S) :
    jets m (eScheme V) yCut s =
      (s.map κ).toFinset.val.map fun i => (s.filter (κ · = i)).sum :=
  jets_eq_of_reflTransGen_clusterStep_of_bundles hadd hzero hpos hbeam hcut hsep hs
    (reflTransGen_clusterStep_init_jets m _ yCut s) (ClusterState.isTerminal_def.2 rfl)

end Bundles

/-- **Two separated bundles are two jets.** Let `S` and `T` be sets of pseudojets closed under
addition, with members of one set at distance zero, members of different sets at positive distance,
and positive beam distances and cut. If the sums of nonempty multisets `u` in `S` and `v` in `T` are
at a distance at least the cut or above one of their beam distances, then the jets of `u + v` are
the two sums. -/
theorem jets_add_of_bundles {S T : Set V} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) (hSS : ∀ a ∈ S, ∀ b ∈ S, m.pairDist a b = 0)
    (hTT : ∀ a ∈ T, ∀ b ∈ T, m.pairDist a b = 0) (hST : ∀ a ∈ S, ∀ b ∈ T, 0 < m.pairDist a b)
    (hbeamS : ∀ a ∈ S, 0 < m.beamDist a) (hbeamT : ∀ a ∈ T, 0 < m.beamDist a) (hcut : 0 < yCut)
    {u v : Multiset V} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∈ T)
    (hsep : yCut ≤ (m.pairDist u.sum v.sum : WithTop ℝ) ∨
      min (m.beamDist u.sum) (m.beamDist v.sum) < m.pairDist u.sum v.sum) :
    jets m (eScheme V) yCut (u + v) = u.sum ::ₘ {v.sum} := by
  classical
  -- label a pseudojet by whether it lies in `S`
  have hTS {x : V} (hx : x ∈ T) : x ∉ S := fun hxS => (hST x hxS x hx).ne' (hSS x hxS x hxS)
  have hfu [DecidableEq Prop] : (u + v).filter ((· ∈ S) · = True) = u := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => eq_true (hu x hx),
      Multiset.filter_eq_nil.2 fun x hx => by simpa using hTS (hv x hx), add_zero]
  have hfv [DecidableEq Prop] : (u + v).filter ((· ∈ S) · = False) = v := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => eq_false (hTS (hv x hx)),
      Multiset.filter_eq_nil.2 fun x hx => by simpa using hu x hx, zero_add]
  have hlab : ((u + v).map (· ∈ S)).toFinset = {True, False} := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hu0
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hv0
    ext q
    by_cases hq : q
    · simpa [hq] using Or.inl ⟨x, hx, hu x hx⟩
    · simpa [hq] using Or.inr ⟨y, hy, hTS (hv y hy)⟩
  rw [jets_eq_of_bundles (κ := (· ∈ S)) (S := S ∪ T), hlab]
  · rw [Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.singleton_val,
      Multiset.map_singleton, hfu, hfv]
  · grind
  · grind
  · grind [m.pairDist_comm]
  · grind
  · exact hcut
  · intro i _ j _ hij
    rcases Classical.propComplete i with rfl | rfl <;>
      rcases Classical.propComplete j with rfl | rfl
    · exact absurd rfl hij
    · rwa [hfu, hfv]
    · rwa [hfu, hfv, m.pairDist_comm, min_comm]
    · exact absurd rfl hij
  · exact fun x hx => (Multiset.mem_add.1 hx).imp (hu x) (hv x)

section GenKt

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {A V : Type} [AddCommMonoid A] [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-- The total momentum of a nonempty collection of particles along `a` is along `a`. -/
private theorem exists_pos_smul_eq_snd_sum {a : V} {u : Multiset (A × V)} (hu0 : u ≠ 0)
    (hu : ∀ x ∈ u, ∃ c : ℝ, 0 < c ∧ x.2 = c • a) : ∃ c : ℝ, 0 < c ∧ u.sum.2 = c • a := by
  induction u using Multiset.induction_on with
  | empty => exact absurd rfl hu0
  | cons x u ih =>
    obtain ⟨c, hc, hx⟩ := hu x (by simp)
    by_cases h0 : u = 0
    · exact ⟨c, hc, by simp [h0, hx]⟩
    obtain ⟨d, hd, hd'⟩ := ih h0 fun y hy => hu y (by simp [hy])
    exact ⟨c + d, add_pos hc hd, by simp [hx, hd', add_smul]⟩

/-- **Two collinear bundles separated by more than the jet radius are two jets.** Let the momenta
of `u` be positive multiples of `a` and those of `v` positive multiples of `b`, for momenta `a` and
`b` of nonzero energy and spatial norm whose opening angle exceeds the radius `ρ > 0`. The
inclusive generalised-`k_T` algorithm with any exponent, clustering the momenta in the `E` scheme
and adding up labels in `A`, finds the two jets `u.sum` and `v.sum`. -/
theorem Frame.jets_comap_genKtMeasure_add (hg : g.IsSymm) (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {a b : V}
    (ha : F.energy a ≠ 0) (hb : F.energy b ≠ 0) (ha' : F.spatialNorm a ≠ 0)
    (hb' : F.spatialNorm b ≠ 0) (hab : ρ < F.angle a b) {u v : Multiset (A × V)} (hu0 : u ≠ 0)
    (hv0 : v ≠ 0) (hu : ∀ x ∈ u, ∃ c : ℝ, 0 < c ∧ x.2 = c • a)
    (hv : ∀ x ∈ v, ∃ c : ℝ, 0 < c ∧ x.2 = c • b) :
    jets ((F.genKtMeasure hg p ρ).comap Prod.snd) (eScheme (A × V)) ⊤ (u + v) =
      u.sum ::ₘ {v.sum} := by
  have hlt {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
      min (F.genKtBeamDist p (c • a)) (F.genKtBeamDist p (d • b)) <
        F.genKtDist p ρ (c • a) (d • b) :=
    F.min_genKtBeamDist_lt_genKtDist_of_abs_lt_angle p hρ.ne' (by simp [hc.ne', ha])
      (by simp [hd.ne', hb])
      (by rwa [F.angle_smul_left_of_pos hc, F.angle_smul_right_of_pos hd, abs_of_pos hρ])
  -- the particles along a momentum `e`
  let ray (e : V) : Set (A × V) := {x | ∃ c : ℝ, 0 < c ∧ x.2 = c • e}
  have hadd (e : V) : ∀ x ∈ ray e, ∀ y ∈ ray e, x + y ∈ ray e := by
    rintro x ⟨c, hc, hx⟩ y ⟨d, hd, hy⟩
    exact ⟨c + d, add_pos hc hd, by simp [hx, hy, add_smul]⟩
  have hzero {e : V} (he : F.spatialNorm e ≠ 0) : ∀ x ∈ ray e, ∀ y ∈ ray e,
      ((F.genKtMeasure hg p ρ).comap Prod.snd).pairDist x y = 0 := by
    rintro x ⟨c, hc, hx⟩ y ⟨d, hd, hy⟩
    simpa [hx, hy] using F.genKtDist_smul_smul_self p ρ he hc hd
  have hbeam {e : V} (he : F.energy e ≠ 0) : ∀ x ∈ ray e,
      0 < ((F.genKtMeasure hg p ρ).comap Prod.snd).beamDist x := by
    rintro x ⟨c, hc, hx⟩
    simpa [hx] using F.genKtBeamDist_pos_of_energy_ne_zero p (a := c • e) (by simp [hc.ne', he])
  refine jets_add_of_bundles (hadd a) (hadd b) (hzero ha') (hzero hb') ?_ (hbeam ha) (hbeam hb)
    WithTop.top_pos hu0 hv0 hu hv (.inr ?_)
  · rintro x ⟨c, hc, hx⟩ y ⟨d, hd, hy⟩
    simpa [hx, hy] using (le_min (F.genKtBeamDist_nonneg _ _) (F.genKtBeamDist_nonneg _ _)).trans_lt
      (hlt hc hd)
  · obtain ⟨c, hc, hcu⟩ := exists_pos_smul_eq_snd_sum hu0 hu
    obtain ⟨d, hd, hdv⟩ := exists_pos_smul_eq_snd_sum hv0 hv
    simpa [hcu, hdv] using hlt hc hd

end GenKt

end EpsilonEridani.QFT.Jets
