/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Map

/-!
# The jets of separated bundles

An event made of well separated bundles of nearby particles has one jet for each bundle, the sum of
its members. This is the jet configuration of a hard process after any number of emissions close to
the hard particles.

A bundle is a multiset of pseudojets. Two conditions on the partial sums of the bundles, the
pseudojets a clustering can produce, are enough. Two disjoint parts of one bundle are nearer to each
other than either is to the beam, and nearer than the cut. Parts of two different bundles are at a
distance at least the cut or above one of their beam distances. The order of the merges, and whether
one bundle is completed before another is merged, depends on the distances, but the outcome does
not: in the `E` scheme every history ends with the bundle sums
(`jets_eq_of_reflTransGen_clusterStep_of_bundles`, `jets_sum_eq_of_bundles`). For two bundles this
is `jets_add_of_bundles`.

For the inclusive generalised-`k_T` algorithm the bundles can be two hard particles, each
accompanied by soft particles in a direction at an angle below the jet radius from it, when the
directions of different bundles are more than the jet radius apart. For sufficiently soft particles
there are exactly two jets, whatever the exponent (`Frame.eventually_jets_genKtMeasure_add`), also
when the pseudojets carry additional labels (`Frame.eventually_jets_comap_genKtMeasure_add`).

## References

* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.1 and §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Filter Relation Topology

variable {V ι : Type*} [AddCommMonoid V] {m : ClusteringMeasure V}
  {yCut : WithTop ℝ} {β : ι → Multiset V} {I : Finset ι}

/-- The states a clustering of separated bundles passes through: the bundles in `D` are completed
jets, and the pseudojets are the sums of the parts `C` of the other bundles, each part labelled by
its bundle. -/
private def BundleInvariant [DecidableEq ι] (β : ι → Multiset V) (I : Finset ι)
    (w : ClusterState V) : Prop :=
  ∃ (D : Finset ι) (C : Multiset (ι × Multiset V)), D ⊆ I ∧
    w.jets = D.val.map (fun i => (β i).sum) ∧ w.pseudojets = C.map (fun x => x.2.sum) ∧
    (∀ x ∈ C, x.1 ∈ I ∧ x.1 ∉ D ∧ x.2 ≠ 0) ∧
    ∀ i ∈ I, i ∉ D → ((C.filter (·.1 = i)).map Prod.snd).sum = β i

/-- At the start every particle is a part of its bundle. -/
private theorem bundleInvariant_init [DecidableEq ι] (β : ι → Multiset V) (I : Finset ι) :
    BundleInvariant β I (.init (∑ i ∈ I, β i)) := by
  refine ⟨∅, I.val.bind fun i => (β i).map fun a => (i, {a}), by simp, by simp, ?_, ?_,
    fun i hi _ => ?_⟩
  · simp only [ClusterState.init_pseudojets, Multiset.map_bind, Multiset.map_map,
      Function.comp_def, Multiset.sum_singleton, Multiset.map_id']
    -- the union of a family of multisets is by definition its sum
    rw [Multiset.bind, Multiset.join, Finset.sum_map_val]
  · simp only [Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨i, hi, a, -, rfl⟩
    simpa using hi
  · have h (j : ι) : ((((β j).map fun a => (j, ({a} : Multiset V))).filter (·.1 = i)).map
        Prod.snd).sum = if j = i then β j else 0 := by
      split_ifs with hj <;> simp [Multiset.filter_map, hj]
    rw [Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
    simp only [h]
    exact (Finset.sum_ite_eq' I i β).trans (ite_eq_left hi)

section Bundles

variable
  (hnear : ∀ i ∈ I, ∀ A B : Multiset V, A ≠ 0 → B ≠ 0 → A + B ≤ β i →
    m.pairDist A.sum B.sum < m.beamDist A.sum ∧ (m.pairDist A.sum B.sum : WithTop ℝ) < yCut)
  (hfar : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ A ≤ β i, ∀ B ≤ β j, A ≠ 0 → B ≠ 0 →
    yCut ≤ (m.pairDist A.sum B.sum : WithTop ℝ) ∨
      min (m.beamDist A.sum) (m.beamDist B.sum) < m.pairDist A.sum B.sum)

include hnear hfar

/-- Every clustering step preserves the bundle invariant. -/
private theorem BundleInvariant.step [DecidableEq ι] {w w' : ClusterState V}
    (hw : BundleInvariant β I w) (h : ClusterStep m (eScheme V) yCut w w') :
    BundleInvariant β I w' := by
  obtain ⟨D, C, hD, hJ, hP, hC, hsum⟩ := hw
  cases h with
  | merge a b r J _ hb hc =>
    obtain ⟨⟨i, A⟩, ⟨j, B⟩, t, rfl, rfl, rfl, rfl⟩ :=
      Multiset.exists_cons_cons_eq_of_cons_cons_eq_map hP
    obtain ⟨hi, hiD, hA⟩ := hC (i, A) (by simp)
    obtain ⟨hj, hjD, hB⟩ := hC (j, B) (by simp)
    -- parts of different bundles are never merged
    obtain rfl : i = j := by
      by_contra hij
      have hAi : A ≤ β i := by simp [← hsum i hi hiD]
      have hBj : B ≤ β j := by simp [← hsum j hj hjD, hij]
      rcases hfar i hi j hj hij A hAi B hBj hA hB with h | h
      · exact h.not_gt hc
      · exact (le_min (hb _ (by simp)) (hb _ (by simp))).not_gt h
    refine ⟨D, (i, A + B) ::ₘ t, hD, hJ, by simp, ?_, fun k hk hkD => ?_⟩
    · simp only [Multiset.mem_cons, forall_eq_or_imp]
      exact ⟨⟨hi, hiD, by simp [hA]⟩, fun x hx => hC x (by simp [hx])⟩
    · rw [← hsum k hk hkD]
      by_cases hik : i = k <;> simp [hik, add_assoc]
  | beam a r J _ hp =>
    classical
    obtain ⟨⟨i, A⟩, hx, hAa, hr⟩ := (Multiset.map_eq_cons _ _ _ _).2 hP.symm
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.erase_cons_head] at hr
    subst hAa hr
    obtain ⟨hi, hiD, hA⟩ := hC (i, A) (by simp)
    -- a second part of the same bundle would be merged first
    have hne : ∀ y ∈ t, y.1 ≠ i := by
      rintro ⟨j, B⟩ hy rfl
      obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hy
      have hle : A + B ≤ β j := by simp [← hsum j hi hiD, ← add_assoc]
      obtain ⟨h₁, h₂⟩ := hnear j hi A B hA (hC (j, B) (by simp)).2.2 hle
      exact (hp A.sum B.sum _ (by simp; rfl)).elim h₁.not_ge h₂.not_ge
    have hAi : A = β i := by
      simpa [Multiset.filter_eq_nil.2 hne] using hsum i hi hiD
    refine ⟨insert i D, t, Finset.insert_subset hi hD, ?_, rfl, fun x hx => ?_, fun k hk hkD => ?_⟩
    · simp only at hJ
      simp [Finset.insert_val_of_notMem hiD, hJ, hAi]
    · obtain ⟨h₁, h₂, h₃⟩ := hC x (by simp [hx])
      exact ⟨h₁, by simp [hne x hx, h₂], h₃⟩
    · obtain ⟨hki, hkD⟩ : k ≠ i ∧ k ∉ D := by simpa using hkD
      simpa [hki.symm] using hsum k hk hkD

/-- **One jet for each bundle, in every history.** Let the nonempty multisets `β i` for `i ∈ I` be
bundles of pseudojets. If the sums of two disjoint parts of one bundle are at a distance below the
cut and below their beam distances, and the sums of parts of two different bundles at a distance at
least the cut or above one of their beam distances, then every history of the `E` scheme from the
union of the bundles ends with the bundle sums as jets. -/
theorem jets_eq_of_reflTransGen_clusterStep_of_bundles (hβ : ∀ i ∈ I, β i ≠ 0) {t : ClusterState V}
    (h : ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (∑ i ∈ I, β i)) t)
    (ht : t.IsTerminal) : t.jets = I.val.map fun i => (β i).sum := by
  classical
  have hinv : BundleInvariant β I t := by
    clear ht
    induction h with
    | refl => exact bundleInvariant_init β I
    | tail _ hstep ih => exact ih.step hnear hfar hstep
  obtain ⟨D, C, hD, hJ, hP, -, hsum⟩ := hinv
  obtain rfl : C = 0 := Multiset.map_eq_zero.1 (hP.symm.trans (ClusterState.isTerminal_def.1 ht))
  obtain rfl : D = I := hD.antisymm fun i hi => by
    by_contra hiD
    exact hβ i hi (by simpa using (hsum i hi hiD).symm)
  exact hJ

/-- **One jet for each bundle.** Under the hypotheses of
`jets_eq_of_reflTransGen_clusterStep_of_bundles` the jets of the union of the bundles are the bundle
sums. -/
theorem jets_sum_eq_of_bundles (hβ : ∀ i ∈ I, β i ≠ 0) :
    jets m (eScheme V) yCut (∑ i ∈ I, β i) = I.val.map fun i => (β i).sum :=
  jets_eq_of_reflTransGen_clusterStep_of_bundles hnear hfar hβ
    (reflTransGen_clusterStep_init_jets m _ yCut _) (ClusterState.isTerminal_def.2 rfl)

end Bundles

/-- **Two separated bundles are two jets.** If the sums of two disjoint parts of `u`, and of two
disjoint parts of `v`, are at a distance below the cut and below their beam distances, and the sums
of a part of `u` and a part of `v` at a distance at least the cut or above one of their beam
distances, then the jets of `u + v` are the two sums. -/
theorem jets_add_of_bundles {u v : Multiset V} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ A B : Multiset V, A ≠ 0 → B ≠ 0 → A + B ≤ u →
      m.pairDist A.sum B.sum < m.beamDist A.sum ∧ (m.pairDist A.sum B.sum : WithTop ℝ) < yCut)
    (hv : ∀ A B : Multiset V, A ≠ 0 → B ≠ 0 → A + B ≤ v →
      m.pairDist A.sum B.sum < m.beamDist A.sum ∧ (m.pairDist A.sum B.sum : WithTop ℝ) < yCut)
    (huv : ∀ A ≤ u, ∀ B ≤ v, A ≠ 0 → B ≠ 0 → yCut ≤ (m.pairDist A.sum B.sum : WithTop ℝ) ∨
      min (m.beamDist A.sum) (m.beamDist B.sum) < m.pairDist A.sum B.sum) :
    jets m (eScheme V) yCut (u + v) = u.sum ::ₘ {v.sum} := by
  have h := jets_sum_eq_of_bundles (m := m) (yCut := yCut) (I := Finset.univ)
    (β := fun i : Bool => bif i then u else v) (by simpa using ⟨hv, hu⟩) ?_ (by simp [hu0, hv0])
  · simpa using h
  · rintro (_ | _) - (_ | _) - hij A hA B hB hA0 hB0
    · exact absurd rfl hij
    · rw [m.pairDist_comm, min_comm]
      exact huv B hB A hA hB0 hA0
    · exact huv A hA B hB hA0 hB0
    · exact absurd rfl hij

section GenKt

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {W : Type*} {V : Type} [AddCommMonoid W] [AddCommGroup V] [Module ℝ V] {g : Bilin V}
  (F : Frame g)

/-- The momenta of the parts of a bundle of a hard particle of momentum `a` and particles along `u`
of total momentum less than `ε • u`: a soft momentum along `u`, with or without `a`. -/
private def bundleMomenta (a u : V) (ε : ℝ) : Set V :=
  {x | (∃ c ∈ Set.Ioo 0 ε, x = c • u) ∨ ∃ c ∈ Set.Ico 0 ε, x = a + c • u}

private theorem map_sum_mem_bundleMomenta (f : W →+ V) {h : W} {P : Multiset W} {u : V} {t ε : ℝ}
    (ht : 0 < t) (hε : P.card * t < ε) (hP : ∀ x ∈ P, f x = t • u) {A : Multiset W}
    (hA : A ≤ h ::ₘ P) (hA0 : A ≠ 0) : f A.sum ∈ bundleMomenta (f h) u ε := by
  have hsum {B : Multiset W} (hB : B ≤ P) : f B.sum = (B.card * t) • u := by
    rw [map_multiset_sum, Multiset.map_congr rfl fun x hx => hP x (Multiset.mem_of_le hB hx),
      Multiset.map_const', Multiset.sum_replicate, mul_smul, Nat.cast_smul_eq_nsmul]
  have hlt {B : Multiset W} (hB : B ≤ P) : B.card * t < ε := by
    refine lt_of_le_of_lt ?_ hε
    gcongr
  rw [← Multiset.mem_powerset, Multiset.powerset_cons, Multiset.mem_add, Multiset.mem_map] at hA
  rcases hA with hA | ⟨B, hB, rfl⟩
  · rw [Multiset.mem_powerset] at hA
    exact .inl ⟨_, ⟨by have := Multiset.card_pos.2 hA0; positivity, hlt hA⟩, hsum hA⟩
  · rw [Multiset.mem_powerset] at hB
    exact .inr ⟨_, ⟨by positivity, hlt hB⟩, by rw [Multiset.sum_cons, map_add, hsum hB]⟩

private theorem eventually_forall_mem_Ico {P : ℝ × ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ Set.Ico 0 ε, ∀ d ∈ Set.Ico 0 ε, P (c, d) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε c hc d hd
  refine h ?_
  rw [dist_zero_right, Prod.norm_mk, Real.norm_of_nonneg hc.1, Real.norm_of_nonneg hd.1]
  exact max_lt (hc.2.trans hε.2) (hd.2.trans hε.2)

variable {ρ : ℝ} {a b u v : V}

private theorem Frame.eventually_energy_ne_zero_of_mem_bundleMomenta (ha : F.energy a ≠ 0)
    (hu : F.energy u ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ bundleMomenta a u ε, F.energy x ≠ 0 := by
  have h : Tendsto (fun x : ℝ × ℝ => F.energy (a + x.1 • u)) (𝓝 0) (𝓝 (F.energy a)) := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [eventually_forall_mem_Ico (h.eventually_ne ha)] with ε h
  rintro _ (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · simp [hc.1.ne', hu]
  · exact h c hc c hc

/-- A strict bound on the opening angles between the directions of two bundles holds for the
momenta of all their parts, if the soft particles are soft enough. -/
private theorem Frame.eventually_angle_mem_of_mem_bundleMomenta {U : Set ℝ} (hU : IsOpen U)
    (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) (hu : F.spatialNorm u ≠ 0)
    (hv : F.spatialNorm v ≠ 0) (hab : F.angle a b ∈ U) (hav : F.angle a v ∈ U)
    (hub : F.angle u b ∈ U) (huv : F.angle u v ∈ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ bundleMomenta a u ε, ∀ y ∈ bundleMomenta b v ε,
      F.angle x y ∈ U := by
  have h₁ := (F.tendsto_angle_add_smul_add_smul ha hb u v).eventually (hU.mem_nhds hab)
  have h₂ := (F.tendsto_angle_add_smul_add_smul ha hv u 0).eventually (hU.mem_nhds hav)
  have h₃ := (F.tendsto_angle_add_smul_add_smul hu hb 0 v).eventually (hU.mem_nhds hub)
  filter_upwards [eventually_forall_mem_Ico h₁, eventually_forall_mem_Ico h₂,
    eventually_forall_mem_Ico h₃] with ε h₁ h₂ h₃
  rintro _ (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) _ (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
  · rwa [F.angle_smul_left_of_pos hc.1, F.angle_smul_right_of_pos hd.1]
  · simpa [F.angle_smul_left_of_pos hc.1] using h₃ c ⟨hc.1.le, hc.2⟩ d hd
  · simpa [F.angle_smul_right_of_pos hd.1] using h₂ c hc d ⟨hd.1.le, hd.2⟩
  · exact h₁ c hc d hd

/-- **Two hard particles with soft companions are two jets.** Let `a` and `b` be the momenta of two
hard particles, `u` a direction at an angle below the radius `ρ` from `a`, and `v` one at an angle
below `ρ` from `b`, while `a` and `u` are at angles above `ρ` from `b` and `v`, all four of nonzero
energy and spatial norm. Add at most `N` particles of momentum `t • u` and at most `N` of momentum
`t • v`. For all sufficiently small `t > 0` the inclusive generalised-`k_T` algorithm with any
exponent finds two jets in the `E` scheme, each a hard particle with its soft companions. The
pseudojets may carry labels: they lie in `W`, with momenta given by an additive map `f`. -/
theorem Frame.eventually_jets_comap_genKtMeasure_add (hg : g.IsSymm) (p : ℝ)
    (hE : ∀ x ∈ ({a, b, u, v} : Set V), F.energy x ≠ 0)
    (hN : ∀ x ∈ ({a, b, u, v} : Set V), F.spatialNorm x ≠ 0)
    (hau : F.angle a u < ρ) (hbv : F.angle b v < ρ)
    (hsep : ∀ x ∈ ({a, u} : Set V), ∀ y ∈ ({b, v} : Set V), ρ < F.angle x y)
    (f : W →+ V) (N : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (h k : W) (P Q : Multiset W), f h = a → f k = b →
      (∀ x ∈ P, f x = t • u) → (∀ x ∈ Q, f x = t • v) → P.card ≤ N → Q.card ≤ N →
      jets ((F.genKtMeasure hg p ρ).comap f) (eScheme W) ⊤ ((h ::ₘ P) + (k ::ₘ Q)) =
        (h + P.sum) ::ₘ {k + Q.sum} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hE hN hsep
  obtain ⟨hEa, hEb, hEu, hEv⟩ := hE
  obtain ⟨hNa, hNb, hNu, hNv⟩ := hN
  have hρ : 0 < ρ := (F.angle_nonneg a u).trans_lt hau
  have hsoft : Tendsto (fun t : ℝ => (N + 1) * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Set.mem_Ioi.2 (by positivity)
  have hself {x : V} (hx : F.spatialNorm x ≠ 0) : F.angle x x ∈ Set.Iio ρ := by
    simpa [F.angle_self hx] using hρ
  filter_upwards [self_mem_nhdsWithin,
    hsoft.eventually (F.eventually_energy_ne_zero_of_mem_bundleMomenta hEa hEu),
    hsoft.eventually (F.eventually_energy_ne_zero_of_mem_bundleMomenta hEb hEv),
    hsoft.eventually (F.eventually_angle_mem_of_mem_bundleMomenta isOpen_Iio hNa hNa hNu hNu
      (hself hNa) hau (by rwa [F.angle_comm hg]) (hself hNu)),
    hsoft.eventually (F.eventually_angle_mem_of_mem_bundleMomenta isOpen_Iio hNb hNb hNv hNv
      (hself hNb) hbv (by rwa [F.angle_comm hg]) (hself hNv)),
    hsoft.eventually (F.eventually_angle_mem_of_mem_bundleMomenta isOpen_Ioi hNa hNb hNu hNv
      hsep.1.1 hsep.1.2 hsep.2.1 hsep.2.2)]
    with t (ht : 0 < t) hEu' hEv' hnu hnv hfar h k P Q hh hk hP hQ hPN hQN
  subst hh hk
  have hcard {R : Multiset W} (hR : R.card ≤ N) : R.card * t < (N + 1) * t := by
    gcongr
    exact_mod_cast Nat.lt_succ_of_le hR
  have hu {A : Multiset W} := map_sum_mem_bundleMomenta f (A := A) (h := h) ht (hcard hPN) hP
  have hv {A : Multiset W} := map_sum_mem_bundleMomenta f (A := A) (h := k) ht (hcard hQN) hQ
  have hnear {x y : V} (hx : F.energy x ≠ 0) (hy : F.energy y ≠ 0) (hxy : F.angle x y < ρ) :
      F.genKtDist p ρ x y < F.genKtBeamDist p x :=
    (F.genKtDist_lt_min_of_angle_lt_abs p hx hy (by rwa [abs_of_pos hρ])).trans_le (min_le_left _ _)
  rw [← Multiset.sum_cons, ← Multiset.sum_cons]
  refine jets_add_of_bundles (by simp) (by simp) (fun A B hA hB hAB => ?_)
    (fun A B hA hB hAB => ?_) fun A hA B hB hA0 hB0 => .inr ?_
  · have hx := hu ((Multiset.le_add_right A B).trans hAB) hA
    have hy := hu ((Multiset.le_add_left B A).trans hAB) hB
    exact ⟨by simpa using hnear (hEu' _ hx) (hEu' _ hy) (hnu _ hx _ hy), WithTop.coe_lt_top _⟩
  · have hx := hv ((Multiset.le_add_right A B).trans hAB) hA
    have hy := hv ((Multiset.le_add_left B A).trans hAB) hB
    exact ⟨by simpa using hnear (hEv' _ hx) (hEv' _ hy) (hnv _ hx _ hy), WithTop.coe_lt_top _⟩
  · have hx := hu hA hA0
    have hy := hv hB hB0
    simpa using F.min_genKtBeamDist_lt_genKtDist_of_abs_lt_angle p hρ.ne' (hEu' _ hx) (hEv' _ hy)
      (by simpa [abs_of_pos hρ] using hfar _ hx _ hy)

/-- **Two hard momenta with soft companions are two jets.** The case of
`Frame.eventually_jets_comap_genKtMeasure_add` without labels: with `m` soft momenta `t • u` near
`a` and `n` soft momenta `t • v` near `b`, the jets for all sufficiently small `t > 0` are
`a + m • t • u` and `b + n • t • v`, which tend to `a` and `b`. -/
theorem Frame.eventually_jets_genKtMeasure_add (hg : g.IsSymm) (p : ℝ)
    (hE : ∀ x ∈ ({a, b, u, v} : Set V), F.energy x ≠ 0)
    (hN : ∀ x ∈ ({a, b, u, v} : Set V), F.spatialNorm x ≠ 0)
    (hau : F.angle a u < ρ) (hbv : F.angle b v < ρ)
    (hsep : ∀ x ∈ ({a, u} : Set V), ∀ y ∈ ({b, v} : Set V), ρ < F.angle x y) (m n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, jets (F.genKtMeasure hg p ρ) (eScheme V) ⊤
      ((a ::ₘ .replicate m (t • u)) + (b ::ₘ .replicate n (t • v))) =
        (a + m • t • u) ::ₘ {b + n • t • v} := by
  filter_upwards [F.eventually_jets_comap_genKtMeasure_add hg p hE hN hau hbv hsep
    (AddMonoidHom.id V) (max m n)] with t ht
  simpa using ht a b (.replicate m (t • u)) (.replicate n (t • v)) rfl rfl
    (fun x hx => Multiset.eq_of_mem_replicate hx) (fun x hx => Multiset.eq_of_mem_replicate hx)
    (by simp) (by simp)

end GenKt

end EpsilonEridani.QFT.Jets
