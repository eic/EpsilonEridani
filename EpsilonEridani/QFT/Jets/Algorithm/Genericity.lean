/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Partition
public import EpsilonEridani.QFT.Jets.Frame.Isotropic
public import Mathlib.MeasureTheory.Constructions.Pi
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.EqHaarExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.ProdExtensions
import EpsilonEridani.Mathematics.Topology.Algebra.Module.ModuleTopologyExtensions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Almost every input has no tied pair distance

The jets of a sequential-recombination algorithm are a function of the input when no pair distance
is tied at any state the clustering passes through (`jets_eq_of_isPairTieFree`). This file proves
that in at least two spatial dimensions this holds for almost every input in the `E` scheme, for the
generalised-`k_T` measure with any exponent and any nonzero radius and for the Durham measure.
"Almost every" is meant in two senses: for the momenta of all particles with respect to additive
Haar measure on the momentum space, and, at fixed masses, for their spatial momenta with respect to
additive Haar measure on the space of spatial momenta `LinearMap.ker F.energy`. The second is a
separate statement, since the tuples with given masses are a null set in the first sense.

## Main statements

* `Frame.IsAngular`: the two properties of a clustering measure that are used. The beam distance
  depends on the energy only, and at fixed nonzero energies the pair distance determines the cosine
  of the opening angle. `Frame.isAngular_genKtMeasure` and `Frame.isAngular_durhamMeasure`: the
  generalised-`k_T` measure with `R ≠ 0` and the Durham measure with `Q² > 0` have them.
* `Frame.ae_isPairTieFree`: for almost every tuple of momenta, at every reachable state and at any
  cut, the pseudojets are distinct, the distances of two different pairs are distinct and no pair
  distance equals a beam distance (`IsPairTieFree` at the cut `⊤`).
* `Frame.ae_isPairTieFree_onShell`: the same for almost every tuple of spatial momenta, when
  particle `i` has the energy `√(m_i² + |x_i|²)`.
* `Frame.ae_jets_eq` and `Frame.ae_jets_eq_onShell`: in both senses every history of almost every
  input ends with the same jets. Equal beam distances are not excluded; they change only the order
  in which jets are declared.
* `Frame.ae_isPairTieFree_of_isIsotropic`: the common generalisation, for independent momenta with
  isotropic distributions (`Frame.IsIsotropic`), one for each particle.

## Proof

The pseudojets of a reachable state are sums over disjoint nonempty blocks of particles
(`exists_finpartition_pseudojets_of_reflTransGen_clusterStep_eScheme`), so finitely many possible
ties have to be excluded. Of two different pairs, one has a block `A` that the other has not; for a
tie with a beam distance let `A` be either block of the pair. Reflect the momentum of one particle
of `A` in the spatial direction at angle `φ / 2` in a fixed plane. This changes no energy and no
other block, so a tie at two values of `φ` puts the opening angle of the pair containing `A` at the
same value. For almost every tuple of momenta the opening angle takes a given value only for a null
set of `φ` (`Frame.ae_cosAngle_reflection_add_ne`). As the reflections preserve the measure,
Fubini's theorem shows that the tie has measure zero.

The dimension hypothesis is needed: see `EpsilonEridani.QFT.Jets.Algorithm.OneDimensionalTies`.
Events at fixed total momentum, distributed by `n`-body phase space, are not covered.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open MeasureTheory Relation

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

namespace Frame

variable (F : Frame g)

/-! ### Clustering measures that determine the opening angle -/

/-- A clustering measure is *angular* in the frame if it is measurable, its beam distance depends on
the energy only, and at fixed nonzero energies its pair distance determines the cosine of the
opening angle. -/
structure IsAngular [MeasurableSpace V] (m : ClusteringMeasure V) : Prop where
  /-- The pair distance is measurable. -/
  measurable_pairDist : Measurable fun x : V × V => m.pairDist x.1 x.2
  /-- The beam distance is measurable. -/
  measurable_beamDist : Measurable m.beamDist
  /-- At fixed nonzero energies, equal pair distances come from equal opening angles. -/
  cosAngle_eq_of_pairDist_eq : ∀ {a b a' b' : V}, F.energy a = F.energy a' →
    F.energy b = F.energy b' → F.energy a ≠ 0 → F.energy b ≠ 0 →
    m.pairDist a b = m.pairDist a' b' → F.cosAngle a b = F.cosAngle a' b'
  /-- The beam distance depends on the energy only. -/
  beamDist_eq_of_energy_eq : ∀ {a a' : V}, F.energy a = F.energy a' → m.beamDist a = m.beamDist a'

section Topology

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The cosine of the opening angle is measurable in the pair of momenta. -/
theorem measurable_cosAngle : Measurable fun x : V × V => F.cosAngle x.1 x.2 := by
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  simp_rw [cosAngle_def]
  exact F.continuous_apply_spatialPart.measurable.neg.div
    ((F.continuous_spatialNorm.measurable.comp measurable_fst).mul
      (F.continuous_spatialNorm.measurable.comp measurable_snd))

/-- The generalised-`k_T` measure of any exponent and nonzero radius is angular. -/
theorem isAngular_genKtMeasure (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (p : ℝ) {R : ℝ} (hR : R ≠ 0) :
    F.IsAngular (F.genKtMeasure hg p R) := by
  have hbeam : Measurable (F.genKtBeamDist p) := by
    rw [funext (F.genKtBeamDist_def p)]
    exact (F.continuous_energy.measurable.pow_const 2).pow_const p
  refine ⟨?_, by simpa using hbeam, fun {a b a' b'} ha hb ha0 hb0 h => ?_, fun h => ?_⟩
  · simp only [genKtMeasure_pairDist, genKtDist_def, angle_def]
    exact (((hbeam.comp measurable_fst).min (hbeam.comp measurable_snd)).mul
      ((Real.measurable_arccos.comp F.measurable_cosAngle).pow_const 2)).div_const _
  · have hw : 0 < min (F.genKtBeamDist p a) (F.genKtBeamDist p b) :=
      lt_min (F.genKtBeamDist_pos_of_energy_ne_zero p ha0)
        (F.genKtBeamDist_pos_of_energy_ne_zero p hb0)
    have hEa : F.genKtBeamDist p a' = F.genKtBeamDist p a := by
      rw [genKtBeamDist_def, genKtBeamDist_def, ha]
    have hEb : F.genKtBeamDist p b' = F.genKtBeamDist p b := by
      rw [genKtBeamDist_def, genKtBeamDist_def, hb]
    rw [genKtMeasure_pairDist, genKtDist_def, genKtDist_def, hEa, hEb,
      div_left_inj₀ (pow_ne_zero 2 hR), mul_right_inj' hw.ne',
      pow_left_inj₀ (F.angle_nonneg _ _) (F.angle_nonneg _ _) two_ne_zero] at h
    rw [← F.cos_angle hg hs, h, F.cos_angle hg hs]
  · simp only [genKtMeasure_beamDist, genKtBeamDist_def, h]

/-- The Durham measure of positive hard scale and any constant beam distance is angular. -/
theorem isAngular_durhamMeasure (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {Q2 : ℝ} (hQ2 : 0 < Q2) (b : ℝ) :
    F.IsAngular (F.durhamMeasure hg hs Q2 hQ2.le b) := by
  have hE : Measurable fun a => F.energy a ^ 2 := F.continuous_energy.measurable.pow_const 2
  refine ⟨?_, by simp [funext (F.durhamMeasure_beamDist hg hs Q2 hQ2.le b)],
    fun {a b a' b'} ha hb ha0 hb0 h => ?_, fun _ => by simp⟩
  · simp only [durhamMeasure_pairDist, durhamDist_def]
    exact ((((hE.comp measurable_fst).min (hE.comp measurable_snd)).const_mul 2).mul
      (F.measurable_cosAngle.const_sub 1)).div_const _
  · have hw : 0 < min (F.energy a ^ 2) (F.energy b ^ 2) :=
      lt_min (sq_pos_of_ne_zero ha0) (sq_pos_of_ne_zero hb0)
    rw [durhamMeasure_pairDist, durhamDist_def, durhamDist_def, ← ha, ← hb,
      div_left_inj₀ hQ2.ne', mul_right_inj' (by positivity)] at h
    linarith

/-! ### Reflecting one particle -/

section Reflect

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure V} [∀ i, SigmaFinite (μ i)]
  {e₁ e₂ : V}

/-- To prove a property of almost every tuple it is enough to prove it, for almost every tuple,
after the reflection of one particle in almost every direction of a spatial plane. -/
private theorem ae_of_ae_ae_reflection (hg : g.IsSymm) (hμ : ∀ i, F.IsIsotropic (μ i))
    (hE₁ : F.energy e₁ = 0) (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1)
    (h₁₂ : g e₁ e₂ = 0) (k : ι) {P : (ι → V) → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ p ∂Measure.pi μ, ∀ᵐ φ : ℝ,
      P (Function.update p k (g.reflection (halfAngleDirection e₁ e₂ φ) (p k)))) :
    ∀ᵐ p ∂Measure.pi μ, P p := by
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.toContinuousSMul ℝ V
  refine ae_of_ae_ae_measurePreserving (ν := (volume : Measure ℝ))
    (T := fun φ p => Function.update p k (g.reflection (halfAngleDirection e₁ e₂ φ) (p k)))
    ?_ (fun φ => ?_) hP h
  · refine measurable_pi_iff.2 fun i => ?_
    rcases eq_or_ne i k with rfl | hi
    · have hg₁ : Measurable (g e₁) :=
        (IsModuleTopology.continuous_of_linearMap (R := ℝ) _).measurable
      have hg₂ : Measurable (g e₂) :=
        (IsModuleTopology.continuous_of_linearMap (R := ℝ) _).measurable
      simp only [Function.update_self, LinearMap.BilinForm.reflection_apply,
        apply_halfAngleDirection_self hg h₁ h₂ h₁₂]
      simp only [halfAngleDirection_def, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [Function.update_of_ne hi]
      fun_prop
  · have hpi := measurePreserving_pi μ μ
      (f := fun i => if i = k then g.reflection (halfAngleDirection e₁ e₂ φ) else id) fun i => by
        split_ifs
        · exact (hμ i).measurePreserving_reflection _ (F.energy_halfAngleDirection hE₁ hE₂ φ)
            (apply_halfAngleDirection_self hg h₁ h₂ h₁₂ φ)
        · exact .id _
    convert hpi using 1
    ext p i
    rcases eq_or_ne i k with rfl | hi <;> simp [*]

/-- The component of a block momentum along a spatial direction avoids any measurable function
that does not change when one particle of the block is reflected. -/
private theorem ae_apply_sum_ne (hg : g.IsSymm) (hμ : ∀ i, F.IsIsotropic (μ i))
    (hE₁ : F.energy e₁ = 0) (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1)
    (h₁₂ : g e₁ e₂ = 0) {k : ι} {A : Finset ι} (hk : k ∈ A) {κ : (ι → V) → ℝ}
    (hκ : Measurable κ) (hκk : ∀ p x, κ (Function.update p k x) = κ p) :
    ∀ᵐ p ∂Measure.pi μ, g e₁ (∑ i ∈ A, p i) ≠ κ p := by
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have hg₁ : Measurable (g e₁) :=
    (IsModuleTopology.continuous_of_linearMap (R := ℝ) _).measurable
  refine F.ae_of_ae_ae_reflection hg hμ hE₁ hE₂ h₁ h₂ h₁₂ k
    (measurableSet_eq_fun (by fun_prop) hκ).compl ?_
  filter_upwards [(Measure.quasiMeasurePreserving_eval μ k).ae
    ((hμ k).ae_apply_ne_zero e₁ hE₁ h₁)] with p hp
  filter_upwards [ae_apply_reflection_ne hg h₁ h₂ h₁₂ hp (w := e₁) (by simp [h₁])
    (κ p - g e₁ (∑ i ∈ A \ {k}, p i))] with φ hφ h
  rw [Finset.sum_update_of_mem hk, hκk, map_add, hg.eq] at h
  exact hφ (by linarith)

/-- The distance of a pair of disjoint blocks avoids any measurable function that does not change
when one particle of the first block is reflected. -/
private theorem ae_pairDist_sum_ne (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (hμ : ∀ i, F.IsIsotropic (μ i))
    (hE : ∀ A : Finset ι, A.Nonempty → ∀ᵐ p ∂Measure.pi μ, F.energy (∑ i ∈ A, p i) ≠ 0)
    {m : ClusteringMeasure V} (hm : F.IsAngular m)
    (hE₁ : F.energy e₁ = 0) (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1)
    (h₁₂ : g e₁ e₂ = 0) {k : ι} {A B : Finset ι} (hk : k ∈ A) (hB : B.Nonempty)
    (hAB : Disjoint A B) {κ : (ι → V) → ℝ} (hκ : Measurable κ)
    (hκk : ∀ p v, F.energy v = 0 → κ (Function.update p k (g.reflection v (p k))) = κ p) :
    ∀ᵐ p ∂Measure.pi μ, m.pairDist (∑ i ∈ A, p i) (∑ i ∈ B, p i) ≠ κ p := by
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have hkB : k ∉ B := Finset.disjoint_left.1 hAB hk
  obtain ⟨l, hl⟩ := hB
  refine F.ae_of_ae_ae_reflection hg hμ hE₁ hE₂ h₁ h₂ h₁₂ k (measurableSet_eq_fun
    (hm.measurable_pairDist.comp (f := fun p : ι → V => (∑ i ∈ A, p i, ∑ i ∈ B, p i))
      (by fun_prop)) hκ).compl ?_
  filter_upwards [(Measure.quasiMeasurePreserving_eval μ k).ae
    ((hμ k).ae_apply_ne_zero e₁ hE₁ h₁), hE A ⟨k, hk⟩, hE B ⟨l, hl⟩,
    F.ae_apply_sum_ne hg hμ hE₁ hE₂ h₁ h₂ h₁₂ hl (measurable_const (a := (0 : ℝ))) (by simp)]
    with p hp hEA hEB hpB
  -- the energy of the first block is unchanged by the reflection
  have hEφ (φ : ℝ) : F.energy (g.reflection (halfAngleDirection e₁ e₂ φ) (p k) +
      ∑ i ∈ A \ {k}, p i) = F.energy (∑ i ∈ A, p i) := by
    rw [map_add, F.energy_reflection (F.energy_halfAngleDirection hE₁ hE₂ φ), ← map_add,
      ← Finset.sum_update_of_mem hk, Function.update_eq_self]
  simp only [Finset.sum_update_of_mem hk, Finset.sum_update_of_notMem hkB,
    hκk p _ (F.energy_halfAngleDirection hE₁ hE₂ _)]
  by_cases h : ∃ φ₀, m.pairDist (g.reflection (halfAngleDirection e₁ e₂ φ₀) (p k) +
      ∑ i ∈ A \ {k}, p i) (∑ i ∈ B, p i) = κ p
  · -- a tie fixes the opening angle
    obtain ⟨φ₀, hφ₀⟩ := h
    filter_upwards [F.ae_cosAngle_reflection_add_ne hg hs hE₁ hE₂ h₁ h₂ h₁₂ hp hpB
      (∑ i ∈ A \ {k}, p i) (F.cosAngle (g.reflection (halfAngleDirection e₁ e₂ φ₀) (p k) +
        ∑ i ∈ A \ {k}, p i) (∑ i ∈ B, p i))] with φ hφ hφκ
    exact hφ (hm.cosAngle_eq_of_pairDist_eq ((hEφ φ).trans (hEφ φ₀).symm) rfl
      (by rwa [hEφ]) hEB (hφκ.trans hφ₀.symm))
  · exact .of_forall (not_exists.1 h)

end Reflect

/-! ### No tie at any reachable state -/

variable {ι : Type*} [Fintype ι]

/-- **Genericity for isotropic measures.** Let the momentum of particle `i` be distributed by a
σ-finite isotropic measure `μ i`, let the energy of every nonempty set of particles be nonzero
almost everywhere, and let the space of spatial momenta have dimension at least two. For an angular
clustering measure and the `E` scheme, almost every tuple of momenta has the following property:
at every state reachable from it, at any cut, the pseudojets are distinct, the distances of two
different pairs are distinct, and no pair distance equals a beam distance. -/
theorem ae_isPairTieFree_of_isIsotropic (hg : g.IsSymm)
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) {m : ClusteringMeasure V}
    (hm : F.IsAngular m) (μ : ι → Measure V) [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, F.IsIsotropic (μ i))
    (hE : ∀ A : Finset ι, A.Nonempty → ∀ᵐ p ∂Measure.pi μ, F.energy (∑ i ∈ A, p i) ≠ 0) :
    ∀ᵐ p ∂Measure.pi μ, ∀ (yCut : WithTop ℝ) (t : ClusterState V),
      ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (Finset.univ.val.map p)) t →
        t.pseudojets.Nodup ∧ IsPairTieFree m ⊤ t.pseudojets := by
  classical
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have hs := F.apply_spatialPart_self_nonpos hneg
  obtain ⟨e₁, e₂, hE₁, hE₂, h₁, h₂, h₁₂⟩ := F.exists_orthonormal_pair hneg hdim
  have hg₁ : Measurable (g e₁) :=
    (IsModuleTopology.continuous_of_linearMap (R := ℝ) _).measurable
  -- the total momenta of disjoint blocks are distinct
  have hne : ∀ᵐ p ∂Measure.pi μ, ∀ A B : Finset ι, A.Nonempty → Disjoint A B →
      ∑ i ∈ A, p i ≠ ∑ i ∈ B, p i := by
    refine ae_all_iff.2 fun A => ae_all_iff.2 fun B => ae_all_iff.2 fun ⟨k, hk⟩ =>
      ae_all_iff.2 fun hAB => ?_
    filter_upwards [F.ae_apply_sum_ne hg hμ hE₁ hE₂ h₁ h₂ h₁₂ hk
      (κ := fun p => g e₁ (∑ i ∈ B, p i)) (by fun_prop) fun p x => by
        rw [Finset.sum_update_of_notMem (Finset.disjoint_left.1 hAB hk)]] with p hp h
    exact hp (congrArg (g e₁) h)
  -- the first block of the pair is disjoint from both blocks of the other pair
  have hpair : ∀ᵐ p ∂Measure.pi μ, ∀ A B C D : Finset ι, A.Nonempty → B.Nonempty → Disjoint A B →
      Disjoint A C → Disjoint A D → m.pairDist (∑ i ∈ A, p i) (∑ i ∈ B, p i) ≠
        m.pairDist (∑ i ∈ C, p i) (∑ i ∈ D, p i) := by
    refine ae_all_iff.2 fun A => ae_all_iff.2 fun B => ae_all_iff.2 fun C => ae_all_iff.2 fun D =>
      ae_all_iff.2 fun ⟨k, hk⟩ => ae_all_iff.2 fun hB => ae_all_iff.2 fun hAB =>
      ae_all_iff.2 fun hAC => ae_all_iff.2 fun hAD => ?_
    exact F.ae_pairDist_sum_ne hg hs hμ hE hm hE₁ hE₂ h₁ h₂ h₁₂ hk hB hAB
      (hm.measurable_pairDist.comp (f := fun p : ι → V => (∑ i ∈ C, p i, ∑ i ∈ D, p i))
        (by fun_prop)) fun p v _ => by
        simp only [Finset.sum_update_of_notMem (Finset.disjoint_left.1 hAC hk),
          Finset.sum_update_of_notMem (Finset.disjoint_left.1 hAD hk)]
  have hbeam : ∀ᵐ p ∂Measure.pi μ, ∀ A B C : Finset ι, A.Nonempty → B.Nonempty → Disjoint A B →
      m.pairDist (∑ i ∈ A, p i) (∑ i ∈ B, p i) ≠ m.beamDist (∑ i ∈ C, p i) := by
    refine ae_all_iff.2 fun A => ae_all_iff.2 fun B => ae_all_iff.2 fun C =>
      ae_all_iff.2 fun ⟨k, hk⟩ => ae_all_iff.2 fun hB => ae_all_iff.2 fun hAB => ?_
    refine F.ae_pairDist_sum_ne hg hs hμ hE hm hE₁ hE₂ h₁ h₂ h₁₂ hk hB hAB
      (hm.measurable_beamDist.comp (f := fun p : ι → V => ∑ i ∈ C, p i) (by fun_prop))
      fun p v hv => hm.beamDist_eq_of_energy_eq ?_
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i k with rfl | hi <;> simp [F.energy_reflection hv, *]
  filter_upwards [hne, hpair, hbeam] with p hne hpair hbeam yCut t ht
  obtain ⟨I, -, P, hP⟩ := exists_finpartition_pseudojets_of_reflTransGen_clusterStep_eScheme p ht
  have hdisj {A B : Finset ι} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
      Disjoint A B := P.disjoint hA hB hAB
  -- a pair of pseudojets is the pair of sums over two different blocks
  have hblocks {a b : V} {r : Multiset V} (h : a ::ₘ b ::ₘ r = t.pseudojets) :
      ∃ A ∈ P.parts, ∃ B ∈ P.parts, A ≠ B ∧ ∑ i ∈ A, p i = a ∧ ∑ i ∈ B, p i = b := by
    obtain ⟨A, B, T, hT, hA, hB, -⟩ :=
      Multiset.exists_cons_cons_eq_of_cons_cons_eq_map (h.trans hP.symm)
    have hnd := hT ▸ P.parts.nodup
    refine ⟨A, ?_, B, ?_, ?_, hA, hB⟩
    · rw [← Finset.mem_val, ← hT]; simp
    · rw [← Finset.mem_val, ← hT]; simp
    · rintro rfl
      simp at hnd
  refine ⟨?_, fun a b c d r r' hr hr' _ heq => ?_, fun a b r hr _ c hc => ?_⟩
  · rw [← hP]
    refine Multiset.Nodup.map_on (fun A hA B hB h => ?_) P.parts.nodup
    by_contra hAB
    exact hne A B (P.nonempty_of_mem_parts hA) (hdisj hA hB hAB) h
  · obtain ⟨A, hA, B, hB, hAB, rfl, rfl⟩ := hblocks hr
    obtain ⟨C, hC, D, hD, hCD, rfl, rfl⟩ := hblocks hr'
    have hA0 := P.nonempty_of_mem_parts hA
    have hB0 := P.nonempty_of_mem_parts hB
    by_cases hA' : A = C ∨ A = D
    · by_cases hB' : B = C ∨ B = D
      · rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> simp_all [Sym2.eq_swap]
      · obtain ⟨hBC, hBD⟩ := not_or.1 hB'
        rw [m.pairDist_comm] at heq
        exact absurd heq (hpair B A C D hB0 hA0 (hdisj hB hA hAB.symm) (hdisj hB hC hBC)
          (hdisj hB hD hBD))
    · obtain ⟨hAC, hAD⟩ := not_or.1 hA'
      exact absurd heq (hpair A B C D hA0 hB0 (hdisj hA hB hAB) (hdisj hA hC hAC)
        (hdisj hA hD hAD))
  · obtain ⟨A, hA, B, hB, hAB, rfl, rfl⟩ := hblocks hr
    obtain ⟨C, -, rfl⟩ := Multiset.mem_map.1 (hP ▸ hc)
    exact hbeam A B C (P.nonempty_of_mem_parts hA) (P.nonempty_of_mem_parts hB) (hdisj hA hB hAB)

/-- **Genericity in all momenta.** For an angular clustering measure and the `E` scheme, in at
least two spatial dimensions, almost every tuple of momenta with respect to additive Haar measure
has no tied pair distance at any reachable state and at any cut. -/
theorem ae_isPairTieFree (hg : g.IsSymm)
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) {m : ClusteringMeasure V}
    (hm : F.IsAngular m) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂Measure.pi fun _ : ι => μ, ∀ (yCut : WithTop ℝ) (t : ClusterState V),
      ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (Finset.univ.val.map p)) t →
        t.pseudojets.Nodup ∧ IsPairTieFree m ⊤ t.pseudojets := by
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.toContinuousSMul ℝ V
  have := IsModuleTopology.t2Space_of_finite_real V
  have := IsModuleTopology.sigmaCompactSpace_of_finite_real V
  refine F.ae_isPairTieFree_of_isIsotropic hg hneg hdim hm (fun _ => μ)
    (fun _ => F.isIsotropic_of_isAddHaarMeasure μ) fun A ⟨k, hk⟩ => ?_
  have hf : F.energy ∘ₗ ∑ i ∈ A, LinearMap.proj (R := ℝ) (φ := fun _ : ι => V) i ≠ 0 := fun h => by
    classical
    have := LinearMap.congr_fun h (Pi.single k F.n)
    simp [Pi.single_apply, hk, -energy_n, F.energy_n_pos.ne'] at this
  filter_upwards [LinearMap.ae_apply_ne_zero (Measure.pi fun _ : ι => μ) hf] with p hp
  simpa [LinearMap.sum_apply] using hp

/-- **Genericity at fixed masses.** For an angular clustering measure and the `E` scheme, in at
least two spatial dimensions and for any fixed masses, almost every tuple of spatial momenta with
respect to additive Haar measure has no tied pair distance at any reachable state and at any cut,
when each particle carries the energy `√(m_i² + |x_i|²)`. -/
theorem ae_isPairTieFree_onShell (hg : g.IsSymm)
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) {m : ClusteringMeasure V}
    (hm : F.IsAngular m) (mass : ι → ℝ) (μ : Measure (LinearMap.ker F.energy))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ∀ (yCut : WithTop ℝ) (t : ClusterState V),
      ReflTransGen (ClusterStep m (eScheme V) yCut)
          (.init (Finset.univ.val.map fun i => F.onShell (mass i) (x i))) t →
        t.pseudojets.Nodup ∧ IsPairTieFree m ⊤ t.pseudojets := by
  have := IsModuleTopology.secondCountableTopology_of_finite_real V
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.toContinuousSMul ℝ V
  have := IsModuleTopology.t2Space_of_finite_real V
  have : IsModuleTopology ℝ (LinearMap.ker F.energy) := isModuleTopologyOfFiniteDimensional
  have := IsModuleTopology.sigmaCompactSpace_of_finite_real (LinearMap.ker F.energy)
  have (i : ι) := F.sigmaFinite_map_onShell (mass i) μ
  have hP (i : ι) : Measurable fun x : LinearMap.ker F.energy => F.onShell (mass i) x := by
    fun_prop
  have hiso (i : ι) := F.isIsotropic_map_onShell hg (mass i) μ
  have hmap := Measure.pi_map_pi (μ := fun _ : ι => μ) fun i => (hP i).aemeasurable
  have hpi : Measurable fun (x : ι → LinearMap.ker F.energy) i => F.onShell (mass i) (x i) :=
    measurable_pi_iff.2 fun i => (hP i).comp (measurable_pi_apply i)
  obtain ⟨e₁, -, hE₁, -, h₁, -⟩ := F.exists_orthonormal_pair hneg hdim
  refine ae_of_ae_map hpi.aemeasurable (hmap ▸ F.ae_isPairTieFree_of_isIsotropic hg hneg hdim hm _
    hiso fun A ⟨k, hk⟩ => ?_)
  have hm0 : MeasurableSet {p : ι → V | F.energy (∑ i ∈ A, p i) ≠ 0} :=
    (measurableSet_eq_fun (F.continuous_energy.measurable.comp
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)) measurable_const).compl
  rw [← hmap, ae_map_iff hpi.aemeasurable hm0]
  have hf : (g e₁).domRestrict (LinearMap.ker F.energy) ≠ 0 := fun h => by
    have := LinearMap.congr_fun h ⟨e₁, hE₁⟩
    simp [h₁] at this
  filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) k).ae
    (LinearMap.ae_apply_ne_zero μ hf)] with x hx
  have hxs : F.spatialPart (x k) = x k :=
    F.spatialPart_eq_self_iff.2 (F.energy_eq_zero_iff.1 (x k).property)
  have hx0 : F.spatialPart (x k) ≠ 0 := fun h => hx <| by
    rw [LinearMap.domRestrict_apply, ← hxs, h, map_zero]
  rw [map_sum]
  refine (Finset.sum_pos' (fun i _ => ?_) ⟨k, hk, ?_⟩).ne'
  · simp
  · rw [energy_onShell]
    have := (F.spatialNorm_pos_iff (x k)).2 (hneg _ hx0)
    positivity

/-! ### The jets of almost every input -/

/-- For an angular clustering measure and the `E` scheme, in at least two spatial dimensions, the
jets do not depend on the history for almost every tuple of momenta: at any cut, every history
ending in a terminal state ends with the jets `jets m (eScheme V) yCut`. -/
theorem ae_jets_eq (hg : g.IsSymm)
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) {m : ClusteringMeasure V}
    (hm : F.IsAngular m) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂Measure.pi fun _ : ι => μ, ∀ (yCut : WithTop ℝ) (t : ClusterState V),
      ReflTransGen (ClusterStep m (eScheme V) yCut) (.init (Finset.univ.val.map p)) t →
        t.IsTerminal → t.jets = jets m (eScheme V) yCut (Finset.univ.val.map p) := by
  filter_upwards [F.ae_isPairTieFree hg hneg hdim hm μ] with p hp yCut t ht hterm
  exact (jets_eq_of_isPairTieFree (fun u hu => (hp yCut u hu).2.anti le_top) ht hterm).symm

/-- For an angular clustering measure and the `E` scheme, in at least two spatial dimensions and
for any fixed masses, the jets do not depend on the history for almost every tuple of spatial
momenta. -/
theorem ae_jets_eq_onShell (hg : g.IsSymm)
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) {m : ClusteringMeasure V}
    (hm : F.IsAngular m) (mass : ι → ℝ) (μ : Measure (LinearMap.ker F.energy))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ∀ (yCut : WithTop ℝ) (t : ClusterState V),
      ReflTransGen (ClusterStep m (eScheme V) yCut)
          (.init (Finset.univ.val.map fun i => F.onShell (mass i) (x i))) t →
        t.IsTerminal → t.jets =
          jets m (eScheme V) yCut (Finset.univ.val.map fun i => F.onShell (mass i) (x i)) := by
  filter_upwards [F.ae_isPairTieFree_onShell hg hneg hdim hm mass μ] with x hx yCut t ht hterm
  exact (jets_eq_of_isPairTieFree (fun u hu => (hx yCut u hu).2.anti le_top) ht hterm).symm

end Topology

end Frame

end EpsilonEridani.QFT.Jets
