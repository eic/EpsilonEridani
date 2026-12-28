/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Regularity

/-!
# Regularity from light-front profiles

If the average hadron plus momentum and the position-space profiles vary continuously over the
physical domain, local integrable bounds give joint continuity of the momentum-space quark
helicity matrix. Continuity of the profiles in the dominated criterion is required for almost
every separation. Joint profile continuity and locally common compact support in the separation
supply these bounds. Both criteria give GTMD regularity, including the transfer continuity at
zero required for forward reduction. The Fourier phase and normalization are those of
`regularQuarkCorrelator`, following Meissner, Metz and Schlegel, JHEP 08 (2009) 056, Eq. (3.1).
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion LightFront Filter Topology
open scoped Matrix.Norms.Elementwise

variable {Flavor H C G ι κ : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor) (L : TMD.LinkPath) (Λ : ℝ)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

local notation "Args" => (ℝ × ℝ × Transverse × Transverse)
local notation "physical" =>
  (Set.ofPred fun a : Args => |Prod.fst a| ≤ 1 ∧ |Prod.fst (Prod.snd a)| < 1)
local notation "fromArgs" => (fun a : Args => Kinematics.mk (Prod.fst a) (Prod.fst (Prod.snd a))
  (Prod.fst (Prod.snd (Prod.snd a))) (Prod.snd (Prod.snd (Prod.snd a))))

variable {p p' : Kinematics → Lorentz.Vector}
  (v : ∀ K, ι → MomentumEigenstate T (p' K)) (u : ∀ K, κ → MomentumEigenstate T (p K))

local notation "profile" => (fun (K : Kinematics) i j =>
  quarkLightFrontProfile W ρ ψ A f L Λ (v K i) (u K j))
local notation "profileFamily" => (fun (a : Args) i j => profile (fromArgs a) i j)
local notation "avgPlus" => (fun (a : Args) =>
  plusComponent ((2⁻¹ : ℝ) • (p (fromArgs a) + p' (fromArgs a))))

/-- The quark helicity matrix is jointly continuous on the physical domain if the average
hadron plus momentum is continuous there and each light-front profile is almost everywhere
continuous in the kinematics and locally integrably dominated. The bound may depend on the
kinematic point and the helicity entry. -/
theorem continuousOn_regularQuarkCorrelatorMatrix
    (hIntegrable : ∀ K i j, Integrable (profile K i j))
    (hPlus : ContinuousOn avgPlus physical)
    (hCont : ∀ a ∈ physical, ∀ i j, ∀ᵐ z,
      ContinuousWithinAt (fun b => profileFamily b i j z) physical a)
    (hBound : ∀ a ∈ physical, ∀ i j, ∃ bound : ℝ × Transverse → ℝ,
      Integrable bound ∧ ∀ᶠ b in 𝓝[physical] a, ∀ᵐ z, ‖profileFamily b i j z‖ ≤ bound z) :
    ContinuousOn (fun a : Args => regularQuarkCorrelatorMatrix W ρ ψ A f L Λ
      (v (fromArgs a)) (u (fromArgs a)) (hIntegrable (fromArgs a)) a.1 a.2.2.1) physical := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j a ha => ?_
  simp only [regularQuarkCorrelatorMatrix_apply, regularQuarkCorrelator_def]
  obtain ⟨bound, hb, hbd⟩ := hBound a ha i j
  have hkPlus : ContinuousWithinAt (fun b : Args => b.1 * avgPlus b) physical a :=
    continuous_fst.continuousWithinAt.mul (hPlus a ha)
  have hkT : ContinuousWithinAt (fun b : Args => b.2.2.1) physical a := by fun_prop
  exact continuousWithinAt_const.mul
    (tendsto_lightFrontFourier hkPlus hkT
      (.of_forall fun b => (hIntegrable (fromArgs b) i j).aestronglyMeasurable)
      hbd hb (hCont a ha i j))

/-- If the average hadron plus momentum is continuous on the physical domain and the profiles
are jointly continuous in kinematics and separation there, the quark helicity matrix is jointly
continuous on the physical domain provided the profiles are locally supported in a common compact
set of separations. The set may depend on the kinematic point and the helicity entry. -/
theorem continuousOn_regularQuarkCorrelatorMatrix_of_compact_support
    (hIntegrable : ∀ K i j, Integrable (profile K i j))
    (hPlus : ContinuousOn avgPlus physical)
    (hCont : ∀ i j, ContinuousOn (fun q : Args × (ℝ × Transverse) =>
      profileFamily q.1 i j q.2) (physical ×ˢ Set.univ))
    (hSupport : ∀ a ∈ physical, ∀ i j, ∃ S : Set (ℝ × Transverse), IsCompact S ∧
      ∀ᶠ b in 𝓝[physical] a, ∀ z ∉ S, profileFamily b i j z = 0) :
    ContinuousOn (fun a : Args => regularQuarkCorrelatorMatrix W ρ ψ A f L Λ
      (v (fromArgs a)) (u (fromArgs a)) (hIntegrable (fromArgs a)) a.1 a.2.2.1) physical := by
  refine continuousOn_regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u hIntegrable hPlus ?_ ?_
  · intro a ha i j
    exact ae_of_all _ fun z => ((hCont i j).comp (Continuous.prodMk_left z).continuousOn
      (fun _ hb => ⟨hb, Set.mem_univ _⟩)) a ha
  · intro a ha i j
    obtain ⟨S, hS, hzero⟩ := hSupport a ha i j
    have hJoint : ContinuousOn (fun q : Args × (ℝ × Transverse) =>
        profileFamily q.1 i j q.2) (physical ×ˢ S) :=
      (hCont i j).mono (Set.prod_mono_right (Set.subset_univ S))
    obtain ⟨U, hU, hClose⟩ := hS.mem_uniformity_of_prod
      (f := fun b z => profileFamily b i j z) hJoint ha
      (Metric.dist_mem_uniformity (zero_lt_one : (0 : ℝ) < 1))
    refine ⟨S.indicator (fun z => ‖profileFamily a i j z‖ + 1), ?_, ?_⟩
    · exact (((hIntegrable (fromArgs a) i j).norm.integrableOn).add
        (integrableOn_const hS.measure_ne_top)).integrable_indicator hS.measurableSet
    · filter_upwards [hU, hzero] with b hb hz
      refine ae_of_all _ fun z => ?_
      by_cases hmem : z ∈ S
      · rw [Set.indicator_of_mem hmem]
        have hdist : dist (profileFamily b i j z) (profileFamily a i j z) < 1 := hClose b hb z hmem
        rw [dist_eq_norm] at hdist
        rw [add_comm ‖profileFamily a i j z‖ 1]
        exact (norm_le_norm_sub_add _ _).trans (add_le_add hdist.le le_rfl)
      · simp only [Set.indicator_of_notMem hmem, hz z hmem, norm_zero, le_refl]

/-- Joint continuity from continuously varying average hadron plus momentum and locally
dominated, almost everywhere continuously varying profiles gives GTMD regularity. -/
theorem regularity_regularQuarkCorrelatorMatrix [Fintype ι] [Fintype κ]
    (hIntegrable : ∀ K i j, Integrable (profile K i j))
    (hPlus : ContinuousOn avgPlus physical)
    (hCont : ∀ a ∈ physical, ∀ i j, ∀ᵐ z,
      ContinuousWithinAt (fun b => profileFamily b i j z) physical a)
    (hBound : ∀ a ∈ physical, ∀ i j, ∃ bound : ℝ × Transverse → ℝ,
      Integrable bound ∧ ∀ᶠ b in 𝓝[physical] a, ∀ᵐ z, ‖profileFamily b i j z‖ ≤ bound z) :
    Regularity (fun K => regularQuarkCorrelatorMatrix W ρ ψ A f L Λ
      (v K) (u K) (hIntegrable K) K.x K.kT) :=
  Regularity.of_continuousOn
    (continuousOn_regularQuarkCorrelatorMatrix W ρ ψ A f L Λ v u hIntegrable hPlus hCont hBound)

/-- Continuous average hadron plus momentum and jointly continuous profiles with locally
common compact support in the separation give GTMD regularity on the physical domain. -/
theorem regularity_regularQuarkCorrelatorMatrix_of_compact_support [Fintype ι] [Fintype κ]
    (hIntegrable : ∀ K i j, Integrable (profile K i j))
    (hPlus : ContinuousOn avgPlus physical)
    (hCont : ∀ i j, ContinuousOn (fun q : Args × (ℝ × Transverse) =>
      profileFamily q.1 i j q.2) (physical ×ˢ Set.univ))
    (hSupport : ∀ a ∈ physical, ∀ i j, ∃ S : Set (ℝ × Transverse), IsCompact S ∧
      ∀ᶠ b in 𝓝[physical] a, ∀ z ∉ S, profileFamily b i j z = 0) :
    Regularity (fun K => regularQuarkCorrelatorMatrix W ρ ψ A f L Λ
      (v K) (u K) (hIntegrable K) K.x K.kT) :=
  Regularity.of_continuousOn
    (continuousOn_regularQuarkCorrelatorMatrix_of_compact_support W ρ ψ A f L Λ v u
      hIntegrable hPlus hCont hSupport)

end EpsilonEridani.Particles.Parton.GTMD
