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

Local integrable bounds on the position-space profiles of the off-forward quark operator give
joint continuity of its momentum-space helicity matrix on the physical domain. In particular,
this supplies the transfer continuity required for forward reduction, even if the bounds
deteriorate as the skewness approaches an excluded endpoint. The Fourier phase and normalization
are those of `regularQuarkCorrelator`, following Meissner, Metz and Schlegel, JHEP 08 (2009) 056,
Eq. (3.1).
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector Fermion LightFront Filter Topology
open scoped InnerProductSpace Matrix.Norms.Elementwise

/-- The light-front Fourier integral is continuous within a parameter set when the momenta and
almost every position-space value of the profile vary continuously, and an integrable function
dominates the profiles locally in that set. -/
theorem continuousWithinAt_lightFrontFourier {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X} {a : X} {kPlus : X → ℝ} {kT : X → Transverse}
    {Φ : X → ℝ × Transverse → ℂ} {bound : ℝ × Transverse → ℝ}
    (hkPlus : ContinuousWithinAt kPlus s a) (hkT : ContinuousWithinAt kT s a)
    (hΦ : ∀ᶠ y in 𝓝[s] a, AEStronglyMeasurable (Φ y))
    (hBound : ∀ᶠ y in 𝓝[s] a, ∀ᵐ z, ‖Φ y z‖ ≤ bound z) (hb : Integrable bound)
    (hCont : ∀ᵐ z, ContinuousWithinAt (Φ · z) s a) :
    ContinuousWithinAt (fun y => lightFrontFourier (kPlus y) (kT y) (Φ y)) s a := by
  let phase (y : X) (z : ℝ × Transverse) : ℂ :=
    Complex.exp (↑(kPlus y * z.1 - ⟪kT y, z.2⟫_ℝ) * Complex.I)
  simp only [lightFrontFourier_def]
  refine continuousWithinAt_of_dominated (F := fun y z => phase y z * Φ y z) ?_ ?_ hb ?_
  · filter_upwards [hΦ] with y hy
    have hc : Continuous (phase y) := by
      dsimp [phase]
      fun_prop
    exact hc.aestronglyMeasurable.mul hy
  · filter_upwards [hBound] with y hy
    filter_upwards [hy] with z hz
    simpa only [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hz
  · filter_upwards [hCont] with z hz
    have hc : ContinuousWithinAt (phase · z) s a := by
      dsimp [phase]
      fun_prop
    exact hc.mul hz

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

/-- An operator-defined quark helicity matrix is regular if the average hadron plus momentum
varies continuously on the physical domain. At each physical kinematic point, each light-front
profile must be continuous in the parameters for almost every separation and locally dominated
by an integrable bound. The bound may depend on the kinematic point and the helicity entry. -/
theorem regularity_regularQuarkCorrelatorMatrix [Fintype ι] [Fintype κ]
    (hIntegrable : ∀ K i j, Integrable (profile K i j))
    (hPlus : ContinuousOn avgPlus physical)
    (hCont : ∀ a ∈ physical, ∀ i j, ∀ᵐ z,
      ContinuousWithinAt (fun b => profileFamily b i j z) physical a)
    (hBound : ∀ a ∈ physical, ∀ i j, ∃ bound : ℝ × Transverse → ℝ,
      Integrable bound ∧ ∀ᶠ b in 𝓝[physical] a, ∀ᵐ z, ‖profileFamily b i j z‖ ≤ bound z) :
    Regularity (fun K => regularQuarkCorrelatorMatrix W ρ ψ A f L Λ
      (v K) (u K) (hIntegrable K) K.x K.kT) := by
  refine regularity_matrix_iff.mpr fun i j => Regularity.of_continuousOn fun a ha => ?_
  simp only [regularQuarkCorrelatorMatrix_apply, regularQuarkCorrelator_def]
  obtain ⟨bound, hb, hbd⟩ := hBound a ha i j
  have hkPlus : ContinuousWithinAt (fun b : Args => b.1 * avgPlus b) physical a :=
    continuous_fst.continuousWithinAt.mul (hPlus a ha)
  have hkT : ContinuousWithinAt (fun b : Args => b.2.2.1) physical a := by fun_prop
  exact continuousWithinAt_const.mul
    (continuousWithinAt_lightFrontFourier hkPlus hkT
      (.of_forall fun b => (hIntegrable (fromArgs b) i j).aestronglyMeasurable)
      hbd hb (hCont a ha i j))

/-- Quark helicity matrices from jointly continuous profiles with a common compact support in
the light-front separation are regular. This applies when a compact cutoff in the separation
is used and the resulting profiles vary continuously over the physical domain. -/
theorem regularity_regularQuarkCorrelatorMatrix_of_compact_support [Fintype ι] [Fintype κ]
    (hIntegrable : ∀ K i j, Integrable (profile K i j))
    (hPlus : ContinuousOn avgPlus physical)
    {support : Set (ℝ × Transverse)} (hCompact : IsCompact support)
    (hCont : ∀ i j, ContinuousOn (fun q : Args × (ℝ × Transverse) =>
      profileFamily q.1 i j q.2) (physical ×ˢ Set.univ))
    (hSupport : ∀ a ∈ physical, ∀ i j z, z ∉ support → profileFamily a i j z = 0) :
    Regularity (fun K => regularQuarkCorrelatorMatrix W ρ ψ A f L Λ
      (v K) (u K) (hIntegrable K) K.x K.kT) := by
  refine regularity_matrix_iff.mpr fun i j => Regularity.of_continuousOn ?_
  simp only [regularQuarkCorrelatorMatrix_apply, regularQuarkCorrelator_def, lightFrontFourier_def]
  let phase (a : Args) (z : ℝ × Transverse) : ℂ :=
    Complex.exp (↑(a.1 * avgPlus a * z.1 - ⟪a.2.2.1, z.2⟫_ℝ) * Complex.I)
  have hPlus' : ContinuousOn (fun q : Args × (ℝ × Transverse) => avgPlus q.1)
      (physical ×ˢ Set.univ) :=
    hPlus.comp continuous_fst.continuousOn fun _ hq => hq.1
  have hPhase : ContinuousOn (fun q : Args × (ℝ × Transverse) => phase q.1 q.2)
      (physical ×ˢ Set.univ) := by
    dsimp only [phase]
    fun_prop
  refine continuousOn_const.mul (continuousOn_integral_of_compact_support
    (f := fun a z => phase a z * profileFamily a i j z) hCompact (hPhase.mul (hCont i j)) ?_)
  intro a z ha hz
  simp only [hSupport a ha i j z hz, mul_zero]

end EpsilonEridani.Particles.Parton.GTMD
