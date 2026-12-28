/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Particles.Parton.Species
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Measurable
public import Physlib.Relativity.Causality.CausallyFollows
public import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Measurable configurations of labelled particles

A configuration is an indexed tuple of four-momenta and particle labels, with variable
multiplicity. Distinct slots can carry the same momentum and label. Parton configurations
carry a parton species and a colour label at every slot. Hadron configurations use the same
construction with hadron labels.

The measurable space is the disjoint union of the finite product spaces, using the Borel
σ-algebra on the four-momenta and the measurable space of the labels. For discrete labels this
is the product of the Borel and discrete σ-algebras at each slot. TauCeti's
`measurable_sigma_iff` reduces measurability on configurations to measurability at fixed
multiplicity.

The on-shell configurations are a measurable subset when the mass assigned to each label is
measurable. Their total momentum is future causal. Lorentz transformations act on the
momenta, preserve the invariant mass, and preserve the on-shell subset if orthochronous.
-/

public section

open MeasureTheory
open scoped Lorentz.Vector

namespace EpsilonEridani.Particles

/-- Finite indexed configurations with four-momenta and labels of type `Label`. -/
abbrev ParticleConfiguration (Label : Type*) : Type _ :=
  Σ n : ℕ, Fin n → Lorentz.Vector 3 × Label

/-- Parton configurations with quark flavours in `Flavor` and colour labels in `Color`. -/
abbrev PartonConfiguration (Flavor : Type) (Color : Type*) :=
  ParticleConfiguration (Parton.Species Flavor × Color)

namespace ParticleConfiguration

variable {Label : Type*}

/-- The four-momentum at the given slot. -/
def momentum (c : ParticleConfiguration Label) (i : Fin c.1) : Lorentz.Vector 3 := (c.2 i).1

/-- The particle label at the given slot. -/
def label (c : ParticleConfiguration Label) (i : Fin c.1) : Label := (c.2 i).2

@[simp]
theorem momentum_mk {n : ℕ} (p : Fin n → Lorentz.Vector 3 × Label) (i : Fin n) :
    momentum (⟨n, p⟩ : ParticleConfiguration Label) i = (p i).1 := (rfl)

@[simp]
theorem label_mk {n : ℕ} (p : Fin n → Lorentz.Vector 3 × Label) (i : Fin n) :
    label (⟨n, p⟩ : ParticleConfiguration Label) i = (p i).2 := (rfl)

/-- The total four-momentum, summing over all slots with their multiplicities. -/
def totalMomentum (c : ParticleConfiguration Label) : Lorentz.Vector 3 := ∑ i, c.momentum i

theorem totalMomentum_def (c : ParticleConfiguration Label) :
    c.totalMomentum = ∑ i, c.momentum i := (rfl)

/-- The Minkowski square of the total momentum. -/
noncomputable def invariantMassSq (c : ParticleConfiguration Label) : ℝ :=
  ⟪c.totalMomentum, c.totalMomentum⟫ₘ

theorem invariantMassSq_def (c : ParticleConfiguration Label) :
    c.invariantMassSq = ⟪c.totalMomentum, c.totalMomentum⟫ₘ := (rfl)

/-- The invariant mass of the configuration, taking the nonnegative square root. -/
noncomputable def invariantMass (c : ParticleConfiguration Label) : ℝ := √c.invariantMassSq

theorem invariantMass_def (c : ParticleConfiguration Label) :
    c.invariantMass = √c.invariantMassSq := (rfl)

/-- Every slot lies on the nonnegative-energy mass shell specified by its label. -/
def IsOnShell (m : Label → ℝ) (c : ParticleConfiguration Label) : Prop :=
  ∀ i, ⟪c.momentum i, c.momentum i⟫ₘ = (m (c.label i)) ^ 2 ∧
    0 ≤ (c.momentum i).timeComponent

theorem isOnShell_iff (m : Label → ℝ) (c : ParticleConfiguration Label) :
    c.IsOnShell m ↔ ∀ i, ⟪c.momentum i, c.momentum i⟫ₘ = (m (c.label i)) ^ 2 ∧
      0 ≤ (c.momentum i).timeComponent := (Iff.rfl)

/-- On-shell momenta with nonnegative energy sum to a future causal momentum. -/
theorem IsOnShell.causallyFollows_totalMomentum {m : Label → ℝ}
    {c : ParticleConfiguration Label} (h : c.IsOnShell m) :
    Lorentz.Vector.causallyFollows 0 c.totalMomentum := by
  rw [totalMomentum_def]
  apply Finset.sum_induction _ (fun v => Lorentz.Vector.causallyFollows 0 v)
  · exact fun _ _ => Lorentz.Vector.causallyFollows_zero_add_of_causallyFollows
  · exact Lorentz.Vector.causallyFollows_zero_iff.mpr (by simp)
  · intro i _
    obtain ⟨hsq, ht⟩ := h i
    exact Lorentz.Vector.causallyFollows_zero_iff.mpr ⟨hsq ▸ sq_nonneg (m (c.label i)), ht⟩

/-- The invariant mass of an on-shell configuration squares to its total Minkowski square. -/
theorem IsOnShell.invariantMass_sq {m : Label → ℝ} {c : ParticleConfiguration Label}
    (h : c.IsOnShell m) : c.invariantMass ^ 2 = c.invariantMassSq := by
  rw [invariantMass_def]
  exact Real.sq_sqrt (Lorentz.Vector.causallyFollows_zero_iff.mp h.causallyFollows_totalMomentum).1

/-- Assemble a configuration from labels and spatial momenta by setting each energy to
the nonnegative on-shell energy of its particle. -/
noncomputable def ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) : ParticleConfiguration Label :=
  ⟨n, fun i => (onShellMomentum (m (l i)) (p i), l i)⟩

theorem ofSpatialMomenta_def {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) :
    ofSpatialMomenta m l p = ⟨n, fun i => (onShellMomentum (m (l i)) (p i), l i)⟩ := (rfl)

@[simp]
theorem isOnShell_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) : (ofSpatialMomenta m l p).IsOnShell m := by
  simp [isOnShell_iff, ofSpatialMomenta_def, onShellEnergy_nonneg]

/-- Every on-shell configuration is recovered from its labels and spatial momenta. -/
theorem IsOnShell.ofSpatialMomenta_eq {m : Label → ℝ} {c : ParticleConfiguration Label}
    (h : c.IsOnShell m) :
    ofSpatialMomenta m c.label (fun i => (c.momentum i).spatialPart) = c := by
  obtain ⟨n, p⟩ := c
  rw [ofSpatialMomenta_def]
  apply congrArg (Sigma.mk n)
  funext i
  exact Prod.ext (onShellMomentum_spatialPart_of_timeComponent_nonneg (h i).1 (h i).2) rfl

section Measurable

variable [MeasurableSpace Label]

/-- The number of particles in a configuration is measurable. -/
@[fun_prop]
theorem measurable_multiplicity : Measurable (Sigma.fst : ParticleConfiguration Label → ℕ) :=
  TauCeti.measurable_sigma_iff.mpr fun _ => measurable_const

/-- The total four-momentum is measurable across all multiplicities. -/
@[fun_prop]
theorem measurable_totalMomentum :
    Measurable (totalMomentum : ParticleConfiguration Label → Lorentz.Vector 3) := by
  refine TauCeti.measurable_sigma_iff.mpr fun n => ?_
  simp only [totalMomentum_def, momentum_mk]
  exact Finset.measurable_sum (M := Lorentz.Vector 3) Finset.univ fun i _ =>
    measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n => Lorentz.Vector 3 × Label) i)

/-- The invariant mass squared is a measurable configuration observable. -/
@[fun_prop]
theorem measurable_invariantMassSq :
    Measurable (invariantMassSq : ParticleConfiguration Label → ℝ) := by
  simpa only [← invariantMassSq_def] using
    (measurable_totalMomentum (Label := Label)).minkowskiProduct measurable_totalMomentum

/-- The invariant mass is a measurable configuration observable. -/
@[fun_prop]
theorem measurable_invariantMass :
    Measurable (invariantMass : ParticleConfiguration Label → ℝ) := by
  simpa only [Function.comp_def, ← invariantMass_def] using
    Real.continuous_sqrt.measurable.comp (measurable_invariantMassSq (Label := Label))

/-- The on-shell configurations form a measurable set. For discrete labels any mass assignment
is measurable. -/
theorem measurableSet_isOnShell {m : Label → ℝ} (hm : Measurable m) :
    MeasurableSet {c : ParticleConfiguration Label | c.IsOnShell m} := by
  refine TauCeti.measurableSet_sigma_iff.mpr fun n => ?_
  simp only [Set.preimage_ofPred_eq, isOnShell_iff, momentum_mk, label_mk, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hp : Measurable (fun p : Fin n → Lorentz.Vector 3 × Label => (p i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have hl : Measurable (fun p : Fin n → Lorentz.Vector 3 × Label => m (p i).2) :=
    hm.comp (measurable_snd.comp (measurable_pi_apply i))
  exact (measurableSet_eq_fun (hp.minkowskiProduct hp) (hl.pow_const 2)).inter
    (measurableSet_le measurable_const (Lorentz.Vector.measurable_timeComponent.comp hp))

/-- Assembling an on-shell configuration at fixed multiplicity is jointly measurable in its
labels and spatial momenta when the particle mass is a measurable function of the label. -/
@[fun_prop]
theorem measurable_ofSpatialMomenta {α : Type*} [MeasurableSpace α] {n : ℕ}
    {m : Label → ℝ} (hm : Measurable m) {l : α → Fin n → Label}
    {p : α → Fin n → EuclideanSpace ℝ (Fin 3)} (hl : Measurable l) (hp : Measurable p) :
    Measurable (fun x => ofSpatialMomenta m (l x) (p x)) := by
  simp only [ofSpatialMomenta_def]
  refine (TauCeti.measurable_sigmaMk n).comp (measurable_pi_iff.mpr fun i => ?_)
  have hli := (measurable_pi_apply i).comp hl
  have hpi := (measurable_pi_apply i).comp hp
  exact (continuous_uncurry_onShellMomentum.measurable.comp
    ((hm.comp hli).prodMk hpi)).prodMk hli

end Measurable

/-- Transform every momentum by the same Lorentz transformation and keep the labels. -/
noncomputable def lorentzTransform (c : ParticleConfiguration Label) (Λ : LorentzGroup 3) :
    ParticleConfiguration Label :=
  ⟨c.1, fun i => (Λ • c.momentum i, c.label i)⟩

theorem lorentzTransform_def (c : ParticleConfiguration Label) (Λ : LorentzGroup 3) :
    c.lorentzTransform Λ = ⟨c.1, fun i => (Λ • c.momentum i, c.label i)⟩ := (rfl)

/-- The total momentum transforms as a four-vector. -/
@[simp]
theorem totalMomentum_lorentzTransform (c : ParticleConfiguration Label) (Λ : LorentzGroup 3) :
    (c.lorentzTransform Λ).totalMomentum = Λ • c.totalMomentum := by
  simp only [lorentzTransform_def, totalMomentum_def, momentum_mk,
    ← Lorentz.Vector.actionCLM_apply, map_sum]

/-- A common Lorentz transformation preserves the Minkowski square of the total momentum. -/
@[simp]
theorem invariantMassSq_lorentzTransform (c : ParticleConfiguration Label) (Λ : LorentzGroup 3) :
    (c.lorentzTransform Λ).invariantMassSq = c.invariantMassSq := by
  simp only [invariantMassSq_def, totalMomentum_lorentzTransform,
    Lorentz.Vector.minkowskiProduct_invariant]

/-- A common Lorentz transformation preserves the invariant mass. -/
@[simp]
theorem invariantMass_lorentzTransform (c : ParticleConfiguration Label) (Λ : LorentzGroup 3) :
    (c.lorentzTransform Λ).invariantMass = c.invariantMass := by
  simp only [invariantMass_def, invariantMassSq_lorentzTransform]

/-- An orthochronous Lorentz transformation preserves the mass shell and energy sign of each
particle. -/
theorem IsOnShell.lorentzTransform {m : Label → ℝ} {c : ParticleConfiguration Label}
    (h : c.IsOnShell m) {Λ : LorentzGroup 3} (hΛ : LorentzGroup.IsOrthochronous Λ) :
    (c.lorentzTransform Λ).IsOnShell m := by
  simp only [lorentzTransform_def, isOnShell_iff, momentum_mk, label_mk]
  exact fun i => onShell_smul_of_isOrthochronous hΛ (h i).1 (h i).2

/-- The transformation by a fixed Lorentz transformation is measurable. -/
@[fun_prop]
theorem measurable_lorentzTransform [MeasurableSpace Label] (Λ : LorentzGroup 3) :
    Measurable (fun c : ParticleConfiguration Label => c.lorentzTransform Λ) := by
  simp only [lorentzTransform_def]
  refine TauCeti.measurable_sigma_iff.mpr fun n => (TauCeti.measurable_sigmaMk n).comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [momentum_mk, label_mk, ← Lorentz.Vector.actionCLM_apply]
  exact (((Lorentz.Vector.actionCLM Λ).continuous.measurable.comp measurable_fst).prodMk
    measurable_snd).comp (measurable_pi_apply i)

end ParticleConfiguration

end EpsilonEridani.Particles
