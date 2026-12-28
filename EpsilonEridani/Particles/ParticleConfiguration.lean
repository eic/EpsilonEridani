/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Particles.Parton.Species
public import EpsilonEridani.QFT.Jets.Observable.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Measurable
public import Physlib.Relativity.Causality.CausallyFollows
public import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Measurable configurations of labelled particles

A configuration is an indexed tuple of Lorentz momenta and particle labels, with variable
multiplicity. Distinct slots can carry the same momentum and label. Parton configurations
carry four-momenta, a parton species, and a colour label at every slot. Hadron configurations
use the same construction with hadron labels.

The measurable space is the disjoint union of the finite product spaces, using the Borel
σ-algebra on the Lorentz momenta and the measurable space of the labels. For discrete labels this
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

/-- Finite indexed configurations with Lorentz momenta and labels of type `Label`. -/
abbrev ParticleConfiguration (d : ℕ) (Label : Type*) : Type _ :=
  Σ n : ℕ, Fin n → Lorentz.Vector d × Label

/-- Parton configurations with quark flavours in `Flavor` and colour labels in `Color`. -/
abbrev PartonConfiguration (Flavor : Type) (Color : Type*) :=
  ParticleConfiguration 3 (Parton.Species Flavor × Color)

namespace ParticleConfiguration

variable {d : ℕ} {Label : Type*}

/-- The Lorentz momentum at the given slot. -/
def momentum (c : ParticleConfiguration d Label) (i : Fin c.1) : Lorentz.Vector d := (c.2 i).1

/-- The particle label at the given slot. -/
def label (c : ParticleConfiguration d Label) (i : Fin c.1) : Label := (c.2 i).2

@[simp]
theorem momentum_mk {n : ℕ} (p : Fin n → Lorentz.Vector d × Label) (i : Fin n) :
    momentum (⟨n, p⟩ : ParticleConfiguration d Label) i = (p i).1 := (rfl)

@[simp]
theorem label_mk {n : ℕ} (p : Fin n → Lorentz.Vector d × Label) (i : Fin n) :
    label (⟨n, p⟩ : ParticleConfiguration d Label) i = (p i).2 := (rfl)

/-- The total Lorentz momentum, summing once for each slot, including repeated momenta. -/
def totalMomentum (c : ParticleConfiguration d Label) : Lorentz.Vector d := ∑ i, c.momentum i

theorem totalMomentum_def (c : ParticleConfiguration d Label) :
    c.totalMomentum = ∑ i, c.momentum i := (rfl)

/-- The Minkowski square of the total momentum. -/
noncomputable def invariantMassSq (c : ParticleConfiguration d Label) : ℝ :=
  ⟪c.totalMomentum, c.totalMomentum⟫ₘ

theorem invariantMassSq_def (c : ParticleConfiguration d Label) :
    c.invariantMassSq = ⟪c.totalMomentum, c.totalMomentum⟫ₘ := (rfl)

/-- Forgetting labels and slot order gives the same invariant mass squared as the
final-state observable `QFT.Jets.invariantMassSq`. -/
theorem invariantMassSq_eq_jets (c : ParticleConfiguration d Label) :
    c.invariantMassSq =
      QFT.Jets.invariantMassSq (Lorentz.Vector.minkowskiProduct (d := d)).toBilinForm
        (Finset.univ.val.map c.momentum) := by
  simp only [invariantMassSq_def, QFT.Jets.invariantMassSq_def, Finset.sum_map_val,
    ContinuousLinearMap.toBilinForm_apply, totalMomentum_def]

/-- The invariant mass of the configuration, defined as the real square root of the Minkowski
square of its total momentum. It is zero for spacelike total momentum. For on-shell
configurations it squares to `invariantMassSq` (`IsOnShell.invariantMass_sq`). -/
noncomputable def invariantMass (c : ParticleConfiguration d Label) : ℝ := √c.invariantMassSq

theorem invariantMass_def (c : ParticleConfiguration d Label) :
    c.invariantMass = √c.invariantMassSq := (rfl)

/-- Every slot lies on the nonnegative-energy mass shell specified by its label. -/
def IsOnShell (m : Label → ℝ) (c : ParticleConfiguration d Label) : Prop :=
  ∀ i, ⟪c.momentum i, c.momentum i⟫ₘ = (m (c.label i)) ^ 2 ∧
    0 ≤ (c.momentum i).timeComponent

theorem isOnShell_iff (m : Label → ℝ) (c : ParticleConfiguration d Label) :
    c.IsOnShell m ↔ ∀ i, ⟪c.momentum i, c.momentum i⟫ₘ = (m (c.label i)) ^ 2 ∧
      0 ≤ (c.momentum i).timeComponent := (Iff.rfl)

/-- On-shell momenta with nonnegative energy sum to a future causal momentum. -/
theorem IsOnShell.causallyFollows_totalMomentum {m : Label → ℝ}
    {c : ParticleConfiguration d Label} (h : c.IsOnShell m) :
    Lorentz.Vector.causallyFollows 0 c.totalMomentum := by
  rw [totalMomentum_def]
  apply Finset.sum_induction _ (fun v => Lorentz.Vector.causallyFollows 0 v)
  · exact fun _ _ => Lorentz.Vector.causallyFollows_zero_add_of_causallyFollows
  · exact Lorentz.Vector.causallyFollows_zero_iff.mpr (by simp)
  · intro i _
    obtain ⟨hsq, ht⟩ := h i
    exact Lorentz.Vector.causallyFollows_zero_iff.mpr ⟨hsq ▸ sq_nonneg (m (c.label i)), ht⟩

/-- The invariant mass of an on-shell configuration squares to its total Minkowski square. -/
theorem IsOnShell.invariantMass_sq {m : Label → ℝ} {c : ParticleConfiguration d Label}
    (h : c.IsOnShell m) : c.invariantMass ^ 2 = c.invariantMassSq := by
  rw [invariantMass_def, invariantMassSq_def]
  exact Real.sq_sqrt (Lorentz.Vector.causallyFollows_zero_iff.mp h.causallyFollows_totalMomentum).1

/-- Assemble a configuration from labels and spatial momenta by setting each energy to
the nonnegative on-shell energy of its particle. -/
noncomputable def ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : ParticleConfiguration d Label :=
  ⟨n, fun i => (onShellMomentum (m (l i)) (p i), l i)⟩

theorem ofSpatialMomenta_def {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofSpatialMomenta m l p = ⟨n, fun i => (onShellMomentum (m (l i)) (p i), l i)⟩ := (rfl)

@[simp]
theorem ofSpatialMomenta_fst {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : (ofSpatialMomenta m l p).1 = n := (rfl)

@[simp]
theorem momentum_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin (ofSpatialMomenta m l p).1) :
    (ofSpatialMomenta m l p).momentum i =
      onShellMomentum (m (l (i.cast (ofSpatialMomenta_fst m l p))))
        (p (i.cast (ofSpatialMomenta_fst m l p))) := (rfl)

@[simp]
theorem label_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin (ofSpatialMomenta m l p).1) :
    (ofSpatialMomenta m l p).label i = l (i.cast (ofSpatialMomenta_fst m l p)) := (rfl)

@[simp]
theorem isOnShell_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : (ofSpatialMomenta m l p).IsOnShell m := by
  simp [isOnShell_iff, ofSpatialMomenta_def, onShellEnergy_nonneg]

/-- Every on-shell configuration is recovered from its labels and spatial momenta. -/
theorem IsOnShell.ofSpatialMomenta_eq {m : Label → ℝ} {c : ParticleConfiguration d Label}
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
theorem measurable_sigmaFst : Measurable (Sigma.fst : ParticleConfiguration d Label → ℕ) :=
  TauCeti.measurable_sigma_iff.mpr fun _ => measurable_const

/-- The total Lorentz momentum is measurable across all multiplicities. -/
@[fun_prop]
theorem measurable_totalMomentum :
    Measurable (totalMomentum : ParticleConfiguration d Label → Lorentz.Vector d) := by
  refine TauCeti.measurable_sigma_iff.mpr fun n => ?_
  simp only [totalMomentum_def, momentum_mk]
  exact Finset.measurable_sum (M := Lorentz.Vector d) Finset.univ fun i _ =>
    measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n => Lorentz.Vector d × Label) i)

/-- The invariant mass squared is a measurable configuration observable. -/
@[fun_prop]
theorem measurable_invariantMassSq :
    Measurable (invariantMassSq : ParticleConfiguration d Label → ℝ) := by
  simpa only [← invariantMassSq_def] using
    (measurable_totalMomentum (d := d) (Label := Label)).minkowskiProduct measurable_totalMomentum

/-- The invariant mass is a measurable configuration observable. -/
@[fun_prop]
theorem measurable_invariantMass :
    Measurable (invariantMass : ParticleConfiguration d Label → ℝ) := by
  simpa only [Function.comp_def, ← invariantMass_def] using
    Real.continuous_sqrt.measurable.comp (measurable_invariantMassSq (d := d) (Label := Label))

/-- The on-shell configurations form a measurable set. For discrete labels any mass assignment
is measurable. -/
theorem measurableSet_isOnShell {m : Label → ℝ} (hm : Measurable m) :
    MeasurableSet {c : ParticleConfiguration d Label | c.IsOnShell m} := by
  refine TauCeti.measurableSet_sigma_iff.mpr fun n => ?_
  simp only [Set.preimage_ofPred_eq, isOnShell_iff, momentum_mk, label_mk, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hp : Measurable (fun p : Fin n → Lorentz.Vector d × Label => (p i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have hl : Measurable (fun p : Fin n → Lorentz.Vector d × Label => m (p i).2) :=
    hm.comp (measurable_snd.comp (measurable_pi_apply i))
  exact (measurableSet_eq_fun (hp.minkowskiProduct hp) (hl.pow_const 2)).inter
    (measurableSet_le measurable_const (Lorentz.Vector.measurable_timeComponent.comp hp))

/-- Assembling an on-shell configuration at fixed multiplicity is jointly measurable in its
labels and spatial momenta when the particle mass is a measurable function of the label. -/
@[fun_prop]
theorem measurable_uncurry_ofSpatialMomenta {n : ℕ}
    {m : Label → ℝ} (hm : Measurable m) :
    Measurable (Function.uncurry (ofSpatialMomenta (d := d) (n := n) m)) := by
  simp only [Function.uncurry_def, ofSpatialMomenta_def]
  refine (TauCeti.measurable_sigmaMk n).comp (measurable_pi_iff.mpr fun i => ?_)
  have hl : Measurable (fun x : (Fin n → Label) × (Fin n → EuclideanSpace ℝ (Fin d)) => x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hp : Measurable (fun x : (Fin n → Label) × (Fin n → EuclideanSpace ℝ (Fin d)) => x.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (continuous_uncurry_onShellMomentum.measurable.comp
    ((hm.comp hl).prodMk hp)).prodMk hl

end Measurable

/-- Transform every momentum by the same Lorentz transformation and keep the labels. -/
noncomputable def lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    ParticleConfiguration d Label :=
  ⟨c.1, fun i => (Λ • c.momentum i, c.label i)⟩

theorem lorentzTransform_def (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    c.lorentzTransform Λ = ⟨c.1, fun i => (Λ • c.momentum i, c.label i)⟩ := (rfl)

@[simp]
theorem lorentzTransform_fst (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).1 = c.1 := (rfl)

@[simp]
theorem momentum_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d)
    (i : Fin (c.lorentzTransform Λ).1) :
    (c.lorentzTransform Λ).momentum i =
      Λ • c.momentum (i.cast (lorentzTransform_fst c Λ)) := (rfl)

@[simp]
theorem label_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d)
    (i : Fin (c.lorentzTransform Λ).1) :
    (c.lorentzTransform Λ).label i = c.label (i.cast (lorentzTransform_fst c Λ)) := (rfl)

@[simp]
theorem lorentzTransform_one (c : ParticleConfiguration d Label) :
    c.lorentzTransform 1 = c := by
  obtain ⟨n, p⟩ := c
  simp [lorentzTransform_def]

theorem lorentzTransform_mul (c : ParticleConfiguration d Label) (Λ₁ Λ₂ : LorentzGroup d) :
    c.lorentzTransform (Λ₁ * Λ₂) = (c.lorentzTransform Λ₂).lorentzTransform Λ₁ := by
  simp [lorentzTransform_def, mul_smul]

/-- The total momentum transforms as a Lorentz vector. -/
@[simp]
theorem totalMomentum_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).totalMomentum = Λ • c.totalMomentum := by
  simp only [lorentzTransform_def, totalMomentum_def, momentum_mk,
    ← Lorentz.Vector.actionCLM_apply, map_sum]

/-- A common Lorentz transformation preserves the Minkowski square of the total momentum. -/
@[simp]
theorem invariantMassSq_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).invariantMassSq = c.invariantMassSq := by
  simp only [invariantMassSq_def, totalMomentum_lorentzTransform,
    Lorentz.Vector.minkowskiProduct_invariant]

/-- A common Lorentz transformation preserves the invariant mass. -/
@[simp]
theorem invariantMass_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).invariantMass = c.invariantMass := by
  simp only [invariantMass_def, invariantMassSq_lorentzTransform]

/-- An orthochronous Lorentz transformation preserves the mass shell and energy sign of each
particle. -/
theorem IsOnShell.lorentzTransform {m : Label → ℝ} {c : ParticleConfiguration d Label}
    (h : c.IsOnShell m) {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) :
    (c.lorentzTransform Λ).IsOnShell m := by
  simp only [lorentzTransform_def, isOnShell_iff, momentum_mk, label_mk]
  exact fun i => onShell_smul_of_isOrthochronous hΛ (h i).1 (h i).2

/-- The transformation by a fixed Lorentz transformation is measurable. -/
@[fun_prop]
theorem measurable_lorentzTransform [MeasurableSpace Label] (Λ : LorentzGroup d) :
    Measurable (fun c : ParticleConfiguration d Label => c.lorentzTransform Λ) := by
  simp only [lorentzTransform_def]
  refine TauCeti.measurable_sigma_iff.mpr fun n => (TauCeti.measurable_sigmaMk n).comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [momentum_mk, label_mk, ← Lorentz.Vector.actionCLM_apply]
  exact (((Lorentz.Vector.actionCLM Λ).continuous.measurable.comp measurable_fst).prodMk
    measurable_snd).comp (measurable_pi_apply i)

end ParticleConfiguration

end EpsilonEridani.Particles
