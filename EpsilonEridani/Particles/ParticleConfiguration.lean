/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Measurable
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import Physlib.Relativity.Causality.CausallyFollows
public import TauCeti.MeasureTheory.MeasurableSpace.List

/-!
# Measurable configurations of labelled particles

A configuration is a finite list of Lorentz momenta and particle labels. Distinct slots can
carry the same momentum and label. Parton and hadron configurations use the same construction
with their respective labels.

The measurable space is the disjoint union of the finite product spaces, using the Borel
σ-algebra on the Lorentz momenta and the measurable space of the labels. For discrete labels this
is the product of the Borel and discrete σ-algebras at each slot. TauCeti's measurable list
instance supplies this structure, and `TauCeti.measurable_from_list_iff` reduces measurability
to fixed multiplicity.

The on-shell configurations are a measurable subset when the mass assigned to each label is
measurable. The kinematics use Physlib's Lorentz vectors, Minkowski product, and causal
relation. The total momentum of an on-shell configuration is future causal. Lorentz
transformations act on the momenta, preserve the invariant mass, and preserve the on-shell
subset if orthochronous.
-/

public section

open MeasureTheory
open scoped Lorentz.Vector

namespace EpsilonEridani.Particles

/-- Finite indexed configurations with Lorentz momenta and labels of type `Label`. -/
abbrev ParticleConfiguration (d : ℕ) (Label : Type*) : Type _ :=
  List (Lorentz.Vector d × Label)

namespace ParticleConfiguration

variable {d : ℕ} {Label : Type*}

/-- The number of particles in the configuration, including repeated entries. -/
def multiplicity (c : ParticleConfiguration d Label) : ℕ := c.length

theorem multiplicity_def (c : ParticleConfiguration d Label) : c.multiplicity = c.length := (rfl)

@[simp]
theorem multiplicity_nil : multiplicity ([] : ParticleConfiguration d Label) = 0 := (rfl)

@[simp]
theorem multiplicity_cons (p : Lorentz.Vector d × Label) (c : ParticleConfiguration d Label) :
    multiplicity (p :: c) = c.multiplicity + 1 := (rfl)

@[simp]
theorem multiplicity_append (c₁ c₂ : ParticleConfiguration d Label) :
    multiplicity (c₁ ++ c₂) = c₁.multiplicity + c₂.multiplicity := by
  simp only [multiplicity_def, List.length_append]

@[simp]
theorem multiplicity_ofFn {n : ℕ} (p : Fin n → Lorentz.Vector d × Label) :
    multiplicity (List.ofFn p) = n := by
  rw [multiplicity_def, List.length_ofFn]

/-- The Lorentz momentum at the given slot. -/
def momentum (c : ParticleConfiguration d Label) (i : Fin c.multiplicity) : Lorentz.Vector d :=
  (c.get i).1

theorem momentum_def (c : ParticleConfiguration d Label) (i : Fin c.multiplicity) :
    c.momentum i = (c.get (i.cast (multiplicity_def c))).1 := (rfl)

/-- The particle label at the given slot. -/
def label (c : ParticleConfiguration d Label) (i : Fin c.multiplicity) : Label := (c.get i).2

theorem label_def (c : ParticleConfiguration d Label) (i : Fin c.multiplicity) :
    c.label i = (c.get (i.cast (multiplicity_def c))).2 := (rfl)

@[simp]
theorem momentum_ofFn {n : ℕ} (p : Fin n → Lorentz.Vector d × Label)
    (i : Fin (multiplicity (List.ofFn p))) :
    momentum (List.ofFn p) i = (p (i.cast (multiplicity_ofFn p))).1 := by
  simp only [momentum_def, List.get_ofFn, Fin.cast_cast]

@[simp]
theorem label_ofFn {n : ℕ} (p : Fin n → Lorentz.Vector d × Label)
    (i : Fin (multiplicity (List.ofFn p))) :
    label (List.ofFn p) i = (p (i.cast (multiplicity_ofFn p))).2 := by
  simp only [label_def, List.get_ofFn, Fin.cast_cast]

/-- The total Lorentz momentum, summing once for each slot, including repeated momenta. -/
def totalMomentum (c : ParticleConfiguration d Label) : Lorentz.Vector d := (c.map Prod.fst).sum

theorem totalMomentum_def (c : ParticleConfiguration d Label) :
    c.totalMomentum = (c.map Prod.fst).sum := (rfl)

@[simp]
theorem totalMomentum_nil : totalMomentum ([] : ParticleConfiguration d Label) = 0 := (rfl)

@[simp]
theorem totalMomentum_cons (p : Lorentz.Vector d × Label) (c : ParticleConfiguration d Label) :
    totalMomentum (p :: c) = p.1 + c.totalMomentum := (rfl)

@[simp]
theorem totalMomentum_append (c₁ c₂ : ParticleConfiguration d Label) :
    totalMomentum (c₁ ++ c₂) = c₁.totalMomentum + c₂.totalMomentum := by
  simp only [totalMomentum_def, List.map_append, List.sum_append]

theorem totalMomentum_eq_sum (c : ParticleConfiguration d Label) :
    c.totalMomentum = ∑ i, c.momentum i := by
  rw [totalMomentum_def, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine Fintype.sum_equiv (finCongr (multiplicity_def c).symm) _ _ fun i => ?_
  simp only [momentum_def, List.get_eq_getElem, Fin.val_cast, finCongr_apply_coe]

/-- A configuration with future causal momenta has future causal total momentum. -/
theorem causallyFollows_totalMomentum {c : ParticleConfiguration d Label}
    (h : ∀ p ∈ c, Lorentz.Vector.causallyFollows 0 p.1) :
    Lorentz.Vector.causallyFollows 0 c.totalMomentum := by
  rw [totalMomentum_def]
  refine List.sum_induction (Lorentz.Vector.causallyFollows 0)
    (fun _ _ => Lorentz.Vector.causallyFollows_zero_add_of_causallyFollows)
    (Lorentz.Vector.causallyFollows_zero_iff.mpr (by simp)) ?_
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact h p hp

/-- The Minkowski quadratic form applied to the total momentum. -/
noncomputable def invariantMassSq (c : ParticleConfiguration d Label) : ℝ :=
  minkowskiQuadraticForm c.totalMomentum

theorem invariantMassSq_eq_minkowskiProduct (c : ParticleConfiguration d Label) :
    c.invariantMassSq = ⟪c.totalMomentum, c.totalMomentum⟫ₘ := by
  rw [invariantMassSq, minkowskiQuadraticForm_apply]

/-- The invariant mass of the configuration, defined as the real square root of the Minkowski
square of its total momentum. It is zero for spacelike total momentum. For on-shell
configurations it squares to `invariantMassSq` (`IsOnShell.invariantMass_sq`). -/
noncomputable def invariantMass (c : ParticleConfiguration d Label) : ℝ := √c.invariantMassSq

theorem invariantMass_def (c : ParticleConfiguration d Label) :
    c.invariantMass = √c.invariantMassSq := (rfl)

/-- The invariant mass is nonnegative. -/
theorem invariantMass_nonneg (c : ParticleConfiguration d Label) : 0 ≤ c.invariantMass := by
  rw [invariantMass_def]
  exact Real.sqrt_nonneg _

/-- The invariant mass vanishes when the Minkowski square is nonpositive. -/
theorem invariantMass_eq_zero_of_invariantMassSq_nonpos (c : ParticleConfiguration d Label)
    (h : c.invariantMassSq ≤ 0) : c.invariantMass = 0 := by
  rw [invariantMass_def, Real.sqrt_eq_zero_of_nonpos h]

/-- Every slot lies on the nonnegative-energy mass shell specified by its label. -/
def IsOnShell (m : Label → ℝ) (c : ParticleConfiguration d Label) : Prop :=
  ∀ p ∈ c, ⟪p.1, p.1⟫ₘ = (m p.2) ^ 2 ∧ 0 ≤ p.1.timeComponent

@[simp]
theorem isOnShell_nil (m : Label → ℝ) : IsOnShell m ([] : ParticleConfiguration d Label) :=
  List.forall_mem_nil _

@[simp]
theorem isOnShell_cons (m : Label → ℝ) (p : Lorentz.Vector d × Label)
    (c : ParticleConfiguration d Label) :
    IsOnShell m (p :: c) ↔
      (⟪p.1, p.1⟫ₘ = (m p.2) ^ 2 ∧ 0 ≤ p.1.timeComponent) ∧ c.IsOnShell m := by
  simp only [IsOnShell, List.forall_mem_cons]

@[simp]
theorem isOnShell_append (m : Label → ℝ) (c₁ c₂ : ParticleConfiguration d Label) :
    IsOnShell m (c₁ ++ c₂) ↔ c₁.IsOnShell m ∧ c₂.IsOnShell m := by
  simp only [IsOnShell, List.forall_mem_append]

theorem isOnShell_iff (m : Label → ℝ) (c : ParticleConfiguration d Label) :
    c.IsOnShell m ↔ ∀ i, ⟪c.momentum i, c.momentum i⟫ₘ = (m (c.label i)) ^ 2 ∧
      0 ≤ (c.momentum i).timeComponent := by
  rw [IsOnShell, List.forall_mem_iff_get]
  refine (finCongr (multiplicity_def c).symm).forall_congr fun i => ?_
  simp only [momentum_def, label_def, List.get_eq_getElem, Fin.val_cast, finCongr_apply_coe]

/-- On-shell momenta with nonnegative energy sum to a future causal momentum. -/
theorem IsOnShell.causallyFollows_totalMomentum {m : Label → ℝ}
    {c : ParticleConfiguration d Label} (h : c.IsOnShell m) :
    Lorentz.Vector.causallyFollows 0 c.totalMomentum := by
  refine ParticleConfiguration.causallyFollows_totalMomentum fun p hp => ?_
  obtain ⟨hsq, ht⟩ := h p hp
  exact Lorentz.Vector.causallyFollows_zero_iff.mpr ⟨hsq ▸ sq_nonneg (m p.2), ht⟩

/-- The invariant mass squares to the total Minkowski square whenever that square is
nonnegative. -/
theorem invariantMass_sq_of_invariantMassSq_nonneg (c : ParticleConfiguration d Label)
    (h : 0 ≤ c.invariantMassSq) : c.invariantMass ^ 2 = c.invariantMassSq := by
  rw [invariantMass_def]
  exact Real.sq_sqrt h

/-- The invariant mass of an on-shell configuration squares to its total Minkowski square. -/
theorem IsOnShell.invariantMass_sq {m : Label → ℝ} {c : ParticleConfiguration d Label}
    (h : c.IsOnShell m) : c.invariantMass ^ 2 = c.invariantMassSq := by
  apply c.invariantMass_sq_of_invariantMassSq_nonneg
  rw [invariantMassSq_eq_minkowskiProduct]
  exact (Lorentz.Vector.causallyFollows_zero_iff.mp h.causallyFollows_totalMomentum).1

/-- Assemble a configuration from labels and spatial momenta by setting each energy to
the nonnegative on-shell energy of its particle. -/
noncomputable def ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : ParticleConfiguration d Label :=
  List.ofFn (fun i => (onShellMomentum (m (l i)) (p i), l i))

theorem ofSpatialMomenta_def {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofSpatialMomenta m l p = List.ofFn (fun i => (onShellMomentum (m (l i)) (p i), l i)) := (rfl)

@[simp]
theorem multiplicity_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : (ofSpatialMomenta m l p).multiplicity = n := by
  rw [ofSpatialMomenta_def, multiplicity_ofFn]

@[simp]
theorem momentum_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin (ofSpatialMomenta m l p).multiplicity) :
    (ofSpatialMomenta m l p).momentum i =
      onShellMomentum (m (l (i.cast (multiplicity_ofSpatialMomenta m l p))))
        (p (i.cast (multiplicity_ofSpatialMomenta m l p))) := by
  simp only [momentum_def, List.get_eq_getElem, ofSpatialMomenta_def, List.getElem_ofFn, Fin.cast]

@[simp]
theorem label_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin (ofSpatialMomenta m l p).multiplicity) :
    (ofSpatialMomenta m l p).label i = l (i.cast (multiplicity_ofSpatialMomenta m l p)) := by
  simp only [label_def, List.get_eq_getElem, ofSpatialMomenta_def, List.getElem_ofFn, Fin.cast]

/-- Setting every energy to its on-shell value gives an on-shell configuration. -/
@[simp]
theorem isOnShell_ofSpatialMomenta {n : ℕ} (m : Label → ℝ) (l : Fin n → Label)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : (ofSpatialMomenta m l p).IsOnShell m := by
  simp [IsOnShell, ofSpatialMomenta_def, onShellEnergy_nonneg]

/-- Every on-shell configuration is recovered from its labels and spatial momenta. -/
theorem IsOnShell.ofSpatialMomenta_eq {m : Label → ℝ} {c : ParticleConfiguration d Label}
    (h : c.IsOnShell m) :
    ofSpatialMomenta m c.label (fun i => (c.momentum i).spatialPart) = c := by
  rw [ofSpatialMomenta_def]
  refine Eq.trans (congrArg List.ofFn (funext fun i => ?_)) (List.ofFn_get c)
  obtain ⟨hsq, ht⟩ := (isOnShell_iff m c).mp h i
  exact Prod.ext (onShellMomentum_spatialPart_of_timeComponent_nonneg hsq ht) rfl

section Measurable

variable [MeasurableSpace Label]

/-- The number of particles in a configuration is measurable. -/
@[fun_prop]
theorem measurable_multiplicity :
    Measurable (multiplicity : ParticleConfiguration d Label → ℕ) :=
  TauCeti.measurable_list_length

/-- The total Lorentz momentum is measurable across all multiplicities. -/
@[fun_prop]
theorem measurable_totalMomentum :
    Measurable (totalMomentum : ParticleConfiguration d Label → Lorentz.Vector d) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n => ?_
  simp only [totalMomentum_def, ← List.ofFn_comp', List.sum_ofFn]
  exact Finset.measurable_sum (M := Lorentz.Vector d) Finset.univ fun i _ =>
    measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n => Lorentz.Vector d × Label) i)

/-- The invariant mass squared is a measurable configuration observable. -/
@[fun_prop]
theorem measurable_invariantMassSq :
    Measurable (invariantMassSq : ParticleConfiguration d Label → ℝ) := by
  simpa only [← invariantMassSq_eq_minkowskiProduct] using
    (measurable_totalMomentum (d := d) (Label := Label)).minkowskiProduct measurable_totalMomentum

/-- The invariant mass is a measurable configuration observable. -/
@[fun_prop]
theorem measurable_invariantMass :
    Measurable (invariantMass : ParticleConfiguration d Label → ℝ) := by
  simpa only [Function.comp_def, ← invariantMass_def] using
    Real.continuous_sqrt.measurable.comp (measurable_invariantMassSq (d := d) (Label := Label))

/-- The on-shell predicate is measurable when the mass assigned to each label is measurable. -/
@[fun_prop]
theorem measurable_isOnShell {m : Label → ℝ} (hm : Measurable m) :
    Measurable (IsOnShell (d := d) m) := by
  rw [TauCeti.measurable_from_list_iff]
  intro n
  rw [← measurableSet_setOfPred]
  simp only [IsOnShell, List.forall_mem_ofFn_iff, Set.ofPred_forall]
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
  refine TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun i => ?_)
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
  c.map (fun p => (Λ • p.1, p.2))

theorem lorentzTransform_def (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    c.lorentzTransform Λ = c.map (fun p => (Λ • p.1, p.2)) := (rfl)

@[simp]
theorem lorentzTransform_nil (Λ : LorentzGroup d) :
    lorentzTransform ([] : ParticleConfiguration d Label) Λ = [] := (rfl)

@[simp]
theorem lorentzTransform_cons (p : Lorentz.Vector d × Label) (c : ParticleConfiguration d Label)
    (Λ : LorentzGroup d) : lorentzTransform (p :: c) Λ = (Λ • p.1, p.2) :: c.lorentzTransform Λ :=
  (rfl)

@[simp]
theorem lorentzTransform_append (c₁ c₂ : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    lorentzTransform (c₁ ++ c₂) Λ = c₁.lorentzTransform Λ ++ c₂.lorentzTransform Λ := by
  simp only [lorentzTransform_def, List.map_append]

@[simp]
theorem multiplicity_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).multiplicity = c.multiplicity := by
  simp only [multiplicity_def, lorentzTransform_def, List.length_map]

private theorem get_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d)
    (i : Fin (c.lorentzTransform Λ).multiplicity) :
    (c.lorentzTransform Λ).get (i.cast (multiplicity_def (c.lorentzTransform Λ))) =
      (Λ • c.momentum (i.cast (multiplicity_lorentzTransform c Λ)),
        c.label (i.cast (multiplicity_lorentzTransform c Λ))) := by
  simpa only [lorentzTransform_def, momentum_def, label_def, List.get_eq_getElem, Fin.val_cast]
    using List.getElem_map (fun p : Lorentz.Vector d × Label => (Λ • p.1, p.2))
      (l := c) (i := i.val)
      (h := by simpa only [multiplicity_def, lorentzTransform_def] using i.isLt)

@[simp]
theorem momentum_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d)
    (i : Fin (c.lorentzTransform Λ).multiplicity) :
    (c.lorentzTransform Λ).momentum i =
      Λ • c.momentum (i.cast (multiplicity_lorentzTransform c Λ)) := by
  simpa only [momentum_def] using congrArg Prod.fst (get_lorentzTransform c Λ i)

@[simp]
theorem label_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d)
    (i : Fin (c.lorentzTransform Λ).multiplicity) :
    (c.lorentzTransform Λ).label i = c.label (i.cast (multiplicity_lorentzTransform c Λ)) := by
  simpa only [label_def] using congrArg Prod.snd (get_lorentzTransform c Λ i)

/-- The identity Lorentz transformation fixes the configuration. -/
@[simp]
theorem lorentzTransform_one (c : ParticleConfiguration d Label) :
    c.lorentzTransform 1 = c := by
  simp [lorentzTransform_def]

/-- Acting by a product applies the right transformation first. -/
@[simp]
theorem lorentzTransform_mul (c : ParticleConfiguration d Label) (Λ₁ Λ₂ : LorentzGroup d) :
    c.lorentzTransform (Λ₁ * Λ₂) = (c.lorentzTransform Λ₂).lorentzTransform Λ₁ := by
  simp [lorentzTransform_def, mul_smul, Function.comp_def]

/-- The total momentum transforms as a Lorentz vector. -/
@[simp]
theorem totalMomentum_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).totalMomentum = Λ • c.totalMomentum := by
  simp only [lorentzTransform_def, totalMomentum_def, ← Lorentz.Vector.actionCLM_apply,
    map_list_sum, List.map_map, Function.comp_def]

/-- A common Lorentz transformation preserves the Minkowski square of the total momentum. -/
@[simp]
theorem invariantMassSq_lorentzTransform (c : ParticleConfiguration d Label) (Λ : LorentzGroup d) :
    (c.lorentzTransform Λ).invariantMassSq = c.invariantMassSq := by
  simp only [invariantMassSq_eq_minkowskiProduct, totalMomentum_lorentzTransform,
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
  rw [isOnShell_iff]
  intro i
  simp only [momentum_lorentzTransform, label_lorentzTransform]
  obtain ⟨hsq, ht⟩ :=
    (isOnShell_iff m c).mp h (i.cast (multiplicity_lorentzTransform c Λ))
  exact onShell_smul_of_isOrthochronous hΛ hsq ht

/-- An orthochronous Lorentz transformation preserves and reflects the on-shell condition. -/
@[simp]
theorem IsOnShell.lorentzTransform_iff {m : Label → ℝ} {c : ParticleConfiguration d Label}
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) :
    (c.lorentzTransform Λ).IsOnShell m ↔ c.IsOnShell m := by
  refine ⟨fun h => ?_, fun h => h.lorentzTransform hΛ⟩
  have hinv := h.lorentzTransform (LorentzGroup.isOrthochronous_inv_iff.mpr hΛ)
  rwa [← lorentzTransform_mul, inv_mul_cancel, lorentzTransform_one] at hinv

/-- The transformation by a fixed Lorentz transformation is measurable. -/
@[fun_prop]
theorem measurable_lorentzTransform [MeasurableSpace Label] (Λ : LorentzGroup d) :
    Measurable (fun c : ParticleConfiguration d Label => c.lorentzTransform Λ) := by
  refine TauCeti.measurable_from_list_iff.mpr fun n => ?_
  simp only [lorentzTransform_def, List.map_ofFn, Function.comp_def,
    ← Lorentz.Vector.actionCLM_apply]
  refine TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun i => ?_)
  exact (((Lorentz.Vector.actionCLM Λ).continuous.measurable.comp measurable_fst).prodMk
    measurable_snd).comp (measurable_pi_apply i)

end ParticleConfiguration

end EpsilonEridani.Particles
