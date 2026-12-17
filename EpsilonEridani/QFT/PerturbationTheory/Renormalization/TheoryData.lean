/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.PowerCounting
public import Mathlib.Data.Fintype.Sum
public meta import Mathlib.Tactic.DeriveFintype

/-!
# Power-counting data for scalar φ⁴, QED, and QCD

The data record the fields, the field content of each bare interaction, and its total number of
derivatives. The four-dimensional classifications enumerate external field multisets allowed
by power counting. Realization by graphs also requires incidence and symmetry constraints.

Canonical dimensions follow from the quadratic kinetic terms. The interaction lists follow
J. C. Collins, *Renormalization*, §§2.8 and 2.14. The QCD ghost and antighost have equal canonical
dimension, using the two-derivative ghost kinetic term. The Dirac interactions preserve flavour
at each vertex. Spin and colour indices play no role in the dimension count.
-/

public section

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

namespace Phi4

/-- The quartic interaction of one real scalar, of canonical dimension `(d − 2) / 2`. -/
def theoryDatum : TheoryDatum Unit where
  fieldDim d _ := ((d : ℚ) - 2) / 2
  vertices := {⟨{(), (), (), ()}, 0⟩}

@[simp]
theorem fieldDim_theoryDatum (d : ℕ) (f : Unit) :
    theoryDatum.fieldDim d f = ((d : ℚ) - 2) / 2 := (rfl)

@[simp]
theorem mem_vertices_theoryDatum {v : VertexType Unit} :
    v ∈ theoryDatum.vertices ↔ v = ⟨{(), (), (), ()}, 0⟩ :=
  Finset.mem_singleton

/-- The scalar quartic coupling is dimensionless in four dimensions. -/
theorem isStrictlyRenormalizable_theoryDatum : theoryDatum.IsStrictlyRenormalizable 4 := by
  rw [TheoryDatum.isStrictlyRenormalizable_iff]
  intro v hv
  obtain rfl := mem_vertices_theoryDatum.mp hv
  norm_num [TheoryDatum.couplingDim_def]

/-- Power counting allows precisely the scalar multisets of cardinality zero through four. -/
@[simp]
theorem mem_renormalizationStructures_theoryDatum {legs : Multiset Unit} :
    legs ∈ theoryDatum.renormalizationStructures 4 ↔ legs.card ≤ 4 := by
  rw [isStrictlyRenormalizable_theoryDatum.isRenormalizable.mem_renormalizationStructures_iff]
  simp only [fieldDim_theoryDatum]
  norm_num [Multiset.sum_replicate]

end Phi4

namespace QED

/-- Field labels for spinor electrodynamics with charged Dirac flavours in `F`. -/
inductive Field (F : Type*)
  | photon
  | fermion (flavour : F)
  | antifermion (flavour : F)
  deriving DecidableEq, Fintype

/-- Select the two ends of a Dirac propagator. -/
def Field.isDirac {F : Type*} : Field F → Bool
  | .photon => false
  | .fermion _ | .antifermion _ => true

@[simp]
theorem Field.isDirac_photon {F : Type*} :
    isDirac (photon : Field F) = false := (rfl)

@[simp]
theorem Field.isDirac_fermion {F : Type*} (i : F) :
    isDirac ((fermion i) : Field F) = true := (rfl)

@[simp]
theorem Field.isDirac_antifermion {F : Type*} (i : F) :
    isDirac ((antifermion i) : Field F) = true := (rfl)

/-- The photon interaction with each charged fermion flavour, with at least one interaction
vertex supplied by the nonempty flavour type. -/
def theoryDatum (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] :
    { T : TheoryDatum (Field F) // T.vertices.Nonempty } :=
  ⟨{ fieldDim := fun d f => if f.isDirac then ((d : ℚ) - 1) / 2 else ((d : ℚ) - 2) / 2
     vertices := Finset.univ.image fun i : F => ⟨{.photon, .fermion i, .antifermion i}, 0⟩ },
    (Finset.univ_nonempty (α := F)).image _⟩

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]

@[simp]
theorem fieldDim_theoryDatum (d : ℕ) (f : Field F) :
    (theoryDatum F).val.fieldDim d f =
      if f.isDirac then ((d : ℚ) - 1) / 2 else ((d : ℚ) - 2) / 2 := (rfl)

@[simp]
theorem mem_vertices_theoryDatum {v : VertexType (Field F)} :
    v ∈ (theoryDatum F).val.vertices ↔
      ∃ i : F, v = ⟨{.photon, .fermion i, .antifermion i}, 0⟩ := by
  simp only [theoryDatum, Finset.mem_image, Finset.mem_univ, true_and]
  simp only [eq_comm (a := v)]

/-- The photon–fermion couplings are dimensionless in four dimensions. -/
theorem isStrictlyRenormalizable_theoryDatum :
    (theoryDatum F).val.IsStrictlyRenormalizable 4 := by
  rw [TheoryDatum.isStrictlyRenormalizable_iff]
  intro v hv
  obtain ⟨i, rfl⟩ := mem_vertices_theoryDatum.mp hv
  norm_num [TheoryDatum.couplingDim_def]

/-- Power counting allows up to four photon legs, up to two photon legs with one Dirac leg,
or up to one photon leg with two Dirac legs. -/
@[simp]
theorem mem_renormalizationStructures_theoryDatum {legs : Multiset (Field F)} :
    legs ∈ (theoryDatum F).val.renormalizationStructures 4 ↔
      (legs.countP (·.isDirac) = 0 ∧ legs.card ≤ 4) ∨
      (legs.countP (·.isDirac) = 1 ∧ legs.card ≤ 3) ∨
      (legs.countP (·.isDirac) = 2 ∧ legs.card ≤ 3) := by
  refine isStrictlyRenormalizable_theoryDatum.isRenormalizable
    |>.mem_renormalizationStructures_iff_of_fieldDim_eq_ite (fun f => f.isDirac) ?_ legs
  intro f
  cases f <;> norm_num

end QED

namespace QCD

/-- Field labels for covariantly gauge-fixed QCD with quark flavours in `F`. -/
inductive Field (F : Type*)
  | gluon
  | ghost
  | antighost
  | quark (flavour : F)
  | antiquark (flavour : F)
  deriving DecidableEq, Fintype

/-- Select quarks and antiquarks. The ghosts have dimension one in four dimensions. -/
def Field.isDirac {F : Type*} : Field F → Bool
  | .quark _ | .antiquark _ => true
  | .gluon | .ghost | .antighost => false

@[simp]
theorem Field.isDirac_gluon {F : Type*} :
    isDirac (gluon : Field F) = false := (rfl)

@[simp]
theorem Field.isDirac_ghost {F : Type*} :
    isDirac (ghost : Field F) = false := (rfl)

@[simp]
theorem Field.isDirac_antighost {F : Type*} :
    isDirac (antighost : Field F) = false := (rfl)

@[simp]
theorem Field.isDirac_quark {F : Type*} (i : F) :
    isDirac ((quark i) : Field F) = true := (rfl)

@[simp]
theorem Field.isDirac_antiquark {F : Type*} (i : F) :
    isDirac ((antiquark i) : Field F) = true := (rfl)

/-- The quark–gluon, three-gluon, four-gluon and ghost–gluon interactions. Only the
three-gluon and ghost–gluon interactions carry one derivative. -/
def theoryDatum (F : Type*) [Fintype F] [DecidableEq F] : TheoryDatum (Field F) where
  fieldDim d f := if f.isDirac then ((d : ℚ) - 1) / 2 else ((d : ℚ) - 2) / 2
  vertices :=
    insert ⟨{.gluon, .gluon, .gluon}, 1⟩ <|
    insert ⟨{.gluon, .gluon, .gluon, .gluon}, 0⟩ <|
    insert ⟨{.gluon, .ghost, .antighost}, 1⟩ <|
    Finset.univ.image fun i : F => ⟨{.gluon, .quark i, .antiquark i}, 0⟩

variable {F : Type*} [Fintype F] [DecidableEq F]

@[simp]
theorem fieldDim_theoryDatum (d : ℕ) (f : Field F) :
    (theoryDatum F).fieldDim d f =
      if f.isDirac then ((d : ℚ) - 1) / 2 else ((d : ℚ) - 2) / 2 := (rfl)

@[simp]
theorem mem_vertices_theoryDatum {v : VertexType (Field F)} :
    v ∈ (theoryDatum F).vertices ↔
      v = ⟨{.gluon, .gluon, .gluon}, 1⟩ ∨
      v = ⟨{.gluon, .gluon, .gluon, .gluon}, 0⟩ ∨
      v = ⟨{.gluon, .ghost, .antighost}, 1⟩ ∨
      ∃ i : F, v = ⟨{.gluon, .quark i, .antiquark i}, 0⟩ := by
  simp only [theoryDatum, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  simp only [eq_comm (a := v)]

/-- Every covariant-gauge QCD interaction has dimensionless coupling in four dimensions. -/
theorem isStrictlyRenormalizable_theoryDatum : (theoryDatum F).IsStrictlyRenormalizable 4 := by
  rw [TheoryDatum.isStrictlyRenormalizable_iff]
  intro v hv
  rcases mem_vertices_theoryDatum.mp hv with rfl | rfl | rfl | ⟨i, rfl⟩ <;>
    norm_num [TheoryDatum.couplingDim_def]

/-- Power counting allows up to four dimension-one legs, up to two with one quark or
antiquark leg, and up to one with two quark or antiquark legs. -/
@[simp]
theorem mem_renormalizationStructures_theoryDatum {legs : Multiset (Field F)} :
    legs ∈ (theoryDatum F).renormalizationStructures 4 ↔
      (legs.countP (·.isDirac) = 0 ∧ legs.card ≤ 4) ∨
      (legs.countP (·.isDirac) = 1 ∧ legs.card ≤ 3) ∨
      (legs.countP (·.isDirac) = 2 ∧ legs.card ≤ 3) := by
  refine isStrictlyRenormalizable_theoryDatum.isRenormalizable
    |>.mem_renormalizationStructures_iff_of_fieldDim_eq_ite (fun f => f.isDirac) ?_ legs
  intro f
  cases f <;> norm_num

end QCD

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
