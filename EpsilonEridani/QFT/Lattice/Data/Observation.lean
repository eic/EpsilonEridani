/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Lattice.Continuation.Basic
public import EpsilonEridani.QFT.Lattice.Data.Basic

/-!
# Parameters of Euclidean lattice observations

A sampled matrix element comes with a Euclidean separation, a hadron Lorentz momentum, a
renormalization scale and scheme, a lattice spacing and spatial extent, and labels for the
operator channel. The parameter records of a `EuclideanObservationDataset` are indexed by the same
finite type as the central values and covariance, so each row of a design operator can use the
parameters of the corresponding measurement. The dataset is parameterized by its admissible
spacings. Choosing `Set.Ioi 0` models sampled rows with strictly positive spacing, and choosing
`{0}` models continuum rows with zero spacing.

In a continuum extrapolation the spacing tends to zero from above. Each observation index
keeps its own separation, momentum, scale, scheme, extent and operator labels fixed near zero.
The numerical convergence is the one in `EuclideanDataset.HasContinuumLimit`.
-/

public section

namespace EpsilonEridani.QFT.Lattice

open Filter Topology
open scoped NNReal

/-- Parameters and operator labels of a Euclidean matrix-element observation in `1 + d`
dimensions. The scheme, Dirac and color label types are supplied by the observable. -/
@[ext]
structure EuclideanObservationParameters (d : ℕ) (Scheme Dirac Color : Type*) where
  /-- The real Euclidean separation of the field insertions. -/
  separation : Continuation.EuclideanSeparation d
  /-- The hadron Lorentz momentum in `1 + d` dimensions. -/
  momentum : Lorentz.Vector d
  /-- The renormalization scale. -/
  scale : ℝ
  /-- The renormalization scale is strictly positive. -/
  scale_pos : 0 < scale
  /-- The renormalization scheme of the observed matrix element. -/
  scheme : Scheme
  /-- The lattice spacing, with zero used for a continuum limit. -/
  latticeSpacing : ℝ≥0
  /-- The spatial extent in physical units. -/
  spatialExtent : ℝ
  /-- The spatial extent is strictly positive. -/
  spatialExtent_pos : 0 < spatialExtent
  /-- The Dirac structure label. -/
  dirac : Dirac
  /-- The color structure label. -/
  color : Color

/-- The real central value of a renormalized matrix element with its parameters and operator
labels. -/
@[ext]
structure EuclideanObservation (d : ℕ) (Scheme Dirac Color : Type*) where
  /-- The parameters and labels of the observation. -/
  parameters : EuclideanObservationParameters d Scheme Dirac Color
  /-- The central value of the observed matrix element. -/
  value : ℝ

/-- A finite family of Euclidean observations with a positive semidefinite covariance.
Use `Set.Ioi 0` for the admissible spacings of sampled data and `{0}` for continuum data. -/
@[ext (flat := false)]
structure EuclideanObservationDataset (ι : Type*) [Finite ι] (d : ℕ)
    (Scheme Dirac Color : Type*) (spacings : Set ℝ≥0) extends EuclideanDataset ι where
  /-- The parameters of each observation, with the same indices as the covariance matrix. -/
  parameters : ι → EuclideanObservationParameters d Scheme Dirac Color
  /-- Each row has a lattice spacing in the dataset's admissible set. -/
  latticeSpacing_mem : ∀ i, (parameters i).latticeSpacing ∈ spacings

namespace EuclideanObservationDataset

variable {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν]
  {d : ℕ} {Scheme Dirac Color : Type*} {spacings : Set ℝ≥0}

/-- Read one observation from the dataset. -/
def observation (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings) (i : ι) :
    EuclideanObservation d Scheme Dirac Color :=
  ⟨D.parameters i, D.value i⟩

@[simp]
theorem observation_parameters (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings)
    (i : ι) : (D.observation i).parameters = D.parameters i :=
  (rfl)

@[simp]
theorem observation_value (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings)
    (i : ι) : (D.observation i).value = D.value i :=
  (rfl)

/-- Assemble a dataset from observations whose spacings are admissible and their positive
semidefinite covariance. -/
def ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    (hspacing : ∀ i, (obs i).parameters.latticeSpacing ∈ spacings)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) :
    EuclideanObservationDataset ι d Scheme Dirac Color spacings where
  value i := (obs i).value
  covariance := covariance
  posSemidef_covariance := hcov
  parameters i := (obs i).parameters
  latticeSpacing_mem := hspacing

@[simp]
theorem observation_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    (hspacing : ∀ i, (obs i).parameters.latticeSpacing ∈ spacings)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) (i : ι) :
    (ofObservations obs hspacing hcov).observation i = obs i :=
  (rfl)

@[simp]
theorem parameters_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    (hspacing : ∀ i, (obs i).parameters.latticeSpacing ∈ spacings)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) (i : ι) :
    (ofObservations obs hspacing hcov).parameters i = (obs i).parameters :=
  (rfl)

@[simp]
theorem value_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    (hspacing : ∀ i, (obs i).parameters.latticeSpacing ∈ spacings)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) (i : ι) :
    (ofObservations obs hspacing hcov).value i = (obs i).value :=
  (rfl)

@[simp]
theorem covariance_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    (hspacing : ∀ i, (obs i).parameters.latticeSpacing ∈ spacings)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) :
    (ofObservations obs hspacing hcov).covariance = covariance :=
  (rfl)

/-- The observations and their covariance recover the dataset. -/
@[simp]
theorem ofObservations_observation
    (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings) :
    ofObservations D.observation
      (by simpa only [observation_parameters] using D.latticeSpacing_mem)
      D.posSemidef_covariance = D :=
  (rfl)

/-- Reindex the observations and their covariance along the same map. -/
def comp (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings) (e : κ → ι) :
    EuclideanObservationDataset κ d Scheme Dirac Color spacings where
  toEuclideanDataset := D.toEuclideanDataset.comp e
  parameters := D.parameters ∘ e
  latticeSpacing_mem k := D.latticeSpacing_mem (e k)

@[simp]
theorem comp_toEuclideanDataset (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings)
    (e : κ → ι) : (D.comp e).toEuclideanDataset = D.toEuclideanDataset.comp e :=
  (rfl)

@[simp]
theorem comp_parameters (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings)
    (e : κ → ι) : (D.comp e).parameters = D.parameters ∘ e :=
  (rfl)

@[simp]
theorem comp_observation (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings)
    (e : κ → ι) (k : κ) : (D.comp e).observation k = D.observation (e k) := by
  apply EuclideanObservation.ext <;> simp

@[simp]
theorem comp_id (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings) :
    D.comp id = D :=
  EuclideanObservationDataset.ext (by simp) (by simp)

@[simp]
theorem comp_comp (D : EuclideanObservationDataset ι d Scheme Dirac Color spacings)
    (e : κ → ι) (e' : ν → κ) : (D.comp e).comp e' = D.comp (e ∘ e') :=
  EuclideanObservationDataset.ext (by simp) (by simp [Function.comp_assoc])

/-- A continuum limit at fixed physical parameters and operator labels. Near zero on the
positive side, the parameters in each row of `F a` are the parameters of the corresponding
limit row with its spacing set to `a` (viewed as a nonnegative real). The central values and
covariance converge. -/
structure HasContinuumLimit
    (F : ℝ → EuclideanObservationDataset ι d Scheme Dirac Color (Set.Ioi 0))
    (D : EuclideanObservationDataset ι d Scheme Dirac Color {0}) : Prop where
  /-- Each row's parameters vary only through the spacing in a right neighborhood of zero. -/
  eventually_parameters_eq : ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ i, (F a).parameters i = { D.parameters i with latticeSpacing := a.toNNReal }
  /-- The limit of the numerical data, including the covariance. -/
  toEuclideanDataset :
    EuclideanDataset.HasContinuumLimit (fun a => (F a).toEuclideanDataset) D.toEuclideanDataset

namespace HasContinuumLimit

variable {F : ℝ → EuclideanObservationDataset ι d Scheme Dirac Color (Set.Ioi 0)}
  {D D' : EuclideanObservationDataset ι d Scheme Dirac Color {0}}

/-- Reindexing the observations commutes with the fixed-parameter continuum limit. -/
theorem comp (h : HasContinuumLimit F D) (e : κ → ι) :
    HasContinuumLimit (fun a => (F a).comp e) (D.comp e) where
  eventually_parameters_eq := by
    filter_upwards [h.eventually_parameters_eq] with a ha k
    simpa using ha (e k)
  toEuclideanDataset := by simpa using h.toEuclideanDataset.comp e

/-- The limit is unique as a dataset with parameters. -/
theorem unique (h : HasContinuumLimit F D) (h' : HasContinuumLimit F D') : D = D' := by
  apply EuclideanObservationDataset.ext (h.toEuclideanDataset.unique h'.toEuclideanDataset)
  obtain ⟨a, ha, ha'⟩ := (h.eventually_parameters_eq.and h'.eventually_parameters_eq).exists
  funext i
  have hp := congrArg (fun p : EuclideanObservationParameters d Scheme Dirac Color =>
    { p with latticeSpacing := 0 }) ((ha i).symm.trans (ha' i))
  have hD : (D.parameters i).latticeSpacing = 0 := D.latticeSpacing_mem i
  have hD' : (D'.parameters i).latticeSpacing = 0 := D'.latticeSpacing_mem i
  calc
    D.parameters i = { D.parameters i with latticeSpacing := 0 } :=
      congrArg (fun a => { D.parameters i with latticeSpacing := a }) hD
    _ = { D'.parameters i with latticeSpacing := 0 } := hp
    _ = D'.parameters i :=
      congrArg (fun a => { D'.parameters i with latticeSpacing := a }) hD'.symm

end HasContinuumLimit
end EuclideanObservationDataset
end EpsilonEridani.QFT.Lattice
