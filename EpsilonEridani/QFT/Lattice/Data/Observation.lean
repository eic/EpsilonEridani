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

A sampled matrix element comes with a Euclidean separation, a hadron momentum, a
renormalization scale and scheme, a lattice spacing and spatial extent, and labels for the
operator channel. The parameter records of a `SampledEuclideanDataset` are indexed by the same
finite type as the central values and covariance, so each row of a design operator can use the
parameters of the corresponding measurement.

In a continuum extrapolation the spacing tends to zero from above. Each observation index
keeps its own separation, momentum, scale, scheme, extent and operator labels fixed near zero.
The numerical convergence is the one in `EuclideanDataset.HasContinuumLimit`.
-/

public section

namespace EpsilonEridani.QFT.Lattice

open Filter Topology

/-- Parameters and operator labels of a Euclidean matrix-element observation in `1 + d`
dimensions. The scheme, Dirac and color label types are supplied by the observable. -/
@[ext]
structure EuclideanObservationParameters (d : ℕ) (Scheme Dirac Color : Type*) where
  /-- The real Euclidean separation of the field insertions. -/
  separation : Continuation.EuclideanSeparation d
  /-- The hadron four-momentum. -/
  momentum : Lorentz.Vector d
  /-- The renormalization scale. -/
  scale : ℝ
  /-- The renormalization scheme of the observed matrix element. -/
  scheme : Scheme
  /-- The lattice spacing, with zero used for a continuum limit. -/
  latticeSpacing : ℝ
  /-- The spatial extent in physical units. -/
  spatialExtent : ℝ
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

/-- A finite family of Euclidean observations with a positive semidefinite covariance. -/
@[ext (flat := false)]
structure SampledEuclideanDataset (ι : Type*) [Finite ι] (d : ℕ) (Scheme Dirac Color : Type*)
    extends EuclideanDataset ι where
  /-- The parameters of each observation, with the same indices as the covariance matrix. -/
  parameters : ι → EuclideanObservationParameters d Scheme Dirac Color

namespace SampledEuclideanDataset

variable {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν]
  {d : ℕ} {Scheme Dirac Color : Type*}

/-- Read one observation from the dataset. -/
def observation (D : SampledEuclideanDataset ι d Scheme Dirac Color) (i : ι) :
    EuclideanObservation d Scheme Dirac Color :=
  ⟨D.parameters i, D.value i⟩

@[simp]
theorem observation_parameters (D : SampledEuclideanDataset ι d Scheme Dirac Color) (i : ι) :
    (D.observation i).parameters = D.parameters i :=
  (rfl)

@[simp]
theorem observation_value (D : SampledEuclideanDataset ι d Scheme Dirac Color) (i : ι) :
    (D.observation i).value = D.value i :=
  (rfl)

/-- Assemble a dataset from its observations and their positive semidefinite covariance. -/
def ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) :
    SampledEuclideanDataset ι d Scheme Dirac Color where
  value i := (obs i).value
  covariance := covariance
  posSemidef_covariance := hcov
  parameters i := (obs i).parameters

@[simp]
theorem observation_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) (i : ι) :
    (ofObservations obs hcov).observation i = obs i :=
  (rfl)

@[simp]
theorem parameters_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) (i : ι) :
    (ofObservations obs hcov).parameters i = (obs i).parameters :=
  (rfl)

@[simp]
theorem value_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) (i : ι) :
    (ofObservations obs hcov).value i = (obs i).value :=
  (rfl)

@[simp]
theorem covariance_ofObservations (obs : ι → EuclideanObservation d Scheme Dirac Color)
    {covariance : Matrix ι ι ℝ} (hcov : covariance.PosSemidef) :
    (ofObservations obs hcov).covariance = covariance :=
  (rfl)

/-- The observations and their covariance recover the dataset. -/
@[simp]
theorem ofObservations_observation (D : SampledEuclideanDataset ι d Scheme Dirac Color) :
    ofObservations D.observation D.posSemidef_covariance = D :=
  (rfl)

/-- Reindex the observations and their covariance along the same map. -/
def comp (D : SampledEuclideanDataset ι d Scheme Dirac Color) (e : κ → ι) :
    SampledEuclideanDataset κ d Scheme Dirac Color where
  toEuclideanDataset := D.toEuclideanDataset.comp e
  parameters := D.parameters ∘ e

@[simp]
theorem toEuclideanDataset_comp (D : SampledEuclideanDataset ι d Scheme Dirac Color)
    (e : κ → ι) : (D.comp e).toEuclideanDataset = D.toEuclideanDataset.comp e :=
  (rfl)

@[simp]
theorem parameters_comp (D : SampledEuclideanDataset ι d Scheme Dirac Color) (e : κ → ι) :
    (D.comp e).parameters = D.parameters ∘ e :=
  (rfl)

@[simp]
theorem observation_comp (D : SampledEuclideanDataset ι d Scheme Dirac Color) (e : κ → ι)
    (k : κ) : (D.comp e).observation k = D.observation (e k) := by
  apply EuclideanObservation.ext <;> simp

@[simp]
theorem comp_id (D : SampledEuclideanDataset ι d Scheme Dirac Color) : D.comp id = D :=
  SampledEuclideanDataset.ext (by simp) (by simp)

@[simp]
theorem comp_comp (D : SampledEuclideanDataset ι d Scheme Dirac Color) (e : κ → ι) (e' : ν → κ) :
    (D.comp e).comp e' = D.comp (e ∘ e') :=
  SampledEuclideanDataset.ext (by simp) (by simp [Function.comp_assoc])

/-- A continuum limit at fixed physical parameters and operator labels. Near zero on the
positive side, the parameters in each row of `F a` are the parameters of the corresponding
limit row with its spacing set to `a`. The central values and covariance converge. -/
structure HasContinuumLimit (F : ℝ → SampledEuclideanDataset ι d Scheme Dirac Color)
    (D : SampledEuclideanDataset ι d Scheme Dirac Color) : Prop where
  /-- The limiting observations have zero lattice spacing. -/
  latticeSpacing_eq_zero : ∀ i, (D.parameters i).latticeSpacing = 0
  /-- Each row's parameters vary only through the spacing in a right neighborhood of zero. -/
  eventually_parameters_eq : ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ i, (F a).parameters i = { D.parameters i with latticeSpacing := a }
  /-- The limit of the numerical data, including the covariance. -/
  toEuclideanDataset :
    EuclideanDataset.HasContinuumLimit (fun a => (F a).toEuclideanDataset) D.toEuclideanDataset

namespace HasContinuumLimit

variable {F : ℝ → SampledEuclideanDataset ι d Scheme Dirac Color}
  {D D' : SampledEuclideanDataset ι d Scheme Dirac Color}

/-- Reindexing the observations commutes with the fixed-parameter continuum limit. -/
theorem comp (h : HasContinuumLimit F D) (e : κ → ι) :
    HasContinuumLimit (fun a => (F a).comp e) (D.comp e) where
  latticeSpacing_eq_zero k := by simpa using h.latticeSpacing_eq_zero (e k)
  eventually_parameters_eq := by
    filter_upwards [h.eventually_parameters_eq] with a ha k
    simpa using ha (e k)
  toEuclideanDataset := by simpa using h.toEuclideanDataset.comp e

/-- The limit is unique as a dataset with parameters. -/
theorem unique (h : HasContinuumLimit F D) (h' : HasContinuumLimit F D') : D = D' := by
  apply SampledEuclideanDataset.ext (h.toEuclideanDataset.unique h'.toEuclideanDataset)
  obtain ⟨a, ha, ha'⟩ := (h.eventually_parameters_eq.and h'.eventually_parameters_eq).exists
  funext i
  have hp := congrArg (fun p : EuclideanObservationParameters d Scheme Dirac Color =>
    { p with latticeSpacing := 0 }) ((ha i).symm.trans (ha' i))
  calc
    D.parameters i = { D.parameters i with latticeSpacing := 0 } := by
      rw [← h.latticeSpacing_eq_zero i]
    _ = { D'.parameters i with latticeSpacing := 0 } := hp
    _ = D'.parameters i := by rw [← h'.latticeSpacing_eq_zero i]

end HasContinuumLimit
end SampledEuclideanDataset
end EpsilonEridani.QFT.Lattice
