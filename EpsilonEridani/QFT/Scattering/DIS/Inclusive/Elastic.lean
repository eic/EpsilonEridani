/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.NeutralCurrent
public import EpsilonEridani.Particles.Parton.PDF.Model

/-!
# Elastic parton-model structure functions

At leading twist and leading order, the final parton is on shell when its fraction `z` of the
target momentum equals the Bjorken variable `x`. The convolution therefore uses the point mass
at `x` and the weight `1 / (4 z (p·q))` in the normalization of `Longitudinal.ElasticChannel`.
The two independent spin-half tensor coefficients give the textbook charge-weighted `F₁`
and `F₂`, while spin zero gives the same `F₂` and vanishing `F₁`.

The formulae are valid for `0 < x ≤ 1` and `p·q ≠ 0`. The indicator of `(0,1]` in the global
factorization formula accounts for the support of the convolution and the singular weight
at `x = 0`. In particular `F₂` agrees everywhere with `f2LO` for densities supported on `[0,1]`.
The longitudinal combination is identically zero for spin half, whereas the scalar channel
has a nonzero longitudinal structure function for a nonzero charge-weighted density at
positive `x` in the physical interval.

The elastic coefficients and normalization follow the convention of `Tensors.Longitudinal`
and Devenish and Cooper-Sarkar, *Deep Inelastic Scattering* (2004), chapter 5.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal

open MeasureTheory Set
open EpsilonEridani.QFT.Factorization.DIS
open EpsilonEridani.Particles.Parton.PDF

/-- Elastic kinematics for a massless collinear parton. The struck parton with incoming
momentum `z • p` has null outgoing momentum precisely at the Bjorken fraction. -/
theorem outgoingParton_sq_eq_zero_iff {V : Type} [AddCommGroup V] [Module ℝ V]
    (g : Kinematics.Bilin V) (K : Kinematics.DisKinematics V) (hg : g.IsSymm)
    (hp : g K.p K.p = 0) (hpq : g K.p K.q ≠ 0) (z : ℝ) :
    g (z • K.p + K.q) (z • K.p + K.q) = 0 ↔ z = K.xBj g := by
  have hBj := K.two_xBj_mul_pq g hpq
  rw [K.Q2_def] at hBj
  have hsq : g (z • K.p + K.q) (z • K.p + K.q) =
      2 * g K.p K.q * (z - K.xBj g) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hp, hg.eq K.q K.p, mul_zero, zero_add]
    linear_combination hBj
  rw [hsq]
  simp [hpq, sub_eq_zero]

variable {Flavor : Type}

/-- Kinematic normalization of the elastic partonic tensor against the Dirac measure at `x`.
The reciprocal is evaluated at the struck parton's fraction `z`. -/
def elasticWeight (pq : ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ z _ => (4 * z * pq)⁻¹

@[simp] theorem elasticWeight_apply (pq x z Q2 : ℝ) :
    elasticWeight pq x z Q2 = (4 * z * pq)⁻¹ := (rfl)

/-- The independently normalized spin-half transverse hard coefficient is `eᵢ² / 2` at
nonzero parton fraction and `p·q`. -/
theorem spinHalfChannel_hardF1_elasticWeight (charge : Flavor → ℝ) {pq z : ℝ}
    (hpq : pq ≠ 0) (hz : z ≠ 0) (i : Flavor) (x Q2 : ℝ) :
    (spinHalfChannel charge pq (elasticWeight pq)).hardF1 i x z Q2 = charge i ^ 2 / 2 := by
  simp only [spinHalfChannel, ElasticChannel.hardF1, elasticWeight_apply]
  field_simp
  ring

/-- The independently normalized spin-half `F₂` hard coefficient is `z eᵢ²`. -/
theorem spinHalfChannel_hardF2_elasticWeight (charge : Flavor → ℝ) {pq z : ℝ}
    (hpq : pq ≠ 0) (hz : z ≠ 0) (i : Flavor) (x Q2 : ℝ) :
    (spinHalfChannel charge pq (elasticWeight pq)).hardF2 i x z Q2 = z * charge i ^ 2 := by
  simp only [spinHalfChannel, ElasticChannel.hardF2, elasticWeight_apply]
  field_simp

variable [Fintype Flavor]

/-- The normalized elastic spin-half channel yields `F₁ = (1/2) Σᵢ eᵢ² fᵢ(x)` on the physical
interval and vanishes elsewhere. -/
theorem loStructureFunction_spinHalfChannel_hardF1_dirac (charge : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (f : Pdf Flavor) (x Q2 : ℝ) :
    loStructureFunction (spinHalfChannel charge pq (elasticWeight pq)).hardF1 f x Q2
      (Measure.dirac x) = (Ioc 0 1).indicator (fun z => f1LO charge f z Q2) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    simp only [loStructureFunction_dirac, ite_eq_left hx', indicator_of_mem hx, f1LO_def,
      spinHalfChannel_hardF1_elasticWeight charge hpq hx.1.ne', Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [indicator_of_notMem hx, loStructureFunction_dirac]
    split_ifs with h
    · have hzero : x = 0 := le_antisymm (not_lt.mp fun hx0 => hx ⟨hx0, h.2⟩) h.1
      simp [hzero, ElasticChannel.hardF1, spinHalfChannel]
    · rfl

/-- The normalized elastic spin-half channel yields `F₂ = x Σᵢ eᵢ² fᵢ(x)` on the physical
interval and vanishes elsewhere. -/
theorem loStructureFunction_spinHalfChannel_hardF2_dirac (charge : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (f : Pdf Flavor) (x Q2 : ℝ) :
    loStructureFunction (spinHalfChannel charge pq (elasticWeight pq)).hardF2 f x Q2
      (Measure.dirac x) = (Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    simp only [loStructureFunction_dirac, ite_eq_left hx', indicator_of_mem hx, f2LO_def,
      spinHalfChannel_hardF2_elasticWeight charge hpq hx.1.ne', Finset.mul_sum, mul_assoc]
  · rw [indicator_of_notMem hx, loStructureFunction_dirac]
    split_ifs with h
    · have hzero : x = 0 := le_antisymm (not_lt.mp fun hx0 => hx ⟨hx0, h.2⟩) h.1
      simp [hzero, ElasticChannel.hardF2, spinHalfChannel]
    · rfl

/-- The physical-domain `F₁` is leading-order factorized by the normalized elastic kernel. -/
theorem isLOFactorized_f1LO_indicator (charge : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0)
    (f : Pdf Flavor) :
    IsLOFactorized (fun x Q2 => (Ioc 0 1).indicator (fun z => f1LO charge f z Q2) x)
      (spinHalfChannel charge pq (elasticWeight pq)).hardF1 f (fun x _ => Measure.dirac x) :=
  fun x Q2 => (loStructureFunction_spinHalfChannel_hardF1_dirac charge hpq f x Q2).symm

/-- For densities supported on the unit interval, the existing parton-model `f2LO` is
leading-order factorized by the normalized elastic kernel at every Bjorken fraction. -/
theorem isLOFactorized_f2LO (charge : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0)
    (f : Pdf Flavor) (hs : ∀ i x Q2, x < 0 ∨ 1 < x → f i x Q2 = 0) :
    IsLOFactorized (f2LO charge f) (spinHalfChannel charge pq (elasticWeight pq)).hardF2 f
      (fun x _ => Measure.dirac x) := by
  intro x Q2
  rw [loStructureFunction_spinHalfChannel_hardF2_dirac charge hpq]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, f2LO_def]
    rcases lt_trichotomy x 0 with hneg | heq | hpos
    · simp [hs _ _ _ (Or.inl hneg)]
    · simp [heq]
    · have hgt : 1 < x := lt_of_not_ge fun h => hx ⟨hpos, h⟩
      simp [hs _ _ _ (Or.inr hgt)]

/-- Every pair obtained by convolving the normalized elastic spin-half kernels with a density
satisfies Callan–Gross. -/
theorem isCallanGross_spinHalfChannel_dirac (charge : Flavor → ℝ) (pq : ℝ)
    (f : Pdf Flavor) (x Q2 : ℝ) :
    IsCallanGross x
      (loStructureFunction (spinHalfChannel charge pq (elasticWeight pq)).hardF1 f x Q2
        (Measure.dirac x))
      (loStructureFunction (spinHalfChannel charge pq (elasticWeight pq)).hardF2 f x Q2
        (Measure.dirac x)) := by
  rw [isCallanGross_iff]
  exact loStructureFunction_spinHalfChannel_hardF2 charge pq (isOnShell_dirac _) f x Q2

/-- Spin zero has the same normalized `F₂` as spin half. -/
theorem loStructureFunction_scalarChannel_hardF2_dirac (charge : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (f : Pdf Flavor) (x Q2 : ℝ) :
    loStructureFunction (scalarChannel charge pq (elasticWeight pq)).hardF2 f x Q2
      (Measure.dirac x) = (Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  simpa only [loStructureFunction, loChannel, scalarChannel_hardF2_apply] using
    loStructureFunction_spinHalfChannel_hardF2_dirac charge hpq f x Q2

/-- A unit-charge, single-flavour constant valence density gives nonzero spin-half structure
functions satisfying Callan–Gross. At `x = 1/2`, both `F₁` and `F₂` equal `1/2`. -/
theorem spinHalfChannel_modelPdf_half :
    loStructureFunction (spinHalfChannel (fun _ : Unit => 1) 1 (elasticWeight 1)).hardF1
      (modelPdf Unit 0 0) (1 / 2) 1 (Measure.dirac (1 / 2)) = 1 / 2 ∧
    loStructureFunction (spinHalfChannel (fun _ : Unit => 1) 1 (elasticWeight 1)).hardF2
      (modelPdf Unit 0 0) (1 / 2) 1 (Measure.dirac (1 / 2)) = 1 / 2 := by
  have hx : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hx' : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  rw [loStructureFunction_spinHalfChannel_hardF1_dirac _ one_ne_zero,
    loStructureFunction_spinHalfChannel_hardF2_dirac _ one_ne_zero]
  rw [indicator_of_mem hx, indicator_of_mem hx]
  norm_num [f1LO_def, f2LO_def, modelPdf_zero_zero_apply_of_mem_Icc Unit hx']

/-- The same density and normalization for a scalar parton yield `F_L = 1/2` at `x = 1/2`.
This channel violates Callan–Gross with a nonzero longitudinal structure function. -/
theorem scalarChannel_modelPdf_FL_half :
    FL (1 / 2)
      (loStructureFunction (scalarChannel (fun _ : Unit => 1) 1 (elasticWeight 1)).hardF1
        (modelPdf Unit 0 0) (1 / 2) 1 (Measure.dirac (1 / 2)))
      (loStructureFunction (scalarChannel (fun _ : Unit => 1) 1 (elasticWeight 1)).hardF2
        (modelPdf Unit 0 0) (1 / 2) 1 (Measure.dirac (1 / 2))) = 1 / 2 := by
  rw [loStructureFunction_scalarChannel_hardF1 _ _ _ _ _ _ _, FL_def,
    loStructureFunction_scalarChannel_hardF2_dirac _ one_ne_zero]
  have hx : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hx' : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  rw [indicator_of_mem hx]
  norm_num [f2LO_def, modelPdf_zero_zero_apply_of_mem_Icc Unit hx']

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal
