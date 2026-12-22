/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.PhysicalRegion
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.RapidityGap.Basic
public import EpsilonEridani.Relativity.LightConeBasis

/-!
# Mass and rapidity-gap selections can disagree

Two longitudinal final states in the hadronic centre-of-mass frame illustrate the difference
between selecting on target-side invariant mass and selecting on the rapidity gap. In units
where the incoming target mass is `3`, its energy is `5` and its longitudinal momentum is `4`,
the virtual photon has energy `7/2` and longitudinal momentum `-4`. The hadronic centre-of-mass
energy is therefore `17/2` in both examples, and the incoming and outgoing leptons are massless.

The first final state has an elastic target of energy `13/4` and longitudinal momentum `5/4`.
The second has two target-side particles, each of mass `2` and momentum `(5/2, 3/2)` in the
time-longitudinal plane. Both target-side particles have the same rapidity, and the target-side
invariant mass is `4`. All final-state momenta are future timelike. The respective gaps are
`(1/2) log(117/32)` and `(1/2) log(52)`. Thus a mass cut of `3` accepts the first and rejects
the second, whereas a gap cut of `log 3` does the reverse.

The examples use the actual particle rapidities and the invariant target-side mass; the
selection criteria are those discussed in G. Wolf, *Rept. Prog. Phys.* **73** (2010) 116202,
§§2–3, and ZEUS Collaboration, *Nucl. Phys. B* **816** (2009) 1.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics

open Lorentz Vector
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
open LinearMap.BilinForm.LightConeBasis
open scoped BigOperators

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))
local notation "axis" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
local notation "mom" => (fun E z : ℝ => ofTimeAndSpatial (d := 3) E (EuclideanSpace.single 0 z))

private theorem selectionMomentum_spatial (E z : ℝ) (i : Fin 3) :
    (mom E z) (Sum.inr i) = if i = 0 then z else 0 := by
  rw [← spatialPart_apply_eq_toCoord, spatialPart_ofTimeAndSpatial_eq]
  simp [PiLp.single_apply]

/-- The common incoming momenta and the variable target-side system of the two examples. -/
private def selectionKinematics (E z : ℝ) : DisKinematics (Vector 3) where
  p := mom 5 4
  pPrime := mom E z
  k := mom (15 / 4) (-15 / 4)
  kPrime := mom (1 / 4) (1 / 4)
  q := mom (7 / 2) (-4)
  hq := by
    apply ext_of_apply
    rintro (i | i)
    · fin_cases i
      norm_num [Vector.apply_sub]
    · fin_cases i <;> norm_num [Vector.apply_sub, selectionMomentum_spatial]

private theorem pX_selectionKinematics (E z : ℝ) :
    pX (selectionKinematics E z) = mom (17 / 2 - E) (-z) := by
  rw [pX_def, deltaLost_def]
  apply ext_of_apply
  rintro (i | i)
  · fin_cases i
    norm_num [selectionKinematics, Vector.apply_add, Vector.apply_sub]
    ring
  · fin_cases i <;> norm_num [selectionKinematics, Vector.apply_add, Vector.apply_sub,
      selectionMomentum_spatial]
    ring

private theorem selectionKinematics_mem {E z MY : ℝ} (hY : E ^ 2 - z ^ 2 = MY ^ 2)
    (hM : 3 ≤ MY) (hE : |z| < E) (hX : |z| < 17 / 2 - E) :
    selectionKinematics E z ∈ physicalRegionProper g 3 MY := by
  have hy := abs_lt.mp hE
  have hx := abs_lt.mp hX
  have hpos : 0 < 17 / 2 - E := (abs_nonneg z).trans_lt hX
  have hsq : z ^ 2 < (17 / 2 - E) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hpos])
  have hMX : 0 < MX2 g (selectionKinematics E z) := by
    simp [MX2_def, pX_selectionKinematics, ContinuousLinearMap.toBilinForm_apply]
    nlinarith
  have hreg : selectionKinematics E z ∈ physicalRegion g 3 MY := by
    rw [mem_physicalRegion_iff]
    refine ⟨?_, ?_, ?_, ?_, by nlinarith, hMX.le, minkowskiAxis (0 : Fin 3),
      fun _ hw => (minkowskiAxis (0 : Fin 3)).minkowskiProduct_self_nonpos_of_mem_transverse hw,
      ?_, ?_, ?_, ?_⟩
    · norm_num [selectionKinematics, DisKinematics.Q2_def, ContinuousLinearMap.toBilinForm_apply,
        EuclideanSpace.inner_single_right]
    · norm_num [selectionKinematics, ContinuousLinearMap.toBilinForm_apply,
        EuclideanSpace.inner_single_right]
    · norm_num [selectionKinematics, ContinuousLinearMap.toBilinForm_apply,
        EuclideanSpace.inner_single_right]
    · simp [MY2_def, selectionKinematics, ContinuousLinearMap.toBilinForm_apply, ← sq, hY]
    · simpa [selectionKinematics, selectionMomentum_spatial] using
        (div_nonneg (by linarith : 0 ≤ E + z) (by positivity : 0 ≤ √(2 : ℝ)))
    · simpa [selectionKinematics, selectionMomentum_spatial] using
        (div_nonneg (by linarith : 0 ≤ E - z) (by positivity : 0 ≤ √(2 : ℝ)))
    · rw [pX_selectionKinematics]
      simpa [selectionMomentum_spatial] using
        (div_nonneg (by linarith : 0 ≤ 17 / 2 - E + -z) (by positivity : 0 ≤ √(2 : ℝ)))
    · rw [pX_selectionKinematics]
      simpa [selectionMomentum_spatial] using
        (div_nonneg (by linarith : 0 ≤ 17 / 2 - E - -z) (by positivity : 0 ≤ √(2 : ℝ)))
  exact mem_physicalRegionProper_iff.mpr ⟨hreg,
    (tMom_nonpos_of_mem_physicalRegion isSymm_toBilinForm_minkowskiProduct hreg).trans_lt hMX⟩

private theorem rapidity_mom (E z : ℝ) (h : |z| < E) :
    (mom E z).rapidity axis = 1 / 2 * Real.log ((E + z) / (E - z)) := by
  rw [rapidity_single_eq_half_log_minkowskiAxis]
  · simp [minkowskiAxis_plus_apply, minkowskiAxis_minus_apply, selectionMomentum_spatial,
      div_div_div_cancel_right₀ (by positivity : √(2 : ℝ) ≠ 0)]
  · have hh := abs_lt.mp h
    simpa [minkowskiAxis_plus_apply, minkowskiAxis_minus_apply, selectionMomentum_spatial] using
      mul_pos (div_pos (by linarith : 0 < E + z) (by positivity : 0 < √(2 : ℝ)))
        (div_pos (by linarith : 0 < E - z) (by positivity : 0 < √(2 : ℝ)))

/-- An elastic two-particle diffractive final state passes the mass cut `3` but fails the
rapidity-gap cut `log 3`. The final-state momenta sum to the incoming hadronic momentum, and
both particles have positive energy and strictly positive invariant mass squared. -/
theorem exists_massSelected_not_gapSelected :
    ∃ (K : DisKinematics (Vector 3)) (p : Fin 2 → Vector 3),
      K ∈ physicalRegionProper g 3 3 ∧ K.p = mom 5 4 ∧ K.q = mom (7 / 2) (-4) ∧
      g K.k K.k = 0 ∧ g K.kPrime K.kPrime = 0 ∧ 0 < K.k.timeComponent ∧
      0 < K.kPrime.timeComponent ∧ p 0 = pX K ∧ p 1 = K.pPrime ∧
      (∑ j, p j) = K.p + K.q ∧ (∀ j, 0 < (p j).timeComponent ∧ 0 < g (p j) (p j)) ∧
      targetSideMass g K ≤ 3 ∧ rapidityGap p 1 axis = 1 / 2 * Real.log (117 / 32) ∧
      rapidityGap p 1 axis < Real.log 3 := by
  let K := selectionKinematics (13 / 4) (5 / 4)
  let p : Fin 2 → Vector 3 := ![mom (21 / 4) (-5 / 4), mom (13 / 4) (5 / 4)]
  have hK : K ∈ physicalRegionProper g 3 3 := selectionKinematics_mem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp0 : p 0 = pX K := by norm_num [p, K, pX_selectionKinematics]
  have hp1 : p 1 = K.pPrime := by simp [p, K, selectionKinematics]
  have h0 : ((1 : LorentzGroup 3) • p 0).rapidity axis = 1 / 2 * Real.log (8 / 13) := by
    have hp : p 0 = mom (21 / 4) (-5 / 4) := rfl
    rw [one_smul, hp, rapidity_mom _ _ (by norm_num)]
    norm_num
  have h1 : ((1 : LorentzGroup 3) • p 1).rapidity axis = 1 / 2 * Real.log (9 / 4) := by
    rw [one_smul]
    norm_num [p, rapidity_mom (13 / 4) (5 / 4) (by norm_num)]
  have hgap : rapidityGap p 1 axis = 1 / 2 * Real.log (117 / 32) := by
    have hle : ((1 : LorentzGroup 3) • p 0).rapidity axis ≤
        ((1 : LorentzGroup 3) • p 1).rapidity axis := by
      rw [h0, h1]
      linarith [Real.log_lt_log (by norm_num : 0 < (8 / 13 : ℝ))
        (by norm_num : (8 / 13 : ℝ) < 9 / 4)]
    rw [rapidityGap_eq_sub_of_forall_eq (j := 0) (k := 1) hle
      (fun j => by fin_cases j <;> simp), h0, h1,
      ← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  refine ⟨K, p, hK, rfl, rfl, ?_, ?_, ?_, ?_, hp0, hp1, ?_, ?_, ?_, hgap, ?_⟩
  · norm_num [K, selectionKinematics, ContinuousLinearMap.toBilinForm_apply,
      EuclideanSpace.inner_single_right]
  · norm_num [K, selectionKinematics, ContinuousLinearMap.toBilinForm_apply,
      EuclideanSpace.inner_single_right]
  · norm_num [K, selectionKinematics]
  · norm_num [K, selectionKinematics]
  · rw [Fin.sum_univ_two, hp0, hp1, pX_def, deltaLost_def]
    abel
  · intro j
    fin_cases j <;> norm_num [p, ContinuousLinearMap.toBilinForm_apply,
      EuclideanSpace.inner_single_right]
  · rw [targetSideMass_of_mem_physicalRegion (mem_physicalRegionProper_iff.mp hK).1]
    norm_num
  · rw [hgap]
    have h := Real.log_lt_log (by norm_num : 0 < (117 / 32 : ℝ))
      (by norm_num : (117 / 32 : ℝ) < 3 ^ 2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith

/-- A dissociative final state with two target-side particles passes the gap cut `log 3` but
fails the mass cut `3` at the same incoming momenta. -/
theorem exists_gapSelected_not_massSelected :
    ∃ (K : DisKinematics (Vector 3)) (p : Fin 3 → Vector 3),
      K ∈ physicalRegionProper g 3 4 ∧ K.p = mom 5 4 ∧ K.q = mom (7 / 2) (-4) ∧
      g K.k K.k = 0 ∧ g K.kPrime K.kPrime = 0 ∧ 0 < K.k.timeComponent ∧
      0 < K.kPrime.timeComponent ∧ p 0 = pX K ∧ p 1 + p 2 = K.pPrime ∧
      (∑ j, p j) = K.p + K.q ∧ (∀ j, 0 < (p j).timeComponent ∧ 0 < g (p j) (p j)) ∧
      3 < targetSideMass g K ∧ rapidityGap p 1 axis = 1 / 2 * Real.log 52 ∧
      Real.log 3 ≤ rapidityGap p 1 axis := by
  let K := selectionKinematics 5 3
  let p : Fin 3 → Vector 3 := ![mom (7 / 2) (-3), mom (5 / 2) (3 / 2), mom (5 / 2) (3 / 2)]
  have hK : K ∈ physicalRegionProper g 3 4 := selectionKinematics_mem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp0 : p 0 = pX K := by norm_num [p, K, pX_selectionKinematics]
  have hpY : p 1 + p 2 = K.pPrime := by
    apply ext_of_apply
    rintro (i | i)
    · fin_cases i
      norm_num [p, K, selectionKinematics, Vector.apply_add]
    · fin_cases i <;> norm_num [p, K, selectionKinematics, Vector.apply_add,
        selectionMomentum_spatial]
  have h0 : ((1 : LorentzGroup 3) • p 0).rapidity axis = 1 / 2 * Real.log (1 / 13) := by
    rw [one_smul]
    norm_num [p, rapidity_mom (7 / 2) (-3) (by norm_num)]
  have h1 : ((1 : LorentzGroup 3) • p 1).rapidity axis = 1 / 2 * Real.log 4 := by
    rw [one_smul]
    norm_num [p, rapidity_mom (5 / 2) (3 / 2) (by norm_num)]
  have hgap : rapidityGap p 1 axis = 1 / 2 * Real.log 52 := by
    have hle : ((1 : LorentzGroup 3) • p 0).rapidity axis ≤
        ((1 : LorentzGroup 3) • p 1).rapidity axis := by
      rw [h0, h1]
      linarith [Real.log_lt_log (by norm_num : 0 < (1 / 13 : ℝ))
        (by norm_num : (1 / 13 : ℝ) < 4)]
    rw [rapidityGap_eq_sub_of_forall_eq (j := 0) (k := 1) hle
      (fun j => by fin_cases j <;> simp [p]), h0, h1,
      ← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  refine ⟨K, p, hK, rfl, rfl, ?_, ?_, ?_, ?_, hp0, hpY, ?_, ?_, ?_, hgap, ?_⟩
  · norm_num [K, selectionKinematics, ContinuousLinearMap.toBilinForm_apply,
      EuclideanSpace.inner_single_right]
  · norm_num [K, selectionKinematics, ContinuousLinearMap.toBilinForm_apply,
      EuclideanSpace.inner_single_right]
  · norm_num [K, selectionKinematics]
  · norm_num [K, selectionKinematics]
  · rw [Fin.sum_univ_three, _root_.add_assoc, hp0, hpY, pX_def, deltaLost_def]
    abel
  · intro j
    fin_cases j <;> norm_num [p, ContinuousLinearMap.toBilinForm_apply,
      EuclideanSpace.inner_single_right]
  · rw [targetSideMass_of_mem_physicalRegion (mem_physicalRegionProper_iff.mp hK).1]
    norm_num
  · rw [hgap]
    have h := Real.log_lt_log (by norm_num : 0 < (3 : ℝ) ^ 2)
      (by norm_num : (3 : ℝ) ^ 2 < 52)
    rw [Real.log_pow] at h
    norm_num at h
    linarith

end EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics
