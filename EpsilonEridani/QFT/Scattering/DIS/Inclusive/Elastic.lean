/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.NeutralCurrent
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ElasticOdd
import EpsilonEridani.Mathematics.Algebra.Order.GroupWithZero.Indicator

/-!
# Elastic parton-model structure functions

The elastic photon-parton channel has its Born atom at unit Mellin fraction, corresponding
to the on-shell struck parton with momentum fraction `z = x`. The coefficient functionals
of `Tensors.Longitudinal.ElasticChannel` evaluate the independently normalized partonic
coefficients at that fraction. Their convolutions give the textbook charge-weighted `F₁`
and `F₂`, while spin zero gives the same `F₂` and vanishing `F₁`.

The formulae are valid for `0 < x ≤ 1` and `p·q ≠ 0`. The indicator of `(0,1]` in the global
factorization formula accounts for the physical support and the singular weight at `x = 0`.
In particular `F₂` agrees everywhere with `f2LO` for densities supported on `[0,1]`.
The vector/axial channel convoluted against the quark-minus-antiquark density gives the
parity-odd neutral-current structure function.
The elastic coefficients and normalization follow the convention of `Tensors.Longitudinal`
and Devenish and Cooper-Sarkar, *Deep Inelastic Scattering* (2004), chapter 5.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Inclusive

open Set Tensors.Longitudinal
open EpsilonEridani.QFT.Factorization (CoefficientFunctional)
open EpsilonEridani.QFT.Factorization.DIS
open EpsilonEridani.Particles.Parton (Species)
open EpsilonEridani.Particles.Parton.PDF (Pdf quarkSubAntiquark quarkSubAntiquark_apply)

variable {Flavor : Type}

/-- The inclusive electromagnetic Born coefficient for `F₂`, an atom at unit Mellin fraction
with weight `x * charge i ^ 2`. The coefficient is independent of the scale. -/
def bornF2Coefficient (charge : Flavor → ℝ) (i : Flavor) (x _Q2 : ℝ) :
    CoefficientFunctional :=
  CoefficientFunctional.deltaAtOne (x * charge i ^ 2)

/-- The spin-half elastic realization gives the inclusive Born coefficient for every nonzero
normalization parameter. -/
theorem spinHalfChannel_hardF2Coefficient_eq_bornF2Coefficient (charge : Flavor → ℝ)
    {pq : ℝ} (hpq : pq ≠ 0) :
    (spinHalfChannel (fun i => charge i ^ 2) pq (elasticWeight pq)).hardF2Coefficient =
      bornF2Coefficient charge := by
  funext i x Q2
  exact spinHalfChannel_hardF2Coefficient_elasticWeight _ hpq i x Q2

variable [Fintype Flavor]

/-- The normalized spin-half elastic coefficient convolution recovers the parton-model `F₁`
on the physical interval and vanishes elsewhere. -/
theorem loCoefficientStructureFunction_spinHalfChannel_hardF1 (charge : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction
      (spinHalfChannel (fun i => charge i ^ 2) pq (elasticWeight pq)).hardF1Coefficient
      f x Q2 = (Ioc 0 1).indicator (fun z => f1LO charge f z Q2) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx, indicator_of_mem hx, f1LO_def,
      Finset.sum_div, spinHalfChannel_hardF1Coefficient_elasticWeight _ hpq hx.1.ne',
      CoefficientFunctional.convolve_deltaAtOne _ _ hx.2]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [hx]

/-- The normalized spin-half elastic coefficient convolution recovers the parton-model `F₂`
on the physical interval and vanishes elsewhere. -/
theorem loCoefficientStructureFunction_spinHalfChannel_hardF2 (charge : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction
      (spinHalfChannel (fun i => charge i ^ 2) pq (elasticWeight pq)).hardF2Coefficient
      f x Q2 = (Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx, indicator_of_mem hx, f2LO_def,
      Finset.mul_sum, spinHalfChannel_hardF2Coefficient_eq_bornF2Coefficient charge hpq,
      bornF2Coefficient,
      CoefficientFunctional.convolve_deltaAtOne _ _ hx.2, mul_assoc]
  · simp [hx]

/-- The physical-domain parton-model `F₁` is factorized by the normalized elastic coefficient. -/
theorem isLOFactorizedByCoefficient_f1LO_indicator (charge : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0)
    (f : Pdf Flavor) :
    IsLOFactorizedByCoefficient (fun x Q2 => (Ioc 0 1).indicator (fun z => f1LO charge f z Q2) x)
      (spinHalfChannel (fun i => charge i ^ 2) pq (elasticWeight pq)).hardF1Coefficient f :=
  (isLOFactorizedByCoefficient_iff _ _ _).mpr fun x Q2 =>
    (loCoefficientStructureFunction_spinHalfChannel_hardF1 charge hpq f x Q2).symm

/-- For densities supported on the unit interval, the existing parton-model `f2LO` is
leading-order factorized by the normalized elastic coefficient at every Bjorken fraction. -/
theorem isLOFactorizedByCoefficient_f2LO (charge : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0)
    (f : Pdf Flavor) (hs : ∀ i x Q2, x < 0 ∨ 1 < x → f i x Q2 = 0) :
    IsLOFactorizedByCoefficient (f2LO charge f)
      (spinHalfChannel (fun i => charge i ^ 2) pq (elasticWeight pq)).hardF2Coefficient f := by
  apply (isLOFactorizedByCoefficient_iff _ _ _).mpr
  intro x Q2
  rw [loCoefficientStructureFunction_spinHalfChannel_hardF2 charge hpq]
  simp only [f2LO_def]
  apply mul_eq_indicator_Ioc_of_eq_zero
  intro hx
  simp [hs _ _ _ hx]

/-- Spin zero has the same normalized `F₂` as spin half. -/
theorem loCoefficientStructureFunction_scalarChannel_hardF2 (charge : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (f : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction
      (scalarChannel (fun i => charge i ^ 2) pq (elasticWeight pq)).hardF2Coefficient
      f x Q2 = (Ioc 0 1).indicator (fun z => f2LO charge f z Q2) x := by
  rw [scalarChannel_hardF2Coefficient_eq_spinHalfChannel,
    loCoefficientStructureFunction_spinHalfChannel_hardF2 charge hpq]

/-- The spin-half odd coefficient convolution gives the vector/axial-weighted density
sum on the physical interval and zero elsewhere. -/
theorem loCoefficientStructureFunction_spinHalfChannelOdd_hardF3 (v a : Flavor → ℝ) {pq : ℝ}
    (hpq : pq ≠ 0) (g : Pdf Flavor) (x Q2 : ℝ) :
    loCoefficientStructureFunction (spinHalfChannelOdd v a pq (elasticWeight pq)).hardF3Coefficient
      g x Q2 = (Ioc 0 1).indicator (fun z => ∑ i, 2 * v i * a i * g i z Q2) x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [loCoefficientStructureFunction_of_mem _ _ hx, indicator_of_mem hx,
      spinHalfChannelOdd_hardF3Coefficient_elasticWeight v a hpq hx.1.ne',
      CoefficientFunctional.convolve_deltaAtOne _ _ hx.2]
  · simp [hx]

/-- The `x F₃` coefficient convolution recovers the existing neutral-current parton-model
formula on the physical interval, extended by zero outside that interval. -/
theorem loCoefficientStructureFunction_smul_spinHalfChannelOdd_hardF3
    (v a : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    loCoefficientStructureFunction
      (fun i z q => z • (spinHalfChannelOdd v a pq (elasticWeight pq)).hardF3Coefficient i z q)
      (quarkSubAntiquark f) x Q2 =
      (Ioc 0 1).indicator (fun z => xf3NCLO v a f z Q2) x := by
  rw [loCoefficientStructureFunction_smul_id,
    loCoefficientStructureFunction_spinHalfChannelOdd_hardF3 v a hpq]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hx, xf3NCLO_def, quarkSubAntiquark_apply]
  · simp [hx]

/-- For valence densities supported on `[0,1]`, the neutral-current `x F₃` is globally leading-order
factorized by the elastic parity-odd coefficient on the valence density. -/
theorem isLOFactorizedByCoefficient_xf3NCLO (v a : Flavor → ℝ) {pq : ℝ} (hpq : pq ≠ 0)
    (f : Pdf (Species Flavor))
    (hs : ∀ i x Q2, x < 0 ∨ 1 < x → quarkSubAntiquark f i x Q2 = 0) :
    IsLOFactorizedByCoefficient (xf3NCLO v a f)
      (fun i z q => z • (spinHalfChannelOdd v a pq (elasticWeight pq)).hardF3Coefficient i z q)
      (quarkSubAntiquark f) := by
  apply (isLOFactorizedByCoefficient_iff _ _ _).mpr
  intro x Q2
  rw [loCoefficientStructureFunction_smul_spinHalfChannelOdd_hardF3 v a hpq]
  simp only [xf3NCLO_def, ← quarkSubAntiquark_apply]
  apply mul_eq_indicator_Ioc_of_eq_zero
  intro hx
  simp only [hs _ _ _ hx, mul_zero, Finset.sum_const_zero]

end EpsilonEridani.QFT.Scattering.DIS.Inclusive
