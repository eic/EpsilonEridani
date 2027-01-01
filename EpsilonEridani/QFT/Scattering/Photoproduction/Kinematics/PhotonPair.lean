/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Rapidity
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Photon-pair mass and rapidity

For head-on real photons with energies `k₁, k₂ > 0`, the total invariant mass is
`W = 2 √(k₁ k₂)` and the rapidity along the first beam is `y = ½ log(k₁ / k₂)`.
The inverse map has absolute Jacobian determinant `W / 2` on `W > 0`. The
integral formulas specialise Tau Ceti's change of variables for densities on the plane.

## References

* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*,
  Phys. Rep. **458** (2008) 1, section 2.2.
-/

public section

noncomputable section

open Real MeasureTheory Set Lorentz.Vector
open scoped InnerProductSpace Lorentz.Vector

namespace EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics

/-- Energies of two head-on real photons in terms of the total invariant mass and the rapidity
along the first beam. -/
def photonPairEnergies (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / 2 * exp p.2, p.1 / 2 * exp (-p.2))

/-- The two photon energies at a given invariant mass and rapidity. -/
theorem photonPairEnergies_def (p : ℝ × ℝ) :
    photonPairEnergies p = (p.1 / 2 * exp p.2, p.1 / 2 * exp (-p.2)) := (rfl)

/-- The invariant mass and signed rapidity of two head-on real photons of positive energies. -/
def photonPairMassRapidity (k : ℝ × ℝ) : ℝ × ℝ :=
  (2 * √(k.1 * k.2), log (k.1 / k.2) / 2)

/-- The invariant mass and rapidity expressed through the two photon energies. -/
theorem photonPairMassRapidity_def (k : ℝ × ℝ) :
    photonPairMassRapidity k = (2 * √(k.1 * k.2), log (k.1 / k.2) / 2) := (rfl)

/-- For two positive-energy photons moving in opposite directions along a unit axis, the
energy formulas give the invariant mass and axial rapidity of the total four-momentum. -/
theorem photonPairMassRapidity_eq_sqrt_minkowskiProduct_rapidity {d : ℕ} {q₁ q₂ : Lorentz.Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (hk₁ : 0 < q₁.timeComponent) (hk₂ : 0 < q₂.timeComponent)
    (hq₁ : q₁.spatialPart = q₁.timeComponent • n)
    (hq₂ : q₂.spatialPart = -q₂.timeComponent • n) :
    photonPairMassRapidity (q₁.timeComponent, q₂.timeComponent) =
      (√⟪q₁ + q₂, q₁ + q₂⟫ₘ, (q₁ + q₂).rapidity n) := by
  have hnull : ⟪q₂, q₂⟫ₘ = 0 := by
    rw [minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul hn hq₂]
    ring
  have hmass : ⟪q₁ + q₂, q₁ + q₂⟫ₘ = 4 * (q₁.timeComponent * q₂.timeComponent) := by
    rw [minkowskiProduct_add_self_of_spatialPart_eq_timeComponent_smul hn hq₁ hq₂, hnull]
    ring
  have hparallel := inner_spatialPart_eq_of_spatialPart_eq_smul hn
    (spatialPart_add_eq_smul_of_spatialPart_eq_smul hq₁ hq₂)
  have htimelike : |⟪(q₁ + q₂).spatialPart, n⟫_ℝ| < |‖n‖ * (q₁ + q₂).timeComponent| := by
    rw [hparallel, hn, one_mul, timeComponent_add, abs_of_pos (add_pos hk₁ hk₂), abs_lt]
    constructor <;> linarith
  rw [photonPairMassRapidity_def, Prod.mk.injEq]
  constructor
  · have hsqrt : √(4 : ℝ) = 2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    rw [hmass, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt]
  · have hforward : q₁.timeComponent + q₂.timeComponent +
        (q₁.timeComponent + -q₂.timeComponent) = 2 * q₁.timeComponent := by ring
    have hbackward : q₁.timeComponent + q₂.timeComponent -
        (q₁.timeComponent + -q₂.timeComponent) = 2 * q₂.timeComponent := by ring
    rw [rapidity_eq_half_log htimelike, hn, one_mul, timeComponent_add, hparallel,
      hforward, hbackward, mul_div_mul_left _ _ two_ne_zero]
    ring

/-- Four times the product of the photon energies is the squared invariant mass coordinate. -/
theorem four_mul_photonPairEnergies_fst_mul_snd (p : ℝ × ℝ) :
    4 * ((photonPairEnergies p).1 * (photonPairEnergies p).2) = p.1 ^ 2 := by
  rw [photonPairEnergies_def]
  calc
    _ = p.1 ^ 2 * (exp p.2 * exp (-p.2)) := by ring
    _ = _ := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Reversing the rapidity exchanges the photon energies at fixed invariant mass. -/
theorem photonPairEnergies_neg_rapidity (W y : ℝ) :
    photonPairEnergies (W, -y) = (photonPairEnergies (W, y)).swap := by
  simp [photonPairEnergies_def, Prod.swap]

/-- Positive invariant mass gives positive photon energies. -/
theorem photonPairEnergies_mem_Ioi_prod_Ioi {p : ℝ × ℝ} (hW : 0 < p.1) :
    photonPairEnergies p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  simp only [photonPairEnergies_def, mem_prod, mem_Ioi]
  exact ⟨by positivity, by positivity⟩

/-- Recovering mass and rapidity from the two energies gives the original coordinates. -/
@[simp]
theorem photonPairMassRapidity_photonPairEnergies {p : ℝ × ℝ} (hW : 0 < p.1) :
    photonPairMassRapidity (photonPairEnergies p) = p := by
  rw [photonPairMassRapidity_def, Prod.mk.injEq]
  have hW₂ : 0 < p.1 / 2 := by positivity
  constructor
  · have hmass : (photonPairEnergies p).1 * (photonPairEnergies p).2 = (p.1 / 2) ^ 2 := by
      linarith only [four_mul_photonPairEnergies_fst_mul_snd p]
    rw [hmass, sqrt_sq hW₂.le]
    ring
  · rw [photonPairEnergies_def, mul_div_mul_left _ _ hW₂.ne',
      log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
    ring

/-- Every pair of positive photon energies is recovered from its mass and rapidity. -/
@[simp]
theorem photonPairEnergies_photonPairMassRapidity {k : ℝ × ℝ}
    (hk₁ : 0 < k.1) (hk₂ : 0 < k.2) :
    photonPairEnergies (photonPairMassRapidity k) = k := by
  rw [photonPairMassRapidity_def, photonPairEnergies_def, Prod.mk.injEq]
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlog : -(log (k.1 / k.2) / 2) = log (k.2 / k.1) / 2 := by
    rw [← inv_div k.1 k.2, log_inv, neg_div]
  exact ⟨sqrt_mul_exp_half_log_div hk₁ hk₂,
    by rw [hlog, mul_comm k.1 k.2]; exact sqrt_mul_exp_half_log_div hk₂ hk₁⟩

/-- The derivative of the photon energies in mass–rapidity coordinates, with rows given by
the gradients of the two energies in the standard pair basis. -/
def fderivPhotonPairEnergies (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![exp p.2 / 2, p.1 / 2 * exp p.2;
      exp (-p.2) / 2, -(p.1 / 2 * exp (-p.2))]).toContinuousLinearMap

/-- The matrix of the photon-energy derivative in the standard pair basis. -/
theorem fderivPhotonPairEnergies_def (p : ℝ × ℝ) :
    fderivPhotonPairEnergies p =
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        !![exp p.2 / 2, p.1 / 2 * exp p.2;
          exp (-p.2) / 2, -(p.1 / 2 * exp (-p.2))]).toContinuousLinearMap := (rfl)

/-- The derivative of the map from mass and rapidity to the two energies. -/
theorem hasFDerivAt_photonPairEnergies (p : ℝ × ℝ) :
    HasFDerivAt photonPairEnergies (fderivPhotonPairEnergies p) p := by
  -- Use the standard pair basis, as in Mathlib's `hasFDerivAt_polarCoord_symm`.
  rw [fderivPhotonPairEnergies_def, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hhalf := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (2⁻¹ : ℝ)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  convert! (hhalf.mul hy.exp).prodMk (hhalf.mul hy.neg.exp) using 2 <;>
    simp [div_eq_mul_inv, smul_smul, add_comm, mul_comm,
      neg_smul (p.1 * (2 : ℝ)⁻¹ * exp (-p.2)) (ContinuousLinearMap.snd ℝ ℝ ℝ)]

/-- The two photon energies are jointly measurable in mass and rapidity. -/
@[fun_prop]
theorem measurable_photonPairEnergies : Measurable photonPairEnergies := by
  have hd : Differentiable ℝ photonPairEnergies :=
    fun p ↦ (hasFDerivAt_photonPairEnergies p).differentiableAt
  exact hd.continuous.measurable

/-- The signed Jacobian of the two photon energies with respect to `(W, y)` is `−W / 2`. -/
theorem det_fderiv_photonPairEnergies (p : ℝ × ℝ) :
    (fderiv ℝ photonPairEnergies p).det = -(p.1 / 2) := by
  rw [(hasFDerivAt_photonPairEnergies p).fderiv, fderivPhotonPairEnergies_def]
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  calc
    _ = -(p.1 / 2) * (exp p.2 * exp (-p.2)) := by ring
    _ = _ := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Positive mass and arbitrary rapidity parametrise all pairs of positive photon energies
bijectively. -/
theorem bijOn_photonPairEnergies :
    BijOn photonPairEnergies (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (Ioi 0 ×ˢ Ioi 0) := by
  have hleft : LeftInvOn photonPairMassRapidity photonPairEnergies
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hp ↦ photonPairMassRapidity_photonPairEnergies hp.1
  refine ⟨fun _ hp ↦ photonPairEnergies_mem_Ioi_prod_Ioi hp.1, hleft.injOn, ?_⟩
  intro k hk
  refine ⟨photonPairMassRapidity k, ⟨?_, mem_univ _⟩,
    photonPairEnergies_photonPairMassRapidity hk.1 hk.2⟩
  rw [photonPairMassRapidity_def, mem_Ioi]
  exact mul_pos (by norm_num) (sqrt_pos.2 (mul_pos hk.1 hk.2))

private theorem measurableSet_massRapidity : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
  measurableSet_Ioi.prod MeasurableSet.univ

/-- At positive invariant mass the absolute photon-energy Jacobian equals `W / 2`. -/
theorem abs_det_fderiv_photonPairEnergies {p : ℝ × ℝ} (hW : 0 < p.1) :
    |(fderiv ℝ photonPairEnergies p).det| = p.1 / 2 := by
  rw [det_fderiv_photonPairEnergies, abs_neg, abs_of_nonneg (by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability in the two positive photon energies is equivalent to integrability in mass
and rapidity after multiplying by the Jacobian factor `W / 2`. -/
theorem integrableOn_comp_photonPairEnergies_iff (g : ℝ × ℝ → E) :
    IntegrableOn (fun p ↦ (p.1 / 2) • g (photonPairEnergies p))
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ↔
      IntegrableOn g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  rw [← bijOn_photonPairEnergies.image_eq]
  symm
  exact TauCeti.integrableOn_image_iff_of_eq_abs_det_smul measurableSet_massRapidity
    bijOn_photonPairEnergies.injOn (fun p _ ↦ (hasFDerivAt_photonPairEnergies p).differentiableAt)
    (fun p hp ↦ by rw [abs_det_fderiv_photonPairEnergies hp.1])

/-- Change from positive mass and arbitrary rapidity to the two positive photon energies.
The Bochner integrand in mass–rapidity coordinates carries the factor `W / 2`. -/
theorem integral_comp_photonPairEnergies (g : ℝ × ℝ → E) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), (p.1 / 2) • g (photonPairEnergies p) =
      ∫ k in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g k := by
  rw [← bijOn_photonPairEnergies.image_eq]
  symm
  exact TauCeti.integral_image_eq_integral_of_eq_abs_det_smul measurableSet_massRapidity
    bijOn_photonPairEnergies.injOn (fun p _ ↦ (hasFDerivAt_photonPairEnergies p).differentiableAt)
    (fun p hp ↦ by rw [abs_det_fderiv_photonPairEnergies hp.1])

end EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics
