/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Electromagnetism.Kinematics.FieldStrength
public import Physlib.SpaceAndTime.SpaceTime.Boosts

/-!
# The Coulomb field of a uniformly moving charge

In units with light speed one, start from the static Coulomb field and apply the Lorentz action
to its field-strength tensor. The charged particle moves along spatial coordinate zero with
signed speed `β`. The time coordinate of the observation event is its zeroth spacetime component.

The transverse electric field is radial in the plane orthogonal to the velocity. The magnetic
field is perpendicular to it and has magnitude `|β|` times its magnitude. Their relative
difference is controlled by the inverse squared Lorentz factor. The transverse electric field
gives the time profile used to compute the equivalent-photon spectrum.

The component signs agree with Physlib's `electricField_eq_toFieldStrength_eval` and
`magneticField_coord_eq_toFieldStrength_eval`. The physical domain excludes the charge
worldline, where Lean's totalized division gives zero.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §§11.10 and 15.1.
* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II,
  [Ch. 26](https://www.feynmanlectures.caltech.edu/II_26.html).
-/

public section

noncomputable section

open Lorentz LorentzGroup TensorProduct TensorSpecies Tensor Tensorial
open scoped InnerProductSpace

namespace EpsilonEridani.QFT.Scattering.Photoproduction

private abbrev timeAxis : Lorentz.Vector 3 := Vector.basis (Sum.inl 0)

private abbrev spatialPosition (x : SpaceTime) : Lorentz.Vector 3 :=
  Vector.ofSpatialComponent x.spatialPart

/-- The static Coulomb field strength in the Physlib convention `F⁰ⁱ = -Eᵢ` with `c = 1`.
The Coulomb coefficient `q` includes the electrostatic constant. The field formula applies away
from the origin, where the denominator is nonzero. -/
def coulombFieldStrength (q : ℝ) (x : SpaceTime) : Lorentz.Vector 3 ⊗[ℝ] Lorentz.Vector 3 :=
  (q / ‖x.space‖ ^ 3) • (spatialPosition x ⊗ₜ[ℝ] timeAxis - timeAxis ⊗ₜ[ℝ] spatialPosition x)

/-- The coefficient of the static Coulomb field strength at spacetime indices `μ, ν`. -/
theorem coulombFieldStrength_apply (q : ℝ) (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {coulombFieldStrength q x | [μ] [ν]}ᵀ =
      (q / ‖x.space‖ ^ 3) * (μ.elim (fun _ ↦ 0) (fun i ↦ x (Sum.inr i)) *
        ν.elim (fun _ ↦ 1) (fun _ ↦ 0) - μ.elim (fun _ ↦ 1) (fun _ ↦ 0) *
        ν.elim (fun _ ↦ 0) (fun i ↦ x (Sum.inr i))) := by
  rw [Vector.toScalar_eval_eval_eq_tensorProduct_repr, coulombFieldStrength]
  cases μ <;> cases ν <;>
    simp [Module.Basis.tensorProduct_repr_tmul_apply, spatialPosition, timeAxis,
      Vector.ofSpatialComponent, Finsupp.single_apply, Fin.eq_zero, eq_comm]

/-- The Coulomb field strength of a charge moving with signed speed `β` along spatial coordinate
zero. Physlib's boost with parameter `-β` sends the rest time axis to the charge's worldline. -/
def boostedCoulombFieldStrength (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    Lorentz.Vector 3 ⊗[ℝ] Lorentz.Vector 3 :=
  (boost (0 : Fin 3) β hβ)⁻¹ • coulombFieldStrength q (boost (0 : Fin 3) β hβ • x)

/-- The field at the observation event is the Lorentz transform of the rest-frame Coulomb field
evaluated at the inverse-transformed event. -/
theorem boostedCoulombFieldStrength_def (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombFieldStrength q hβ x =
      (boost (0 : Fin 3) β hβ)⁻¹ • coulombFieldStrength q (boost (0 : Fin 3) β hβ • x) := (rfl)

/-- The spatial distance from the charge in the rest frame, at a lab event `x` and signed speed
`β`. Its square is `γ² (x₀ - β t)² + x₁² + x₂²`. -/
def coulombRestRadius (β : ℝ) (x : SpaceTime) : ℝ :=
  Real.sqrt ((γ β * (x (Sum.inr 0) - β * x (Sum.inl 0))) ^ 2 +
    x (Sum.inr 1) ^ 2 + x (Sum.inr 2) ^ 2)

/-- The rest-frame radius is the norm of the spatial component of the back-boosted event. -/
theorem coulombRestRadius_eq_norm (β : ℝ) (hβ : |β| < 1) (x : SpaceTime) :
    coulombRestRadius β x = ‖(boost (0 : Fin 3) β hβ • x).space‖ := by
  rw [SpaceTime.boost_x_smul, SpaceTime.space_toCoord_symm]
  simp [coulombRestRadius, Space.norm_eq, Fin.sum_univ_three]

/-- The electric field of the moving point charge in the lab frame. -/
def boostedCoulombElectric (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ -toScalar {boostedCoulombFieldStrength q hβ x | [Sum.inl 0] [Sum.inr i]}ᵀ

/-- The magnetic field of the moving point charge in the lab frame. The cyclic spatial indices
follow Physlib's convention for extracting the magnetic field from the field strength. -/
def boostedCoulombMagnetic (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    -toScalar {boostedCoulombFieldStrength q hβ x | [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ

private theorem boostedCoulombFieldStrength_apply (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    let Λ := (boost (0 : Fin 3) β hβ)⁻¹
    let w := Λ • spatialPosition (boost (0 : Fin 3) β hβ • x)
    let u := Λ • timeAxis
    toScalar {boostedCoulombFieldStrength q hβ x | [μ] [ν]}ᵀ =
      (q / coulombRestRadius β x ^ 3) * (w μ * u ν - u μ * w ν) := by
  dsimp only
  rw [Vector.toScalar_eval_eval_eq_tensorProduct_repr, boostedCoulombFieldStrength_def,
    coulombFieldStrength, coulombRestRadius_eq_norm β hβ]
  simp [smul_comm, smul_sub, smul_prod,
    Module.Basis.tensorProduct_repr_tmul_apply, Vector.basis_repr_apply]
  ring

/-- The electric field is the vector from the charge's lab position to the observation point
scaled by `q γ / r³`, with `r` the rest-frame distance. -/
theorem boostedCoulombElectric_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombElectric q hβ x = (q * γ β / coulombRestRadius β x ^ 3) •
      WithLp.toLp 2 ![x (Sum.inr 0) - β * x (Sum.inl 0), x (Sum.inr 1), x (Sum.inr 2)] := by
  have hγ : γ β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [γ_sq β hβ]
    exact one_div_mul_cancel (γ_det_not_zero β hβ)
  ext i
  simp only [boostedCoulombElectric, PiLp.toLp_apply, boostedCoulombFieldStrength_apply,
    PiLp.smul_apply, smul_eq_mul, boost_inverse, SpaceTime.boost_x_smul]
  fin_cases i <;> simp [spatialPosition, timeAxis, Vector.ofSpatialComponent,
    Fin.sum_univ_three] <;> ring_nf
  linear_combination
    -(q * γ β * x (Sum.inl 0) * β / coulombRestRadius β x ^ 3) * hγ +
      (q * γ β * x (Sum.inr 0) / coulombRestRadius β x ^ 3) * hγ

/-- The magnetic field is `β e₀ × E`, where `e₀` points along the beam axis. -/
theorem boostedCoulombMagnetic_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombMagnetic q hβ x = (β * (q * γ β / coulombRestRadius β x ^ 3)) •
      WithLp.toLp 2 ![0, -x (Sum.inr 2), x (Sum.inr 1)] := by
  ext i
  simp only [boostedCoulombMagnetic, PiLp.toLp_apply, boostedCoulombFieldStrength_apply,
    PiLp.smul_apply, smul_eq_mul, boost_inverse, SpaceTime.boost_x_smul]
  fin_cases i <;> simp [spatialPosition, timeAxis, Vector.ofSpatialComponent,
    Fin.sum_univ_three, Fin.reduceAdd] <;> ring

/-- A charge at rest has zero magnetic field. -/
@[simp]
theorem boostedCoulombMagnetic_zero_speed (q : ℝ) (x : SpaceTime) :
    boostedCoulombMagnetic q (β := 0) (by simp) x = 0 := by
  simp [boostedCoulombMagnetic_eq]

/-- The transverse projection of the electric field, embedded in lab space with its beam-axis
component set to zero. -/
def boostedCoulombElectricTransverse (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, boostedCoulombElectric q hβ x 1, boostedCoulombElectric q hβ x 2]

/-- At fixed transverse position, the electric pulse points along the transverse displacement.
Its time dependence is entirely in the inverse cube of the rest-frame distance. -/
theorem boostedCoulombElectricTransverse_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombElectricTransverse q hβ x = (q * γ β / coulombRestRadius β x ^ 3) •
      WithLp.toLp 2 ![0, x (Sum.inr 1), x (Sum.inr 2)] := by
  rw [boostedCoulombElectricTransverse, boostedCoulombElectric_eq]
  ext i
  fin_cases i <;> simp [PiLp.smul_apply]

/-- At a point in the lab plane through the origin perpendicular to the beam, the transverse
electric field has the time profile `q γ bSep / (‖bSep‖² + (γ(β) β t)²)^(3/2)`. -/
theorem boostedCoulombElectricTransverse_at_plane (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (t : ℝ) (bSep : EuclideanSpace ℝ (Fin 2)) :
    boostedCoulombElectricTransverse q hβ ⟨Sum.elim (fun _ ↦ t) ![0, bSep 0, bSep 1]⟩ =
      (q * γ β / (Real.sqrt (‖bSep‖ ^ 2 + (γ β * β * t) ^ 2)) ^ 3) •
        WithLp.toLp 2 ![0, bSep 0, bSep 1] := by
  rw [boostedCoulombElectricTransverse_eq, coulombRestRadius, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two, add_comm, add_assoc, mul_assoc]

/-- The transverse electric field and the magnetic field are exactly orthogonal. -/
theorem inner_boostedCoulombElectricTransverse_boostedCoulombMagnetic (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (x : SpaceTime) :
    ⟪boostedCoulombElectricTransverse q hβ x, boostedCoulombMagnetic q hβ x⟫_ℝ = 0 := by
  rw [boostedCoulombElectricTransverse_eq, boostedCoulombMagnetic_eq]
  simp [PiLp.inner_apply, PiLp.smul_apply, Fin.sum_univ_three, mul_assoc]
  ring

/-- The magnetic field magnitude is `|β|` times that of the transverse electric field. -/
theorem norm_boostedCoulombMagnetic_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    ‖boostedCoulombMagnetic q hβ x‖ = |β| * ‖boostedCoulombElectricTransverse q hβ x‖ := by
  rw [boostedCoulombMagnetic_eq, boostedCoulombElectricTransverse_eq, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_assoc]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm]

/-- The magnitude mismatch is the transverse electric magnitude divided by
`γ² (1 + |β|)`. -/
theorem norm_boostedCoulombElectricTransverse_sub_norm_boostedCoulombMagnetic (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (x : SpaceTime) :
    ‖boostedCoulombElectricTransverse q hβ x‖ - ‖boostedCoulombMagnetic q hβ x‖ =
      ‖boostedCoulombElectricTransverse q hβ x‖ / γ β ^ 2 / (1 + |β|) := by
  have h : 1 - |β| = (1 - β ^ 2) / (1 + |β|) := by
    apply (eq_div_iff (by positivity)).2
    nlinarith [sq_abs β]
  rw [norm_boostedCoulombMagnetic_eq, ← one_sub_mul, h, γ_sq β hβ]
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  ring

/-- Relative to the transverse electric field magnitude, the difference between the electric and
magnetic magnitudes is at most `1 / γ²`. This form also holds at points where both fields vanish. -/
theorem norm_boostedCoulombElectricTransverse_sub_norm_boostedCoulombMagnetic_le (q : ℝ)
    {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    ‖boostedCoulombElectricTransverse q hβ x‖ - ‖boostedCoulombMagnetic q hβ x‖ ≤
      ‖boostedCoulombElectricTransverse q hβ x‖ / γ β ^ 2 := by
  rw [norm_boostedCoulombElectricTransverse_sub_norm_boostedCoulombMagnetic]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (abs_nonneg β))

end EpsilonEridani.QFT.Scattering.Photoproduction
