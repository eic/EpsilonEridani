/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Electromagnetism.Kinematics.Boosts
public import Physlib.SpaceAndTime.SpaceTime.Boosts
import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions

/-!
# The Coulomb field of a uniformly moving charge

In units with light speed one, start from the static Coulomb field and apply the Lorentz action
to its field-strength tensor. The charged particle moves along spatial coordinate zero with
signed speed `β`. The time coordinate of the observation event is its zeroth spacetime component.

The component signs agree with Physlib's `electricField_eq_toFieldStrength_eval` and
`magneticField_coord_eq_toFieldStrength_eval`. The physical domain excludes the charge
worldline, where Lean's totalized division gives zero.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §11.10.
* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II,
  [Ch. 26](https://www.feynmanlectures.caltech.edu/II_26.html).
-/

public section

noncomputable section

open Lorentz LorentzGroup TensorProduct TensorSpecies Tensor Tensorial

namespace EpsilonEridani.Electromagnetism

private abbrev timeAxis : Lorentz.Vector 3 := Vector.basis (Sum.inl 0)

private abbrev spatialPosition (x : SpaceTime) : Lorentz.Vector 3 :=
  Vector.ofSpatialComponent x.spatialPart

/-- The static Coulomb field strength in the Physlib convention `F⁰ⁱ = -Eᵢ` with `c = 1`.
The Coulomb coefficient `q` includes the electrostatic constant. The field formula applies away
from the origin, where the denominator is nonzero. -/
def coulombFieldStrength (q : ℝ) (x : SpaceTime) : Lorentz.Vector 3 ⊗[ℝ] Lorentz.Vector 3 :=
  (q / ‖x.space‖ ^ 3) • (spatialPosition x ⊗ₜ[ℝ] timeAxis - timeAxis ⊗ₜ[ℝ] spatialPosition x)

/-- The coefficient of the static Coulomb field strength at spacetime indices `μ, ν`. -/
theorem coulombFieldStrength_eval (q : ℝ) (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {coulombFieldStrength q x | [μ] [ν]}ᵀ =
      (q / ‖x.space‖ ^ 3) * (μ.elim (fun _ ↦ 0) (fun i ↦ x (Sum.inr i)) *
        ν.elim (fun _ ↦ 1) (fun _ ↦ 0) - μ.elim (fun _ ↦ 1) (fun _ ↦ 0) *
        ν.elim (fun _ ↦ 0) (fun i ↦ x (Sum.inr i))) := by
  rw [Vector.toScalar_eval_eval_eq_tensorProduct_repr, coulombFieldStrength]
  cases μ <;> cases ν <;>
    simp [Module.Basis.tensorProduct_repr_tmul_apply, spatialPosition, timeAxis,
      Vector.ofSpatialComponent, Finsupp.single_apply, Fin.eq_zero, eq_comm]

/-- The static Coulomb field has no spatial-spatial field-strength components. -/
theorem coulombFieldStrength_eval_inr_inr (q : ℝ) (x : SpaceTime) (i j : Fin 3) :
    toScalar {coulombFieldStrength q x | [Sum.inr i] [Sum.inr j]}ᵀ = 0 := by
  rw [coulombFieldStrength_eval]
  simp

/-- The static Coulomb field strength is antisymmetric in its spacetime indices. -/
theorem coulombFieldStrength_eval_antisymm (q : ℝ) (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {coulombFieldStrength q x | [μ] [ν]}ᵀ =
      -toScalar {coulombFieldStrength q x | [ν] [μ]}ᵀ := by
  rw [coulombFieldStrength_eval, coulombFieldStrength_eval]
  ring

/-- The space-time component of the rest tensor is the negative of its time-space component. -/
theorem coulombFieldStrength_eval_inr_inl (q : ℝ) (x : SpaceTime) (i : Fin 3) :
    toScalar {coulombFieldStrength q x | [Sum.inr i] [Sum.inl 0]}ᵀ =
      -toScalar {coulombFieldStrength q x | [Sum.inl 0] [Sum.inr i]}ᵀ :=
  coulombFieldStrength_eval_antisymm q x (Sum.inr i) (Sum.inl 0)

/-- The field strength of a charge moving with signed speed `β` along spatial coordinate zero.
The inverse of Physlib's boost with parameter `β` sends the rest time axis to the worldline. -/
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

/-- The rest-frame radius in terms of the longitudinal and transverse lab coordinates. -/
theorem coulombRestRadius_def (β : ℝ) (x : SpaceTime) :
    coulombRestRadius β x = Real.sqrt ((γ β * (x (Sum.inr 0) - β * x (Sum.inl 0))) ^ 2 +
      x (Sum.inr 1) ^ 2 + x (Sum.inr 2) ^ 2) := (rfl)

/-- The rest-frame radius is nonnegative. -/
theorem coulombRestRadius_nonneg (β : ℝ) (x : SpaceTime) : 0 ≤ coulombRestRadius β x :=
  Real.sqrt_nonneg _

/-- The rest-frame radius vanishes exactly on the moving charge's worldline. -/
theorem coulombRestRadius_eq_zero_iff {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    coulombRestRadius β x = 0 ↔
      x (Sum.inr 0) = β * x (Sum.inl 0) ∧ x (Sum.inr 1) = 0 ∧ x (Sum.inr 2) = 0 := by
  have hγ : γ β ≠ 0 := by
    intro h
    simpa [h] using γ_sq_mul_one_sub_sq hβ
  rw [coulombRestRadius_def, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [hγ, sub_eq_zero, and_assoc]

/-- The rest-frame radius is the norm of the spatial component of the back-boosted event. -/
theorem coulombRestRadius_eq_norm (β : ℝ) (hβ : |β| < 1) (x : SpaceTime) :
    coulombRestRadius β x = ‖(boost (0 : Fin 3) β hβ • x).space‖ := by
  rw [SpaceTime.boost_x_smul, SpaceTime.space_toCoord_symm]
  simp [coulombRestRadius_def, Space.norm_eq, Fin.sum_univ_three]

/-- The electric field of the moving point charge in the lab frame. -/
def boostedCoulombElectricField (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    EuclideanSpace ℝ (Fin 3) :=
  FieldStrength.electricField (boostedCoulombFieldStrength q hβ x)

/-- The electric field is read from the boosted field-strength tensor. -/
theorem boostedCoulombElectricField_def (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombElectricField q hβ x =
      FieldStrength.electricField (boostedCoulombFieldStrength q hβ x) :=
  (rfl)

/-- The electric component read from the boosted field strength in Physlib's convention. -/
@[simp]
theorem boostedCoulombElectricField_apply (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime)
    (i : Fin 3) :
    boostedCoulombElectricField q hβ x i =
      -toScalar {boostedCoulombFieldStrength q hβ x | [Sum.inl 0] [Sum.inr i]}ᵀ := by
  rw [boostedCoulombElectricField_def, FieldStrength.electricField_apply]

/-- The magnetic field of the moving point charge in the lab frame. -/
def boostedCoulombMagneticField (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    EuclideanSpace ℝ (Fin 3) :=
  FieldStrength.magneticField (boostedCoulombFieldStrength q hβ x)

/-- The magnetic field is read from the boosted field-strength tensor. -/
theorem boostedCoulombMagneticField_def (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombMagneticField q hβ x =
      FieldStrength.magneticField (boostedCoulombFieldStrength q hβ x) :=
  (rfl)

/-- The magnetic component read from the boosted field strength using cyclic spatial indices. -/
@[simp]
theorem boostedCoulombMagneticField_apply (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime)
    (i : Fin 3) :
    boostedCoulombMagneticField q hβ x i =
      -toScalar {boostedCoulombFieldStrength q hβ x | [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ := by
  rw [boostedCoulombMagneticField_def, FieldStrength.magneticField_apply]

private theorem inv_boost_timeAxis_apply {β : ℝ} (hβ : |β| < 1) (μ : Fin 1 ⊕ Fin 3) :
    ((boost (0 : Fin 3) β hβ)⁻¹ • timeAxis) μ =
      μ.elim (fun _ ↦ γ β) ![γ β * β, 0, 0] := by
  rw [boost_inverse, SpaceTime.boost_x_smul]
  fin_cases μ <;> simp [timeAxis]

private theorem inv_boost_spatialPosition_apply {β : ℝ} (hβ : |β| < 1) (x : SpaceTime)
    (μ : Fin 1 ⊕ Fin 3) :
    ((boost (0 : Fin 3) β hβ)⁻¹ • spatialPosition (boost (0 : Fin 3) β hβ • x)) μ =
      let a := γ β ^ 2 * (x (Sum.inr 0) - β * x (Sum.inl 0))
      μ.elim (fun _ ↦ β * a) ![a, x (Sum.inr 1), x (Sum.inr 2)] := by
  have ht (y : SpaceTime) : spatialPosition y (Sum.inl 0) = 0 :=
    Vector.timeComponent_ofSpatialComponent y.spatialPart
  have hs (y : SpaceTime) (i : Fin 3) : spatialPosition y (Sum.inr i) = y (Sum.inr i) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
      (Vector.spatialPart_ofSpatialComponent y.spatialPart)
  rw [boost_inverse, SpaceTime.boost_x_smul (-β)]
  fin_cases μ <;> simp [ht, hs, SpaceTime.boost_x_smul] <;> ring

/-- The boosted Coulomb field strength at indices `μ, ν`, in terms of the lab event.
Here `u` is the charge's four-velocity and `w` is the boosted rest-frame spatial displacement. -/
theorem boostedCoulombFieldStrength_eval (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (x : SpaceTime) (μ ν : Fin 1 ⊕ Fin 3) :
    let a := γ β ^ 2 * (x (Sum.inr 0) - β * x (Sum.inl 0))
    let u : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ γ β) ![γ β * β, 0, 0]
    let w : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ β * a) ![a, x (Sum.inr 1), x (Sum.inr 2)]
    toScalar {boostedCoulombFieldStrength q hβ x | [μ] [ν]}ᵀ =
      (q / coulombRestRadius β x ^ 3) * (w μ * u ν - u μ * w ν) := by
  dsimp only
  rw [Vector.toScalar_eval_eval_eq_tensorProduct_repr, boostedCoulombFieldStrength_def,
    coulombFieldStrength, coulombRestRadius_eq_norm β hβ]
  simp [smul_comm, smul_sub, smul_prod, Module.Basis.tensorProduct_repr_tmul_apply,
    Vector.basis_repr_apply, inv_boost_timeAxis_apply, inv_boost_spatialPosition_apply]
  ring

/-- The electric field is the vector from the charge's lab position to the observation point
scaled by `q γ / r³`, with `r` the rest-frame distance. -/
theorem boostedCoulombElectricField_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombElectricField q hβ x = (q * γ β / coulombRestRadius β x ^ 3) •
      WithLp.toLp 2 ![x (Sum.inr 0) - β * x (Sum.inl 0), x (Sum.inr 1), x (Sum.inr 2)] := by
  ext i
  rw [boostedCoulombElectricField_apply, boostedCoulombFieldStrength_eval]
  simp only [PiLp.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
  fin_cases i
  · simp
    linear_combination
      (q * γ β * (x (Sum.inr 0) - β * x (Sum.inl 0)) / coulombRestRadius β x ^ 3) *
        γ_sq_mul_one_sub_sq hβ
  · simp
    ring
  · simp
    ring

/-- The magnetic field is `β e₀ × E`, where `e₀` points along the direction of motion for
positive `β`. -/
theorem boostedCoulombMagneticField_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombMagneticField q hβ x = (β * (q * γ β / coulombRestRadius β x ^ 3)) •
      WithLp.toLp 2 ![0, -x (Sum.inr 2), x (Sum.inr 1)] := by
  rw [boostedCoulombMagneticField_def, boostedCoulombFieldStrength_def]
  rw [FieldStrength.magneticField_inv_x_boost_eq hβ _ (coulombFieldStrength_eval_inr_inr q _)
    (coulombFieldStrength_eval_inr_inl q _)]
  rw [← boostedCoulombFieldStrength_def q hβ x, FieldStrength.transverseElectricField_eq,
    ← boostedCoulombElectricField_def, boostedCoulombElectricField_eq]
  ext i
  fin_cases i <;> simp [PiLp.smul_apply, mul_assoc]

/-- A charge at rest has zero magnetic field. -/
@[simp]
theorem boostedCoulombMagneticField_zero_speed (q : ℝ) (x : SpaceTime) :
    boostedCoulombMagneticField q (β := 0) (by simp) x = 0 := by
  simp [boostedCoulombMagneticField_eq]

end EpsilonEridani.Electromagnetism
