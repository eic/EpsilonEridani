/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.HalfExtensions

/-!
# The spin-triplet states of two spin-one-half particles

Two particles of spin one half with total spin one have three states of definite spin projection
along the third axis `quantizationAxis`. In terms of the states `↑ = (1, 0)` and `↓ = (0, 1)` of one
particle they are

`|1, 1⟩ = ↑↑`, `|1, 0⟩ = (↑↓ + ↓↑) / √2`, `|1, -1⟩ = ↓↓`.

`tripletState i` is the state of projection `1 - i`, for `i = 0, 1, 2`. These are the magnetic
substates of a spin-one bound state of two such particles in a relative s-wave, and they label the
polarisation of the deuteron.

## Main definitions

* `EpsilonEridani.QuantumMechanics.SpinHalf.quantizationAxis`: the third coordinate axis.
* `EpsilonEridani.QuantumMechanics.SpinHalf.tripletState`: the three states.

## Main statements

* `tripletState_mem_symmetricTensors`: the states lie in the spin triplet, the symmetric part of
  `ℂ² ⊗ ℂ²`.
* `orthonormal_tripletState`: they are orthonormal.
* `Jalong_tensor_pauliSpinHalf_tripletState`: `tripletState i` has spin projection `1 - i` along the
  quantization axis.
-/

public section

open Matrix TensorProduct PauliMatrix PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation

namespace EpsilonEridani.QuantumMechanics.SpinHalf

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

local notation "↑ₛ" => (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))

local notation "↓ₛ" => (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))

/-- The third coordinate axis, as a direction in space: the quantization axis of the spin states
`tripletState`. -/
noncomputable def quantizationAxis : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

@[simp]
theorem coe_quantizationAxis :
    (quantizationAxis : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 := (rfl)

/-- The spin-triplet states of two spin-`1/2` particles with spin projection `1 - i` along the
quantization axis: `↑↑`, `(↑↓ + ↓↑) / √2` and `↓↓` for `i = 0, 1, 2`. -/
noncomputable def tripletState : Fin 3 → ℂ² ⊗[ℂ] ℂ² :=
  ![↑ₛ ⊗ₜ ↑ₛ, ((√2)⁻¹ : ℂ) • (↑ₛ ⊗ₜ ↓ₛ + ↓ₛ ⊗ₜ ↑ₛ), ↓ₛ ⊗ₜ ↓ₛ]

/-- The state of spin projection `1` is `↑↑`. -/
theorem tripletState_zero : tripletState 0 = ↑ₛ ⊗ₜ ↑ₛ := (rfl)

/-- The state of spin projection `0` is `(↑↓ + ↓↑) / √2`. -/
theorem tripletState_one :
    tripletState 1 = ((√2)⁻¹ : ℂ) • (↑ₛ ⊗ₜ ↓ₛ + ↓ₛ ⊗ₜ ↑ₛ) := (rfl)

/-- The state of spin projection `-1` is `↓↓`. -/
theorem tripletState_two : tripletState 2 = ↓ₛ ⊗ₜ ↓ₛ := (rfl)

/-- The triplet states are symmetric under the exchange of the two spins: they have total spin
one. -/
theorem tripletState_mem_symmetricTensors (i : Fin 3) :
    tripletState i ∈ TauCeti.symmetricTensors ℂ ℂ² := by
  rw [TauCeti.mem_symmetricTensors]
  fin_cases i <;> simp [tripletState, add_comm]

/-- The triplet states are orthonormal. -/
theorem orthonormal_tripletState : Orthonormal ℂ tripletState := by
  have h2 : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ * 2 = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
      inv_mul_cancel₀ two_ne_zero]
  have hud : inner ℂ ↑ₛ ↓ₛ = 0 := by simp [EuclideanSpace.inner_single_left]
  have hdu : inner ℂ ↓ₛ ↑ₛ = 0 := by simp [EuclideanSpace.inner_single_left]
  have huu : inner ℂ ↑ₛ ↑ₛ = 1 := by simp
  have hdd : inner ℂ ↓ₛ ↓ₛ = 1 := by simp
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [tripletState, inner_add_left, inner_add_right, inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²),
      inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²), hud, hdu, huu, hdd, -smul_add,
      -inner_self_eq_norm_sq_to_K]
  linear_combination h2

/-- The triplet states are normalised. -/
@[simp]
theorem norm_tripletState (i : Fin 3) : ‖tripletState i‖ = 1 :=
  orthonormal_tripletState.norm_eq_one i

/-- The triplet state `tripletState i` has total spin projection `1 - i` along the
quantization axis. -/
theorem Jalong_tensor_pauliSpinHalf_tripletState (i : Fin 3) :
    (tensor pauliSpinHalf pauliSpinHalf).Jalong (quantizationAxis : EuclideanSpace ℝ (Fin 3)).ofLp
        (tripletState i) =
      (1 - (i : ℂ)) • tripletState i := by
  have hup : toEuclideanLin (vectorMatrix (Pi.single 2 1)) ↑ₛ = ↑ₛ := by
    ext k
    fin_cases k <;> simp [vectorMatrix, pauliMatrix]
  have hdown : toEuclideanLin (vectorMatrix (Pi.single 2 1)) ↓ₛ = -↓ₛ := by
    ext k
    fin_cases k <;> simp [vectorMatrix, pauliMatrix]
  rw [Jalong_tensor_pauliSpinHalf, coe_quantizationAxis, PiLp.ofLp_single]
  fin_cases i <;> simp [tripletState, hup, hdown, tmul_neg, neg_tmul] <;> module

end EpsilonEridani.QuantumMechanics.SpinHalf
