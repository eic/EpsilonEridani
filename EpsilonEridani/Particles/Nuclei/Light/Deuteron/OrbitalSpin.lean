/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.Wave
public import EpsilonEridani.QuantumMechanics.SpinHalf.TensorOperator
import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The deuteron channels on the orbital-spin space

The deuteron in the spin state `χ ∈ ℂ² ⊗ ℂ²` (a state of the spin triplet, which fixes its
polarisation) has the wave function

`ψ_χ(r) = (1 / √(4π)) ((u(|r|) / |r|) χ + (w(|r|) / (√8 |r|)) S₁₂(r̂) χ)`

of the relative position `r`, where `u` and `w` are the `r`-weighted radial amplitudes of the `³S₁`
and `³D₁` channels carried by `DeuteronWave` and `S₁₂(r̂)` is the tensor operator. This file builds
the two channel wave functions on the orbital-spin space `ℝ³ → ℂ² ⊗ ℂ²` of
`EpsilonEridani.QuantumMechanics.SpinHalf.tensorForceOperator`, and computes the matrix elements of
the tensor operator between them.

The two terms carry the quantum numbers of their channels:

* both have total angular momentum one: at each nonzero point `r` at which the radial amplitude
  is differentiable at `|r|`, the total angular momentum `J · b` acts on them as the total spin
  `S · b` acts on `χ` (`totalAngularMomentumAlong_tripletS1Wave`,
  `totalAngularMomentumAlong_tripletD1Wave`), and likewise for the deuteron wave function where
  both amplitudes are differentiable (`DeuteronWave.totalAngularMomentumAlong_orbitalSpinWave`).
  So when the amplitudes are differentiable at every positive radius, for `χ` in the spin triplet
  each family `χ ↦ ψ(χ)` is, away from the origin, a multiplet of `J = 1`. For the `³D₁` term
  this is the commutation of `S₁₂` with `J`;
* the `³S₁` term is a radial function times a constant spinor, so `L · b` annihilates it: it has
  orbital angular momentum zero (`orbitalAngularMomentumAlong_tripletS1Wave`). Each spin component
  of the `³D₁` term is a radial function times a harmonic homogeneous polynomial of degree two in
  `r` (`exists_mem_harmonicSubmodule_inner_tripletD1Wave`), of orbital angular momentum two;
* both have total spin one for `χ` in the spin triplet: their values lie in the triplet
  (`tripletS1Wave_apply_mem_symmetricTensors`, `tripletD1Wave_apply_mem_symmetricTensors`), and
  so do those of the deuteron wave function
  (`DeuteronWave.orbitalSpinWave_apply_mem_symmetricTensors`). The `³D₁` term takes values in the
  triplet for every `χ`, since the range of `S₁₂` lies there, and it vanishes for `χ` in the spin
  singlet (`tripletD1Wave_eq_zero_of_mem_antisymmetricTensors`).

For `χ` in the spin triplet, the tensor operator acts on the pair of radial amplitudes `(u, w)` by
the matrix `[[0, √8], [√8, -2]]` (`tensorForceOperator_tripletS1Wave`,
`tensorForceOperator_tripletD1Wave`, `DeuteronWave.tensorForceOperator_orbitalSpinWave`); in
particular the `³D₁` term is `S₁₂` applied to a `³S₁` term (`tripletD1Wave_def`). The angular
integrals over the sphere of radius `r > 0`, against the sphere measure `μ.toSphere` of total
mass `|S²|`, show that the channels are orthogonal and, for `χ` in the spin triplet, that the
`√8` makes the `³D₁` term as normalised as the `³S₁` term:

`∫_{S²} ⟪ψ_S(u', χ'), ψ_S(u, χ)⟫ = (|S²| / 4π) (u'(r) u(r) / r²) ⟪χ', χ⟫`,
`∫_{S²} ⟪ψ_D(w', χ'), ψ_D(w, χ)⟫ = (|S²| / 4π) (w'(r) w(r) / r²) ⟪χ', χ⟫`,

and the mixed integrals vanish. So for `χ` in the spin triplet the angular integral of two
channel sums is `(|S²| / 4π) ((u'(r) u(r) + w'(r) w(r)) / r²) ⟪χ', χ⟫`
(`integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave`), and that of the deuteron wave
function is `(|S²| / 4π) ((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`
(`DeuteronWave.integral_toSphere_inner_orbitalSpinWave_orbitalSpinWave`). The factor `1 / √(4π)`
of the spin-angle functions normalises the channels: for the volume measure `|S²| = 4π`
(`EuclideanSpace.volume_toSphere_real_univ_fin_three`), so the angular integral is
`((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`
(`DeuteronWave.integral_volume_toSphere_inner_orbitalSpinWave_orbitalSpinWave`). For `ψ' = ψ` and
`χ' = χ`, `r²` times this is `(u_S(r)² + u_D(r)²) ‖χ‖²`, whose radial integral is `‖χ‖²` by the
normalisation `∫₀^∞ (u_S² + u_D²) dr = 1` of `DeuteronWave`: the deuteron wave function is square
integrable on `ℝ³` (`DeuteronWave.memLp_orbitalSpinWave`), with norm `‖χ‖` for `χ` in the spin
triplet (`DeuteronWave.integral_norm_sq_orbitalSpinWave`). It is even in `r`
(`DeuteronWave.orbitalSpinWave_apply_neg`), and almost everywhere equal to its `³S₁` term when the
d-state probability vanishes (`DeuteronWave.orbitalSpinWave_ae_eq_of_dStateProbability_eq_zero`).
Consequently, for `χ` in the spin
triplet, the matrix elements of the tensor operator between the channels are the standard ones,

`⟨³S₁|S₁₂|³S₁⟩ = 0`, `⟨³D₁|S₁₂|³S₁⟩ = ⟨³S₁|S₁₂|³D₁⟩ = √8`, `⟨³D₁|S₁₂|³D₁⟩ = -2`,

each multiplying `|S²| / 4π` (which is `1` for the volume measure), the product of the radial
amplitudes divided by `r²`, and `⟪χ', χ⟫`
(`integral_toSphere_inner_tripletS1Wave_tensorForceOperator_tripletS1Wave_eq_zero` and its three
companions). The tensor operator is what couples the two channels of the deuteron; between two
channel sums, for `χ` in the spin triplet, its matrix element is
`(|S²| / 4π) ((√8 (u'(r) w(r) + w'(r) u(r)) - 2 w'(r) w(r)) / r²) ⟪χ', χ⟫`
(`integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave_tensorForceOperator`), and between two
deuteron wave functions it is
`(|S²| / 4π) ((√8 (u'_S(r) u_D(r) + u'_D(r) u_S(r)) - 2 u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`
(`DeuteronWave.integral_toSphere_inner_orbitalSpinWave_tensorForceOperator_orbitalSpinWave`).

## Main definitions

* `EpsilonEridani.Particles.Nuclei.tripletS1Wave u χ`: the `³S₁` wave function
  `r ↦ (u(|r|) / (√(4π) |r|)) χ`.
* `EpsilonEridani.Particles.Nuclei.tripletD1Wave w χ`: the `³D₁` wave function
  `r ↦ (w(|r|) / (√(4π) √8 |r|)) S₁₂(r̂) χ`.
* `EpsilonEridani.Particles.Nuclei.DeuteronWave.orbitalSpinWave ψ χ`: the deuteron wave function
  of the radial amplitudes `ψ` with polarisation `χ`.

## References

* J. M. Blatt and V. F. Weisskopf, *Theoretical Nuclear Physics*, Wiley (1952), Chapter II and
  Appendix A.
* T. E. O. Ericson and W. Weise, *Pions and Nuclei*, Clarendon Press (1988), Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Metric Real Set TensorProduct PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation
open EpsilonEridani.QuantumMechanics EpsilonEridani.QuantumMechanics.SpinHalf

namespace EpsilonEridani.Particles.Nuclei

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

/-- The `³S₁` wave function `r ↦ (u(|r|) / (√(4π) |r|)) χ` with `r`-weighted radial amplitude
`u` and constant spin state `χ`; it is a `³S₁` state when `χ` lies in the spin triplet. The factor
`1 / √(4π)` normalises the spin-angle part: against the volume sphere measure, of total mass `4π`,
the angular integral of `‖ψ_S(r)‖²` is `(u(r) / r)² ‖χ‖²`. At the origin it takes the value
`0`. -/
def tripletS1Wave (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) : ℂ² ⊗[ℂ] ℂ² :=
  ((u ‖x‖ / (√(4 * π) * ‖x‖) : ℝ) : ℂ) • χ

/-- The `³D₁` wave function `r ↦ (w(|r|) / (√(4π) √8 |r|)) S₁₂(r̂) χ` with `r`-weighted radial
amplitude `w`, built from the spin state `χ`; it is a `³D₁` state when `χ` lies in the spin
triplet, and it vanishes when `χ` lies in the singlet. The factor `1 / (√(4π) √8)` normalises
the spin-angle part for `χ` in the spin triplet: against the volume sphere measure, of total mass
`4π`, the angular integral of `‖ψ_D(r)‖²` is `(w(r) / r)² ‖χ‖²`. At the origin it takes the
value `0`. It is defined as the tensor operator applied to the `³S₁` wave function of amplitude
`w / √8` (`tripletD1Wave_def`), with the pointwise form `tripletD1Wave_apply`. -/
def tripletD1Wave (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) : ℝ³ → ℂ² ⊗[ℂ] ℂ² :=
  tensorForceOperator (tripletS1Wave ((√8)⁻¹ • w) χ)

/-- The value of the `³S₁` wave function at `r`. -/
theorem tripletS1Wave_apply (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletS1Wave u χ x = ((u ‖x‖ / (√(4 * π) * ‖x‖) : ℝ) : ℂ) • χ :=
  (rfl)

/-- The `³D₁` wave function of amplitude `w` is the tensor operator applied to the `³S₁` wave
function of amplitude `w / √8`. -/
theorem tripletD1Wave_def (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave w χ = tensorForceOperator (tripletS1Wave ((√8)⁻¹ • w) χ) :=
  (rfl)

/-- The value of the `³D₁` wave function at `r`. -/
theorem tripletD1Wave_apply (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletD1Wave w χ x =
      ((w ‖x‖ / (√(4 * π) * (√8 * ‖x‖)) : ℝ) : ℂ) • tensorForceOperatorAt (‖x‖⁻¹ • x).ofLp χ := by
  rw [tripletD1Wave_def, tensorForceOperator_apply, tripletS1Wave_apply, map_smul, Pi.smul_apply,
    smul_eq_mul]
  congr 2
  ring

/-- The `³S₁` wave function vanishes at the origin. -/
@[simp]
theorem tripletS1Wave_apply_zero (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) : tripletS1Wave u χ 0 = 0 := by
  simp [tripletS1Wave_apply]

/-- The `³D₁` wave function vanishes at the origin. -/
@[simp]
theorem tripletD1Wave_apply_zero (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) : tripletD1Wave w χ 0 = 0 := by
  simp [tripletD1Wave_apply]

/-- The `³S₁` wave function of the zero radial amplitude vanishes. -/
@[simp]
theorem tripletS1Wave_zero_left (χ : ℂ² ⊗[ℂ] ℂ²) : tripletS1Wave 0 χ = 0 := by
  ext x
  simp [tripletS1Wave_apply]

/-- The `³D₁` wave function of the zero radial amplitude vanishes. -/
@[simp]
theorem tripletD1Wave_zero_left (χ : ℂ² ⊗[ℂ] ℂ²) : tripletD1Wave 0 χ = 0 := by
  ext x
  simp [tripletD1Wave_apply]

/-- The `³S₁` wave function of the zero spin state vanishes. -/
@[simp]
theorem tripletS1Wave_zero_right (u : ℝ → ℝ) : tripletS1Wave u 0 = 0 := by
  ext x
  simp [tripletS1Wave_apply]

/-- The `³D₁` wave function of the zero spin state vanishes. -/
@[simp]
theorem tripletD1Wave_zero_right (w : ℝ → ℝ) : tripletD1Wave w 0 = 0 := by
  rw [tripletD1Wave_def, tripletS1Wave_zero_right, map_zero]

/-- The `³S₁` wave function is additive in its radial amplitude. -/
@[simp]
theorem tripletS1Wave_add_left (u u' : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave (u + u') χ = tripletS1Wave u χ + tripletS1Wave u' χ := by
  ext x
  simp only [tripletS1Wave_apply, Pi.add_apply, add_div, Complex.ofReal_add, add_smul]

/-- The `³D₁` wave function is additive in its radial amplitude. -/
@[simp]
theorem tripletD1Wave_add_left (w w' : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave (w + w') χ = tripletD1Wave w χ + tripletD1Wave w' χ := by
  ext x
  simp only [tripletD1Wave_apply, Pi.add_apply, add_div, Complex.ofReal_add, add_smul]

/-- The `³S₁` wave function is homogeneous in its radial amplitude. -/
@[simp]
theorem tripletS1Wave_smul_left (c : ℝ) (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave (c • u) χ = c • tripletS1Wave u χ := by
  ext x
  simp [tripletS1Wave_apply, ← smul_assoc, mul_div_assoc]

/-- The `³D₁` wave function is homogeneous in its radial amplitude. -/
@[simp]
theorem tripletD1Wave_smul_left (c : ℝ) (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave (c • w) χ = c • tripletD1Wave w χ := by
  rw [tripletD1Wave_def, tripletD1Wave_def, smul_comm, tripletS1Wave_smul_left,
    LinearMap.map_smul_of_tower]

/-- The `³S₁` wave function is additive in its spin state. -/
@[simp]
theorem tripletS1Wave_add_right (u : ℝ → ℝ) (χ χ' : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave u (χ + χ') = tripletS1Wave u χ + tripletS1Wave u χ' := by
  ext x
  simp only [tripletS1Wave_apply, Pi.add_apply, smul_add]

/-- The `³D₁` wave function is additive in its spin state. -/
@[simp]
theorem tripletD1Wave_add_right (w : ℝ → ℝ) (χ χ' : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave w (χ + χ') = tripletD1Wave w χ + tripletD1Wave w χ' := by
  simp only [tripletD1Wave_def, tripletS1Wave_add_right, map_add]

/-- The `³S₁` wave function is `ℂ`-homogeneous in its spin state. -/
@[simp]
theorem tripletS1Wave_smul_right (u : ℝ → ℝ) (c : ℂ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave u (c • χ) = c • tripletS1Wave u χ := by
  ext x
  simp only [tripletS1Wave_apply, Pi.smul_apply, smul_comm c]

/-- The `³D₁` wave function is `ℂ`-homogeneous in its spin state. -/
@[simp]
theorem tripletD1Wave_smul_right (w : ℝ → ℝ) (c : ℂ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave w (c • χ) = c • tripletD1Wave w χ := by
  simp only [tripletD1Wave_def, tripletS1Wave_smul_right, map_smul]

/-- The `³S₁` wave function of a spin state `χ` in the spin triplet takes values in the triplet:
it has total spin one. -/
theorem tripletS1Wave_apply_mem_symmetricTensors (u : ℝ → ℝ) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (x : ℝ³) :
    tripletS1Wave u χ x ∈ TauCeti.symmetricTensors ℂ ℂ² := by
  rw [tripletS1Wave_apply]
  exact Submodule.smul_mem _ _ hχ

/-- The `³D₁` wave function takes values in the spin triplet: it has total spin one. This holds
for every spin state `χ`, since the range of the tensor operator lies in the triplet. -/
theorem tripletD1Wave_apply_mem_symmetricTensors (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletD1Wave w χ x ∈ TauCeti.symmetricTensors ℂ ℂ² := by
  rw [tripletD1Wave_apply]
  exact Submodule.smul_mem _ _ (tensorForceOperatorAt_apply_mem_symmetricTensors _ χ)

/-- The `³S₁` wave function of the negated radial amplitude is the negated wave function. -/
@[simp]
theorem tripletS1Wave_neg_left (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave (-u) χ = -tripletS1Wave u χ := by
  ext x
  simp only [tripletS1Wave_apply, Pi.neg_apply, neg_div, Complex.ofReal_neg, neg_smul]

/-- The `³D₁` wave function of the negated radial amplitude is the negated wave function. -/
@[simp]
theorem tripletD1Wave_neg_left (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave (-w) χ = -tripletD1Wave w χ := by
  simp only [tripletD1Wave_def, smul_neg, tripletS1Wave_neg_left, map_neg]

/-- The `³S₁` wave function of a difference of radial amplitudes is the difference of the wave
functions. -/
@[simp]
theorem tripletS1Wave_sub_left (u u' : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave (u - u') χ = tripletS1Wave u χ - tripletS1Wave u' χ := by
  simp only [sub_eq_add_neg, tripletS1Wave_add_left, tripletS1Wave_neg_left]

/-- The `³D₁` wave function of a difference of radial amplitudes is the difference of the wave
functions. -/
@[simp]
theorem tripletD1Wave_sub_left (w w' : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave (w - w') χ = tripletD1Wave w χ - tripletD1Wave w' χ := by
  simp only [sub_eq_add_neg, tripletD1Wave_add_left, tripletD1Wave_neg_left]

/-- The `³S₁` wave function of the negated spin state is the negated wave function. -/
@[simp]
theorem tripletS1Wave_neg_right (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave u (-χ) = -tripletS1Wave u χ := by
  ext x
  simp only [tripletS1Wave_apply, Pi.neg_apply, smul_neg]

/-- The `³D₁` wave function of the negated spin state is the negated wave function. -/
@[simp]
theorem tripletD1Wave_neg_right (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave w (-χ) = -tripletD1Wave w χ := by
  simp only [tripletD1Wave_def, tripletS1Wave_neg_right, map_neg]

/-- The `³S₁` wave function of a difference of spin states is the difference of the wave
functions. -/
@[simp]
theorem tripletS1Wave_sub_right (u : ℝ → ℝ) (χ χ' : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave u (χ - χ') = tripletS1Wave u χ - tripletS1Wave u χ' := by
  simp only [sub_eq_add_neg, tripletS1Wave_add_right, tripletS1Wave_neg_right]

/-- The `³D₁` wave function of a difference of spin states is the difference of the wave
functions. -/
@[simp]
theorem tripletD1Wave_sub_right (w : ℝ → ℝ) (χ χ' : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave w (χ - χ') = tripletD1Wave w χ - tripletD1Wave w χ' := by
  simp only [sub_eq_add_neg, tripletD1Wave_add_right, tripletD1Wave_neg_right]

/-- There is no spin-singlet `³D₁` wave function: `tripletD1Wave w χ = 0` for `χ` in the spin
singlet, which the tensor operator annihilates. -/
theorem tripletD1Wave_eq_zero_of_mem_antisymmetricTensors (w : ℝ → ℝ) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.antisymmetricTensors ℂ ℂ²) : tripletD1Wave w χ = 0 := by
  ext x
  rw [tripletD1Wave_apply, ← (antisymmetrizer_apply_eq_self_iff χ).2 hχ, ← mul_apply_eq_comp,
    tensorForceOperatorAt_mul_antisymmetrizer]
  simp

/-- On the sphere of radius `|r|`, the `³S₁` wave function is the constant
`(u(|r|) / (√(4π) |r|)) χ`. -/
theorem tripletS1Wave_apply_smul (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) (n : sphere (0 : ℝ³) 1) :
    tripletS1Wave u χ (r • (n : ℝ³)) = ((u |r| / (√(4 * π) * |r|) : ℝ) : ℂ) • χ := by
  simp [tripletS1Wave_apply, norm_smul]

/-- On the sphere of radius `|r|`, the `³D₁` wave function is
`(w(|r|) / (√(4π) √8 |r|)) S₁₂(n) χ` at the direction `n`: the tensor operator is even in the
direction. -/
theorem tripletD1Wave_apply_smul (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) (n : sphere (0 : ℝ³) 1) :
    tripletD1Wave w χ (r • (n : ℝ³)) =
      ((w |r| / (√(4 * π) * (√8 * |r|)) : ℝ) : ℂ) • tensorForceOperatorAt (n : ℝ³).ofLp χ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hnorm : ‖r • (n : ℝ³)‖ = |r| := by
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
  have hsq : (|r|⁻¹ * r) ^ 2 = 1 := by
    rw [inv_mul_eq_div, div_pow, sq_abs, div_self (pow_ne_zero 2 hr)]
  rw [tripletD1Wave_apply, hnorm, smul_smul, WithLp.ofLp_smul, tensorForceOperatorAt_smul,
    ← Complex.ofReal_pow, hsq, Complex.ofReal_one, one_smul]

/-! ### The tensor operator between the two channels -/

private theorem ofReal_sqrt_eight_sq : ((√8 : ℝ) : ℂ) ^ 2 = 8 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem ofReal_sqrt_four_mul_pi_sq : ((√(4 * π) : ℝ) : ℂ) ^ 2 = 4 * π := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- The tensor operator maps the `³S₁` wave function of amplitude `u` to `√8` times the `³D₁` wave
function of amplitude `u`. -/
@[simp]
theorem tensorForceOperator_tripletS1Wave (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tensorForceOperator (tripletS1Wave u χ) = √8 • tripletD1Wave u χ := by
  rw [← tripletD1Wave_smul_left, tripletD1Wave_def, inv_smul_smul₀ (by positivity : √8 ≠ 0)]

/-- For `χ` in the spin triplet, the tensor operator maps the `³D₁` wave function of amplitude `w`
to `√8` times the `³S₁` wave function of amplitude `w` minus twice the `³D₁` wave function of
amplitude `w`. -/
theorem tensorForceOperator_tripletD1Wave (w : ℝ → ℝ) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    tensorForceOperator (tripletD1Wave w χ) =
      √8 • tripletS1Wave w χ - (2 : ℝ) • tripletD1Wave w χ := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [tensorForceOperator_apply, tripletD1Wave_apply, map_smul,
    tensorForceOperatorAt_tensorForceOperatorAt_apply_of_norm_eq_one (by simp [norm_smul, hx]) hχ]
  simp only [Pi.sub_apply, Pi.smul_apply, tripletS1Wave_apply, tripletD1Wave_apply]
  match_scalars
  · simp only [Complex.coe_algebraMap]
    have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
    have hπ : ((√(4 * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(4 * π) ≠ 0)
    have h8 : ((√8 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √8 ≠ 0)
    field_simp
    linear_combination -((w ‖x‖ : ℝ) : ℂ) * ofReal_sqrt_eight_sq
  · ring

/-- The `³S₁` wave function has orbital angular momentum zero: `L · b` annihilates it for every
axis `b`, since it depends on `r` only through `|r|`. No differentiability of the amplitude is
needed. -/
@[simp]
theorem orbitalAngularMomentumAlong_tripletS1Wave (b : Fin 3 → ℝ) (u : ℝ → ℝ)
    (χ : ℂ² ⊗[ℂ] ℂ²) : orbitalAngularMomentumAlong b (tripletS1Wave u χ) = 0 := by
  rw [funext (tripletS1Wave_apply u χ)]
  exact orbitalAngularMomentumAlong_comp_norm b
    fun s ↦ ((u s / (√(4 * π) * s) : ℝ) : ℂ) • χ

/-- The `³D₁` wave function has orbital angular momentum two: each of its spin components is the
radial factor `w(|r|) / (√(4π) √8 |r|³)` times a harmonic homogeneous polynomial of degree two in
`r`, `⟪χ', ψ_D(r)⟫ = (w(|r|) / (√(4π) √8 |r|³)) p(r)` with `p ∈ H₂`. -/
theorem exists_mem_harmonicSubmodule_inner_tripletD1Wave (w : ℝ → ℝ) (χ' χ : ℂ² ⊗[ℂ] ℂ²) :
    ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ 2, ∀ x : ℝ³,
      inner ℂ χ' (tripletD1Wave w χ x) =
        ((w ‖x‖ / (√(4 * π) * (√8 * ‖x‖ ^ 3)) : ℝ) : ℂ) *
          MvPolynomial.eval (fun i ↦ (x i : ℂ)) p := by
  obtain ⟨p, hp, hpe⟩ := exists_mem_harmonicSubmodule_eval_eq_inner_tensorForceOperatorAt_apply χ' χ
  refine ⟨p, hp, fun x ↦ ?_⟩
  simp only [hpe, tripletD1Wave_apply, WithLp.ofLp_smul, tensorForceOperatorAt_smul,
    LinearMap.smul_apply, inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²)]
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · simp [hx]
  · have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx
    push_cast
    field_simp

/-! ### The total angular momentum -/

/-- The radial factor `u(|r|) / (√(4π) |r|)` of the `³S₁` wave function is differentiable away
from the origin wherever `u` is. -/
private theorem differentiableAt_tripletS1Wave_radial {u : ℝ → ℝ} {x : ℝ³} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u ‖x‖) :
    DifferentiableAt ℝ (fun y : ℝ³ ↦ ((u ‖y‖ / (√(4 * π) * ‖y‖) : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x
    ((hu.div (differentiableAt_id.const_mul _)
      (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hx)) :
      DifferentiableAt ℝ (fun s ↦ u s / (√(4 * π) * s)) ‖x‖).comp x
      (DifferentiableAt.norm ℝ (f := id) differentiableAt_id hx))

/-- The `³S₁` wave function is its radial factor times the constant `χ`. -/
private theorem tripletS1Wave_eq_smul_const (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave u χ = fun y ↦ ((u ‖y‖ / (√(4 * π) * ‖y‖) : ℝ) : ℂ) • (fun _ : ℝ³ ↦ χ) y :=
  funext (tripletS1Wave_apply u χ)

/-- Away from the origin the `³S₁` wave function is differentiable wherever its amplitude is. -/
theorem differentiableAt_tripletS1Wave {u : ℝ → ℝ} (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u ‖x‖) : DifferentiableAt ℝ (tripletS1Wave u χ) x := by
  rw [tripletS1Wave_eq_smul_const]
  exact (differentiableAt_tripletS1Wave_radial hx hu).smul_const χ

/-- Away from the origin the `³D₁` wave function is differentiable wherever its amplitude is. -/
theorem differentiableAt_tripletD1Wave {w : ℝ → ℝ} (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0)
    (hw : DifferentiableAt ℝ w ‖x‖) : DifferentiableAt ℝ (tripletD1Wave w χ) x := by
  rw [tripletD1Wave_def]
  exact differentiableAt_tensorForceOperator hx
    (differentiableAt_tripletS1Wave χ hx (hw.const_smul _))

/-- At a nonzero point `x` at which the amplitude `u` is differentiable at `‖x‖`, `J · b` acts on
`tripletS1Wave u χ` as the total spin `S · b` acts on `χ`. So if `u` is differentiable at every
positive radius, then for `χ` in the spin triplet the family `χ ↦ tripletS1Wave u χ` is, away from
the origin, a multiplet of `J = 1`. -/
theorem totalAngularMomentumAlong_tripletS1Wave (b : Fin 3 → ℝ) {u : ℝ → ℝ}
    (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖) :
    totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf) (tripletS1Wave u χ) x =
      tripletS1Wave u ((tensor pauliSpinHalf pauliSpinHalf).Jalong b χ) x := by
  rw [tripletS1Wave_eq_smul_const,
    totalAngularMomentumAlong_smul_comp_norm (f := fun s ↦ ((u s / (√(4 * π) * s) : ℝ) : ℂ)) b _
      (differentiableAt_tripletS1Wave_radial hx hu) (differentiableAt_const (c := χ)),
    totalAngularMomentumAlong_const, tripletS1Wave_apply]

/-- At a nonzero point `x` at which the amplitude `w` is differentiable at `‖x‖`, `J · b` acts on
`tripletD1Wave w χ` as the total spin `S · b` acts on `χ`. So if `w` is differentiable at every
positive radius, then for `χ` in the spin triplet the family `χ ↦ tripletD1Wave w χ` is, away from
the origin, a multiplet of `J = 1`. This uses that the tensor operator commutes with `J`. -/
theorem totalAngularMomentumAlong_tripletD1Wave (b : Fin 3 → ℝ) {w : ℝ → ℝ}
    (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0) (hw : DifferentiableAt ℝ w ‖x‖) :
    totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf) (tripletD1Wave w χ) x =
      tripletD1Wave w ((tensor pauliSpinHalf pauliSpinHalf).Jalong b χ) x := by
  have hw' : DifferentiableAt ℝ ((√8)⁻¹ • w) ‖x‖ := hw.const_smul _
  rw [tripletD1Wave_def,
    totalAngularMomentumAlong_tensorForceOperator b hx (differentiableAt_tripletS1Wave χ hx hw'),
    tensorForceOperator_apply, totalAngularMomentumAlong_tripletS1Wave b χ hx hw',
    ← tensorForceOperator_apply, ← tripletD1Wave_def]

/-! ### The deuteron wave function -/

namespace DeuteronWave

/-- The deuteron wave function on the orbital-spin space,
`ψ_χ(r) = (1 / √(4π)) ((u_S(|r|) / |r|) χ + (u_D(|r|) / (√8 |r|)) S₁₂(r̂) χ)`. For the deuteron
the spin state `χ` lies in the spin triplet and fixes the polarisation. The factor `1 / √(4π)`
normalises the spin-angle functions for the volume measure
(`integral_volume_toSphere_inner_orbitalSpinWave_orbitalSpinWave`). -/
def orbitalSpinWave (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) : ℝ³ → ℂ² ⊗[ℂ] ℂ² :=
  tripletS1Wave ψ.uS χ + tripletD1Wave ψ.uD χ

/-- The deuteron wave function is the sum of its two channel wave functions. -/
theorem orbitalSpinWave_def (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave χ = tripletS1Wave ψ.uS χ + tripletD1Wave ψ.uD χ :=
  (rfl)

/-- The deuteron wave function of the zero polarisation vanishes. -/
@[simp]
theorem orbitalSpinWave_zero_right (ψ : DeuteronWave) : ψ.orbitalSpinWave 0 = 0 := by
  simp [orbitalSpinWave_def]

/-- The deuteron wave function is additive in its polarisation. -/
@[simp]
theorem orbitalSpinWave_add_right (ψ : DeuteronWave) (χ χ' : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave (χ + χ') = ψ.orbitalSpinWave χ + ψ.orbitalSpinWave χ' := by
  rw [orbitalSpinWave_def, orbitalSpinWave_def, orbitalSpinWave_def, tripletS1Wave_add_right,
    tripletD1Wave_add_right]
  abel

/-- The deuteron wave function is `ℂ`-homogeneous in its polarisation. -/
@[simp]
theorem orbitalSpinWave_smul_right (ψ : DeuteronWave) (c : ℂ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave (c • χ) = c • ψ.orbitalSpinWave χ := by
  rw [orbitalSpinWave_def, orbitalSpinWave_def, tripletS1Wave_smul_right, tripletD1Wave_smul_right,
    smul_add]

/-- The deuteron wave function of the negated polarisation is the negated wave function. -/
@[simp]
theorem orbitalSpinWave_neg_right (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave (-χ) = -ψ.orbitalSpinWave χ := by
  rw [orbitalSpinWave_def, orbitalSpinWave_def, tripletS1Wave_neg_right, tripletD1Wave_neg_right,
    neg_add]

/-- The deuteron wave function of a difference of polarisations is the difference of the wave
functions. -/
@[simp]
theorem orbitalSpinWave_sub_right (ψ : DeuteronWave) (χ χ' : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave (χ - χ') = ψ.orbitalSpinWave χ - ψ.orbitalSpinWave χ' := by
  simp only [sub_eq_add_neg, orbitalSpinWave_add_right, orbitalSpinWave_neg_right]

/-- Away from the origin the deuteron wave function is differentiable wherever its two radial
amplitudes are. -/
theorem differentiableAt_orbitalSpinWave (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³}
    (hx : x ≠ 0) (hS : DifferentiableAt ℝ ψ.uS ‖x‖) (hD : DifferentiableAt ℝ ψ.uD ‖x‖) :
    DifferentiableAt ℝ (ψ.orbitalSpinWave χ) x :=
  (differentiableAt_tripletS1Wave χ hx hS).add (differentiableAt_tripletD1Wave χ hx hD)

/-- The deuteron wave function vanishes at the origin. -/
@[simp]
theorem orbitalSpinWave_apply_zero (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave χ 0 = 0 := by
  simp [orbitalSpinWave_def]

/-- The deuteron wave function with polarisation `χ` in the spin triplet takes values in the
triplet: the deuteron has total spin one. -/
theorem orbitalSpinWave_apply_mem_symmetricTensors (ψ : DeuteronWave) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (x : ℝ³) :
    ψ.orbitalSpinWave χ x ∈ TauCeti.symmetricTensors ℂ ℂ² := by
  rw [orbitalSpinWave_def, Pi.add_apply]
  exact Submodule.add_mem _ (tripletS1Wave_apply_mem_symmetricTensors _ hχ x)
    (tripletD1Wave_apply_mem_symmetricTensors _ χ x)

/-- At a nonzero point `x` at which both radial amplitudes are differentiable at `‖x‖`, `J · b`
acts on the deuteron wave function as the total spin `S · b` acts on its polarisation `χ`. So if
both amplitudes are differentiable at every positive radius, then for `χ` in the spin triplet the
deuteron states form, away from the origin, a multiplet of `J = 1`. -/
theorem totalAngularMomentumAlong_orbitalSpinWave (b : Fin 3 → ℝ) (ψ : DeuteronWave)
    (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0) (hS : DifferentiableAt ℝ ψ.uS ‖x‖)
    (hD : DifferentiableAt ℝ ψ.uD ‖x‖) :
    totalAngularMomentumAlong b (tensor pauliSpinHalf pauliSpinHalf) (ψ.orbitalSpinWave χ) x =
      ψ.orbitalSpinWave ((tensor pauliSpinHalf pauliSpinHalf).Jalong b χ) x := by
  rw [orbitalSpinWave_def,
    totalAngularMomentumAlong_add b _ (differentiableAt_tripletS1Wave χ hx hS)
      (differentiableAt_tripletD1Wave χ hx hD), totalAngularMomentumAlong_tripletS1Wave b χ hx hS,
    totalAngularMomentumAlong_tripletD1Wave b χ hx hD, orbitalSpinWave_def, Pi.add_apply]

/-- For `χ` in the spin triplet, the tensor operator acts on the channel amplitudes `(u_S, u_D)` of
a deuteron wave function by the matrix `[[0, √8], [√8, -2]]`:
`S₁₂ ψ_χ = √8 ψ_S(u_D, χ) + (√8 ψ_D(u_S, χ) - 2 ψ_D(u_D, χ))`. -/
theorem tensorForceOperator_orbitalSpinWave (ψ : DeuteronWave) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    tensorForceOperator (ψ.orbitalSpinWave χ) =
      √8 • tripletS1Wave ψ.uD χ + (√8 • tripletD1Wave ψ.uS χ - (2 : ℝ) • tripletD1Wave ψ.uD χ) := by
  rw [orbitalSpinWave_def, map_add, tensorForceOperator_tripletS1Wave,
    tensorForceOperator_tripletD1Wave _ hχ, add_sub_left_comm]

end DeuteronWave

/-! ### Angular integrals and the channel matrix elements -/

variable (μ : Measure ℝ³) [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- The angular integral of the inner product of two `³S₁` wave functions on the sphere of radius
`r > 0`: `∫_{S²} ⟪ψ_S(u', χ'), ψ_S(u, χ)⟫ = (|S²| / 4π) (u'(r) u(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletS1Wave_tripletS1Wave (u' u : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u' χ' (r • (n : ℝ³)))
        (tripletS1Wave u χ (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) * (u' r * u r / r ^ 2) * inner ℂ χ' χ := by
  simp only [tripletS1Wave_apply_smul, abs_of_pos hr, inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²),
    inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²), integral_const, Complex.real_smul, Complex.conj_ofReal]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  rw [ofReal_sqrt_four_mul_pi_sq]
  ring

/-- On the sphere of radius `|r|`, the inner product of the `³S₁` and `³D₁` wave functions at the
direction `n` is `(u(|r|) / (√(4π) |r|)) (w(|r|) / (√(4π) √8 |r|)) ⟪χ', S₁₂(n) χ⟫`. -/
theorem inner_tripletS1Wave_apply_smul_tripletD1Wave_apply_smul (u w : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) (n : sphere (0 : ℝ³) 1) :
    inner ℂ (tripletS1Wave u χ' (r • (n : ℝ³))) (tripletD1Wave w χ (r • (n : ℝ³))) =
      ((u |r| / (√(4 * π) * |r|) : ℝ) : ℂ) * ((w |r| / (√(4 * π) * (√8 * |r|)) : ℝ) : ℂ) *
        inner ℂ χ' (tensorForceOperatorAt (n : ℝ³).ofLp χ) := by
  rw [tripletS1Wave_apply_smul, tripletD1Wave_apply_smul,
    inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²), inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²),
    Complex.conj_ofReal, mul_assoc]

/-- On the sphere of radius `|r|`, the inner product of two `³D₁` wave functions at the direction
`n` is `(w'(|r|) / (√(4π) √8 |r|)) (w(|r|) / (√(4π) √8 |r|)) ⟪S₁₂(n) χ', S₁₂(n) χ⟫`. -/
theorem inner_tripletD1Wave_apply_smul_tripletD1Wave_apply_smul (w' w : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) (n : sphere (0 : ℝ³) 1) :
    inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³))) (tripletD1Wave w χ (r • (n : ℝ³))) =
      ((w' |r| / (√(4 * π) * (√8 * |r|)) : ℝ) : ℂ) *
        ((w |r| / (√(4 * π) * (√8 * |r|)) : ℝ) : ℂ) *
        inner ℂ (tensorForceOperatorAt (n : ℝ³).ofLp χ')
          (tensorForceOperatorAt (n : ℝ³).ofLp χ) := by
  rw [tripletD1Wave_apply_smul, tripletD1Wave_apply_smul,
    inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²), inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²),
    Complex.conj_ofReal, mul_assoc]

/-- The `³S₁` and `³D₁` wave functions are orthogonal on every sphere centred at the origin. -/
theorem integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero (u w : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u χ' (r • (n : ℝ³)))
        (tripletD1Wave w χ (r • (n : ℝ³))) ∂μ.toSphere = 0 := by
  simp_rw [inner_tripletS1Wave_apply_smul_tripletD1Wave_apply_smul]
  rw [integral_const_mul, integral_toSphere_inner_tensorForceOperatorAt_apply_eq_zero, mul_zero]

/-- The `³D₁` and `³S₁` wave functions are orthogonal on every sphere centred at the origin. -/
theorem integral_toSphere_inner_tripletD1Wave_tripletS1Wave_eq_zero (w u : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w χ' (r • (n : ℝ³)))
        (tripletS1Wave u χ (r • (n : ℝ³))) ∂μ.toSphere = 0 := by
  simp_rw [← inner_conj_symm (tripletD1Wave w χ' _)]
  rw [integral_conj, integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ u w χ χ' r,
    map_zero]

/-- The angular integral of the inner product of two `³D₁` wave functions on the sphere of radius
`r > 0`, for `χ` in the spin triplet:
`∫_{S²} ⟪ψ_D(w', χ'), ψ_D(w, χ)⟫ = (|S²| / 4π) (w'(r) w(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletD1Wave_tripletD1Wave (w' w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³)))
        (tripletD1Wave w χ (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) * (w' r * w r / r ^ 2) * inner ℂ χ' χ := by
  simp_rw [inner_tripletD1Wave_apply_smul_tripletD1Wave_apply_smul, abs_of_pos hr]
  rw [integral_const_mul,
    integral_toSphere_inner_tensorForceOperatorAt_apply_tensorForceOperatorAt_apply μ χ' hχ]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  rw [ofReal_sqrt_eight_sq, ofReal_sqrt_four_mul_pi_sq]
  ring

/-- On the sphere of radius `|r|`, the `³S₁` wave function depends continuously on the
direction. -/
theorem continuous_tripletS1Wave_apply_smul (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) :
    Continuous fun n : sphere (0 : ℝ³) 1 ↦ tripletS1Wave u χ (r • (n : ℝ³)) := by
  simp_rw [tripletS1Wave_apply_smul]
  exact continuous_const

/-- On the sphere of radius `|r|`, the `³D₁` wave function depends continuously on the
direction. -/
theorem continuous_tripletD1Wave_apply_smul (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) :
    Continuous fun n : sphere (0 : ℝ³) 1 ↦ tripletD1Wave w χ (r • (n : ℝ³)) := by
  simp_rw [tripletD1Wave_apply_smul]
  exact ((continuous_tensorForceOperatorAt_apply χ).comp continuous_subtypeVal).const_smul
    ((w |r| / (√(4 * π) * (√8 * |r|)) : ℝ) : ℂ)

/-- The angular integral of the inner product of two sums of a `³S₁` and a `³D₁` wave function on
the sphere of radius `r > 0`, for `χ` in the spin triplet: the channels are orthogonal, so
`∫_{S²} ⟪ψ_S(u', χ') + ψ_D(w', χ'), ψ_S(u, χ) + ψ_D(w, χ)⟫ =
(|S²| / 4π) ((u'(r) u(r) + w'(r) w(r)) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave (u' w' u w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ ((tripletS1Wave u' χ' + tripletD1Wave w' χ') (r • (n : ℝ³)))
        ((tripletS1Wave u χ + tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) * ((u' r * u r + w' r * w r) / r ^ 2) * inner ℂ χ' χ := by
  have hS' := continuous_tripletS1Wave_apply_smul u' χ' r
  have hD' := continuous_tripletD1Wave_apply_smul w' χ' r
  have hS := continuous_tripletS1Wave_apply_smul u χ r
  have hD := continuous_tripletD1Wave_apply_smul w χ r
  have hSS := (hS'.inner (𝕜 := ℂ) hS).integrable_of_compactSpace (μ := μ.toSphere)
  have hSD := (hS'.inner (𝕜 := ℂ) hD).integrable_of_compactSpace (μ := μ.toSphere)
  have hDS := (hD'.inner (𝕜 := ℂ) hS).integrable_of_compactSpace (μ := μ.toSphere)
  have hDD := (hD'.inner (𝕜 := ℂ) hD).integrable_of_compactSpace (μ := μ.toSphere)
  simp_rw [Pi.add_apply, inner_add_left, inner_add_right]
  rw [integral_add (hSS.fun_add hSD) (hDS.fun_add hDD), integral_add hSS hSD, integral_add hDS hDD,
    integral_toSphere_inner_tripletS1Wave_tripletS1Wave μ _ _ _ _ hr,
    integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ _ _ _ _ r,
    integral_toSphere_inner_tripletD1Wave_tripletS1Wave_eq_zero μ _ _ _ _ r,
    integral_toSphere_inner_tripletD1Wave_tripletD1Wave μ _ _ _ hχ hr]
  ring

/-- The matrix element of the tensor operator between two sums of a `³S₁` and a `³D₁` wave
function on the sphere of radius `r > 0`, for `χ` in the spin triplet:
`∫_{S²} ⟪ψ_S(u', χ') + ψ_D(w', χ'), S₁₂ (ψ_S(u, χ) + ψ_D(w, χ))⟫ =
(|S²| / 4π) ((√8 (u'(r) w(r) + w'(r) u(r)) - 2 w'(r) w(r)) / r²) ⟪χ', χ⟫`; the tensor operator
acts on the channel amplitudes `(u, w)` by the matrix `[[0, √8], [√8, -2]]`. -/
theorem integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave_tensorForceOperator
    (u' w' u w : ℝ → ℝ) (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ ((tripletS1Wave u' χ' + tripletD1Wave w' χ') (r • (n : ℝ³)))
        (tensorForceOperator (tripletS1Wave u χ + tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) *
        ((√8 * (u' r * w r + w' r * u r) - 2 * (w' r * w r)) / r ^ 2) * inner ℂ χ' χ := by
  -- The channel-sum integral with ket amplitudes `(√8 w, √8 u - 2 w)`.
  have h := integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave μ u' w' (√8 • w)
    (√8 • u - (2 : ℝ) • w) χ' hχ hr
  simp only [tripletS1Wave_smul_left, tripletD1Wave_sub_left, tripletD1Wave_smul_left] at h
  rw [map_add, tensorForceOperator_tripletS1Wave, tensorForceOperator_tripletD1Wave _ hχ,
    add_sub_left_comm, h]
  push_cast [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The `³S₁`-`³S₁` matrix element of the tensor operator on every sphere centred at the origin
vanishes: `S₁₂` maps the `³S₁` channel into the `³D₁` channel. -/
theorem integral_toSphere_inner_tripletS1Wave_tensorForceOperator_tripletS1Wave_eq_zero
    (u' u : ℝ → ℝ) (χ' χ : ℂ² ⊗[ℂ] ℂ²) (r : ℝ) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletS1Wave u χ) (r • (n : ℝ³))) ∂μ.toSphere = 0 := by
  rw [tensorForceOperator_tripletS1Wave, ← tripletD1Wave_smul_left,
    integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ _ _ _ _ r]

/-- The `³D₁`-`³S₁` matrix element of the tensor operator on the sphere of radius `r > 0`, for
`χ` in the spin triplet:
`∫_{S²} ⟪ψ_D(w', χ'), S₁₂ ψ_S(u, χ)⟫ = √8 (|S²| / 4π) (w'(r) u(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletD1Wave_tensorForceOperator_tripletS1Wave (w' u : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletS1Wave u χ) (r • (n : ℝ³))) ∂μ.toSphere =
      √8 * (μ.toSphere.real univ / (4 * π)) * (w' r * u r / r ^ 2) * inner ℂ χ' χ := by
  rw [tensorForceOperator_tripletS1Wave, ← tripletD1Wave_smul_left,
    integral_toSphere_inner_tripletD1Wave_tripletD1Wave μ _ _ _ hχ hr]
  push_cast [Pi.smul_apply, smul_eq_mul]
  ring

/-- The `³S₁`-`³D₁` matrix element of the tensor operator on the sphere of radius `r > 0`, for
`χ` in the spin triplet:
`∫_{S²} ⟪ψ_S(u', χ'), S₁₂ ψ_D(w, χ)⟫ = √8 (|S²| / 4π) (u'(r) w(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletS1Wave_tensorForceOperator_tripletD1Wave (u' w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      √8 * (μ.toSphere.real univ / (4 * π)) * (u' r * w r / r ^ 2) * inner ℂ χ' χ := by
  -- The channel-sum matrix element with bra amplitudes `(u', 0)` and ket amplitudes `(0, w)`.
  have h := integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave_tensorForceOperator μ u' 0 0
    w χ' hχ hr
  simp only [tripletS1Wave_zero_left, tripletD1Wave_zero_left, add_zero, zero_add,
    Pi.zero_apply] at h
  rw [h]
  push_cast
  ring

/-- The `³D₁`-`³D₁` matrix element of the tensor operator on the sphere of radius `r > 0`, for
`χ` in the spin triplet:
`∫_{S²} ⟪ψ_D(w', χ'), S₁₂ ψ_D(w, χ)⟫ = -2 (|S²| / 4π) (w'(r) w(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletD1Wave_tensorForceOperator_tripletD1Wave (w' w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      -2 * (μ.toSphere.real univ / (4 * π)) * (w' r * w r / r ^ 2) * inner ℂ χ' χ := by
  -- The channel-sum matrix element with bra amplitudes `(0, w')` and ket amplitudes `(0, w)`.
  have h := integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave_tensorForceOperator μ 0 w' 0
    w χ' hχ hr
  simp only [tripletS1Wave_zero_left, zero_add, Pi.zero_apply] at h
  rw [h]
  push_cast
  ring

namespace DeuteronWave

/-- The angular integral of the inner product of two deuteron wave functions on the sphere of
radius `r > 0`, for `χ` in the spin triplet: the channels are orthogonal, so
`∫_{S²} ⟪ψ'_{χ'}, ψ_χ⟫ = (|S²| / 4π) ((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_orbitalSpinWave_orbitalSpinWave (ψ' ψ : DeuteronWave)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (ψ'.orbitalSpinWave χ' (r • (n : ℝ³)))
        (ψ.orbitalSpinWave χ (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) * ((ψ'.uS r * ψ.uS r + ψ'.uD r * ψ.uD r) / r ^ 2) *
        inner ℂ χ' χ := by
  rw [orbitalSpinWave_def, orbitalSpinWave_def]
  exact integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave μ _ _ _ _ χ' hχ hr

/-- The matrix element of the tensor operator between two deuteron wave functions on the sphere of
radius `r > 0`, for `χ` in the spin triplet: by the channel matrix elements,
`∫_{S²} ⟪ψ'_{χ'}, S₁₂ ψ_χ⟫ =
(|S²| / 4π) ((√8 (u'_S(r) u_D(r) + u'_D(r) u_S(r)) - 2 u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_orbitalSpinWave_tensorForceOperator_orbitalSpinWave
    (ψ' ψ : DeuteronWave) (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (ψ'.orbitalSpinWave χ' (r • (n : ℝ³)))
        (tensorForceOperator (ψ.orbitalSpinWave χ) (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) *
        ((√8 * (ψ'.uS r * ψ.uD r + ψ'.uD r * ψ.uS r) - 2 * (ψ'.uD r * ψ.uD r)) / r ^ 2) *
        inner ℂ χ' χ := by
  rw [orbitalSpinWave_def, orbitalSpinWave_def]
  exact integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave_tensorForceOperator μ ψ'.uS
    ψ'.uD ψ.uS ψ.uD χ' hχ hr

/-- For the volume measure, of total mass `4π` on the unit sphere, the angular integral of the
inner product of two deuteron wave functions on the sphere of radius `r > 0`, for `χ` in the spin
triplet, is `∫_{S²} ⟪ψ'_{χ'}, ψ_χ⟫ = ((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`: the
factor `1 / √(4π)` normalises the spin-angle functions. For `ψ' = ψ` and `χ' = χ`, `r²` times
this is `(u_S(r)² + u_D(r)²) ‖χ‖²`, whose radial integral is `‖χ‖²`
(`DeuteronWave.integral_norm_sq_orbitalSpinWave`). -/
theorem integral_volume_toSphere_inner_orbitalSpinWave_orbitalSpinWave (ψ' ψ : DeuteronWave)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (ψ'.orbitalSpinWave χ' (r • (n : ℝ³)))
        (ψ.orbitalSpinWave χ (r • (n : ℝ³))) ∂(volume : Measure ℝ³).toSphere =
      (ψ'.uS r * ψ.uS r + ψ'.uD r * ψ.uD r) / r ^ 2 * inner ℂ χ' χ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [integral_toSphere_inner_orbitalSpinWave_orbitalSpinWave volume ψ' ψ χ' hχ hr,
    EuclideanSpace.volume_toSphere_real_univ_fin_three]
  push_cast
  field_simp

/-- For the volume measure, of total mass `4π` on the unit sphere, the matrix element of the tensor
operator between two deuteron wave functions on the sphere of radius `r > 0`, for `χ` in the spin
triplet, is `((√8 (u'_S(r) u_D(r) + u'_D(r) u_S(r)) - 2 u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`. -/
theorem integral_volume_toSphere_inner_orbitalSpinWave_tensorForceOperator_orbitalSpinWave
    (ψ' ψ : DeuteronWave) (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (ψ'.orbitalSpinWave χ' (r • (n : ℝ³)))
        (tensorForceOperator (ψ.orbitalSpinWave χ) (r • (n : ℝ³))) ∂(volume : Measure ℝ³).toSphere =
      (√8 * (ψ'.uS r * ψ.uD r + ψ'.uD r * ψ.uS r) - 2 * (ψ'.uD r * ψ.uD r)) / r ^ 2 *
        inner ℂ χ' χ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [integral_toSphere_inner_orbitalSpinWave_tensorForceOperator_orbitalSpinWave volume ψ' ψ χ' hχ
      hr, EuclideanSpace.volume_toSphere_real_univ_fin_three]
  push_cast
  field_simp

end DeuteronWave

/-! ### Parity, square integrability and normalisation -/

/-- The `³S₁` wave function is even in the relative position. -/
@[simp]
theorem tripletS1Wave_apply_neg (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletS1Wave u χ (-x) = tripletS1Wave u χ x := by
  simp [tripletS1Wave_apply]

/-- The `³D₁` wave function is even in the relative position. -/
@[simp]
theorem tripletD1Wave_apply_neg (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletD1Wave w χ (-x) = tripletD1Wave w χ x := by
  simp [tripletD1Wave_apply]

/-- The radial factor `u(|r|) / (√(4π) |r|)` of the `³S₁` wave function is square integrable on
`ℝ³` when the `r`-weighted amplitude `u` is square integrable on the half-line. -/
private theorem memLp_tripletS1Wave_radial {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioi 0))) :
    MemLp (fun x : ℝ³ ↦ u ‖x‖ / (√(4 * π) * ‖x‖)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun r ↦ u r / (√(4 * π) * r)) (volume.restrict (Ioi 0)) :=
    (hu.aestronglyMeasurable.aemeasurable.div (by fun_prop)).aestronglyMeasurable
  refine (memLp_fun_norm_addHaar_iff μ two_ne_zero ENNReal.ofNat_ne_top hmeas).2 ?_
  refine (hu.integrable_sq.div_const (4 * π)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
  have hr' : r ≠ 0 := (mem_Ioi.1 hr).ne'
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, ENNReal.toReal_ofNat, Real.rpow_two,
    Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * π)]
  field_simp

/-- The `³S₁` wave function is square integrable on `ℝ³` when its `r`-weighted amplitude is square
integrable on the half-line. -/
theorem memLp_tripletS1Wave {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioi 0)))
    (χ : ℂ² ⊗[ℂ] ℂ²) : MemLp (tripletS1Wave u χ) 2 μ := by
  have h := memLp_tripletS1Wave_radial μ hu
  refine h.of_le_mul (c := ‖χ‖) ?_ (.of_forall fun x ↦ ?_)
  · rw [funext (tripletS1Wave_apply u χ)]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable).smul_const χ
  · rw [tripletS1Wave_apply, norm_smul, Complex.norm_real, mul_comm]

/-- The `³D₁` wave function is square integrable on `ℝ³` when its `r`-weighted amplitude is square
integrable on the half-line. -/
theorem memLp_tripletD1Wave {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict (Ioi 0)))
    (χ : ℂ² ⊗[ℂ] ℂ²) : MemLp (tripletD1Wave w χ) 2 μ := by
  -- `S₁₂(n) χ` is bounded on the compact unit sphere.
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℝ³) 1).exists_bound_of_continuousOn
    (continuous_tensorForceOperatorAt_apply χ).continuousOn
  have h := memLp_tripletS1Wave_radial μ (hw.const_smul (√8)⁻¹)
  have heq (x : ℝ³) : tripletD1Wave w χ x =
      ((((√8)⁻¹ • w) ‖x‖ / (√(4 * π) * ‖x‖) : ℝ) : ℂ) •
        tensorForceOperatorAt (‖x‖⁻¹ • x).ofLp χ := by
    rw [tripletD1Wave_def, tensorForceOperator_apply, tripletS1Wave_apply, map_smul]
  refine h.of_le_mul (c := C) ?_ (.of_forall fun x ↦ ?_)
  · rw [funext heq]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable).smul
      ((continuous_tensorForceOperatorAt_apply χ).comp_aestronglyMeasurable
        (by fun_prop : Measurable fun x : ℝ³ ↦ ‖x‖⁻¹ • x).aestronglyMeasurable)
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [heq, norm_smul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ (by simp [norm_smul, hx])) (norm_nonneg _)

namespace DeuteronWave

/-- The deuteron wave function is even in the relative position: the deuteron has positive orbital
parity. -/
@[simp]
theorem orbitalSpinWave_apply_neg (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    ψ.orbitalSpinWave χ (-x) = ψ.orbitalSpinWave χ x := by
  simp [orbitalSpinWave_def]

/-- The deuteron wave function is square integrable on `ℝ³`. -/
theorem memLp_orbitalSpinWave (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²) :
    MemLp (ψ.orbitalSpinWave χ) 2 μ := by
  rw [orbitalSpinWave_def]
  exact (memLp_tripletS1Wave μ ψ.memLp_uS_Ioi χ).add (memLp_tripletD1Wave μ ψ.memLp_uD_Ioi χ)

/-- For a vanishing d-state probability the deuteron wave function is almost everywhere its `³S₁`
part, a radial function times the constant polarisation. -/
theorem orbitalSpinWave_ae_eq_of_dStateProbability_eq_zero {ψ : DeuteronWave}
    (h : ψ.dStateProbability = 0) (χ : ℂ² ⊗[ℂ] ℂ²) :
    ψ.orbitalSpinWave χ =ᵐ[μ] tripletS1Wave ψ.uS χ := by
  have hD := (ae_restrict_iff' measurableSet_Ioi).1 (ψ.dStateProbability_eq_zero_iff.1 h)
  filter_upwards [TauCeti.quasiMeasurePreserving_norm.ae hD] with x hx
  have h0 : ψ.uD ‖x‖ = 0 := by
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · exact ψ.uD_eq_zero_of_nonpos _ h0.ge
    · exact hx h0
  rw [orbitalSpinWave_def, Pi.add_apply, tripletD1Wave_apply, h0]
  simp

/-- The inner product of two deuteron wave functions on `ℝ³`, for `χ` in the spin triplet, is the
overlap of their radial amplitudes times that of their polarisations:
`∫ ⟪ψ'_{χ'}, ψ_χ⟫ = (∫₀^∞ (u'_S u_S + u'_D u_D) dr) ⟪χ', χ⟫`. -/
theorem integral_inner_orbitalSpinWave (ψ' ψ : DeuteronWave) (χ' : ℂ² ⊗[ℂ] ℂ²)
    {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ∫ x : ℝ³, inner ℂ (ψ'.orbitalSpinWave χ' x) (ψ.orbitalSpinWave χ x) =
      (∫ r in Ioi 0, (ψ'.uS r * ψ.uS r + ψ'.uD r * ψ.uD r) : ℝ) * inner ℂ χ' χ := by
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      (MemLp.integrable_inner (𝕜 := ℂ) (ψ'.memLp_orbitalSpinWave volume χ')
        (ψ.memLp_orbitalSpinWave volume χ)),
    ← integral_complex_ofReal, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.1 hr).ne'
  simp only [integral_volume_toSphere_inner_orbitalSpinWave_orbitalSpinWave ψ' ψ χ' hχ hr,
    finrank_euclideanSpace_fin, Nat.add_one_sub_one, Complex.real_smul]
  push_cast
  field_simp

/-- The deuteron wave function with polarisation `χ` in the spin triplet has the norm of `χ` in
`L²(ℝ³)`: `∫ ‖ψ_χ‖² = ‖χ‖²`. -/
theorem integral_norm_sq_orbitalSpinWave (ψ : DeuteronWave) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ∫ x : ℝ³, ‖ψ.orbitalSpinWave χ x‖ ^ 2 = ‖χ‖ ^ 2 := by
  have h := ψ.integral_inner_orbitalSpinWave ψ χ hχ
  simp_rw [← sq, ψ.normalized, Complex.ofReal_one, one_mul,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := ℂ² ⊗[ℂ] ℂ²)] at h
  exact_mod_cast h

end DeuteronWave

end EpsilonEridani.Particles.Nuclei
