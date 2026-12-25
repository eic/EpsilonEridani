/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.Wave
public import EpsilonEridani.QuantumMechanics.SpinHalf.TensorOperator
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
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
* the `³S₁` term is a radial function times a constant spinor, of orbital angular momentum zero.
  Each spin component of the `³D₁` term is a radial function times a harmonic homogeneous
  polynomial of degree two in `r` (`exists_mem_harmonicSubmodule_inner_tripletD1Wave`), of orbital
  angular momentum two;
* the `³D₁` term lies in the spin triplet, and it vanishes for `χ` in the spin singlet
  (`tripletD1Wave_eq_zero_of_mem_antisymmetricTensors`).

On the pair of radial amplitudes `(u, w)` the tensor operator acts by the matrix
`[[0, √8], [√8, -2]]` (`tensorForceOperator_tripletS1Wave`, `tensorForceOperator_tripletD1Wave`,
`DeuteronWave.tensorForceOperator_orbitalSpinWave`). The angular integrals over the sphere of
radius `r > 0`, against the sphere measure `μ.toSphere` of total mass `|S²|`, show that the
channels are orthogonal and that the `√8` makes the `³D₁` term as normalised as the `³S₁` term:

`∫_{S²} ⟪ψ_S(u', χ'), ψ_S(u, χ)⟫ = (|S²| / 4π) (u'(r) u(r) / r²) ⟪χ', χ⟫`,
`∫_{S²} ⟪ψ_D(w', χ'), ψ_D(w, χ)⟫ = (|S²| / 4π) (w'(r) w(r) / r²) ⟪χ', χ⟫`,

and the mixed integrals vanish, so the angular integral of the deuteron wave function is
`(|S²| / 4π) ((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`
(`DeuteronWave.integral_toSphere_inner_orbitalSpinWave_orbitalSpinWave`). The factor `1 / √(4π)`
of the spin-angle functions normalises the channels: for the volume measure `|S²| = 4π`
(`EuclideanSpace.volume_toSphere_real_univ_fin_three`), so the angular integral is
`((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`
(`DeuteronWave.integral_volume_toSphere_inner_orbitalSpinWave_orbitalSpinWave`). For `ψ' = ψ` and
`χ' = χ`, `r²` times this is `(u_S(r)² + u_D(r)²) ‖χ‖²`, whose radial integral is `‖χ‖²` by the
normalisation `∫₀^∞ (u_S² + u_D²) dr = 1` of `DeuteronWave`. Consequently the matrix elements
of the tensor operator between the channels are the standard ones,

`⟨³S₁|S₁₂|³S₁⟩ = 0`, `⟨³D₁|S₁₂|³S₁⟩ = ⟨³S₁|S₁₂|³D₁⟩ = √8`, `⟨³D₁|S₁₂|³D₁⟩ = -2`,

each multiplying `|S²| / 4π` (which is `1` for the volume measure), the product of the radial
amplitudes divided by `r²`, and `⟪χ', χ⟫`
(`integral_toSphere_inner_tripletS1Wave_tensorForceOperator_tripletS1Wave_eq_zero` and its three
companions). The tensor operator is what couples the two channels of the deuteron; between two
deuteron wave functions its matrix element is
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
value `0`. -/
def tripletD1Wave (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) : ℂ² ⊗[ℂ] ℂ² :=
  ((w ‖x‖ / (√(4 * π) * (√8 * ‖x‖)) : ℝ) : ℂ) • tensorForceOperatorAt (‖x‖⁻¹ • x).ofLp χ

/-- The value of the `³S₁` wave function at `r`. -/
theorem tripletS1Wave_apply (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletS1Wave u χ x = ((u ‖x‖ / (√(4 * π) * ‖x‖) : ℝ) : ℂ) • χ :=
  (rfl)

/-- The value of the `³D₁` wave function at `r`. -/
theorem tripletD1Wave_apply (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) (x : ℝ³) :
    tripletD1Wave w χ x =
      ((w ‖x‖ / (√(4 * π) * (√8 * ‖x‖)) : ℝ) : ℂ) • tensorForceOperatorAt (‖x‖⁻¹ • x).ofLp χ :=
  (rfl)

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
  ext x
  simp [tripletD1Wave_apply]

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
    tripletS1Wave (c • u) χ = (c : ℂ) • tripletS1Wave u χ := by
  ext x
  simp only [tripletS1Wave_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc, Complex.ofReal_mul,
    mul_smul]

/-- The `³D₁` wave function is homogeneous in its radial amplitude. -/
@[simp]
theorem tripletD1Wave_smul_left (c : ℝ) (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave (c • w) χ = (c : ℂ) • tripletD1Wave w χ := by
  ext x
  simp only [tripletD1Wave_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc, Complex.ofReal_mul,
    mul_smul]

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
  ext x
  simp only [tripletD1Wave_apply, Pi.add_apply, map_add, smul_add]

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
  ext x
  simp only [tripletD1Wave_apply, Pi.smul_apply, map_smul, smul_comm c]

/-- There is no spin-singlet `³D₁` wave function: `tripletD1Wave w χ = 0` for `χ` in the spin
singlet, which the tensor operator annihilates. -/
theorem tripletD1Wave_eq_zero_of_mem_antisymmetricTensors (w : ℝ → ℝ) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.antisymmetricTensors ℂ ℂ²) : tripletD1Wave w χ = 0 := by
  ext x
  rw [tripletD1Wave_apply, ← (antisymmetrizer_apply_eq_self_iff χ).2 hχ, ← mul_apply_eq_comp,
    tensorForceOperatorAt_mul_antisymmetrizer]
  simp

/-- On the sphere of radius `r > 0`, the `³S₁` wave function is the constant
`(u(r) / (√(4π) r)) χ`. -/
theorem tripletS1Wave_apply_smul (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r)
    (n : sphere (0 : ℝ³) 1) :
    tripletS1Wave u χ (r • (n : ℝ³)) = ((u r / (√(4 * π) * r) : ℝ) : ℂ) • χ := by
  simp [tripletS1Wave_apply, norm_smul, abs_of_pos hr]

/-- On the sphere of radius `r > 0`, the `³D₁` wave function is `(w(r) / (√(4π) √8 r)) S₁₂(n) χ`
at the direction `n`. -/
theorem tripletD1Wave_apply_smul (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r)
    (n : sphere (0 : ℝ³) 1) :
    tripletD1Wave w χ (r • (n : ℝ³)) =
      ((w r / (√(4 * π) * (√8 * r)) : ℝ) : ℂ) • tensorForceOperatorAt (n : ℝ³).ofLp χ := by
  simp [tripletD1Wave_apply, norm_smul, abs_of_pos hr, smul_smul, hr.ne']

/-! ### The tensor operator between the two channels -/

private theorem ofReal_sqrt_eight_sq : ((√8 : ℝ) : ℂ) ^ 2 = 8 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem ofReal_sqrt_four_mul_pi_sq : ((√(4 * π) : ℝ) : ℂ) ^ 2 = 4 * π := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- The tensor operator maps the `³S₁` wave function of amplitude `u` to the `³D₁` wave function of
amplitude `√8 u`. -/
theorem tensorForceOperator_tripletS1Wave (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tensorForceOperator (tripletS1Wave u χ) = tripletD1Wave (√8 • u) χ := by
  ext x
  have h8 : √8 ≠ 0 := by positivity
  rw [tensorForceOperator_apply, tripletS1Wave_apply, tripletD1Wave_apply, map_smul]
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- For `χ` in the spin triplet, the tensor operator maps the `³D₁` wave function of amplitude `w`
to the `³S₁` wave function of amplitude `√8 w` plus the `³D₁` wave function of amplitude
`-2 w`. -/
theorem tensorForceOperator_tripletD1Wave (w : ℝ → ℝ) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    tensorForceOperator (tripletD1Wave w χ) =
      tripletS1Wave (√8 • w) χ + tripletD1Wave ((-2 : ℝ) • w) χ := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Pi.add_apply, tripletS1Wave_apply_zero, tripletD1Wave_apply_zero, add_zero]
    simp
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx]
  rw [tensorForceOperator_apply, tripletD1Wave_apply, map_smul,
    tensorForceOperatorAt_tensorForceOperatorAt_apply_of_norm_eq_one hn hχ]
  simp only [Pi.add_apply, tripletS1Wave_apply, tripletD1Wave_apply, Pi.smul_apply, smul_eq_mul]
  match_scalars
  · have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
    have hπ : ((√(4 * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(4 * π) ≠ 0)
    rw [← ofReal_sqrt_eight_sq]
    field_simp
  · ring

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

/-- The radial factor `w(|r|) / (√(4π) √8 |r|)` of the `³D₁` wave function is differentiable away
from the origin wherever `w` is. -/
private theorem differentiableAt_tripletD1Wave_radial {w : ℝ → ℝ} {x : ℝ³} (hx : x ≠ 0)
    (hw : DifferentiableAt ℝ w ‖x‖) :
    DifferentiableAt ℝ (fun y : ℝ³ ↦ ((w ‖y‖ / (√(4 * π) * (√8 * ‖y‖)) : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x
    ((hw.div ((differentiableAt_id.const_mul _).const_mul _)
      (mul_ne_zero (by positivity) (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hx))) :
      DifferentiableAt ℝ (fun s ↦ w s / (√(4 * π) * (√8 * s))) ‖x‖).comp x
      (DifferentiableAt.norm ℝ (f := id) differentiableAt_id hx))

/-- The `³S₁` wave function is its radial factor times the constant `χ`. -/
private theorem tripletS1Wave_eq_smul_const (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletS1Wave u χ = fun y ↦ ((u ‖y‖ / (√(4 * π) * ‖y‖) : ℝ) : ℂ) • (fun _ : ℝ³ ↦ χ) y :=
  funext (tripletS1Wave_apply u χ)

/-- The `³D₁` wave function is its radial factor times `S₁₂` applied to the constant `χ`. -/
private theorem tripletD1Wave_eq_smul_tensorForceOperator (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) :
    tripletD1Wave w χ =
      fun y ↦ ((w ‖y‖ / (√(4 * π) * (√8 * ‖y‖)) : ℝ) : ℂ) • tensorForceOperator (fun _ ↦ χ) y :=
  funext fun y ↦ by rw [tripletD1Wave_apply, tensorForceOperator_apply]

/-- Away from the origin the `³S₁` wave function is differentiable wherever its amplitude is. -/
theorem differentiableAt_tripletS1Wave {u : ℝ → ℝ} (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u ‖x‖) : DifferentiableAt ℝ (tripletS1Wave u χ) x := by
  rw [tripletS1Wave_eq_smul_const]
  exact (differentiableAt_tripletS1Wave_radial hx hu).smul_const χ

/-- Away from the origin the `³D₁` wave function is differentiable wherever its amplitude is. -/
theorem differentiableAt_tripletD1Wave {w : ℝ → ℝ} (χ : ℂ² ⊗[ℂ] ℂ²) {x : ℝ³} (hx : x ≠ 0)
    (hw : DifferentiableAt ℝ w ‖x‖) : DifferentiableAt ℝ (tripletD1Wave w χ) x := by
  rw [tripletD1Wave_eq_smul_tensorForceOperator]
  exact (differentiableAt_tripletD1Wave_radial hx hw).smul
    (differentiableAt_tensorForceOperator hx (differentiableAt_const (c := χ)))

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
  rw [tripletD1Wave_eq_smul_tensorForceOperator,
    totalAngularMomentumAlong_smul_comp_norm (f := fun s ↦ ((w s / (√(4 * π) * (√8 * s)) : ℝ) : ℂ))
      b _
      (differentiableAt_tripletD1Wave_radial hx hw)
      (differentiableAt_tensorForceOperator hx (differentiableAt_const (c := χ))),
    totalAngularMomentumAlong_tensorForceOperator b hx (differentiableAt_const (c := χ)),
    totalAngularMomentumAlong_const, tensorForceOperator_apply, tripletD1Wave_apply]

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

/-- The tensor operator acts on the channel amplitudes `(u_S, u_D)` of a deuteron wave function
by the matrix `[[0, √8], [√8, -2]]`. -/
theorem tensorForceOperator_orbitalSpinWave (ψ : DeuteronWave) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    tensorForceOperator (ψ.orbitalSpinWave χ) =
      tripletS1Wave (√8 • ψ.uD) χ + tripletD1Wave (√8 • ψ.uS + (-2 : ℝ) • ψ.uD) χ := by
  rw [orbitalSpinWave_def, map_add, tensorForceOperator_tripletS1Wave,
    tensorForceOperator_tripletD1Wave _ hχ, tripletD1Wave_add_left]
  abel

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
  simp only [tripletS1Wave_apply_smul _ _ hr, inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²),
    inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²), integral_const, Complex.real_smul, Complex.conj_ofReal]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [← ofReal_sqrt_four_mul_pi_sq]
  field_simp

/-- On the sphere of radius `r > 0`, the inner product of the `³S₁` and `³D₁` wave functions at
the direction `n` is `(u(r) / (√(4π) r)) (w(r) / (√(4π) √8 r)) ⟪χ', S₁₂(n) χ⟫`. -/
theorem inner_tripletS1Wave_apply_smul_tripletD1Wave_apply_smul (u w : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r) (n : sphere (0 : ℝ³) 1) :
    inner ℂ (tripletS1Wave u χ' (r • (n : ℝ³))) (tripletD1Wave w χ (r • (n : ℝ³))) =
      ((u r / (√(4 * π) * r) : ℝ) : ℂ) * ((w r / (√(4 * π) * (√8 * r)) : ℝ) : ℂ) *
        inner ℂ χ' (tensorForceOperatorAt (n : ℝ³).ofLp χ) := by
  rw [tripletS1Wave_apply_smul _ _ hr, tripletD1Wave_apply_smul _ _ hr,
    inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²), inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²),
    Complex.conj_ofReal, mul_assoc]

/-- On the sphere of radius `r > 0`, the inner product of two `³D₁` wave functions at the
direction `n` is `(w'(r) / (√(4π) √8 r)) (w(r) / (√(4π) √8 r)) ⟪S₁₂(n) χ', S₁₂(n) χ⟫`. -/
theorem inner_tripletD1Wave_apply_smul_tripletD1Wave_apply_smul (w' w : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r) (n : sphere (0 : ℝ³) 1) :
    inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³))) (tripletD1Wave w χ (r • (n : ℝ³))) =
      ((w' r / (√(4 * π) * (√8 * r)) : ℝ) : ℂ) * ((w r / (√(4 * π) * (√8 * r)) : ℝ) : ℂ) *
        inner ℂ (tensorForceOperatorAt (n : ℝ³).ofLp χ')
          (tensorForceOperatorAt (n : ℝ³).ofLp χ) := by
  rw [tripletD1Wave_apply_smul _ _ hr, tripletD1Wave_apply_smul _ _ hr,
    inner_smul_left (E := ℂ² ⊗[ℂ] ℂ²), inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²),
    Complex.conj_ofReal, mul_assoc]

/-- The `³S₁` and `³D₁` wave functions are orthogonal on every sphere of radius `r > 0`. -/
theorem integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero (u w : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u χ' (r • (n : ℝ³)))
        (tripletD1Wave w χ (r • (n : ℝ³))) ∂μ.toSphere = 0 := by
  simp_rw [inner_tripletS1Wave_apply_smul_tripletD1Wave_apply_smul _ _ _ _ hr]
  rw [integral_const_mul, integral_toSphere_inner_tensorForceOperatorAt_apply_eq_zero, mul_zero]

/-- The `³D₁` and `³S₁` wave functions are orthogonal on every sphere of radius `r > 0`. -/
theorem integral_toSphere_inner_tripletD1Wave_tripletS1Wave_eq_zero (w u : ℝ → ℝ)
    (χ' χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w χ' (r • (n : ℝ³)))
        (tripletS1Wave u χ (r • (n : ℝ³))) ∂μ.toSphere = 0 := by
  simp_rw [← inner_conj_symm (tripletD1Wave w χ' _)]
  rw [integral_conj, integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ u w χ χ' hr,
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
  simp_rw [inner_tripletD1Wave_apply_smul_tripletD1Wave_apply_smul _ _ _ _ hr]
  rw [integral_const_mul,
    integral_toSphere_inner_tensorForceOperatorAt_apply_tensorForceOperatorAt_apply μ χ' hχ]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [← ofReal_sqrt_eight_sq, ← ofReal_sqrt_four_mul_pi_sq]
  field_simp

/-- On the sphere of radius `r > 0`, the `³S₁` wave function depends continuously on the
direction. -/
theorem continuous_tripletS1Wave_apply_smul (u : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ}
    (hr : 0 < r) : Continuous fun n : sphere (0 : ℝ³) 1 ↦ tripletS1Wave u χ (r • (n : ℝ³)) := by
  simp_rw [tripletS1Wave_apply_smul _ _ hr]
  exact continuous_const

/-- On the sphere of radius `r > 0`, the `³D₁` wave function depends continuously on the
direction. -/
theorem continuous_tripletD1Wave_apply_smul (w : ℝ → ℝ) (χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ}
    (hr : 0 < r) : Continuous fun n : sphere (0 : ℝ³) 1 ↦ tripletD1Wave w χ (r • (n : ℝ³)) := by
  simp_rw [tripletD1Wave_apply_smul _ _ hr]
  exact ((continuous_tensorForceOperatorAt_apply χ).comp continuous_subtypeVal).const_smul
    ((w r / (√(4 * π) * (√8 * r)) : ℝ) : ℂ)

/-- The `³S₁`-`³S₁` matrix element of the tensor operator on the sphere of radius `r > 0`
vanishes: `S₁₂` maps the `³S₁` channel into the `³D₁` channel. -/
theorem integral_toSphere_inner_tripletS1Wave_tensorForceOperator_tripletS1Wave_eq_zero
    (u' u : ℝ → ℝ) (χ' χ : ℂ² ⊗[ℂ] ℂ²) {r : ℝ} (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletS1Wave u χ) (r • (n : ℝ³))) ∂μ.toSphere = 0 := by
  rw [tensorForceOperator_tripletS1Wave,
    integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ _ _ _ _ hr]

/-- The `³D₁`-`³S₁` matrix element of the tensor operator on the sphere of radius `r > 0`:
`∫_{S²} ⟪ψ_D(w', χ'), S₁₂ ψ_S(u, χ)⟫ = √8 (|S²| / 4π) (w'(r) u(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletD1Wave_tensorForceOperator_tripletS1Wave (w' u : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletS1Wave u χ) (r • (n : ℝ³))) ∂μ.toSphere =
      √8 * (μ.toSphere.real univ / (4 * π)) * (w' r * u r / r ^ 2) * inner ℂ χ' χ := by
  rw [tensorForceOperator_tripletS1Wave,
    integral_toSphere_inner_tripletD1Wave_tripletD1Wave μ _ _ _ hχ hr]
  push_cast [Pi.smul_apply, smul_eq_mul]
  ring

/-- The `³S₁`-`³D₁` matrix element of the tensor operator on the sphere of radius `r > 0`:
`∫_{S²} ⟪ψ_S(u', χ'), S₁₂ ψ_D(w, χ)⟫ = √8 (|S²| / 4π) (u'(r) w(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletS1Wave_tensorForceOperator_tripletD1Wave (u' w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletS1Wave u' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      √8 * (μ.toSphere.real univ / (4 * π)) * (u' r * w r / r ^ 2) * inner ℂ χ' χ := by
  have hS' := continuous_tripletS1Wave_apply_smul u' χ' hr
  simp_rw [tensorForceOperator_tripletD1Wave _ hχ, Pi.add_apply, inner_add_right]
  rw [integral_add
      (hS'.inner (continuous_tripletS1Wave_apply_smul _ χ hr)).integrable_of_compactSpace
      (hS'.inner (continuous_tripletD1Wave_apply_smul _ χ hr)).integrable_of_compactSpace,
    integral_toSphere_inner_tripletS1Wave_tripletS1Wave μ _ _ _ _ hr,
    integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ _ _ _ _ hr, add_zero]
  push_cast [Pi.smul_apply, smul_eq_mul]
  ring

/-- The `³D₁`-`³D₁` matrix element of the tensor operator on the sphere of radius `r > 0`:
`∫_{S²} ⟪ψ_D(w', χ'), S₁₂ ψ_D(w, χ)⟫ = -2 (|S²| / 4π) (w'(r) w(r) / r²) ⟪χ', χ⟫`. -/
theorem integral_toSphere_inner_tripletD1Wave_tensorForceOperator_tripletD1Wave (w' w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ (tripletD1Wave w' χ' (r • (n : ℝ³)))
        (tensorForceOperator (tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      -2 * (μ.toSphere.real univ / (4 * π)) * (w' r * w r / r ^ 2) * inner ℂ χ' χ := by
  have hD' := continuous_tripletD1Wave_apply_smul w' χ' hr
  simp_rw [tensorForceOperator_tripletD1Wave _ hχ, Pi.add_apply, inner_add_right]
  rw [integral_add
      (hD'.inner (continuous_tripletS1Wave_apply_smul _ χ hr)).integrable_of_compactSpace
      (hD'.inner (continuous_tripletD1Wave_apply_smul _ χ hr)).integrable_of_compactSpace,
    integral_toSphere_inner_tripletD1Wave_tripletS1Wave_eq_zero μ _ _ _ _ hr,
    integral_toSphere_inner_tripletD1Wave_tripletD1Wave μ _ _ _ hχ hr, zero_add]
  push_cast [Pi.smul_apply, smul_eq_mul]
  ring

/-- The angular integral of the inner product of two sums of a `³S₁` and a `³D₁` wave function on
the sphere of radius `r > 0`, for `χ` in the spin triplet: the channels are orthogonal, so
`∫_{S²} ⟪ψ_S(u', χ') + ψ_D(w', χ'), ψ_S(u, χ) + ψ_D(w, χ)⟫ =
(|S²| / 4π) ((u'(r) u(r) + w'(r) w(r)) / r²) ⟪χ', χ⟫`. -/
private theorem integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave (u' w' u w : ℝ → ℝ)
    (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) {r : ℝ}
    (hr : 0 < r) :
    ∫ n : sphere (0 : ℝ³) 1, inner ℂ ((tripletS1Wave u' χ' + tripletD1Wave w' χ') (r • (n : ℝ³)))
        ((tripletS1Wave u χ + tripletD1Wave w χ) (r • (n : ℝ³))) ∂μ.toSphere =
      μ.toSphere.real univ / (4 * π) * ((u' r * u r + w' r * w r) / r ^ 2) * inner ℂ χ' χ := by
  have hS' := continuous_tripletS1Wave_apply_smul u' χ' hr
  have hD' := continuous_tripletD1Wave_apply_smul w' χ' hr
  have hS := continuous_tripletS1Wave_apply_smul u χ hr
  have hD := continuous_tripletD1Wave_apply_smul w χ hr
  have hSS := (hS'.inner (𝕜 := ℂ) hS).integrable_of_compactSpace (μ := μ.toSphere)
  have hSD := (hS'.inner (𝕜 := ℂ) hD).integrable_of_compactSpace (μ := μ.toSphere)
  have hDS := (hD'.inner (𝕜 := ℂ) hS).integrable_of_compactSpace (μ := μ.toSphere)
  have hDD := (hD'.inner (𝕜 := ℂ) hD).integrable_of_compactSpace (μ := μ.toSphere)
  simp_rw [Pi.add_apply, inner_add_left, inner_add_right]
  rw [integral_add (hSS.fun_add hSD) (hDS.fun_add hDD), integral_add hSS hSD, integral_add hDS hDD,
    integral_toSphere_inner_tripletS1Wave_tripletS1Wave μ _ _ _ _ hr,
    integral_toSphere_inner_tripletS1Wave_tripletD1Wave_eq_zero μ _ _ _ _ hr,
    integral_toSphere_inner_tripletD1Wave_tripletS1Wave_eq_zero μ _ _ _ _ hr,
    integral_toSphere_inner_tripletD1Wave_tripletD1Wave μ _ _ _ hχ hr]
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
        inner ℂ χ' χ :=
  integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave μ _ _ _ _ χ' hχ hr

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
  rw [tensorForceOperator_orbitalSpinWave ψ hχ, orbitalSpinWave_def,
    integral_toSphere_inner_tripletS1Wave_add_tripletD1Wave μ _ _ _ _ χ' hχ hr]
  push_cast [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For the volume measure, of total mass `4π` on the unit sphere, the angular integral of the
inner product of two deuteron wave functions on the sphere of radius `r > 0`, for `χ` in the spin
triplet, is `∫_{S²} ⟪ψ'_{χ'}, ψ_χ⟫ = ((u'_S(r) u_S(r) + u'_D(r) u_D(r)) / r²) ⟪χ', χ⟫`: the
factor `1 / √(4π)` normalises the spin-angle functions. For `ψ' = ψ` and `χ' = χ`, `r²` times
this is `(u_S(r)² + u_D(r)²) ‖χ‖²`, whose radial integral is `‖χ‖²` by
`DeuteronWave.normalized`. -/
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

end EpsilonEridani.Particles.Nuclei
