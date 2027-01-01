/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.ApplyExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import EpsilonEridani.Mathematics.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Light-front components and transverse boosts

For a four-vector `p` with the `z`-axis as longitudinal direction, the light-front components are

  `p⁺ = (p⁰ + p³) / √2`,  `p⁻ = (p⁰ - p³) / √2`,  `p_T = (p¹, p²)`,

with the transverse part `p_T` a genuine vector of the transverse plane
`EuclideanSpace ℝ (Fin 2)`. In these components the Minkowski product of signature `(+,-,-,-)`
reads `p · q = p⁺ q⁻ + p⁻ q⁺ - p_T · q_T`.

The transverse boost with parameter `v` in the transverse plane is the linear equivalence

  `p⁺ ↦ p⁺`,  `p_T ↦ p_T + p⁺ v`,  `p⁻ ↦ p⁻ + v · p_T + ‖v‖² p⁺ / 2`.

These maps preserve the Minkowski product, and `v ↦` (boost by `v`) turns addition in the transverse
plane into composition: the transverse boosts form a representation of the additive group of the
plane. They act on transverse momenta by a translation proportional to the plus component and do not
change any plus component, so they act like the Galilean boosts of two-dimensional nonrelativistic
mechanics with `p⁺` in the role of the mass. Consequently

* the momentum fraction `k⁺ / P⁺` of a parton in a hadron is boost invariant;
* the transverse momentum of `k` relative to `P`, `k_T - (k⁺ / P⁺) P_T`, is boost invariant, and
  equals the transverse part of `k` in the light-front frame `P_T = 0`, which is reached from any
  `P` with `P⁺ ≠ 0` by exactly one transverse boost;
* points of the light-front hyperplane `x⁺ = 0` keep their transverse position.

Transverse positions on the light front and relative transverse momenta are therefore
frame-independent variables, and so is the oriented area `ω(b_T, k_T)` between them, where `ω` is
the area form of an orientation of the plane, such as the standard one,
`EuclideanSpace.orientation`, for which `ω(u, v) = u₀ v₁ - u₁ v₀`. The same area is invariant under
orientation-preserving isometries of the transverse plane, acting on four-vectors through
`EpsilonEridani.LightFront.transverseIsometry`. This is the kinematic fact behind the use of
transverse position and transverse momentum as phase-space variables of parton Wigner distributions,
and behind `ω(b_T, k_T)` as the weight of parton orbital angular momentum.

The boosts along the longitudinal axis are Physlib's `LorentzGroup.boost 2 β`. In light-front
components the boost with speed `β` multiplies `p⁺` by `γ (1 - β)` and `p⁻` by `γ (1 + β)`, both
positive, and leaves `p_T` unchanged. Such a boost never reverses the direction of a four-vector
whose longitudinal part is spacelike or lightlike, `p⁺ p⁻ ≤ 0`, such as the virtual-photon
momentum in a frame where it has no transverse part.

## Main definitions

* `Lorentz.Vector.plusComponent`, `Lorentz.Vector.minusComponent`,
  `Lorentz.Vector.transversePart`: the light-front components of a four-vector.
* `EpsilonEridani.LightFront.ofLightFront`: the four-vector with prescribed light-front components.
* `EpsilonEridani.LightFront.transverseForm`: the linear form `p ↦ q · p_T`.
* `EpsilonEridani.LightFront.lightFrontEquiv`: the light-front components `(p⁺, p⁻, p_T)` as a
  linear equivalence `Lorentz.Vector 3 ≃ₗ[ℝ] ℝ × ℝ × EuclideanSpace ℝ (Fin 2)`.
* `EpsilonEridani.LightFront.lightFrontTransverseEquiv`: the linear equivalence from the transverse
  plane onto the common Minkowski orthogonal complement of `ofLightFront 0 1 0` and
  `ofLightFront a b 0`, for `a ≠ 0`.
* `EpsilonEridani.LightFront.transverseBoost v`: the light-front transverse boost with parameter
  `v`, as a linear equivalence.
* `EpsilonEridani.LightFront.transverseIsometry R`: an isometry `R` of the transverse plane acting
  on four-vectors, as a linear equivalence.
* `EpsilonEridani.LightFront.transverseIsometryMatrix R`: the Cartesian matrix of `R`, with real
  entries viewed over `ℂ`. It is orthogonal and its determinant equals that of `R`.
* `Lorentz.Vector.relativeTransverse k P`: the transverse momentum of `k` relative to `P`.

## Main statements

* `Lorentz.Vector.minkowskiProduct_eq_lightFront`: `p · q = p⁺ q⁻ + p⁻ q⁺ - p_T · q_T`.
* `EpsilonEridani.LightFront.minkowskiProduct_ofLightFront_left`,
  `EpsilonEridani.LightFront.minkowskiProduct_ofLightFront_self`: the pairing
  `⟪ofLightFront a b kT, q⟫ₘ = a q⁻ + b q⁺ - kT · q_T` and the square `2 a b - ‖kT‖²` of the
  four-vector with light-front components `(a, b, kT)`; with
  `EpsilonEridani.LightFront.minkowskiProduct_ofLightFront_onShell_self`, the minus component
  `(m + ‖kT‖²) / (2 a)` puts it on the mass shell `m`.
* `EpsilonEridani.LightFront.minkowskiProduct_eq_mul_plusComponent_forall_iff`: a four-vector
  pairs with every `q` to `c q⁺` exactly when it is `ofLightFront 0 c 0`.
* `EpsilonEridani.LightFront.minkowskiProduct_transverseBoost`: transverse boosts preserve the
  Minkowski product.
* `EpsilonEridani.LightFront.transverseBoost_zero`, `EpsilonEridani.LightFront.transverseBoost_add`,
  `EpsilonEridani.LightFront.transverseBoost_symm`: the boosts form a representation of the
  additive group of the transverse plane.
* `EpsilonEridani.LightFront.transversePart_transverseBoost_eq_zero_iff`: the unique boost to the
  frame with vanishing transverse momentum.
* `EpsilonEridani.LightFront.relativeTransverse_eq_neg_smul_relativeTransverse`: exchanging the
  two momenta reverses and rescales their relative transverse momentum.
* `EpsilonEridani.LightFront.relativeTransverse_transverseBoost`: relative transverse momenta are
  boost invariant.
* `EpsilonEridani.LightFront.areaForm_relativeTransverse_transverseBoost`: the oriented area
  between two relative transverse momenta is invariant under transverse boosts; in particular
  (`EpsilonEridani.LightFront.areaForm_transversePart_relativeTransverse_transverseBoost`) so is
  the area between a light-front position and a relative transverse momentum.
* `EpsilonEridani.LightFront.areaForm_relativeTransverse_transverseIsometry`,
  `EpsilonEridani.LightFront.areaForm_transversePart_relativeTransverse_transverseIsometry`: the
  same two areas are invariant under orientation-preserving isometries of the transverse plane.
* `Lorentz.Vector.transversePart_boost_two`, `Lorentz.Vector.plusComponent_boost_two`,
  `Lorentz.Vector.minusComponent_boost_two`: a boost along the `z`-axis in light-front components.
  With speed `tanh (log z)` it divides the plus component by `z` and multiplies the minus
  component by `z` (`Lorentz.Vector.boost_two_tanh_log_smul`).
* `EpsilonEridani.LightFront.ofTimeAndSpatial_eq_ofLightFront`: the light-front components of the
  four-vector with given time component and spatial part.
* `Lorentz.Vector.boost_two_inr_two_pos_iff_of_plusComponent_mul_minusComponent_nonpos`: a boost
  along the `z`-axis does not reverse the direction of a four-vector whose longitudinal part is
  spacelike or lightlike.
* `Lorentz.Vector.plusComponent_mul_minusComponent_nonpos_iff_of_transversePart_eq_zero`: a
  four-vector with no transverse part has a spacelike or lightlike longitudinal part,
  `p⁺ p⁻ ≤ 0`, exactly when it is spacelike or lightlike, `p · p ≤ 0`.

## References

* J. B. Kogut and D. E. Soper, *Quantum electrodynamics in the infinite-momentum frame*,
  Phys. Rev. D 1 (1970) 2901.
* S. J. Brodsky, H.-C. Pauli and S. S. Pinsky, *Quantum chromodynamics and other field theories on
  the light cone*, Phys. Rept. 301 (1998) 299, arXiv:hep-ph/9705477.
* M. Burkardt, *Impact parameter dependent parton distributions and off-forward parton
  distributions for ζ → 0*, Phys. Rev. D 62 (2000) 071503, arXiv:hep-ph/0005108.
-/

@[expose] public section

noncomputable section

open scoped EuclideanSpace

namespace Lorentz.Vector

/-- The transverse plane. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The plus light-front component `p⁺ = (p⁰ + p³) / √2` of a four-vector. -/
def plusComponent (p : Vector 3) : ℝ := (p (Sum.inl 0) + p (Sum.inr 2)) / √2

/-- The minus light-front component `p⁻ = (p⁰ - p³) / √2` of a four-vector. -/
def minusComponent (p : Vector 3) : ℝ := (p (Sum.inl 0) - p (Sum.inr 2)) / √2

/-- The transverse part `p_T = (p¹, p²)` of a four-vector, as a vector of the transverse
plane. -/
def transversePart (p : Vector 3) : E² := !₂[p (Sum.inr 0), p (Sum.inr 1)]

lemma plusComponent_def (p : Vector 3) :
    plusComponent p = (p (Sum.inl 0) + p (Sum.inr 2)) / √2 := (rfl)

lemma minusComponent_def (p : Vector 3) :
    minusComponent p = (p (Sum.inl 0) - p (Sum.inr 2)) / √2 := (rfl)

private lemma add_div_sqrt_two_add_sub_div_sqrt_two (x y : ℝ) :
    ((x + y) / √2 + (x - y) / √2) / √2 = x := by
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

private lemma add_div_sqrt_two_sub_sub_div_sqrt_two (x y : ℝ) :
    ((x + y) / √2 - (x - y) / √2) / √2 = y := by
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- The time component of a four-vector in light-front components: `p⁰ = (p⁺ + p⁻) / √2`. -/
lemma apply_inl_zero_eq_plusComponent_add_minusComponent_div_sqrt_two (p : Vector 3) :
    p (Sum.inl 0) = (plusComponent p + minusComponent p) / √2 := by
  rw [plusComponent_def, minusComponent_def, add_div_sqrt_two_add_sub_div_sqrt_two]

/-- The `z`-component of a four-vector in light-front components: `p³ = (p⁺ - p⁻) / √2`. -/
lemma apply_inr_two_eq_plusComponent_sub_minusComponent_div_sqrt_two (p : Vector 3) :
    p (Sum.inr 2) = (plusComponent p - minusComponent p) / √2 := by
  rw [plusComponent_def, minusComponent_def, add_div_sqrt_two_sub_sub_div_sqrt_two]

/-- The product of the light-front components is half the longitudinal Minkowski square:
`p⁺ p⁻ = ((p⁰)² - (p³)²) / 2`. -/
lemma plusComponent_mul_minusComponent (p : Vector 3) :
    plusComponent p * minusComponent p = (p (Sum.inl 0) ^ 2 - p (Sum.inr 2) ^ 2) / 2 := by
  rw [plusComponent_def, minusComponent_def, div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
  ring

lemma transversePart_def (p : Vector 3) :
    transversePart p = !₂[p (Sum.inr 0), p (Sum.inr 1)] := (rfl)

@[simp]
lemma transversePart_apply_zero (p : Vector 3) : transversePart p 0 = p (Sum.inr 0) := (rfl)

@[simp]
lemma transversePart_apply_one (p : Vector 3) : transversePart p 1 = p (Sum.inr 1) := (rfl)

@[simp]
lemma plusComponent_add (p q : Vector 3) :
    plusComponent (p + q) = plusComponent p + plusComponent q := by
  simp only [plusComponent_def, apply_add]
  ring

@[simp]
lemma plusComponent_smul (c : ℝ) (p : Vector 3) :
    plusComponent (c • p) = c * plusComponent p := by
  simp only [plusComponent_def, apply_smul]
  ring

@[simp]
lemma plusComponent_zero : plusComponent 0 = 0 := by
  simpa using plusComponent_smul 0 0

@[simp]
lemma plusComponent_neg (p : Vector 3) : plusComponent (-p) = -plusComponent p := by
  simpa using plusComponent_smul (-1) p

@[simp]
lemma plusComponent_sub (p q : Vector 3) :
    plusComponent (p - q) = plusComponent p - plusComponent q := by
  simp [sub_eq_add_neg]

@[simp]
lemma minusComponent_add (p q : Vector 3) :
    minusComponent (p + q) = minusComponent p + minusComponent q := by
  simp only [minusComponent_def, apply_add]
  ring

@[simp]
lemma minusComponent_smul (c : ℝ) (p : Vector 3) :
    minusComponent (c • p) = c * minusComponent p := by
  simp only [minusComponent_def, apply_smul]
  ring

@[simp]
lemma minusComponent_zero : minusComponent 0 = 0 := by
  simpa using minusComponent_smul 0 0

@[simp]
lemma minusComponent_neg (p : Vector 3) : minusComponent (-p) = -minusComponent p := by
  simpa using minusComponent_smul (-1) p

@[simp]
lemma minusComponent_sub (p q : Vector 3) :
    minusComponent (p - q) = minusComponent p - minusComponent q := by
  simp [sub_eq_add_neg]

@[simp]
lemma transversePart_add (p q : Vector 3) :
    transversePart (p + q) = transversePart p + transversePart q := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma transversePart_smul (c : ℝ) (p : Vector 3) :
    transversePart (c • p) = c • transversePart p := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma transversePart_zero : transversePart 0 = 0 := by
  simpa using transversePart_smul 0 0

@[simp]
lemma transversePart_neg (p : Vector 3) : transversePart (-p) = -transversePart p := by
  simpa using transversePart_smul (-1) p

@[simp]
lemma transversePart_sub (p q : Vector 3) :
    transversePart (p - q) = transversePart p - transversePart q := by
  simp [sub_eq_add_neg]

end Lorentz.Vector

namespace EpsilonEridani
namespace LightFront

open Lorentz.Vector

/-- The transverse plane. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The four-vector with plus component `a`, minus component `b` and transverse part `kT`. -/
def ofLightFront (a b : ℝ) (kT : E²) : Lorentz.Vector 3 :=
  ⟨Sum.elim (fun _ => (a + b) / √2) ![kT 0, kT 1, (a - b) / √2]⟩

lemma ofLightFront_def (a b : ℝ) (kT : E²) :
    ofLightFront a b kT = ⟨Sum.elim (fun _ => (a + b) / √2) ![kT 0, kT 1, (a - b) / √2]⟩ := (rfl)

@[simp]
lemma ofLightFront_inl (a b : ℝ) (kT : E²) (i : Fin 1) :
    ofLightFront a b kT (Sum.inl i) = (a + b) / √2 := (rfl)

@[simp]
lemma ofLightFront_inr_zero (a b : ℝ) (kT : E²) : ofLightFront a b kT (Sum.inr 0) = kT 0 := (rfl)

@[simp]
lemma ofLightFront_inr_one (a b : ℝ) (kT : E²) : ofLightFront a b kT (Sum.inr 1) = kT 1 := (rfl)

@[simp]
lemma ofLightFront_inr_two (a b : ℝ) (kT : E²) :
    ofLightFront a b kT (Sum.inr 2) = (a - b) / √2 := (rfl)

/-- Light-front coordinates formed from time `t` and longitudinal component `z` recover `t`. -/
@[simp high]
lemma ofLightFront_add_sub_inl (t z : ℝ) (kT : E²) (i : Fin 1) :
    ofLightFront ((t + z) / √2) ((t - z) / √2) kT (Sum.inl i) = t := by
  rw [ofLightFront_inl, add_div_sqrt_two_add_sub_div_sqrt_two]

/-- Light-front coordinates formed from time `t` and longitudinal component `z` recover `z`. -/
@[simp high]
lemma ofLightFront_add_sub_inr_two (t z : ℝ) (kT : E²) :
    ofLightFront ((t + z) / √2) ((t - z) / √2) kT (Sum.inr 2) = z := by
  rw [ofLightFront_inr_two, add_div_sqrt_two_sub_sub_div_sqrt_two]

/-- The four-vector with time component `t` and spatial part `s` in light-front components. -/
lemma ofTimeAndSpatial_eq_ofLightFront (t : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    ofTimeAndSpatial t s = ofLightFront ((t + s 2) / √2) ((t - s 2) / √2) !₂[s 0, s 1] := by
  ext i
  rcases i with i | i
  · simp
  · fin_cases i <;> simp

/-- A four-vector without spatial part has equal plus and minus components and no transverse
part. -/
lemma ofTimeAndSpatial_zero_eq_ofLightFront (t : ℝ) :
    (ofTimeAndSpatial t 0 : Lorentz.Vector 3) = ofLightFront (t / √2) (t / √2) 0 := by
  rw [ofTimeAndSpatial_eq_ofLightFront]
  congr 1
  · simp
  · simp
  · ext i
    fin_cases i <;> simp

/-! ### Light-front components as coordinates -/

@[simp]
lemma plusComponent_ofLightFront (a b : ℝ) (kT : E²) : plusComponent (ofLightFront a b kT) = a := by
  rw [plusComponent_def, ofLightFront_inl, ofLightFront_inr_two,
    add_div_sqrt_two_add_sub_div_sqrt_two]

@[simp]
lemma minusComponent_ofLightFront (a b : ℝ) (kT : E²) :
    minusComponent (ofLightFront a b kT) = b := by
  rw [minusComponent_def, ofLightFront_inl, ofLightFront_inr_two,
    add_div_sqrt_two_sub_sub_div_sqrt_two]

@[simp]
lemma transversePart_ofLightFront (a b : ℝ) (kT : E²) :
    transversePart (ofLightFront a b kT) = kT := by
  ext i
  fin_cases i <;> simp

/-- The Minkowski product split into time, longitudinal and transverse contributions. -/
lemma minkowskiProduct_eq_timeComponent_inr_two_transversePart (p q : Lorentz.Vector 3) :
    ⟪p, q⟫ₘ = p.timeComponent * q.timeComponent - p (Sum.inr 2) * q (Sum.inr 2) -
      inner ℝ p.transversePart q.transversePart := by
  simp only [minkowskiProduct_eq_timeComponent_spatialPart, EuclideanSpace.real_inner_eq_sum,
    Fin.sum_univ_three, Fin.sum_univ_two, transversePart_apply_zero, transversePart_apply_one]
  ring

/-- The Minkowski square is the time component squared minus the squared longitudinal and
transverse momenta. -/
lemma minkowskiProduct_self_eq_timeComponent_inr_two_transversePart (p : Lorentz.Vector 3) :
    ⟪p, p⟫ₘ = p.timeComponent ^ 2 - p (Sum.inr 2) ^ 2 - ‖p.transversePart‖ ^ 2 := by
  rw [minkowskiProduct_eq_timeComponent_inr_two_transversePart, real_inner_self_eq_norm_sq,
    pow_two p.timeComponent, pow_two (p (Sum.inr 2))]

/-- For a vector with zero transverse part and nonnegative longitudinal component, the
longitudinal component is determined by the time component and Minkowski square. -/
lemma inr_two_eq_sqrt_of_transversePart_eq_zero {p : Lorentz.Vector 3}
    (hT : p.transversePart = 0) (hz : 0 ≤ p (Sum.inr 2)) :
    p (Sum.inr 2) = √(p.timeComponent ^ 2 - ⟪p, p⟫ₘ) := by
  have hradicand : p.timeComponent ^ 2 - ⟪p, p⟫ₘ = p (Sum.inr 2) ^ 2 := by
    rw [minkowskiProduct_self_eq_timeComponent_inr_two_transversePart, hT, norm_zero]
    ring
  rw [hradicand, Real.sqrt_sq hz]

end LightFront
end EpsilonEridani

namespace Lorentz.Vector

open EpsilonEridani.LightFront

/-- The transverse plane. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

@[simp]
lemma ofLightFront_plusComponent_minusComponent_transversePart (p : Vector 3) :
    ofLightFront (plusComponent p) (minusComponent p) (transversePart p) = p := by
  ext μ
  rcases μ with i | i
  · rw [Subsingleton.elim i 0, ofLightFront_inl]
    exact (apply_inl_zero_eq_plusComponent_add_minusComponent_div_sqrt_two p).symm
  · fin_cases i
    · simp
    · simp
    · simp only [Fin.reduceFinMk, ofLightFront_inr_two]
      exact (apply_inr_two_eq_plusComponent_sub_minusComponent_div_sqrt_two p).symm

/-- A four-vector is determined by its light-front components. -/
lemma ext_lightFront {p q : Vector 3} (hplus : plusComponent p = plusComponent q)
    (hminus : minusComponent p = minusComponent q) (hT : transversePart p = transversePart q) :
    p = q := by
  rw [← ofLightFront_plusComponent_minusComponent_transversePart p,
    ← ofLightFront_plusComponent_minusComponent_transversePart q, hplus, hminus, hT]

lemma ext_lightFront_iff {p q : Vector 3} :
    p = q ↔ plusComponent p = plusComponent q ∧ minusComponent p = minusComponent q ∧
      transversePart p = transversePart q := by
  refine ⟨fun h => by simp [h], fun ⟨h₁, h₂, h₃⟩ => ext_lightFront h₁ h₂ h₃⟩

/-- The Minkowski product in light-front components: `p · q = p⁺ q⁻ + p⁻ q⁺ - p_T · q_T`. -/
lemma minkowskiProduct_eq_lightFront (p q : Vector 3) :
    ⟪p, q⟫ₘ = plusComponent p * minusComponent q + minusComponent p * plusComponent q -
      inner ℝ (transversePart p) (transversePart q) := by
  simp only [minkowskiProduct_toCoord, plusComponent_def, minusComponent_def,
    EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_three,
    transversePart_apply_zero, transversePart_apply_one]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- The Minkowski square in light-front components: `p · p = 2 p⁺ p⁻ - ‖p_T‖²`. -/
lemma minkowskiProduct_self_eq_lightFront (p : Vector 3) :
    ⟪p, p⟫ₘ = 2 * plusComponent p * minusComponent p - ‖transversePart p‖ ^ 2 := by
  rw [minkowskiProduct_eq_lightFront, real_inner_self_eq_norm_sq]
  ring

/-! ### Relative transverse momentum -/

/-- The transverse momentum of `k` relative to `P`, `k_T - (k⁺ / P⁺) P_T`: the transverse part
of `k` in the light-front frame reached by the boost with parameter `-P_T / P⁺`. Requires
`P⁺ ≠ 0` for the frame interpretation; the definition covers `P⁺ = 0` only through the division
convention. -/
def relativeTransverse (k P : Vector 3) : E² :=
  transversePart k - (plusComponent k / plusComponent P) • transversePart P

lemma relativeTransverse_def (k P : Vector 3) :
    relativeTransverse k P =
      transversePart k - (plusComponent k / plusComponent P) • transversePart P := (rfl)

@[simp]
lemma relativeTransverse_add (k k' P : Vector 3) :
    relativeTransverse (k + k') P = relativeTransverse k P + relativeTransverse k' P := by
  simp only [relativeTransverse_def, transversePart_add, plusComponent_add, add_div, add_smul]
  abel

@[simp]
lemma relativeTransverse_smul (c : ℝ) (k P : Vector 3) :
    relativeTransverse (c • k) P = c • relativeTransverse k P := by
  simp only [relativeTransverse_def, transversePart_smul, plusComponent_smul, mul_div_assoc,
    _root_.smul_sub, _root_.smul_smul]

@[simp]
lemma relativeTransverse_zero (P : Vector 3) : relativeTransverse 0 P = 0 := by
  simpa using relativeTransverse_smul 0 0 P

@[simp]
lemma relativeTransverse_neg (k P : Vector 3) :
    relativeTransverse (-k) P = -relativeTransverse k P := by
  simpa using relativeTransverse_smul (-1) k P

@[simp]
lemma relativeTransverse_sub (k k' P : Vector 3) :
    relativeTransverse (k - k') P = relativeTransverse k P - relativeTransverse k' P := by
  simp [sub_eq_add_neg]

lemma relativeTransverse_of_transversePart_eq_zero (k : Vector 3) {P : Vector 3}
    (hP : transversePart P = 0) : relativeTransverse k P = transversePart k := by
  simp [relativeTransverse_def, hP]

/-- Relative to any `P`, the transverse momentum of a point of the light-front hyperplane
`x⁺ = 0` is its transverse part. -/
lemma relativeTransverse_of_plusComponent_eq_zero {b : Vector 3} (hb : plusComponent b = 0)
    (P : Vector 3) : relativeTransverse b P = transversePart b := by
  simp [relativeTransverse_def, hb]

@[simp]
lemma relativeTransverse_self {P : Vector 3} (hP : plusComponent P ≠ 0) :
    relativeTransverse P P = 0 := by
  simp [relativeTransverse_def, div_self hP]

/-! ### Longitudinal boosts -/

section LongitudinalBoost

open LorentzGroup

/-- A boost along the `z`-axis does not change the transverse part of a four-vector. -/
@[simp]
lemma transversePart_boost_two (β : ℝ) (hβ : |β| < 1) (p : Vector 3) :
    transversePart (boost (2 : Fin 3) β hβ • p) = transversePart p := by
  ext i
  fin_cases i <;> simp [boost_inr_other_eq]

/-- A boost along the `z`-axis with speed `β` rescales the plus component by `γ (1 - β)`. -/
@[simp]
lemma plusComponent_boost_two (β : ℝ) (hβ : |β| < 1) (p : Vector 3) :
    plusComponent (boost (2 : Fin 3) β hβ • p) = γ β * (1 - β) * plusComponent p := by
  simp only [plusComponent_def, boost_time_eq, boost_inr_self_eq]
  ring

/-- A boost along the `z`-axis with speed `β` rescales the minus component by `γ (1 + β)`. -/
@[simp]
lemma minusComponent_boost_two (β : ℝ) (hβ : |β| < 1) (p : Vector 3) :
    minusComponent (boost (2 : Fin 3) β hβ • p) = γ β * (1 + β) * minusComponent p := by
  simp only [minusComponent_def, boost_time_eq, boost_inr_self_eq]
  ring

/-- The boost along the `z`-axis with speed `tanh (log z)`, that is with rapidity `log z`, divides
the plus component by `z`, multiplies the minus component by `z`, and does not change the
transverse part. -/
lemma boost_two_tanh_log_smul {z : ℝ} (hz : 0 < z) (p : Vector 3) :
    boost (2 : Fin 3) (Real.tanh (Real.log z)) (Real.abs_tanh_lt_one _) • p =
      ofLightFront (z⁻¹ * plusComponent p) (z * minusComponent p) (transversePart p) := by
  have hβ := Real.abs_tanh_lt_one (Real.log z)
  refine ext_lightFront ?_ ?_ ?_
  · rw [plusComponent_boost_two, plusComponent_ofLightFront, γ_mul_one_sub_eq_exp_neg_artanh hβ,
      Real.artanh_tanh, Real.exp_neg, Real.exp_log hz]
  · rw [minusComponent_boost_two, minusComponent_ofLightFront, γ_mul_one_add_eq_exp_artanh hβ,
      Real.artanh_tanh, Real.exp_log hz]
  · rw [transversePart_boost_two, transversePart_ofLightFront]

/-- A boost along the `z`-axis does not reverse the direction of a four-vector whose longitudinal
part is spacelike or lightlike. -/
lemma boost_two_inr_two_pos_iff_of_plusComponent_mul_minusComponent_nonpos {q : Vector 3}
    (hq : plusComponent q * minusComponent q ≤ 0) (β : ℝ) (hβ : |β| < 1) :
    0 < (boost (2 : Fin 3) β hβ • q) (Sum.inr 2) ↔ 0 < q (Sum.inr 2) := by
  refine boost_inr_self_pos_iff_of_abs_le_abs 2 hβ (sq_le_sq.1 ?_)
  rw [plusComponent_mul_minusComponent] at hq
  linarith

/-- For a four-vector with no transverse part, the longitudinal part is spacelike or lightlike,
`p⁺ p⁻ ≤ 0`, exactly when the four-vector is: `p · p ≤ 0`. This discharges the hypothesis of
`boost_two_inr_two_pos_iff_of_plusComponent_mul_minusComponent_nonpos` for a spacelike or
lightlike vector along the `z`-axis. -/
lemma plusComponent_mul_minusComponent_nonpos_iff_of_transversePart_eq_zero {p : Vector 3}
    (hT : transversePart p = 0) :
    plusComponent p * minusComponent p ≤ 0 ↔ ⟪p, p⟫ₘ ≤ 0 := by
  rw [minkowskiProduct_self_eq_lightFront, hT, norm_zero]
  constructor <;> intro h <;> linarith

end LongitudinalBoost

end Lorentz.Vector

namespace EpsilonEridani
namespace LightFront

open Lorentz.Vector

/-- Exchanging the momentum and its reference reverses the relative transverse momentum
and rescales it by the ratio of their plus components. -/
lemma relativeTransverse_eq_neg_smul_relativeTransverse {P k : Lorentz.Vector 3}
    (hP : P.plusComponent ≠ 0) (hk : k.plusComponent ≠ 0) :
    relativeTransverse P k = -(P.plusComponent / k.plusComponent) • relativeTransverse k P := by
  rw [_root_.neg_smul, relativeTransverse_def, relativeTransverse_def, _root_.smul_sub, smul_smul]
  have h : P.plusComponent / k.plusComponent * (k.plusComponent / P.plusComponent) = 1 := by
    field_simp
  rw [h, one_smul]
  abel

/-- The transverse plane. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-! ### Light-front coordinates as a linear equivalence -/

/-- The light-front components `(p⁺, p⁻, p_T)` of a four-vector, as a linear equivalence
`Lorentz.Vector 3 ≃ₗ[ℝ] ℝ × ℝ × E²` with inverse `ofLightFront`. -/
@[simps]
def lightFrontEquiv : Lorentz.Vector 3 ≃ₗ[ℝ] ℝ × ℝ × E² where
  toFun p := (plusComponent p, minusComponent p, transversePart p)
  map_add' p q := by simp
  map_smul' c p := by simp
  invFun x := ofLightFront x.1 x.2.1 x.2.2
  left_inv := ofLightFront_plusComponent_minusComponent_transversePart
  right_inv x := by simp

/-- The linear form `p ↦ q · p_T` of a transverse vector `q`. -/
@[no_expose]
def transverseForm (q : E²) : Module.Dual ℝ (Lorentz.Vector 3) :=
  innerₛₗ ℝ q ∘ₗ LinearMap.snd ℝ ℝ E² ∘ₗ LinearMap.snd ℝ ℝ (ℝ × E²) ∘ₗ lightFrontEquiv.toLinearMap

@[simp]
lemma transverseForm_apply (q : E²) (p : Lorentz.Vector 3) :
    transverseForm q p = inner ℝ q (transversePart p) := (rfl)

@[simp]
lemma ofLightFront_add (a b a' b' : ℝ) (kT kT' : E²) :
    ofLightFront (a + a') (b + b') (kT + kT') = ofLightFront a b kT + ofLightFront a' b' kT' :=
  map_add lightFrontEquiv.symm (a, b, kT) (a', b', kT')

@[simp]
lemma ofLightFront_smul (c a b : ℝ) (kT : E²) :
    ofLightFront (c * a) (c * b) (c • kT) = c • ofLightFront a b kT :=
  map_smul lightFrontEquiv.symm c (a, b, kT)

@[simp]
lemma ofLightFront_zero : ofLightFront 0 0 (0 : E²) = 0 :=
  map_zero lightFrontEquiv.symm

@[simp]
lemma ofLightFront_neg (a b : ℝ) (kT : E²) :
    ofLightFront (-a) (-b) (-kT) = -ofLightFront a b kT :=
  map_neg lightFrontEquiv.symm (a, b, kT)

/-- Adding a vector with only a minus component `b` to `x` times a vector with only a plus
component `a` gives the light-front components `(x a, b, 0)`. -/
lemma smul_ofLightFront_zero_add_ofLightFront_zero (a b x : ℝ) :
    x • ofLightFront a 0 (0 : E²) + ofLightFront 0 b 0 = ofLightFront (x * a) b 0 := by
  rw [← ofLightFront_smul, ← ofLightFront_add]
  simp

/-- With zero plus component, as for every separation on the light-front hyperplane `z⁺ = 0`,
negating the minus and transverse components negates the four-vector. -/
@[simp]
lemma ofLightFront_zero_left_neg (b : ℝ) (kT : E²) :
    ofLightFront 0 (-b) (-kT) = -ofLightFront 0 b kT := by
  rw [← ofLightFront_neg, neg_zero]

/-- The four-vector with light-front components `(0, b, 0)` is `b` times the light-like direction
`ofLightFront 0 1 0`. -/
lemma ofLightFront_zero_left_zero_right_eq_smul (b : ℝ) :
    ofLightFront 0 b (0 : E²) = b • ofLightFront 0 1 0 := by
  simpa using ofLightFront_smul b 0 1 0

/-- The separation of two points with equal plus and transverse components lies in the span
of the light-like minus direction. -/
lemma ofLightFront_sub_mem_span_singleton (a b b' : ℝ) (kT : E²) :
    ofLightFront a b' kT - ofLightFront a b kT ∈ ℝ ∙ ofLightFront 0 1 0 := by
  refine Submodule.mem_span_singleton.mpr ⟨b' - b, ?_⟩
  rw [← ofLightFront_zero_left_zero_right_eq_smul, eq_sub_iff_add_eq, ← ofLightFront_add,
    zero_add, sub_add_cancel, zero_add]

/-- The Minkowski product with the four-vector of light-front components `(a, b, kT)`:
`⟪ofLightFront a b kT, q⟫ₘ = a q⁻ + b q⁺ - kT · q_T`. In particular the light-like vector
`ofLightFront 0 c 0` pairs to `c q⁺`. -/
@[simp]
lemma minkowskiProduct_ofLightFront_left (a b : ℝ) (kT : E²) (q : Lorentz.Vector 3) :
    ⟪ofLightFront a b kT, q⟫ₘ =
      a * minusComponent q + b * plusComponent q - inner ℝ kT (transversePart q) := by
  rw [minkowskiProduct_eq_lightFront, plusComponent_ofLightFront, minusComponent_ofLightFront,
    transversePart_ofLightFront]

/-- The Minkowski product with the four-vector of light-front components `(a, b, kT)` in the
second argument, the mirror of `minkowskiProduct_ofLightFront_left`:
`⟪q, ofLightFront a b kT⟫ₘ = q⁺ b + q⁻ a - q_T · kT`. The factors are written with `q` first, so
that on a product `⟪ofLightFront a b kT, ofLightFront a' b' kT'⟫ₘ` of two such vectors this lemma
and `minkowskiProduct_ofLightFront_left` both simplify to `a b' + b a' - kT · kT'`. -/
@[simp]
lemma minkowskiProduct_ofLightFront_right (a b : ℝ) (kT : E²) (q : Lorentz.Vector 3) :
    ⟪q, ofLightFront a b kT⟫ₘ =
      plusComponent q * b + minusComponent q * a - inner ℝ (transversePart q) kT := by
  rw [minkowskiProduct_symm, minkowskiProduct_ofLightFront_left, real_inner_comm]
  ring

/-- The Minkowski square of the four-vector with light-front components `(a, b, kT)` is
`2 a b - ‖kT‖²`. On such a square this takes precedence over `minkowskiProduct_ofLightFront_left`
and `minkowskiProduct_ofLightFront_right`, so that the square is normalised as in
`minkowskiProduct_self_eq_lightFront`. -/
@[simp 1100]
lemma minkowskiProduct_ofLightFront_self (a b : ℝ) (kT : E²) :
    ⟪ofLightFront a b kT, ofLightFront a b kT⟫ₘ = 2 * a * b - ‖kT‖ ^ 2 := by
  rw [minkowskiProduct_ofLightFront_left, plusComponent_ofLightFront, minusComponent_ofLightFront,
    transversePart_ofLightFront, real_inner_self_eq_norm_sq]
  ring

/-- A four-vector pairs with every `q` to `c q⁺` exactly when it is the light-like vector
`ofLightFront 0 c 0`. -/
@[simp]
lemma minkowskiProduct_eq_mul_plusComponent_forall_iff (v : Lorentz.Vector 3) (c : ℝ) :
    (∀ q, ⟪v, q⟫ₘ = c * plusComponent q) ↔ v = ofLightFront 0 c 0 := by
  rw [← sub_eq_zero, ← minkowskiProduct_eq_zero_forall_iff]
  refine forall_congr' fun q => ?_
  simp [sub_eq_zero]

/-- The four-vector with plus component `a ≠ 0`, transverse part `kT` and minus component
`(m + ‖kT‖²) / (2 a)` has Minkowski square `m`: this minus component puts a vector of prescribed
`p⁺ ≠ 0` and `p_T` on the mass shell `p² = m`. -/
lemma minkowskiProduct_ofLightFront_onShell_self {a : ℝ} (ha : a ≠ 0) (m : ℝ) (kT : E²) :
    ⟪ofLightFront a ((m + ‖kT‖ ^ 2) / (2 * a)) kT,
      ofLightFront a ((m + ‖kT‖ ^ 2) / (2 * a)) kT⟫ₘ = m := by
  rw [minkowskiProduct_ofLightFront_self, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha)]
  ring

/-- Embed Cartesian transverse coordinates as a four-vector with zero plus and minus components. -/
@[no_expose]
def lightFrontTransverseEmbedding : E² →ₗ[ℝ] Lorentz.Vector 3 :=
  lightFrontEquiv.symm.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ (ℝ × E²) ∘ₗ LinearMap.inr ℝ ℝ E²

/-- The Cartesian transverse embedding sets both longitudinal components to zero. -/
@[simp]
theorem lightFrontTransverseEmbedding_apply (k : E²) :
    lightFrontTransverseEmbedding k = ofLightFront 0 0 k := by
  simp only [lightFrontTransverseEmbedding, LinearMap.comp_apply, LinearMap.inr_apply,
    LinearEquiv.coe_toLinearMap, lightFrontEquiv_symm_apply]

/-- Project a four-vector onto its Cartesian transverse coordinates. -/
@[no_expose]
def lightFrontTransverseProjection : Lorentz.Vector 3 →ₗ[ℝ] E² :=
  LinearMap.snd ℝ ℝ E² ∘ₗ LinearMap.snd ℝ ℝ (ℝ × E²) ∘ₗ lightFrontEquiv.toLinearMap

/-- The Cartesian transverse projection returns the transverse part. -/
@[simp]
theorem lightFrontTransverseProjection_apply (v : Lorentz.Vector 3) :
    lightFrontTransverseProjection v = transversePart v := by
  simp only [lightFrontTransverseProjection, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearEquiv.coe_toLinearMap, lightFrontEquiv_apply]

/-- The Cartesian transverse projection recovers the coordinates of an embedded vector. -/
theorem lightFrontTransverseProjection_leftInverse :
    Function.LeftInverse lightFrontTransverseProjection lightFrontTransverseEmbedding := by
  intro k
  rw [lightFrontTransverseEmbedding_apply, lightFrontTransverseProjection_apply,
    transversePart_ofLightFront]

/-- The Cartesian transverse embedding has image precisely the four-vectors with vanishing
plus and minus components. -/
theorem mem_range_lightFrontTransverseEmbedding {v : Lorentz.Vector 3} :
    v ∈ LinearMap.range lightFrontTransverseEmbedding ↔
      v.plusComponent = 0 ∧ v.minusComponent = 0 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨hplus, hminus⟩
    refine ⟨transversePart v, ?_⟩
    rw [lightFrontTransverseEmbedding_apply]
    simpa only [hplus, hminus] using ofLightFront_plusComponent_minusComponent_transversePart v

/-- The Cartesian transverse image is the common Minkowski orthogonal complement of the
standard null direction and a longitudinal momentum with nonzero plus component. -/
theorem range_lightFrontTransverseEmbedding {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    LinearMap.range lightFrontTransverseEmbedding =
      LinearMap.BilinForm.orthogonal (minkowskiProduct (d := 3)).toBilinForm
        (Submodule.span ℝ {ofLightFront 0 1 0, ofLightFront a b 0}) := by
  ext v
  rw [mem_range_lightFrontTransverseEmbedding, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span]
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton,
    ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_ofLightFront_left,
    zero_mul, one_mul, inner_zero_left, sub_zero, zero_add]
  constructor
  · rintro ⟨hplus, hminus⟩
    simp [hplus, hminus]
  · rintro ⟨hplus, h⟩
    refine ⟨hplus, (mul_eq_zero.mp ?_).resolve_left ha⟩
    simpa only [hplus, mul_zero, add_zero] using h

/-- The Cartesian transverse coordinates identify the transverse plane with the Minkowski
orthogonal complement of the standard null direction and a longitudinal momentum with
nonzero plus component. -/
@[no_expose]
noncomputable def lightFrontTransverseEquiv {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    E² ≃ₗ[ℝ] LinearMap.BilinForm.orthogonal (minkowskiProduct (d := 3)).toBilinForm
      (Submodule.span ℝ {ofLightFront 0 1 0, ofLightFront a b 0}) :=
  (LinearEquiv.ofLeftInverse lightFrontTransverseProjection_leftInverse).trans
    (LinearEquiv.ofEq _ _ (range_lightFrontTransverseEmbedding ha b))

/-- Embedding a Cartesian transverse vector gives a four-vector with zero longitudinal
components. -/
@[simp]
theorem lightFrontTransverseEquiv_apply {a : ℝ} (ha : a ≠ 0) (b : ℝ) (k : E²) :
    (lightFrontTransverseEquiv ha b k : Lorentz.Vector 3) = ofLightFront 0 0 k := by
  rw [lightFrontTransverseEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  rw [LinearEquiv.ofLeftInverse_apply (g := lightFrontTransverseProjection),
    lightFrontTransverseEmbedding_apply]

/-- Recover the Cartesian transverse coordinates by taking the transverse part. -/
@[simp]
theorem lightFrontTransverseEquiv_symm_apply {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (v : LinearMap.BilinForm.orthogonal (minkowskiProduct (d := 3)).toBilinForm
      (Submodule.span ℝ {ofLightFront 0 1 0, ofLightFront a b 0})) :
    (lightFrontTransverseEquiv ha b).symm v = transversePart (v : Lorentz.Vector 3) := by
  rw [lightFrontTransverseEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofLeftInverse_symm_apply (g := lightFrontTransverseProjection),
    lightFrontTransverseProjection_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

/-! ### Transverse boosts -/

/-- The light-front transverse boost with parameter `v`: it fixes `p⁺`, shifts the transverse
part by `p⁺ v`, and shifts `p⁻` by `v · p_T + ‖v‖² p⁺ / 2`. Its inverse is the boost with
parameter `-v` (`transverseBoost_symm`). -/
def transverseBoost (v : E²) : Lorentz.Vector 3 ≃ₗ[ℝ] Lorentz.Vector 3 where
  toFun p := ofLightFront (plusComponent p)
    (minusComponent p + inner ℝ v (transversePart p) + ‖v‖ ^ 2 / 2 * plusComponent p)
    (transversePart p + plusComponent p • v)
  map_add' p q := by
    apply ext_lightFront
    · simp
    · simp only [minusComponent_add, minusComponent_ofLightFront, plusComponent_add,
        transversePart_add, inner_add_right]
      ring
    · simp only [transversePart_add, transversePart_ofLightFront, plusComponent_add, add_smul]
      abel
  map_smul' c p := by
    apply ext_lightFront
    · simp
    · simp only [minusComponent_smul, minusComponent_ofLightFront, plusComponent_smul,
        transversePart_smul, inner_smul_right, RingHom.id_apply]
      ring
    · simp [_root_.smul_add, _root_.smul_smul]
  invFun p := ofLightFront (plusComponent p)
    (minusComponent p - inner ℝ v (transversePart p) + ‖v‖ ^ 2 / 2 * plusComponent p)
    (transversePart p - plusComponent p • v)
  left_inv p := by
    apply ext_lightFront
    · simp
    · simp only [minusComponent_ofLightFront, plusComponent_ofLightFront,
        transversePart_ofLightFront, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    · simp
  right_inv p := by
    apply ext_lightFront
    · simp
    · simp only [minusComponent_ofLightFront, plusComponent_ofLightFront,
        transversePart_ofLightFront, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    · simp

lemma transverseBoost_apply (v : E²) (p : Lorentz.Vector 3) :
    transverseBoost v p = ofLightFront (plusComponent p)
      (minusComponent p + inner ℝ v (transversePart p) + ‖v‖ ^ 2 / 2 * plusComponent p)
      (transversePart p + plusComponent p • v) := (rfl)

@[simp]
lemma plusComponent_transverseBoost (v : E²) (p : Lorentz.Vector 3) :
    plusComponent (transverseBoost v p) = plusComponent p := by
  rw [transverseBoost_apply, plusComponent_ofLightFront]

@[simp]
lemma minusComponent_transverseBoost (v : E²) (p : Lorentz.Vector 3) :
    minusComponent (transverseBoost v p) =
      minusComponent p + inner ℝ v (transversePart p) + ‖v‖ ^ 2 / 2 * plusComponent p := by
  rw [transverseBoost_apply, minusComponent_ofLightFront]

@[simp]
lemma transversePart_transverseBoost (v : E²) (p : Lorentz.Vector 3) :
    transversePart (transverseBoost v p) = transversePart p + plusComponent p • v := by
  rw [transverseBoost_apply, transversePart_ofLightFront]

/-- In the light-front frame of `P`, reached by the boost with parameter `-P_T / P⁺`, the
transverse part of `k` is its transverse momentum relative to `P`. This holds as a
consequence of the definition for all `P`; the "frame reached by the boost with parameter
`-P_T / P⁺`" interpretation requires `P⁺ ≠ 0`. -/
lemma transversePart_transverseBoost_eq_relativeTransverse (k P : Lorentz.Vector 3) :
    transversePart (transverseBoost (-((plusComponent P)⁻¹ • transversePart P)) k) =
      relativeTransverse k P := by
  rw [transversePart_transverseBoost, relativeTransverse_def]
  module

/-- Transverse boosts preserve the Minkowski product. -/
@[simp]
lemma minkowskiProduct_transverseBoost (v : E²) (p q : Lorentz.Vector 3) :
    ⟪transverseBoost v p, transverseBoost v q⟫ₘ = ⟪p, q⟫ₘ := by
  simp only [minkowskiProduct_eq_lightFront, plusComponent_transverseBoost,
    minusComponent_transverseBoost, transversePart_transverseBoost, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v, RCLike.conj_to_real]
  ring

/-- The transverse boost with parameter `0` is the identity. -/
@[simp]
lemma transverseBoost_zero : transverseBoost 0 = LinearEquiv.refl ℝ (Lorentz.Vector 3) := by
  ext1 p
  apply ext_lightFront <;> simp

/-- Composition of transverse boosts adds their parameters. -/
lemma transverseBoost_add (u v : E²) :
    transverseBoost (u + v) = (transverseBoost v).trans (transverseBoost u) := by
  ext1 p
  apply ext_lightFront
  · simp
  · simp only [minusComponent_transverseBoost, LinearEquiv.trans_apply,
      transversePart_transverseBoost, plusComponent_transverseBoost, inner_add_left,
      inner_add_right, inner_smul_right, norm_add_sq_real]
    ring
  · simp only [transversePart_transverseBoost, LinearEquiv.trans_apply,
      plusComponent_transverseBoost, _root_.smul_add]
    abel

/-- The inverse of the transverse boost with parameter `v` is the boost with parameter `-v`. -/
@[simp]
lemma transverseBoost_symm (v : E²) : (transverseBoost v).symm = transverseBoost (-v) := by
  ext1 p
  rw [LinearEquiv.symm_apply_eq, ← LinearEquiv.trans_apply, ← transverseBoost_add,
    add_neg_cancel, transverseBoost_zero, LinearEquiv.refl_apply]

/-- For `P⁺ ≠ 0`, exactly one transverse boost removes the transverse part of `P`: the one with
parameter `-P_T / P⁺`. -/
lemma transversePart_transverseBoost_eq_zero_iff (v : E²)
    {P : Lorentz.Vector 3} (hP : plusComponent P ≠ 0) :
    transversePart (transverseBoost v P) = 0 ↔
      v = -((plusComponent P)⁻¹ • transversePart P) := by
  rw [transversePart_transverseBoost]
  constructor
  · intro h
    have h' := congrArg ((plusComponent P)⁻¹ • ·) h
    rw [_root_.smul_add, _root_.smul_smul, inv_mul_cancel₀ hP, one_smul, _root_.smul_zero] at h'
    exact eq_neg_of_add_eq_zero_right h'
  · intro h
    subst h
    simp [_root_.smul_smul, mul_inv_cancel₀ hP]

/-- Relative transverse momenta are invariant under transverse boosts. -/
@[simp]
lemma relativeTransverse_transverseBoost (v : E²) (k : Lorentz.Vector 3) {P : Lorentz.Vector 3}
    (hP : plusComponent P ≠ 0) :
    relativeTransverse (transverseBoost v k) (transverseBoost v P) = relativeTransverse k P := by
  simp only [relativeTransverse_def, transversePart_transverseBoost,
    plusComponent_transverseBoost, _root_.smul_add, _root_.smul_smul, div_mul_cancel₀ _ hP]
  abel

/-- The oriented area between two relative transverse momenta is invariant under transverse
boosts. -/
lemma areaForm_relativeTransverse_transverseBoost (o : Orientation ℝ E² (Fin 2)) (v : E²)
    (b k : Lorentz.Vector 3) {P : Lorentz.Vector 3} (hP : plusComponent P ≠ 0) :
    o.areaForm (relativeTransverse (transverseBoost v b) (transverseBoost v P))
      (relativeTransverse (transverseBoost v k) (transverseBoost v P)) =
      o.areaForm (relativeTransverse b P) (relativeTransverse k P) := by
  rw [relativeTransverse_transverseBoost v b hP, relativeTransverse_transverseBoost v k hP]

/-- The oriented area between the transverse position of a point of the light-front hyperplane
`x⁺ = 0` and a relative transverse momentum is invariant under transverse boosts. -/
lemma areaForm_transversePart_relativeTransverse_transverseBoost (o : Orientation ℝ E² (Fin 2))
    (v : E²) {b : Lorentz.Vector 3} (hb : plusComponent b = 0) (k : Lorentz.Vector 3)
    {P : Lorentz.Vector 3} (hP : plusComponent P ≠ 0) :
    o.areaForm (transversePart (transverseBoost v b))
        (relativeTransverse (transverseBoost v k) (transverseBoost v P)) =
      o.areaForm (transversePart b) (relativeTransverse k P) := by
  have hb' : plusComponent (transverseBoost v b) = 0 := by rwa [plusComponent_transverseBoost]
  rw [← relativeTransverse_of_plusComponent_eq_zero hb' (transverseBoost v P),
    ← relativeTransverse_of_plusComponent_eq_zero hb P,
    areaForm_relativeTransverse_transverseBoost o v b k hP]

/-! ### Isometries of the transverse plane -/

/-- The Cartesian matrix of a transverse isometry, with real entries viewed as complex scalars. -/
@[no_expose]
def transverseIsometryMatrix (R : E² ≃ₗᵢ[ℝ] E²) : Matrix (Fin 2) (Fin 2) ℂ :=
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  (LinearMap.toMatrix e e R.toLinearMap).map ((↑) : ℝ → ℂ)

/-- The entries of the complex Cartesian matrix are the images of the transverse basis vectors. -/
@[simp]
theorem transverseIsometryMatrix_apply (R : E² ≃ₗᵢ[ℝ] E²) (i j : Fin 2) :
    transverseIsometryMatrix R i j = ((R (EuclideanSpace.single j 1) i : ℝ) : ℂ) := by
  simp [transverseIsometryMatrix, LinearMap.toMatrix_apply]

/-- Matrix multiplication gives the transverse isometry on real vectors viewed over `ℂ`. -/
theorem transverseIsometryMatrix_mulVec (R : E² ≃ₗᵢ[ℝ] E²) (v : E²) (i : Fin 2) :
    (transverseIsometryMatrix R).mulVec (fun j => (v j : ℂ)) i = (R v i : ℂ) := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [transverseIsometryMatrix, Matrix.map_ofReal_mulVec]
  exact congrArg (fun w : Fin 2 → ℝ => (w i : ℂ))
    (LinearMap.toMatrix_mulVec_repr e e R.toLinearMap v)

/-- The Cartesian matrix of the identity isometry is the identity matrix. -/
@[simp]
theorem transverseIsometryMatrix_refl :
    transverseIsometryMatrix (LinearIsometryEquiv.refl ℝ E²) = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite Complex.ofReal]

/-- Composition of transverse isometries corresponds to multiplication of their matrices. -/
theorem transverseIsometryMatrix_trans (R S : E² ≃ₗᵢ[ℝ] E²) :
    transverseIsometryMatrix (R.trans S) =
      transverseIsometryMatrix S * transverseIsometryMatrix R := by
  simp only [transverseIsometryMatrix]
  rw [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans,
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _,
    Matrix.map_ofReal_mul]

open scoped Matrix in
/-- A transverse isometry's Cartesian matrix has its transpose as a right inverse. -/
@[simp]
theorem transverseIsometryMatrix_mul_transpose_self (R : E² ≃ₗᵢ[ℝ] E²) :
    transverseIsometryMatrix R * (transverseIsometryMatrix R)ᵀ = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  unfold transverseIsometryMatrix
  exact Matrix.map_ofReal_mul_transpose_map_ofReal_eq_one (R.toMatrix_mem_unitaryGroup e e)

open scoped Matrix in
/-- The complex Cartesian matrix of a transverse isometry is orthogonal. -/
@[simp]
theorem transverseIsometryMatrix_transpose_mul_self (R : E² ≃ₗᵢ[ℝ] E²) :
    (transverseIsometryMatrix R)ᵀ * transverseIsometryMatrix R = 1 :=
  mul_eq_one_comm.mp (transverseIsometryMatrix_mul_transpose_self R)

open scoped Matrix in
/-- The Cartesian matrix of the inverse isometry is the transpose of the original matrix. -/
@[simp]
theorem transverseIsometryMatrix_symm (R : E² ≃ₗᵢ[ℝ] E²) :
    transverseIsometryMatrix R.symm = (transverseIsometryMatrix R)ᵀ := by
  apply left_inv_eq_right_inv _ (transverseIsometryMatrix_mul_transpose_self R)
  rw [← transverseIsometryMatrix_trans, LinearIsometryEquiv.self_trans_symm,
    transverseIsometryMatrix_refl]

open scoped Matrix in
/-- The Cartesian matrix of a reflection is symmetric. -/
@[simp]
theorem transpose_transverseIsometryMatrix_reflection (K : Submodule ℝ E²)
    [K.HasOrthogonalProjection] :
    (transverseIsometryMatrix K.reflection)ᵀ = transverseIsometryMatrix K.reflection := by
  rw [← transverseIsometryMatrix_symm, Submodule.reflection_symm]

/-- The determinant of the complex Cartesian matrix is the real isometry determinant. -/
@[simp]
theorem det_transverseIsometryMatrix (R : E² ≃ₗᵢ[ℝ] E²) :
    (transverseIsometryMatrix R).det = (↑(LinearMap.det R.toLinearMap) : ℂ) := by
  rw [transverseIsometryMatrix, Matrix.det_map_ofReal, LinearMap.det_toMatrix]

/-- An isometry `R` of the transverse plane acting on four-vectors: it fixes `p⁺` and `p⁻` and
maps the transverse part by `R`. For `R` a rotation this is a rotation about the longitudinal
axis. -/
def transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) : Lorentz.Vector 3 ≃ₗ[ℝ] Lorentz.Vector 3 where
  toFun p := ofLightFront (plusComponent p) (minusComponent p) (R (transversePart p))
  map_add' p q := by apply ext_lightFront <;> simp
  map_smul' c p := by apply ext_lightFront <;> simp
  invFun p := ofLightFront (plusComponent p) (minusComponent p) (R.symm (transversePart p))
  left_inv p := by apply ext_lightFront <;> simp
  right_inv p := by apply ext_lightFront <;> simp

lemma transverseIsometry_apply (R : E² ≃ₗᵢ[ℝ] E²) (p : Lorentz.Vector 3) :
    transverseIsometry R p =
      ofLightFront (plusComponent p) (minusComponent p) (R (transversePart p)) := (rfl)

/-- A purely transverse four-vector, expanded in the two transverse axes. -/
theorem ofLightFront_zero_zero_eq_sum (v : E²) :
    ofLightFront 0 0 v = ∑ k, v k • ofLightFront 0 0 (EuclideanSpace.single k 1) := by
  apply ext_lightFront
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · ext k
    fin_cases k <;> simp [Fin.sum_univ_two]

/-- In light-front components a transverse isometry acts on the transverse part alone. -/
@[simp]
lemma transverseIsometry_ofLightFront (R : E² ≃ₗᵢ[ℝ] E²) (a b : ℝ) (kT : E²) :
    transverseIsometry R (ofLightFront a b kT) = ofLightFront a b (R kT) := by
  simp [transverseIsometry_apply]

@[simp]
lemma plusComponent_transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) (p : Lorentz.Vector 3) :
    plusComponent (transverseIsometry R p) = plusComponent p := by
  rw [transverseIsometry_apply, plusComponent_ofLightFront]

@[simp]
lemma minusComponent_transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) (p : Lorentz.Vector 3) :
    minusComponent (transverseIsometry R p) = minusComponent p := by
  rw [transverseIsometry_apply, minusComponent_ofLightFront]

@[simp]
lemma transversePart_transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) (p : Lorentz.Vector 3) :
    transversePart (transverseIsometry R p) = R (transversePart p) := by
  rw [transverseIsometry_apply, transversePart_ofLightFront]

/-- The identity isometry of the transverse plane acts as the identity on four-vectors. -/
@[simp]
lemma transverseIsometry_refl :
    transverseIsometry (LinearIsometryEquiv.refl ℝ E²) = LinearEquiv.refl ℝ (Lorentz.Vector 3) := by
  ext1 p
  apply ext_lightFront <;> simp

/-- Transverse isometries compose like the isometries of the plane they come from. -/
lemma transverseIsometry_trans (R S : E² ≃ₗᵢ[ℝ] E²) :
    transverseIsometry (R.trans S) = (transverseIsometry R).trans (transverseIsometry S) := by
  ext1 p
  apply ext_lightFront <;> simp

@[simp]
lemma transverseIsometry_symm (R : E² ≃ₗᵢ[ℝ] E²) :
    (transverseIsometry R).symm = transverseIsometry R.symm := by
  ext1 p
  rw [LinearEquiv.symm_apply_eq]
  apply ext_lightFront <;> simp

/-- Isometries of the transverse plane preserve the Minkowski product. -/
@[simp]
lemma minkowskiProduct_transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) (p q : Lorentz.Vector 3) :
    ⟪transverseIsometry R p, transverseIsometry R q⟫ₘ = ⟪p, q⟫ₘ := by
  simp [minkowskiProduct_eq_lightFront]

/-- The Cartesian matrix of the reflection in the transverse line normal to a unit vector `n` is
`δ_{ij} - 2 n_i n_j`. -/
theorem transverseIsometryMatrix_reflection_apply {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (i j : Fin 2) :
    transverseIsometryMatrix ((ℝ ∙ n)ᗮ.reflection) i j =
      (if i = j then 1 else 0) - 2 * (n i : ℂ) * n j := by
  rw [transverseIsometryMatrix_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [hn, EuclideanSpace.inner_single_right]
  split_ifs with h <;> simp [h] <;> ring

/-- Reflection in the transverse line normal to a unit vector, expressed in four-vector
coordinates. -/
theorem transverseIsometry_reflection {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (p : Lorentz.Vector) :
    transverseIsometry ((ℝ ∙ n)ᗮ.reflection) p =
      p + (2 * ⟪ofLightFront 0 0 n, p⟫ₘ) • ofLightFront 0 0 n := by
  apply ext_lightFront
  · simp
  · simp
  · simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hn,
      minkowskiProduct_ofLightFront_left]
    module

/-- Conjugating a transverse boost by a transverse isometry `R` maps its parameter by `R`. -/
lemma transverseBoost_trans_transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) (v : E²) :
    (transverseBoost v).trans (transverseIsometry R) =
      (transverseIsometry R).trans (transverseBoost (R v)) := by
  ext1 p
  apply ext_lightFront <;> simp

@[simp]
lemma relativeTransverse_transverseIsometry (R : E² ≃ₗᵢ[ℝ] E²) (k P : Lorentz.Vector 3) :
    relativeTransverse (transverseIsometry R k) (transverseIsometry R P) =
      R (relativeTransverse k P) := by
  simp [relativeTransverse_def]

/-- The oriented area between transverse position and relative transverse momentum is invariant
under orientation-preserving isometries of the transverse plane. -/
lemma areaForm_transversePart_relativeTransverse_transverseIsometry
    (o : Orientation ℝ E² (Fin 2)) (R : E² ≃ₗᵢ[ℝ] E²)
    (hR : 0 < LinearMap.det (R.toLinearEquiv : E² →ₗ[ℝ] E²)) (b k P : Lorentz.Vector 3) :
    o.areaForm (transversePart (transverseIsometry R b))
        (relativeTransverse (transverseIsometry R k) (transverseIsometry R P)) =
      o.areaForm (transversePart b) (relativeTransverse k P) := by
  rw [transversePart_transverseIsometry, relativeTransverse_transverseIsometry,
    Orientation.areaForm_comp_linearIsometryEquiv _ R hR]

/-- The oriented area between two relative transverse momenta is invariant under
orientation-preserving isometries of the transverse plane. -/
lemma areaForm_relativeTransverse_transverseIsometry (o : Orientation ℝ E² (Fin 2))
    (R : E² ≃ₗᵢ[ℝ] E²) (hR : 0 < LinearMap.det (R.toLinearEquiv : E² →ₗ[ℝ] E²))
    (b k P : Lorentz.Vector 3) :
    o.areaForm (relativeTransverse (transverseIsometry R b) (transverseIsometry R P))
      (relativeTransverse (transverseIsometry R k) (transverseIsometry R P)) =
      o.areaForm (relativeTransverse b P) (relativeTransverse k P) := by
  rw [relativeTransverse_transverseIsometry, relativeTransverse_transverseIsometry,
    Orientation.areaForm_comp_linearIsometryEquiv _ R hR]

end LightFront
end EpsilonEridani
