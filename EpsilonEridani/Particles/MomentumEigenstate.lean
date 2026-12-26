/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Momentum eigenstates

A momentum eigenstate in a representation of spacetime translations transforms by the
character `a ↦ exp(i p · a)` of its four-momentum `p`. Momentum eigenstates are transported
along linear maps intertwining translations with a Minkowski isometry
(`MomentumEigenstate.mapLorentz`), and along antilinear maps reversing translations
(`MomentumEigenstate.mapAntilinear`), which keep the four-momentum. Translation covariance of a
local operator determines the phase and the directional derivatives of its matrix elements.

A state of definite momentum in a continuous spectrum is not a normalisable vector but a linear
functional `⟨X|` with the same translation law, a `MomentumEigenfunctional`. A normalisable momentum
eigenstate defines one by its inner product (`MomentumEigenstate.toFunctional`).

For canonical and improved energy-momentum tensors related by a divergence, the Belinfante
improvement gives an off-forward difference proportional to the momentum transfer. The
forward matrix elements therefore agree, even between distinct states of equal momentum.
The operator identity is an input, as is the identity giving the ordinary directional
derivative of each selected scalar matrix element at the point along the corresponding
coordinate basis vector.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
-/

public section

namespace EpsilonEridani

open Lorentz.Vector

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- External vectors of four-momentum `p` in the representation `T` of spacetime translations.
Translations by `a` act with phase `exp(i p · a)`. The zero vector is included. -/
abbrev MomentumEigenstate (T : Representation ℂ (Multiplicative Lorentz.Vector) H)
    (p : Lorentz.Vector) :=
  {v : H // ∀ a : Lorentz.Vector,
    T (Multiplicative.ofAdd a) v = Complex.exp (↑⟪p, a⟫ₘ * Complex.I) • v}

/-- Use a momentum eigenstate at an equal momentum. -/
def MomentumEigenstate.cast {p q : Lorentz.Vector} (h : p = q)
    (w : MomentumEigenstate T p) : MomentumEigenstate T q :=
  ⟨w.val, h ▸ w.property⟩

@[simp]
theorem MomentumEigenstate.val_cast {p q : Lorentz.Vector} (h : p = q)
    (w : MomentumEigenstate T p) : (w.cast h).val = w.val := (rfl)

/-- A linear map intertwining translations under a Minkowski isometry sends a momentum
eigenstate at `p` to one at the transformed momentum. -/
def MomentumEigenstate.mapLorentz {p : Lorentz.Vector} (w : MomentumEigenstate T p)
    (F : Lorentz.Vector ≃ₗ[ℝ] Lorentz.Vector)
    (hF : ∀ a b, ⟪F a, F b⟫ₘ = ⟪a, b⟫ₘ)
    (U : H →ₗ[ℂ] H)
    (hU : ∀ a v, T (Multiplicative.ofAdd (F a)) (U v) =
      U (T (Multiplicative.ofAdd a) v)) : MomentumEigenstate T (F p) :=
  ⟨U w.val, by
    intro a
    obtain ⟨b, rfl⟩ := F.surjective a
    rw [hU, w.property, map_smul, hF]⟩

@[simp]
theorem MomentumEigenstate.val_mapLorentz {p : Lorentz.Vector} (w : MomentumEigenstate T p)
    (F : Lorentz.Vector ≃ₗ[ℝ] Lorentz.Vector)
    (hF : ∀ a b, ⟪F a, F b⟫ₘ = ⟪a, b⟫ₘ)
    (U : H →ₗ[ℂ] H)
    (hU : ∀ a v, T (Multiplicative.ofAdd (F a)) (U v) =
      U (T (Multiplicative.ofAdd a) v)) : (w.mapLorentz F hF U hU).val = U w.val := (rfl)

/-- An antilinear map reversing translations, `T a ∘ Θ = Θ ∘ T (-a)`, as for an antiunitary
space-time reflection, sends a momentum eigenstate to one of the same four-momentum: the
reversal of the translation and the complex conjugation of the phase compensate. -/
def MomentumEigenstate.mapAntilinear {p : Lorentz.Vector} (w : MomentumEigenstate T p)
    (Θ : H →ₗ⋆[ℂ] H)
    (hΘ : ∀ a v, T (Multiplicative.ofAdd a) (Θ v) = Θ (T (Multiplicative.ofAdd (-a)) v)) :
    MomentumEigenstate T p :=
  ⟨Θ w.val, by
    intro a
    rw [hΘ, w.property, map_smulₛₗ, map_neg, ← Complex.exp_conj]
    simp⟩

@[simp]
theorem MomentumEigenstate.val_mapAntilinear {p : Lorentz.Vector} (w : MomentumEigenstate T p)
    (Θ : H →ₗ⋆[ℂ] H)
    (hΘ : ∀ a v, T (Multiplicative.ofAdd a) (Θ v) = Θ (T (Multiplicative.ofAdd (-a)) v)) :
    (w.mapAntilinear Θ hΘ).val = Θ w.val := (rfl)

/-- Generalised momentum eigenstates `⟨X|` of four-momentum `p`: linear functionals on the states
for which a translation by `a` acts with the phase `exp(i p · a)`. They need not be given by the
inner product with a vector, as for a state of definite momentum in a continuous spectrum. -/
abbrev MomentumEigenfunctional (T : Representation ℂ (Multiplicative Lorentz.Vector) H)
    (p : Lorentz.Vector) :=
  {X : H →ₗ[ℂ] ℂ // ∀ (a : Lorentz.Vector) (v : H),
    X (T (Multiplicative.ofAdd a) v) = Complex.exp (↑⟪p, a⟫ₘ * Complex.I) * X v}

/-- The matrix element of a translation-covariant local operator between a generalised and a
normalisable momentum eigenstate acquires the relative translation phase `exp(i (p' - p) · a)`. -/
theorem MomentumEigenfunctional.apply_map_add_eq_exp_mul {p p' : Lorentz.Vector}
    (X : MomentumEigenfunctional T p') (u : MomentumEigenstate T p)
    (O : Lorentz.Vector → Module.End ℂ H) (x a : Lorentz.Vector)
    (hO : ∀ w, O (x + a) (T (Multiplicative.ofAdd a) w) = T (Multiplicative.ofAdd a) (O x w)) :
    X.val (O (x + a) u.val) = Complex.exp (↑⟪p' - p, a⟫ₘ * Complex.I) * X.val (O x u.val) := by
  have h := X.property a (O x u.val)
  rw [← hO, u.property, map_smul, map_smul, smul_eq_mul] at h
  have hexp : Complex.exp (↑⟪p' - p, a⟫ₘ * Complex.I) =
      (Complex.exp (↑⟪p, a⟫ₘ * Complex.I))⁻¹ * Complex.exp (↑⟪p', a⟫ₘ * Complex.I) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, map_sub, sub_apply]
    congr 1
    push_cast
    ring
  rw [hexp, mul_assoc, ← h, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

section MatrixElements

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {K : Type*} [SeminormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : Representation ℂ (Multiplicative Lorentz.Vector) K}
  {p p' : Lorentz.Vector}

/-- The matrix element of a local operator between momentum eigenstates acquires the relative
translation phase `exp(i (p' - p) · a)`. Translations preserve the inner product and the
operator transforms by conjugation by the translation representation. -/
theorem MomentumEigenstate.inner_map_add_eq_exp_mul (v : MomentumEigenstate U p')
    (u : MomentumEigenstate U p) (O : Lorentz.Vector → Module.End ℂ K)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x a : Lorentz.Vector)
    (hO : ∀ w, O (x + a) (U (Multiplicative.ofAdd a) w) = U (Multiplicative.ofAdd a) (O x w)) :
    ⟪v.val, O (x + a) u.val⟫_ℂ =
      exp (↑⟪p' - p, a⟫ₘ * I) * ⟪v.val, O x u.val⟫_ℂ := by
  have h := hU a v.val (O x u.val)
  rw [← hO] at h
  simp only [v.property, u.property, map_smul, inner_smul_left, inner_smul_right] at h
  have hd : ⟪p' - p, a⟫ₘ = ⟪p', a⟫ₘ - ⟪p, a⟫ₘ := by
    simp [map_sub]
  have he : exp (↑⟪p, a⟫ₘ * I) * conj (exp (↑⟪p', a⟫ₘ * I)) =
      exp (-(↑⟪p' - p, a⟫ₘ * I)) := by
    rw [← exp_conj, ← exp_add, hd]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
    ring
  rw [← mul_assoc, he] at h
  rw [← h, ← mul_assoc, ← exp_add]
  simp

/-- A momentum eigenstate as a generalised one, `w ↦ ⟪v, w⟫`, when translations preserve the inner
product. -/
noncomputable def MomentumEigenstate.toFunctional (v : MomentumEigenstate U p)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) : MomentumEigenfunctional U p :=
  ⟨innerₛₗ ℂ v.val, fun a w => by
    have h := hU a v.val w
    rw [v.property, inner_smul_left, ← exp_conj] at h
    rw [innerₛₗ_apply_apply, innerₛₗ_apply_apply, ← h, ← mul_assoc, ← exp_add]
    simp⟩

@[simp]
theorem MomentumEigenstate.toFunctional_apply (v : MomentumEigenstate U p)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (w : K) : (v.toFunctional hU).val w = ⟪v.val, w⟫_ℂ := (rfl)

/-- The ordinary directional derivative of a translation-covariant local matrix element is
its value times `i (p' - p) · b`. In particular the matrix element is differentiable along
lines under the stated translation law. -/
theorem MomentumEigenstate.hasLineDerivAt_inner_map (v : MomentumEigenstate U p')
    (u : MomentumEigenstate U p) (O : Lorentz.Vector → Module.End ℂ K)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x b : Lorentz.Vector)
    (hO : ∀ a w, O (x + a) (U (Multiplicative.ofAdd a) w) = U (Multiplicative.ofAdd a) (O x w)) :
    HasLineDerivAt ℝ (fun y => ⟪v.val, O y u.val⟫_ℂ)
      (↑⟪p' - p, b⟫ₘ * I * ⟪v.val, O x u.val⟫_ℂ) x b := by
  let c : ℂ := ↑⟪p' - p, b⟫ₘ * I
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := 0)).mul_const c
  have he := hc.cexp.mul_const (⟪v.val, O x u.val⟫_ℂ)
  simp only [ofReal_zero, zero_mul, exp_zero, one_mul] at he
  -- A line derivative is the ordinary derivative of the restriction to `x + t • b`.
  unfold HasLineDerivAt
  apply he.congr_of_eventuallyEq
  filter_upwards with t
  rw [v.inner_map_add_eq_exp_mul u O hU x (t • b) (hO _)]
  simp [c, mul_assoc]

/-- The matrix element of the sum of derivative operators for a translation-covariant
family. The matrix element of `dB κ` gives the ordinary directional derivative of
`fun y => ⟪v.val, B κ y u.val⟫_ℂ` at `x` along `basis κ`. The Minkowski pairing
with the coordinate basis lowers the index of the momentum transfer. -/
theorem MomentumEigenstate.inner_sum_map_eq_sum_of_hasLineDerivAt (v : MomentumEigenstate U p')
    (u : MomentumEigenstate U p)
    (B : (Fin 1 ⊕ Fin 3) → Lorentz.Vector → Module.End ℂ K)
    (dB : (Fin 1 ⊕ Fin 3) → Module.End ℂ K)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x : Lorentz.Vector)
    (hB : ∀ κ a w, B κ (x + a) (U (Multiplicative.ofAdd a) w) =
      U (Multiplicative.ofAdd a) (B κ x w))
    (hdB : ∀ κ, HasLineDerivAt ℝ (fun y => ⟪v.val, B κ y u.val⟫_ℂ)
      (⟪v.val, dB κ u.val⟫_ℂ) x (basis κ)) :
    ⟪v.val, (∑ κ, dB κ) u.val⟫_ℂ =
      ∑ κ, (↑⟪p' - p, basis κ⟫ₘ : ℂ) * Complex.I * ⟪v.val, B κ x u.val⟫_ℂ := by
  rw [LinearMap.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun κ _ =>
    (hdB κ).unique (v.hasLineDerivAt_inner_map u (B κ) hU x (basis κ) (hB κ))

/-- The off-forward difference of the improved and canonical tensor matrix elements is the
momentum-transfer contraction of the superpotential. Here `hImprove` is the Belinfante operator
identity at `x` for a fixed component `μ, ν`. -/
theorem MomentumEigenstate.inner_improved_sub_canonical (v : MomentumEigenstate U p')
    (u : MomentumEigenstate U p)
    (canonicalTensor improvedTensor : Module.End ℂ K)
    (B : (Fin 1 ⊕ Fin 3) → Lorentz.Vector → Module.End ℂ K)
    (dB : (Fin 1 ⊕ Fin 3) → Module.End ℂ K)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x : Lorentz.Vector)
    (hB : ∀ κ a w, B κ (x + a) (U (Multiplicative.ofAdd a) w) =
      U (Multiplicative.ofAdd a) (B κ x w))
    (hdB : ∀ κ, HasLineDerivAt ℝ (fun y => ⟪v.val, B κ y u.val⟫_ℂ)
      (⟪v.val, dB κ u.val⟫_ℂ) x (basis κ))
    (hImprove : improvedTensor = canonicalTensor + ∑ κ, dB κ) :
    ⟪v.val, improvedTensor u.val⟫_ℂ - ⟪v.val, canonicalTensor u.val⟫_ℂ =
      ∑ κ, (↑⟪p' - p, basis κ⟫ₘ : ℂ) * Complex.I * ⟪v.val, B κ x u.val⟫_ℂ := by
  rw [hImprove, LinearMap.add_apply, inner_add_right, add_sub_cancel_left,
    v.inner_sum_map_eq_sum_of_hasLineDerivAt u B dB hU x hB hdB]

/-- For a fixed component of the canonical and improved energy-momentum tensors related by
an operator divergence, their forward matrix elements coincide. The matrix element of
`dB κ` gives the ordinary directional derivative of `fun y => ⟪v.val, B κ y u.val⟫_ℂ`
at `x` along `basis κ`. The two states can have different spin labels, provided
their momenta agree. -/
theorem MomentumEigenstate.inner_improved_eq_canonical_of_forward (v u : MomentumEigenstate U p)
    (canonicalTensor improvedTensor : Module.End ℂ K)
    (B : (Fin 1 ⊕ Fin 3) → Lorentz.Vector → Module.End ℂ K)
    (dB : (Fin 1 ⊕ Fin 3) → Module.End ℂ K)
    (hU : ∀ a (z w : K), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x : Lorentz.Vector)
    (hB : ∀ κ a w, B κ (x + a) (U (Multiplicative.ofAdd a) w) =
      U (Multiplicative.ofAdd a) (B κ x w))
    (hdB : ∀ κ, HasLineDerivAt ℝ (fun y => ⟪v.val, B κ y u.val⟫_ℂ)
      (⟪v.val, dB κ u.val⟫_ℂ) x (basis κ))
    (hImprove : improvedTensor = canonicalTensor + ∑ κ, dB κ) :
    ⟪v.val, improvedTensor u.val⟫_ℂ = ⟪v.val, canonicalTensor u.val⟫_ℂ := by
  apply sub_eq_zero.mp
  rw [v.inner_improved_sub_canonical u canonicalTensor improvedTensor B dB hU x hB hdB hImprove]
  simp

end MatrixElements

end EpsilonEridani
