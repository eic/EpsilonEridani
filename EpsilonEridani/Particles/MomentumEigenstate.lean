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

section MatrixElements

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {K : Type*} [SeminormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : Representation ℂ (Multiplicative Lorentz.Vector) K}
  {p p' : Lorentz.Vector}

/-- The matrix element of a local operator between momentum eigenstates acquires the relative
translation phase `exp(i (p' - p) · a)`. Translations preserve the inner product and the
operator transforms by conjugation by the translation representation. -/
theorem MomentumEigenstate.inner_apply_translate (v : MomentumEigenstate U p')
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

/-- The ordinary directional derivative of a translation-covariant local matrix element is
its value times `i (p' - p) · b`. In particular the matrix element is differentiable along
lines under the stated translation law. -/
theorem MomentumEigenstate.hasLineDerivAt_inner_apply (v : MomentumEigenstate U p')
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
  rw [v.inner_apply_translate u O hU x (t • b) (hO _)]
  simp [c, mul_assoc]

end MatrixElements

end EpsilonEridani
