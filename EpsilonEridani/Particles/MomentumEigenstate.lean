/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RepresentationTheory.Basic

/-!
# Momentum eigenstates

A momentum eigenstate in a representation of spacetime translations transforms by the
character `a ↦ exp(i p · a)` of its four-momentum `p`. Momentum eigenstates are transported
along linear maps intertwining translations with a Minkowski isometry
(`MomentumEigenstate.mapLorentz`), and along antilinear maps reversing translations
(`MomentumEigenstate.mapAntilinear`), which keep the four-momentum.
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

end EpsilonEridani
