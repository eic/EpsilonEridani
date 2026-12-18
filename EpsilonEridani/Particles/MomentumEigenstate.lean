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
character `a ↦ exp(i p · a)` of its four-momentum `p`.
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

end EpsilonEridani
