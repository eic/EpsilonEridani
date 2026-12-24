/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Isometry-invariant functions of two vectors

A function of two vectors of a finite-dimensional real inner product space that is invariant
under every linear isometry depends on the pair only through its Gram data `(‖u‖², ‖v‖², ⟪u, v⟫)`:
two pairs with the same Gram data are related by a linear isometry, by Gram rigidity
(`TauCeti.exists_linearIsometryEquiv_of_inner_eq`).

This is the reduction behind the decomposition of a rotation- and reflection-invariant amplitude
of two transverse momenta into scalar structure functions of the invariants, as in the
classification of generalized parton correlators. The orientation-sensitive analogues in an
oriented plane, pseudoscalar and pseudovector-valued functions, are classified in
`EpsilonEridani.Mathematics.Analysis.InnerProductSpace.TwoDimExtensions`.

## Main statements

* `EpsilonEridani.factorsThrough_norm_sq_inner`,
  `EpsilonEridani.exists_forall_eq_apply_norm_sq_inner`: an isometry-invariant function of two
  vectors factors through the Gram data.

## References

* S. Meissner, A. Metz, M. Schlegel and K. Goeke, *Generalized parton correlation functions for a
  spin-0 hadron*, JHEP 08 (2008) 038, arXiv:0805.3165, §3, for the use of these decompositions.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace EpsilonEridani

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function of two vectors invariant under every linear isometry factors through the Gram data
`(‖u‖², ‖v‖², ⟪u, v⟫)`. -/
theorem factorsThrough_norm_sq_inner {f : E → E → X}
    (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) u v, f (R u) (R v) = f u v) :
    Function.FactorsThrough (fun p : E × E => f p.1 p.2)
      (fun p : E × E => (‖p.1‖ ^ 2, ‖p.2‖ ^ 2, ⟪p.1, p.2⟫)) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hu, hv, huv⟩ := h
  -- Pairs with equal Gram data are related by a linear isometry (Gram rigidity).
  obtain ⟨R, hR⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℝ) (v := ![u, v])
    (w := ![u', v']) fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [hu, hv, huv, real_inner_comm u, real_inner_comm u']
  have hu' : R u = u' := hR 0
  have hv' : R v = v' := hR 1
  simpa only [hu', hv'] using (hf R u v).symm

/-- A function of two vectors invariant under every linear isometry is a function of the Gram
data `(‖u‖², ‖v‖², ⟪u, v⟫)`. -/
theorem exists_forall_eq_apply_norm_sq_inner {f : E → E → X}
    (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) u v, f (R u) (R v) = f u v) :
    ∃ g : ℝ × ℝ × ℝ → X, ∀ u v, f u v = g (‖u‖ ^ 2, ‖v‖ ^ 2, ⟪u, v⟫) :=
  ⟨Function.extend (fun p : E × E => (‖p.1‖ ^ 2, ‖p.2‖ ^ 2, ⟪p.1, p.2⟫))
      (fun p : E × E => f p.1 p.2) (fun _ => f 0 0),
    fun u v => ((factorsThrough_norm_sq_inner hf).extend_apply _ (u, v)).symm⟩

end EpsilonEridani
