/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Isometry-invariant functions of two vectors

A function of two vectors of a finite-dimensional real inner product space that is invariant
under every linear isometry depends on the pair only through its Gram data `(‖u‖², ‖v‖², ⟪u, v⟫)`:
two pairs with the same Gram data are related by a linear isometry, by Gram rigidity
(`TauCeti.exists_linearIsometryEquiv_of_inner_eq`). An invariant function of one vector is
likewise a function of `‖u‖²`. In dimension at least two a function of one vector that picks up
the determinant of every isometry vanishes, since every vector is fixed by a reflection.

The same reduction classifies an isometry-invariant family of linear functionals `T u`,
`T (R u) (R t) = T u t`: it is `⟪u, ·⟫` times a function of `‖u‖²`. The reflection in the line
through `u` fixes `u` and reverses the orthogonal complement of that line, on which `T u` must
therefore vanish.

This is the reduction behind the decomposition of a rotation- and reflection-invariant amplitude
of two transverse momenta into scalar structure functions of the invariants, as in the
classification of generalized parton correlators. The orientation-sensitive analogues in an
oriented plane, pseudoscalar and pseudovector-valued functions, are classified in
`EpsilonEridani.Mathematics.Analysis.InnerProductSpace.TwoDimExtensions`.

## Main statements

* `TauCeti.factorsThrough_norm_sq_inner`,
  `TauCeti.exists_forall_eq_apply_norm_sq_inner`: an isometry-invariant function of two
  vectors factors through the Gram data.
* `TauCeti.exists_forall_eq_apply_norm_sq`: an isometry-invariant function of one vector is a
  function of `‖u‖²`.
* `TauCeti.pseudoscalar_eq_zero`: in dimension at least two, a function of one vector that picks
  up the determinant of every linear isometry vanishes.
* `TauCeti.exists_forall_apply_eq_inner_smul`: an isometry-invariant family of linear functionals
  `T u` is `⟪u, ·⟫` times a function of `‖u‖²`.

## References

* S. Meissner, A. Metz, M. Schlegel and K. Goeke, *Generalized parton correlation functions for a
  spin-0 hadron*, JHEP 08 (2008) 038, arXiv:0805.3165, §3, for the use of these decompositions.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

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
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℝ) (v := ![u, v])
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

/-- A function of one vector invariant under every linear isometry is a function of `‖u‖²`. -/
theorem exists_forall_eq_apply_norm_sq {f : E → X} (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) u, f (R u) = f u) :
    ∃ a : ℝ → X, ∀ u, f u = a (‖u‖ ^ 2) := by
  obtain ⟨g, hg⟩ := exists_forall_eq_apply_norm_sq_inner (f := fun u (_ : E) => f u)
    fun R u _ => hf R u
  exact ⟨fun r => g (r, 0, 0), fun u => by simpa using hg u 0⟩

omit [FiniteDimensional ℝ E] in
/-- In dimension at least two, a pseudoscalar function of one vector, one that picks up the
determinant of every linear isometry, vanishes: every vector is fixed by a reflection. -/
theorem pseudoscalar_eq_zero [AddCommGroup X] [Module ℝ X] (hE : 2 ≤ Module.finrank ℝ E) {f : E → X}
    (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) u, f (R u) = LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) • f u)
    (u : E) : f u = 0 := by
  obtain ⟨R, hdet, hu⟩ := exists_det_eq_neg_one_apply_eq_self (𝕜 := ℝ) hE u
  have h : f u = -f u := by simpa [hu, ← LinearEquiv.coe_det, hdet] using hf R u
  have h2 : (2 : ℝ) • f u = 0 := by linear_combination (norm := module) h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A family of linear functionals `T u` invariant under every linear isometry,
`T (R u) (R t) = T u t`, is `⟪u, ·⟫` times a function of `‖u‖²`. -/
theorem exists_forall_apply_eq_inner_smul {X : Type*} [AddCommGroup X] [Module ℝ X]
    {T : E → E →ₗ[ℝ] X} (hT : ∀ (R : E ≃ₗᵢ[ℝ] E) u t, T (R u) (R t) = T u t) :
    ∃ a : ℝ → X, ∀ u t, T u t = ⟪u, t⟫ • a (‖u‖ ^ 2) := by
  -- The coefficient `‖u‖⁻² • T u u` is invariant, hence a function of `‖u‖²`.
  obtain ⟨g, hg⟩ := exists_forall_eq_apply_norm_sq (f := fun u => (‖u‖ ^ 2)⁻¹ • T u u)
    fun R u => by simp [hT]
  refine ⟨g, fun u t => ?_⟩
  rw [← hg u, smul_smul, ← div_eq_mul_inv]
  -- The reflection in the line through `u` fixes `u` and sends `t` to
  -- `2 (⟪u, t⟫ / ‖u‖²) • u - t`, so `T u t` is half of `2 (⟪u, t⟫ / ‖u‖²) • T u u`.
  have h := hT (ℝ ∙ u).reflection u t
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u),
    Submodule.reflection_singleton_apply, map_sub, map_nsmul, map_smul] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_nsmul] at h
  linear_combination (norm := module) (-2⁻¹ : ℝ) • h

end TauCeti
