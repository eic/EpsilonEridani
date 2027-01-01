/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Contracting a tensor against functionals on a graded module

Let `N` be a graded module. A tensor in `M ⊗ N` involves only finitely many degrees of `N`, so its
contraction against a functional on `N` depends only on the values of the functional in those
degrees. For a comodule over a graded coalgebra, this says that functionals vanishing in enough
degrees act by zero on a given vector.

## Main statements

* `TauCeti.InternalGrading.exists_finset_forall_tensorComponent_eq_zero`: a given tensor
  contracts to zero against every functional vanishing in a suitable finite set of degrees.
-/

public section

open scoped TensorProduct

namespace TauCeti.InternalGrading

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι]

/-- For every tensor `t` in `M ⊗ N`, with `N` graded, there is a finite set of degrees such that the
contraction of `t` against any functional on `N` vanishing in these degrees is zero. -/
theorem exists_finset_forall_tensorComponent_eq_zero (G : InternalGrading R N ι) (t : M ⊗[R] N) :
    ∃ s : Finset ι, ∀ φ : N →ₗ[R] R, (∀ i ∈ s, G.piece i ≤ LinearMap.ker φ) →
      LinearMap.tensorComponent φ t = 0 := by
  classical
  induction t using TensorProduct.inductionOn with
  | tmul m x =>
    refine ⟨(DirectSum.decompose G.piece x).support, fun φ hφ => ?_⟩
    have hx : φ x = 0 := by
      rw [← DirectSum.sum_support_decompose G.piece x, map_sum]
      exact Finset.sum_eq_zero fun i hi => LinearMap.mem_ker.mp (hφ i hi (SetLike.coe_mem _))
    rw [LinearMap.tensorComponent_tmul, hx, zero_smul]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, fun φ hφ => by
      rw [map_add, hs φ fun i hi => hφ i (Finset.mem_union_left t hi),
        ht φ fun i hi => hφ i (Finset.mem_union_right s hi), add_zero]⟩

end TauCeti.InternalGrading
