/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Flag.Induction
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Fixed vectors from nilpotency of the convolution action

Let `M` be a comodule over a bialgebra `H`. The functionals on `H` that vanish at `1` act on `M`
through the convolution action. When `H` is projective over the base ring, a vector is fixed, with
coaction `w ↦ w ⊗ 1`, exactly when all of them kill it. Over a field, if all products of some length
`n` of such functionals kill a nonzero vector, then `M` has a nonzero fixed vector: this is the
comodule form of the statement that a nilpotent algebra of operators has a common kernel.

## Main statements

* `TauCeti.Comodule.coact_eq_tmul_one_iff_forall_convolutionAction_eq_zero`: a vector is fixed if
  and only if every functional vanishing at `1` kills it.
* `TauCeti.Comodule.hasNonzeroFixedVector_of_forall_convolutionAction_prod_eq_zero`: the nilpotency
  criterion for a nonzero fixed vector.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.Comodule

/-- A vector `w` of a comodule over a bialgebra is fixed, that is, has coaction `w ⊗ 1`, if and only
if every functional vanishing at `1` kills it. -/
theorem coact_eq_tmul_one_iff_forall_convolutionAction_eq_zero {R H M : Type*} [CommRing R]
    [Ring H] [Bialgebra R H] [Module.Projective R H] [AddCommGroup M] [Module R M]
    [Comodule R H M] {w : M} :
    coact (R := R) (C := H) w = w ⊗ₜ[R] (1 : H) ↔
      ∀ f : WithConv (H →ₗ[R] R), f.ofConv 1 = 0 → convolutionAction (M := M) f w = 0 := by
  refine ⟨fun h f hf => by simp [h, hf], fun h =>
    TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ => ?_⟩
  -- The functional `φ - φ 1 • ε` vanishes at `1`, so `φ` acts on `w` as the scalar `φ 1`.
  have := h (toConv φ - φ 1 • 1) (by simp)
  rw [map_sub, map_smul, map_one convolutionAction, LinearMap.sub_apply, sub_eq_zero,
    convolutionAction_apply] at this
  simpa using this

/-- **A nilpotency criterion for fixed vectors.** If every convolution product of `n` functionals
vanishing at `1` kills a given nonzero vector of a comodule over a bialgebra, the comodule has a
nonzero fixed vector. -/
theorem hasNonzeroFixedVector_of_forall_convolutionAction_prod_eq_zero {k H M : Type*} [Field k]
    [Ring H] [Bialgebra k H] [AddCommGroup M] [Module k M] [Comodule k H M] (n : ℕ) {v : M}
    (hv : v ≠ 0)
    (h : ∀ l : List (WithConv (H →ₗ[k] k)), l.length = n → (∀ f ∈ l, f.ofConv 1 = 0) →
      convolutionAction (M := M) l.prod v = 0) :
    HasNonzeroFixedVector k H M := by
  induction n generalizing v with
  | zero => exact absurd (by simpa using h [] rfl (by simp)) hv
  | succ n ih =>
    by_cases hf : ∀ f : WithConv (H →ₗ[k] k), f.ofConv 1 = 0 →
        convolutionAction (M := M) f v = 0
    · exact hasNonzeroFixedVector_iff.mpr
        ⟨v, hv, coact_eq_tmul_one_iff_forall_convolutionAction_eq_zero.mpr hf⟩
    · push Not at hf
      obtain ⟨f, hf1, hfv⟩ := hf
      refine ih hfv fun l hl hl1 => ?_
      have := h (l ++ [f]) (by simp [hl]) (by simpa [or_imp, forall_and] using ⟨hl1, hf1⟩)
      rwa [List.prod_append, List.prod_singleton, map_mul, mul_apply_eq_comp] at this

end TauCeti.Comodule
