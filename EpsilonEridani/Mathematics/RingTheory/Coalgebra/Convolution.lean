/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange

/-!
# Convolution powers, base change and the regular comodule

Let `C` be a coalgebra over `R`. A functional `f` on `C` acts on `C` by `x ↦ ∑ f(x₍₂₎) x₍₁₎`, the
convolution action on the regular comodule, and the counit recovers `f` from this action. For a
commutative `R`-algebra `S`, a linear map `f : C → S` extends to a functional on the coalgebra
`S ⊗[R] C` over `S`, and restriction along `c ↦ 1 ⊗ c` turns the convolution powers of the extension
into those of `f`. Together these compute the convolution powers of an `S`-valued linear map from
the iterates of an operator on `S ⊗[R] C`.

## Main statements

* `Coalgebra.counit_tensorComponent_comul`: the action of a functional on the regular comodule,
  followed by the counit, is the functional.
* `LinearMap.convPow_apply_one_tmul`: convolution powers commute with restriction along
  `c ↦ 1 ⊗ c`.
* `TauCeti.Comodule.counit_convolutionAction_pow_one_tmul`: the counit of an iterate of the
  convolution action on `S ⊗[R] C` is a convolution power on `C`.
-/

public section

open scoped TensorProduct
open WithConv

/-- Contracting the second factor of the comultiplication against a functional `f` and applying the
counit gives `f`: `ε (∑ f(x₍₂₎) x₍₁₎) = f x`. -/
@[simp]
theorem Coalgebra.counit_tensorComponent_comul {R C : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] (f : C →ₗ[R] R) (x : C) :
    Coalgebra.counit (R := R) (LinearMap.tensorComponent f (Coalgebra.comul (R := R) x)) = f x := by
  conv_rhs =>
    rw [← ofConv_toConv f, ← one_mul (toConv f), LinearMap.convMul_eq_comp_tensorComponent]
  simp

/-- **Convolution powers commute with restriction along `c ↦ 1 ⊗ c`.** If `F` restricts to `f`
along `c ↦ 1 ⊗ c`, then `F ^ n` restricts to `f ^ n`. -/
theorem LinearMap.convPow_apply_one_tmul {R S C B : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid C] [Module R C] [Coalgebra R C] [Semiring B] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] {F : WithConv (S ⊗[R] C →ₗ[S] B)}
    {f : WithConv (C →ₗ[R] B)} (h : ∀ c, F.ofConv (1 ⊗ₜ c) = f.ofConv c) (n : ℕ) (c : C) :
    (F ^ n).ofConv (1 ⊗ₜ c) = (f ^ n).ofConv c := by
  induction n generalizing c with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact LinearMap.map_convMul_apply_one_tmul (RingHom.id B) (F ^ n) F (f ^ n) f ih h c

/-- **Convolution powers from iterates of the convolution action.** Let the functional `F` on
`S ⊗[R] C` restrict to `f : C → S` along `c ↦ 1 ⊗ c`. Applying the action of `F` on the regular
comodule `n` times to `1 ⊗ c`, and then the counit, gives the convolution power `f ^ n` at `c`. -/
theorem TauCeti.Comodule.counit_convolutionAction_pow_one_tmul {R S C : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    {F : WithConv (S ⊗[R] C →ₗ[S] S)} {f : WithConv (C →ₗ[R] S)}
    (h : ∀ c, F.ofConv (1 ⊗ₜ c) = f.ofConv c) (n : ℕ) (c : C) :
    Coalgebra.counit (R := S)
      ((convolutionAction (R := S) (M := S ⊗[R] C) F ^ n) (1 ⊗ₜ[R] c)) = (f ^ n).ofConv c := by
  rw [← map_pow, convolutionAction_apply, instSelf_coact, Coalgebra.counit_tensorComponent_comul,
    LinearMap.convPow_apply_one_tmul h]
