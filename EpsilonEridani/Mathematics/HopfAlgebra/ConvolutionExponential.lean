/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Logarithm
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange

/-!
# The exponential and the logarithm of a unipotent group as convolution series

Let `H` be the coordinate Hopf algebra of a unipotent affine group over a field `k`, and `A` a
commutative `k`-algebra such that `A ⊗[k] H` is a `ℚ`-algebra, as it is when `k` has characteristic
zero. Tau Ceti's `unipotentCommHopfAlgProperty.expValuePointEquiv` is the bijection between the
`A`-valued tangent vectors at the identity and the `A`-valued points `H →ₐ[k] A`. It is constructed
from the flow of a vector field on the base change `A ⊗[k] H`.

This file computes it in the convolution algebra of linear maps `H → A`, without base change. With
`δ : H → A` the linear map underlying a tangent vector `d`, and `γ` that underlying a point `g`,

  `(exp d) x = ∑ i, δ ^ i x / i!`,  `(log g) x = ∑ i ≥ 1, (-1) ^ (i + 1) (γ - 1) ^ i x / i`,

where the powers are convolution powers and `1 = η ∘ ε`. The sums are truncated at any order
beyond which the convolution powers vanish at `x`.

## Main statements

* `Coalgebra.counit_tensorComponent_comul`: the action of a functional on the regular
  representation, followed by the counit, is the functional.
* `LinearMap.convPow_apply_one_tmul`: convolution powers commute with restriction along
  `c ↦ 1 ⊗ c`.
* `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_apply_eq_sum`: the exponential series.
* `TauCeti.unipotentCommHopfAlgProperty.algEquivSelf_expValuePointEquiv_symm_apply_eq_sum`: the
  logarithm series.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.32.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365. The
  exponential and the logarithm for the convolution product.
-/

public section

open scoped TensorProduct
open TauCeti WithConv Finset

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

namespace TauCeti.unipotentCommHopfAlgProperty

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [Algebra ℚ (A ⊗[k] H)] (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))

/-- **The exponential series.** If the convolution powers of degree at least `N` of the linear map
`δ` underlying an `A`-valued tangent vector `d` vanish at `x`, the exponential of `d` takes at `x`
the value `∑ i < N, δ ^ i x / i!`. -/
theorem expValuePointEquiv_apply_eq_sum (d : Derivation k H (Bialgebra.CounitAlgebra k H A))
    {x : H} {N : ℕ}
    (hN : ∀ i, N ≤ i → (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
      d.toLinearMap) ^ i).ofConv x = 0) :
    (hH.expValuePointEquiv A d).ofConv x = ∑ i ∈ range N, (i.factorial : k)⁻¹ •
      (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
        d.toLinearMap) ^ i).ofConv x := by
  set D := Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv (K := A) d)
  -- The vector field `D` on `A ⊗ H` is the action of the extension of `δ`, so `ε ∘ D ^ i` is the
  -- convolution power of that extension, which restricts to `δ ^ i`.
  have hD (i : ℕ) : Coalgebra.counit (R := A) (D^[i] (1 ⊗ₜ[k] x)) =
      (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
        d.toLinearMap) ^ i).ofConv x := by
    have hact : D.toLinearMap = Comodule.convolutionAction (R := A) (M := A ⊗[k] H)
        (toConv ((Bialgebra.CounitAlgebra.algEquivSelf A (A ⊗[k] H) A).toLinearMap ∘ₗ
          (tangentBaseChangeLieEquiv (K := A) d).toLinearMap)) :=
      LinearMap.ext fun y => by simp [D, Bialgebra.leftInvariantDerivation_apply]
    rw [← Derivation.coeFn_coe, ← pow_apply_eq_iterate, hact, ← map_pow,
      Comodule.convolutionAction_apply, Comodule.instSelf_coact,
      Coalgebra.counit_tensorComponent_comul]
    refine LinearMap.convPow_apply_one_tmul (fun y => ?_) i x
    rw [ofConv_toConv, ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe, Derivation.coeFn_coe, tangentBaseChangeLieEquiv_tmul]
    simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, one_mul]
  obtain ⟨M, hM⟩ := hH.exists_iterate_leftInvariantDerivation_baseChange_eq_zero A
    (tangentBaseChangeLieEquiv d) (1 ⊗ₜ[k] x)
  have hM' : D^[max M N] (1 ⊗ₜ[k] x) = 0 := by
    simpa [pow_apply_eq_iterate] using Module.End.pow_map_zero_of_le (f := D.toLinearMap)
      (le_max_left M N) (by simpa [pow_apply_eq_iterate] using hM)
  rw [hH.expValuePointEquiv_apply, Bialgebra.expPoint_apply,
    Derivation.taylorExp_apply_eq_sum _ _ hM', map_sum,
    sum_subset (range_mono (le_max_right M N)) fun i _ hi => by
      rw [hN i (by simpa using hi), smul_zero]]
  refine sum_congr rfl fun i _ => ?_
  rw [← hD i]
  exact map_inv_natCast_smul (Coalgebra.counit (R := A) (A := A ⊗[k] H)) ℚ k _ _

/-- **The logarithm series.** If the convolution powers of degree at least `N` of `γ - 1` vanish at
`x`, with `γ` the linear map underlying an `A`-valued point `g`, the logarithm of `g` takes at `x`
the value `∑ 1 ≤ i < N, (-1) ^ (i + 1) (γ - 1) ^ i x / i`; the term `i = 0` of the sum is `0`. -/
theorem algEquivSelf_expValuePointEquiv_symm_apply_eq_sum (g : WithConv (H →ₐ[k] A))
    {x : H} {N : ℕ}
    (hN : ∀ i, N ≤ i → ((toConv g.ofConv.toLinearMap - 1) ^ i).ofConv x = 0) :
    Bialgebra.CounitAlgebra.algEquivSelf k H A ((hH.expValuePointEquiv A).symm g x) =
      ∑ i ∈ range N, ((-1) ^ (i + 1) / i : k) •
        ((toConv g.ofConv.toLinearMap - 1) ^ i).ofConv x := by
  set γ := AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A) g
  set u := (HopfAlgebra.rightTranslationAlgHom γ).toLinearMap
  -- `u - 1` is the action of `γ - 1`, so `ε ∘ (u - 1) ^ i` is its convolution power.
  have hu (i : ℕ) : Coalgebra.counit (R := A) (((u - 1) ^ i) (1 ⊗ₜ[k] x)) =
      ((toConv g.ofConv.toLinearMap - 1) ^ i).ofConv x := by
    have hact : u - 1 = Comodule.convolutionAction (R := A) (M := A ⊗[k] H)
        (toConv γ.ofConv.toLinearMap - 1) := by
      ext y
      simp [u, HopfAlgebra.rightTranslationAlgHom_apply_eq_tensorComponent]
    rw [hact, ← map_pow, Comodule.convolutionAction_apply, Comodule.instSelf_coact,
      Coalgebra.counit_tensorComponent_comul]
    refine LinearMap.convPow_apply_one_tmul (fun y => ?_) i x
    simp [γ, Algebra.algebraMap_eq_smul_one]
  obtain ⟨M, hM⟩ := hH.exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero A γ
    (1 ⊗ₜ[k] x)
  have hM' : ((u - 1) ^ max M N) (1 ⊗ₜ[k] x) = 0 :=
    Module.End.pow_map_zero_of_le (le_max_left M N) hM
  rw [hH.expValuePointEquiv_symm_apply, tangentBaseChangeLieEquiv_symm_apply,
    AlgEquiv.apply_symm_apply, HopfAlgebra.algEquivSelf_logPoint_apply,
    AlgHom.locallyUnipotentLog_apply, Module.End.locallyUnipotentLog_apply_eq_sum _ _ hM', map_sum,
    sum_subset (range_mono (le_max_right M N)) fun i _ hi => by
      rw [hN i (by simpa using hi), smul_zero]]
  refine sum_congr rfl fun i _ => ?_
  rw [← hu i]
  have h := map_inv_natCast_smul (Coalgebra.counit (R := A) (A := A ⊗[k] H)) ℚ k i
    (((u - 1) ^ i) (1 ⊗ₜ[k] x))
  rcases Nat.even_or_odd (i + 1) with hi | hi <;> simp [hi.neg_one_pow, neg_div, h]

end TauCeti.unipotentCommHopfAlgProperty
