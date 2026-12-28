/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HopfAlgebra.ConnectedGraded
public import EpsilonEridani.Mathematics.HopfAlgebra.ConvolutionExponential

/-!
# Infinitesimal characters of a connected graded Hopf algebra

A character of a Hopf algebra `H` with values in a commutative algebra `A` is an algebra map
`H → A`; characters form a group under convolution. An *infinitesimal character* is a linear map
`δ : H → A` that vanishes at `1` and on products of two elements of the augmentation ideal. These
are the derivations of `H` into `A` with `H` acting through the counit
(`exists_derivation_eq_iff`), that is, Tau Ceti's
`Derivation R H (Bialgebra.CounitAlgebra R H A)`, on which the convolution commutator is a Lie
bracket (`Derivation.instLieAlgebraCounitAlgebra`).

Let `H` be commutative over a field `k`, with an `ℕ`-grading preserved by the comultiplication and
with degree-zero piece consisting of scalars. We show that `H` is the coordinate ring of a unipotent
group: every nonzero comodule contains a nonzero fixed vector. In characteristic zero Tau Ceti's
exponential `unipotentCommHopfAlgProperty.expValuePointEquiv` is therefore a bijection from
infinitesimal characters to characters. In degree `n` it is the exponential series for the
convolution product truncated after the `n`-th power, and its inverse is the logarithm series
truncated there.

In perturbative renormalisation `H` is the Hopf algebra of Feynman graphs graded by loop number.
Its characters are the Feynman rules, the counterterms and the renormalised values, and the change
of the renormalisation scale acts by the exponentials of multiples of one infinitesimal character,
the beta function (Connes–Kreimer).

## Main statements

* `EpsilonEridani.exists_derivation_eq_iff`: infinitesimal characters are the counit-valued
  derivations.
* `EpsilonEridani.hasNonzeroFixedVector_of_connectedGrading`: a nonzero comodule over a connected
  graded bialgebra has a nonzero fixed vector.
* `EpsilonEridani.unipotentCommHopfAlgProperty_of_connectedGrading`: a connected graded commutative
  Hopf algebra is unipotent.
* `EpsilonEridani.expValuePointEquiv_apply_of_mem_piece` and
  `EpsilonEridani.algEquivSelf_expValuePointEquiv_symm_apply_of_mem_piece`: the exponential
  bijection and its inverse, degree by degree.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365.
-/

public section

open scoped TensorProduct
open TauCeti WithConv Finset

namespace EpsilonEridani

section Leibniz

variable {R H A : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]

/-- **Infinitesimal characters are counit-valued derivations.** A linear map `δ : H → A` underlies a
derivation of `H` into `A`, with `H` acting through the counit, if and only if it vanishes at `1`
and on products of two elements of the augmentation ideal. -/
theorem exists_derivation_eq_iff {δ : H →ₗ[R] A} :
    (∃ d : Derivation R H (Bialgebra.CounitAlgebra R H A),
        (Bialgebra.CounitAlgebra.algEquivSelf R H A).toLinearMap ∘ₗ d.toLinearMap = δ) ↔
      δ 1 = 0 ∧ ∀ x y, Coalgebra.counit (R := R) x = 0 → Coalgebra.counit (R := R) y = 0 →
        δ (x * y) = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨by rw [LinearMap.comp_apply, Derivation.coeFn_coe, d.map_one_eq_zero, map_zero],
      fun x y hx hy => ?_⟩
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, d.leibniz, map_add,
      AlgEquiv.toLinearMap_apply, Bialgebra.CounitAlgebra.algEquivSelf_smul, hx, hy, map_zero,
      zero_mul, add_zero]
  · rintro ⟨h1, hmul⟩
    refine ⟨Derivation.ofConvLeibniz (toConv δ) (ofConv_injective ?_), ?_⟩
    · ext x y
      have h := hmul (x - algebraMap R H (Coalgebra.counit x))
        (y - algebraMap R H (Coalgebra.counit y)) (by simp) (by simp)
      simp only [sub_mul, mul_sub, map_sub, map_smul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, smul_zero, sub_zero] at h
      suffices δ (x * y) = algebraMap R A (Coalgebra.counit x) * δ y +
          δ x * algebraMap R A (Coalgebra.counit y) by simpa using this
      rw [Algebra.smul_def, Algebra.smul_def] at h
      linear_combination h
    · exact congrArg ofConv (Derivation.toConv_algEquivSelf_comp_ofConvLeibniz (toConv δ) _)

end Leibniz

/-- A linear map vanishing at `1` vanishes on a degree-zero piece consisting of scalars. -/
private theorem piece_zero_le_ker {R H A : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    [AddCommMonoid A] [Module R A] {G : InternalGrading R H ℕ} (h₀ : G.piece 0 ≤ 1)
    {f : H →ₗ[R] A} (hf : f 1 = 0) : G.piece 0 ≤ LinearMap.ker f := by
  intro x hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (h₀ hx)
  rw [LinearMap.mem_ker, Algebra.algebraMap_eq_smul_one, map_smul, hf, smul_zero]

section FixedVector

variable {k H M : Type*} [Field k] [Ring H] [Bialgebra k H] [AddCommGroup M] [Module k M]
  (G : InternalGrading k H ℕ)

/-- The contraction of a given tensor against a functional is zero if the functional vanishes in
sufficiently many low degrees. -/
private theorem exists_forall_tensorComponent_eq_zero (t : M ⊗[k] H) :
    ∃ N, ∀ φ : H →ₗ[k] k, (∀ i < N, G.piece i ≤ LinearMap.ker φ) →
      LinearMap.tensorComponent φ t = 0 := by
  have hadd {s t : M ⊗[k] H}
      (hs : ∃ N, ∀ φ : H →ₗ[k] k, (∀ i < N, G.piece i ≤ LinearMap.ker φ) →
        LinearMap.tensorComponent φ s = 0)
      (ht : ∃ N, ∀ φ : H →ₗ[k] k, (∀ i < N, G.piece i ≤ LinearMap.ker φ) →
        LinearMap.tensorComponent φ t = 0) :
      ∃ N, ∀ φ : H →ₗ[k] k, (∀ i < N, G.piece i ≤ LinearMap.ker φ) →
        LinearMap.tensorComponent φ (s + t) = 0 := by
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨max a b, fun φ hφ => by
      rw [map_add, ha φ fun i hi => hφ i (lt_max_of_lt_left hi),
        hb φ fun i hi => hφ i (lt_max_of_lt_right hi), add_zero]⟩
  induction t using TensorProduct.inductionOn with
  | tmul m h =>
    induction h using DirectSum.Decomposition.inductionOn G.piece with
    | zero => exact ⟨0, by simp⟩
    | @homogeneous i h =>
      exact ⟨i + 1, fun φ hφ => by
        simp [LinearMap.mem_ker.mp (hφ i (Nat.lt_succ_self i) h.property)]⟩
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact hadd hx hy
  | add x y hx hy => exact hadd hx hy

variable [Comodule k H M]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := k) (A := H)) G.piece
    (G.tensorProduct G).piece 0)
  (h₀ : G.piece 0 ≤ 1)

/-- If every product of `n` functionals vanishing at `1` kills a nonzero vector `v`, then some
nonzero vector is killed by every functional vanishing at `1`. -/
private theorem exists_ne_zero_forall_convolutionAction_eq_zero (n : ℕ) {v : M} (hv : v ≠ 0)
    (h : ∀ l : List (WithConv (H →ₗ[k] k)), l.length = n → (∀ f ∈ l, f.ofConv 1 = 0) →
      Comodule.convolutionAction (M := M) l.prod v = 0) :
    ∃ w : M, w ≠ 0 ∧ ∀ f : WithConv (H →ₗ[k] k), f.ofConv 1 = 0 →
      Comodule.convolutionAction (M := M) f w = 0 := by
  induction n generalizing v with
  | zero => exact absurd (by simpa using h [] rfl (by simp)) hv
  | succ n ih =>
    by_cases hf : ∀ f : WithConv (H →ₗ[k] k), f.ofConv 1 = 0 →
        Comodule.convolutionAction (M := M) f v = 0
    · exact ⟨v, hv, hf⟩
    · push Not at hf
      obtain ⟨f, hf1, hfv⟩ := hf
      refine ih hfv fun l hl hl1 => ?_
      have := h (l ++ [f]) (by simp [hl]) (by simpa [or_imp, forall_and] using ⟨hl1, hf1⟩)
      rwa [List.prod_append, List.prod_singleton, map_mul, mul_apply_eq_comp] at this

include hΔ h₀ in
/-- **Comodules over a connected graded bialgebra have fixed vectors.** If the comultiplication of
`H` preserves an `ℕ`-grading whose degree-zero piece consists of scalars, every nonzero
`H`-comodule contains a nonzero vector `w` with coaction `w ⊗ 1`. -/
theorem hasNonzeroFixedVector_of_connectedGrading [Nontrivial M] :
    Comodule.HasNonzeroFixedVector k H M := by
  -- A product of `n` functionals vanishing at `1` vanishes in degrees below `n`.
  have hprod (l : List (WithConv (H →ₗ[k] k))) (hl : ∀ f ∈ l, f.ofConv 1 = 0) :
      ∀ i < l.length, G.piece i ≤ LinearMap.ker l.prod.ofConv := by
    induction l with
    | nil => simp
    | cons f l ih =>
      intro i hi
      rw [List.prod_cons]
      refine piece_le_ker_convMul G hΔ (p := 1) (fun j hj => ?_)
        (ih fun g hg => hl g (List.mem_cons_of_mem f hg)) (by simpa [add_comm] using hi)
      rw [Nat.lt_one_iff.mp hj]
      exact piece_zero_le_ker h₀ (hl f List.mem_cons_self)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨N, hN⟩ :=
    exists_forall_tensorComponent_eq_zero G (Comodule.coact (R := k) (C := H) (M := M) v)
  obtain ⟨w, hw, hfix⟩ :=
    exists_ne_zero_forall_convolutionAction_eq_zero (k := k) (H := H) N hv fun l hl hl1 => by
      rw [Comodule.convolutionAction_apply]
      exact hN _ (hl ▸ hprod l hl1)
  refine Comodule.hasNonzeroFixedVector_iff.mpr
    ⟨w, hw, TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ => ?_⟩
  -- The functional `φ - φ 1 • ε` vanishes at `1`, so `φ` acts on `w` as the scalar `φ 1`.
  have := hfix (toConv φ - φ 1 • 1) (by simp)
  rw [map_sub, map_smul, map_one Comodule.convolutionAction, LinearMap.sub_apply, sub_eq_zero,
    Comodule.convolutionAction_apply] at this
  simpa using this

end FixedVector

section Exponential

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] (G : InternalGrading k H ℕ)
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := k) (A := H)) G.piece
    (G.tensorProduct G).piece 0)
  (h₀ : G.piece 0 ≤ 1)

include hΔ h₀ in
/-- **Connected graded commutative Hopf algebras are unipotent**: they are the coordinate rings of
unipotent affine groups. -/
theorem unipotentCommHopfAlgProperty_of_connectedGrading :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  (unipotentCommHopfAlgProperty_iff _ _).mpr fun _ _ _ _ _ _ =>
    hasNonzeroFixedVector_of_connectedGrading G hΔ h₀

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra ℚ (A ⊗[k] H)]

/-- **The exponential of an infinitesimal character, degree by degree.** On the piece of degree `n`
of a connected graded commutative Hopf algebra, the character `exp d` is `∑ i ≤ n, δ ^ i / i!`,
with `δ : H → A` the linear map underlying `d` and the powers taken for the convolution product. -/
theorem expValuePointEquiv_apply_of_mem_piece
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) {n : ℕ} {x : H} (hx : x ∈ G.piece n) :
    ((unipotentCommHopfAlgProperty_of_connectedGrading G hΔ h₀).expValuePointEquiv A d).ofConv x =
      ∑ i ∈ range (n + 1), (i.factorial : k)⁻¹ •
        (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
          d.toLinearMap) ^ i).ofConv x :=
  unipotentCommHopfAlgProperty.expValuePointEquiv_apply_eq_sum _ d fun _ hi =>
    piece_le_ker_convPow G hΔ (piece_zero_le_ker h₀ (exists_derivation_eq_iff.mp ⟨d, rfl⟩).1) hi hx

/-- **The logarithm of a character, degree by degree.** On the piece of degree `n` of a connected
graded commutative Hopf algebra, the infinitesimal character whose exponential is the character `g`
is `∑ 1 ≤ i ≤ n, (-1) ^ (i + 1) (γ - 1) ^ i / i`, with `γ : H → A` the linear map underlying `g`,
`1 = η ∘ ε`, and the powers taken for the convolution product; the term `i = 0` of the sum
is `0`. -/
theorem algEquivSelf_expValuePointEquiv_symm_apply_of_mem_piece (g : WithConv (H →ₐ[k] A)) {n : ℕ}
    {x : H} (hx : x ∈ G.piece n) :
    Bialgebra.CounitAlgebra.algEquivSelf k H A
        (((unipotentCommHopfAlgProperty_of_connectedGrading G hΔ h₀).expValuePointEquiv A).symm
          g x) =
      ∑ i ∈ range (n + 1), ((-1) ^ (i + 1) / i : k) •
        ((toConv g.ofConv.toLinearMap - 1) ^ i).ofConv x :=
  unipotentCommHopfAlgProperty.algEquivSelf_expValuePointEquiv_symm_apply_eq_sum _ g fun _ hi =>
    piece_le_ker_convPow G hΔ (piece_zero_le_ker h₀ (by simp)) hi hx

end Exponential

end EpsilonEridani
