/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The basis generating polynomial of a matroid

The *basis generating polynomial* of a matroid `M` on `α` is the polynomial
`P_M = ∑_B ∏_{e ∈ B} X e`
in one variable `X e` for each element `e`, the sum running over the bases `B` of `M`. It records
the bases of `M` as squarefree monomials when the ground set `M.E` is finite. Since the bases of
the dual matroid `M✶` are the complements `M.E \ B` of the bases of `M`, for a finite ground set
the polynomial of the dual is obtained from that of `M` by inverting every variable and
multiplying by the product of all variables of the ground set: at a point `x` with no zero
coordinate at the nonloops of `M`, `P_{M✶}(x) = (∏_{e ∈ M.E} x e) * P_M(x⁻¹)`.
A relabelling of the ground set along a map injective on it relabels the variables.

For the cycle matroid of a multigraph with finitely many edges, the polynomial of the dual matroid
is the sum over spanning forests of the products of the edge variables outside the forest, the
first Symanzik polynomial `U` of the graph, and the duality above is the relation between the
Symanzik polynomials of a planar graph and of its planar dual. The polynomial of the cycle
matroid itself, the sum over spanning forests of the products of the edge variables in the
forest, is the Kirchhoff polynomial of Bogner–Weinzierl, and the duality is their relation
`U = (∏ x) * K(x⁻¹)`.

Sums over bases and products over elements are taken as `finsum` and `finprod`, so the
definition typechecks for every matroid, but it is the basis generating polynomial only for a
finite ground set: when there are infinitely many bases the `finsum` is `0`, and a base with
infinitely many elements contributes the `finprod` value `1`. The reindexing of sums over the
bases of the dual (`Matroid.finsum_mem_setOfPred_dual_isBase`) and
`Matroid.basisGeneratingPolynomial_dual` hold for every matroid, as formal identities between
these `finsum`s; the `Finset`-sum form, the coefficients, the evaluation, duality and relabelling
results assume `M.Finite`.

## Main definitions

* `Matroid.basisGeneratingPolynomial R M`: the basis generating polynomial of `M`, with
  coefficients in `R`.

## Main results

* `Matroid.coeff_basisGeneratingPolynomial`: the coefficient of a monomial is `1` when its
  exponent is the indicator function of a base and `0` otherwise.
* `Matroid.basisGeneratingPolynomial_dual`: the polynomial of `M✶` as the sum over the bases `B` of
  `M` of the products of the variables outside `B`.
* `Matroid.ringHom_apply_basisGeneratingPolynomial`: the image under a ring homomorphism is the
  sum over the bases of the products of the images of the variables.
* `Matroid.eval_basisGeneratingPolynomial`: the value at a point is the sum over the bases of the
  products of the coordinates.
* `Matroid.eval_basisGeneratingPolynomial_dual`: the duality `P_{M✶}(x) = (∏ x) * P_M(x⁻¹)` at a
  point of a semifield with no zero coordinate at the nonloops.
* `Matroid.basisGeneratingPolynomial_map`: relabelling the ground set renames the variables.

## References

* P. Brändén and J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020) 821.
* J. Oxley, *Matroid Theory*, second edition, Oxford University Press (2011), Chapter 2.
* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §§6–7.
-/

public section

open Set MvPolynomial

namespace EpsilonEridani

open scoped Classical in
/-- The product of variables in a finite set has coefficient `1` at the indicator exponent
and coefficient `0` at every other exponent. -/
theorem coeff_finprod_X {α R : Type*} [CommSemiring R] (s : Set α) (hs : s.Finite)
    (n : α →₀ ℕ) :
    (∏ᶠ e ∈ s, (X e : MvPolynomial α R)).coeff n = if ⇑n = s.indicator 1 then 1 else 0 := by
  have hind : ⇑(Finsupp.indicator hs.toFinset fun _ _ => 1) = s.indicator 1 := by
    ext x
    simp [Finsupp.indicator_apply, Set.indicator_apply]
  rw [finprod_mem_eq_finite_toFinset_prod _ hs]
  simpa only [pow_one, ← DFunLike.coe_fn_eq, hind] using
    coeff_prod_X_pow (R := R) n (fun _ => 1) hs.toFinset

end EpsilonEridani

namespace Matroid

variable {α β R : Type*} [CommSemiring R] {M : Matroid α}

variable (R) in
/-- The *basis generating polynomial* `∑_B ∏_{e ∈ B} X e` of a matroid, the sum over its bases
`B`. The sums are `finsum`s, meaningful for a finite ground set; for an infinite ground set the
definition is a formal expression that need not record the bases. -/
noncomputable def basisGeneratingPolynomial (M : Matroid α) : MvPolynomial α R :=
  ∑ᶠ B ∈ {B | M.IsBase B}, ∏ᶠ e ∈ B, X e

variable (R) in
/-- The basis generating polynomial as the sum over the bases defining it. -/
theorem basisGeneratingPolynomial_def (M : Matroid α) :
    M.basisGeneratingPolynomial R = ∑ᶠ B ∈ {B | M.IsBase B}, ∏ᶠ e ∈ B, X e := (rfl)

/-- A matroid with finite ground set has finitely many bases. -/
theorem finite_setOfPred_isBase [M.Finite] : {B | M.IsBase B}.Finite :=
  M.ground_finite.finite_subsets.subset fun _ hB => hB.subset_ground

/-- For a finite ground set, the basis generating polynomial is the `Finset` sum over the bases of
the products of their variables. -/
theorem basisGeneratingPolynomial_eq_sum [M.Finite] :
    M.basisGeneratingPolynomial R =
      ∑ B ∈ (finite_setOfPred_isBase (M := M)).toFinset, ∏ᶠ e ∈ B, X e := by
  rw [basisGeneratingPolynomial_def, finsum_mem_eq_finite_toFinset_sum _ finite_setOfPred_isBase]

open scoped Classical in
/-- **Coefficients of the basis generating polynomial.** For a finite ground set, the coefficient
of the monomial with exponent `n` is `1` when `n` is the indicator function of a base and `0`
otherwise: the bases are recorded as distinct squarefree monomials. -/
theorem coeff_basisGeneratingPolynomial [M.Finite] (n : α →₀ ℕ) :
    (M.basisGeneratingPolynomial R).coeff n =
      if ∃ B, M.IsBase B ∧ ⇑n = B.indicator 1 then 1 else 0 := by
  rw [basisGeneratingPolynomial_eq_sum, coeff_sum, Finset.sum_congr rfl fun B hB =>
    EpsilonEridani.coeff_finprod_X B (finite_setOfPred_isBase.mem_toFinset.mp hB).finite n,
    Finset.sum_ite_zero]
  · simp
  · exact fun B _ B' _ hB hB' => Set.indicator_one_inj ℕ (hB.symm.trans hB')

/-- For a finite ground set over a nontrivial semiring, the monomials of the basis generating
polynomial are exactly the indicator functions of the bases. -/
theorem mem_support_basisGeneratingPolynomial_iff [Nontrivial R] [M.Finite] {n : α →₀ ℕ} :
    n ∈ (M.basisGeneratingPolynomial R).support ↔ ∃ B, M.IsBase B ∧ ⇑n = B.indicator 1 := by
  classical
  rw [mem_support_iff, coeff_basisGeneratingPolynomial]
  split_ifs with h <;> simp [h]

/-- A sum over the bases of the dual matroid is the sum over the bases `B` of `M` of the summand
at their complements `M.E \ B`. -/
theorem finsum_mem_setOfPred_dual_isBase {S : Type*} [AddCommMonoid S] (g : Set α → S) :
    ∑ᶠ B ∈ {B | M✶.IsBase B}, g B = ∑ᶠ B ∈ {B | M.IsBase B}, g (M.E \ B) := by
  have hinj : InjOn (M.E \ ·) {B | M.IsBase B} := fun B hB B' hB' h => by
    simpa only [sdiff_sdiff_cancel_left hB.subset_ground,
      sdiff_sdiff_cancel_left hB'.subset_ground] using congrArg (M.E \ ·) h
  rw [setOfPred_dual_isBase_eq, finsum_mem_image hinj]

variable (R) in
/-- **The basis generating polynomial of the dual.** The basis generating polynomial of `M✶` is
`∑_B ∏_{e ∈ M.E \ B} X e`, the sum over the bases `B` of `M` of the products of the variables
outside `B`. For an infinite ground set this is a formal identity between the `finsum`s. -/
theorem basisGeneratingPolynomial_dual (M : Matroid α) :
    M✶.basisGeneratingPolynomial R = ∑ᶠ B ∈ {B | M.IsBase B}, ∏ᶠ e ∈ M.E \ B, X e := by
  rw [basisGeneratingPolynomial_def, finsum_mem_setOfPred_dual_isBase]

/-- The image of the basis generating polynomial under a ring homomorphism `φ` is
`∑_B ∏_{e ∈ B} φ (X e)`, the sum over the bases. -/
theorem ringHom_apply_basisGeneratingPolynomial {S F : Type*} [CommSemiring S] [M.Finite]
    [FunLike F (MvPolynomial α R) S] [RingHomClass F (MvPolynomial α R) S] (φ : F) :
    φ (M.basisGeneratingPolynomial R) = ∑ᶠ B ∈ {B | M.IsBase B}, ∏ᶠ e ∈ B, φ (X e) := by
  rw [basisGeneratingPolynomial_def, ← RingHom.coe_coe φ]
  exact ((φ : MvPolynomial α R →+* S).toAddMonoidHom.map_finsum_mem _ finite_setOfPred_isBase).trans
    (finsum_mem_congr rfl fun B hB => (φ : MvPolynomial α R →+* S).toMonoidHom.map_finprod_mem _
      hB.finite)

/-- **Values of the basis generating polynomial.** At a point `x`, the basis generating
polynomial takes the value `∑_B ∏_{e ∈ B} x e`, the sum over the bases. -/
theorem eval_basisGeneratingPolynomial [M.Finite] (x : α → R) :
    eval x (M.basisGeneratingPolynomial R) = ∑ᶠ B ∈ {B | M.IsBase B}, ∏ᶠ e ∈ B, x e := by
  simp [ringHom_apply_basisGeneratingPolynomial]

/-- **Duality.** At a point `x` of a semifield whose coordinates at the nonloops of `M` are
non-zero, the basis generating polynomial of the dual matroid is
`P_{M✶}(x) = (∏_{e ∈ M.E} x e) * P_M(x⁻¹)`. The coordinates at the loops of `M` may vanish: a loop
of `M` lies in every base of `M✶`, so both sides then vanish. -/
theorem eval_basisGeneratingPolynomial_dual {K : Type*} [Semifield K] [M.Finite] {x : α → K}
    (hx : ∀ e, M.IsNonloop e → x e ≠ 0) :
    eval x (M✶.basisGeneratingPolynomial K) =
      (∏ᶠ e ∈ M.E, x e) * eval x⁻¹ (M.basisGeneratingPolynomial K) := by
  rw [eval_basisGeneratingPolynomial, finsum_mem_setOfPred_dual_isBase,
    eval_basisGeneratingPolynomial, mul_finsum_mem' _ _ finite_setOfPred_isBase]
  refine finsum_mem_congr rfl fun B hB => ?_
  -- On a base `B`, the product over `M.E` splits into the products over `B` and `M.E \ B`.
  have hE := M.ground_finite
  have hone : ∏ᶠ e ∈ B, x e * x⁻¹ e = 1 := finprod_mem_eq_one_of_forall_eq_one fun e he => by
    rw [Pi.inv_apply, mul_inv_cancel₀ (hx e (hB.indep.isNonloop_of_mem he))]
  rw [← finprod_mem_mul_sdiff hB.subset_ground hE, mul_right_comm,
    ← finprod_mem_mul_distrib hB.finite, hone, one_mul]

/-- **Relabelling.** Mapping a matroid along a function `f` injective on its ground set renames
the variables of its basis generating polynomial along `f`. -/
@[simp]
theorem basisGeneratingPolynomial_map [M.Finite] (f : α → β) (hf : InjOn f M.E) :
    (M.map f hf).basisGeneratingPolynomial R = rename f (M.basisGeneratingPolynomial R) := by
  rw [basisGeneratingPolynomial_def, ringHom_apply_basisGeneratingPolynomial]
  have himage : {B | (M.map f hf).IsBase B} = (f '' ·) '' {B | M.IsBase B} := by
    ext B
    simp [eq_comm]
  have hinj : InjOn (f '' ·) {B | M.IsBase B} := hf.image.mono fun _ hB => hB.subset_ground
  rw [himage, finsum_mem_image hinj]
  refine finsum_mem_congr rfl fun B hB => ?_
  rw [finprod_mem_image (hf.mono hB.subset_ground)]
  simp

end Matroid
