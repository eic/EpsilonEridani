/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HopfAlgebra.ConnectedGraded
public import EpsilonEridani.Mathematics.HopfAlgebra.RotaBaxter.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The algebraic Birkhoff decomposition

Let `H` be a bialgebra over a commutative ring `R` with an `ℕ`-grading preserved by the
comultiplication and with degree-zero piece in the image of `R`, a connected graded bialgebra
(hence a Hopf algebra, `EpsilonEridani.HopfAlgebra.ofConnectedGrading`). Let `A` be a commutative
`R`-algebra and `T` a Rota–Baxter operator of weight `-1` on `A`. Every character
`φ : H →ₐ[R] A` has a *negative part* `φ₋`, the character determined by Bogoliubov's recursion

`φ₋ = η ∘ ε - T ∘ (φ₋ * (φ - η ∘ ε))`

in the convolution algebra, which on the augmentation ideal reads
`φ₋ x = -T (φ x + ∑ φ₋ x' * φ x'')`, the sum over the reduced coproduct, and a *positive part*
`φ₊ = φ₋ * φ = η ∘ ε + (id - T) ∘ (φ₋ * (φ - η ∘ ε))`, also a character. When `T` is idempotent
and `T 1 = 0`, as for the pole part `LaurentSeries.polePart` of Laurent series
(`LaurentSeries.isRotaBaxter_polePart`), `φ₋` sends the augmentation ideal into `T(A)`, `φ₊` takes
values in `ker T = (id - T)(A)`, and these two properties determine the pair: this is the algebraic
Birkhoff decomposition of Connes and Kreimer. In perturbative renormalisation, with `H` the Hopf
algebra of Feynman graphs, `φ` the dimensionally regularised Feynman rules and `T` the pole part,
`φ₋` is the counterterm map and `φ₊` the renormalised Feynman rules.

The file also contains the two general facts the construction rests on: a self-map of the linear
maps out of an `ℕ`-graded module that is contracting for the degree filtration has a unique fixed
point, and the comultiplication of a tensor product of graded coalgebras preserves the total
grading, for gradings by any additive commutative monoid.

## Main definitions

* `EpsilonEridani.birkhoffNeg`: the negative part `φ₋` of a character.
* `EpsilonEridani.birkhoffPos`: the positive part `φ₊ = φ₋ * φ` of a character.

## Main statements

* `EpsilonEridani.existsUnique_eq_of_eqOn_piece`: fixed points of maps contracting for the degree
  filtration.
* `EpsilonEridani.isHomogeneous_comul_tensorProduct`: the comultiplication of a tensor product of
  graded coalgebras is homogeneous of degree zero.
* `EpsilonEridani.existsUnique_sub_comp_convMul_eq`: Bogoliubov-type recursions
  `Y = c - S ∘ (Y * b)` with `b` vanishing in degree zero have a unique solution.
* `EpsilonEridani.sub_comp_convMul_birkhoffNeg`,
  `EpsilonEridani.eq_birkhoffNeg_of_sub_comp_convMul_eq`: the negative part is the solution of
  Bogoliubov's recursion.
* `EpsilonEridani.birkhoffNeg_apply`, `EpsilonEridani.birkhoffPos_apply`: the two parts pointwise.
* `EpsilonEridani.birkhoffNeg_apply_mem_range`, `EpsilonEridani.birkhoffPos_apply_mem_ker`: the
  range conditions.
* `EpsilonEridani.eq_birkhoffNeg`, `EpsilonEridani.eq_birkhoffPos`: the range conditions determine
  the decomposition.
* `EpsilonEridani.existsUnique_birkhoff`: the algebraic Birkhoff decomposition exists and is
  unique.

## Implementation notes

The recursion determines `φ₋` degree by degree because `φ - η ∘ ε` vanishes in degree zero. That
`φ₋` is multiplicative is where the Rota–Baxter identity is used: `φ₋ ∘ μ` and the exterior
product `φ₋ ⊠ φ₋` both solve the analogous recursion on `H ⊗ H` for `φ ⊠ φ = φ ∘ μ`, the second
by the Rota–Baxter identity, and that recursion has a unique solution. Neither commutativity of
`H` nor compatibility of the grading with the multiplication of `H` is needed, and idempotency of
`T` and `T 1 = 0` enter only through the range conditions and uniqueness.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem I", *Commun. Math. Phys.* **210** (2000) 249, Theorem 4.
* K. Ebrahimi-Fard, L. Guo and D. Kreimer, "Spitzer's identity and the algebraic Birkhoff
  decomposition in pQFT", *J. Phys. A* **37** (2004) 11037. The decomposition for a Rota–Baxter
  operator of weight `-1`.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365, §II.5.
-/

public section

open scoped TensorProduct
open TauCeti WithConv

namespace EpsilonEridani

section FixedPoint

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [AddCommMonoid M]
  [Module R M] (G : InternalGrading R C ℕ)

/-- A self-map `Λ` of the linear maps out of an `ℕ`-graded module that is contracting for the degree
filtration, in the sense that the values of `Λ f` in degree `n` depend only on the values of `f` in
degrees `< n`, has exactly one fixed point. -/
theorem existsUnique_eq_of_eqOn_piece (Λ : (C →ₗ[R] M) → C →ₗ[R] M)
    (hΛ : ∀ n (f g : C →ₗ[R] M), (∀ i < n, Set.EqOn f g (G.piece i)) →
      Set.EqOn (Λ f) (Λ g) (G.piece n)) :
    ∃! f, Λ f = f := by
  classical
  -- The iterates `Y k = Λ^[k] 0` stabilise degree by degree.
  let Y : ℕ → C →ₗ[R] M := fun k => Λ^[k] 0
  have hY : ∀ k, ∀ i < k, Set.EqOn (Y k) (Y (k + 1)) (G.piece i) := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      simpa only [Y, Function.iterate_succ_apply'] using
        hΛ i (Y k) (Y (k + 1)) fun j hj => ih j (by omega)
  have hYstab : ∀ i k, i < k → Set.EqOn (Y k) (Y (i + 1)) (G.piece i) := by
    intro i k hk
    induction k, hk using Nat.le_induction with
    | base => exact Set.eqOn_refl _ _
    | succ k hk ih => exact (hY k i (by omega)).symm.trans ih
  let f : C →ₗ[R] M :=
    DirectSum.homogeneousExtend G.piece fun n => Y (n + 1) ∘ₗ (G.piece n).subtype
  have hf : ∀ n, Set.EqOn f (Y (n + 1)) (G.piece n) := fun n x hx => by
    simp [f, DirectSum.homogeneousExtend_of_mem G.piece _ hx]
  have hfix : Λ f = f := G.linearMap_ext fun n x hx => by
    have hlt : ∀ i < n, Set.EqOn f (Y (n + 1)) (G.piece i) := fun i hi =>
      (hf i).trans (hYstab i (n + 1) (by omega)).symm
    rw [hΛ n f (Y (n + 1)) hlt hx, hf n hx]
    simpa only [Y, Function.iterate_succ_apply'] using hYstab n (n + 2) (by omega) hx
  refine ⟨f, hfix, fun g hg => G.linearMap_ext fun n x hx => ?_⟩
  -- Two fixed points agree degree by degree, by strong induction on the degree.
  have h : ∀ n, Set.EqOn g f (G.piece n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih => rw [← hg, ← hfix]; exact hΛ n g f ih
  exact h n hx

end FixedPoint

section TensorProduct

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [AddCommMonoid D]
  [Module R D] {ι : Type*} [DecidableEq ι] [AddCommMonoid ι]

/-- The interchange `(M ⊗ N) ⊗ (P ⊗ Q) ≃ (M ⊗ P) ⊗ (N ⊗ Q)` preserves the total degree, for
gradings by any additive commutative monoid; `InternalGrading.isHomogeneous_tensorTensorTensorComm`
is the case of `ℤ`-gradings. -/
theorem isHomogeneous_tensorTensorTensorComm {M N P Q : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (GM : InternalGrading R M ι) (GN : InternalGrading R N ι) (GP : InternalGrading R P ι)
    (GQ : InternalGrading R Q ι) :
    TauCeti.LinearMap.IsHomogeneous (TensorProduct.tensorTensorTensorComm R M N P Q).toLinearMap
      ((GM.tensorProduct GN).tensorProduct (GP.tensorProduct GQ)).piece
      ((GM.tensorProduct GP).tensorProduct (GN.tensorProduct GQ)).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro n z hz
  set e := (TensorProduct.tensorTensorTensorComm R M N P Q).toLinearMap
  set target := ((GM.tensorProduct GP).tensorProduct (GN.tensorProduct GQ)).piece (n + 0)
  -- Reduce to pure tensors `(x₁ ⊗ x₂) ⊗ (y₁ ⊗ y₂)` of homogeneous elements, one factor at a time.
  refine (GM.tensorProduct GN).tensorProduct_piece_le_of_add_eq (GP.tensorProduct GQ)
    (C := target.comap e) (fun p q hpq u hu v hv => ?_) hz
  refine GM.tensorProduct_piece_le_of_add_eq GN
    (C := target.comap (e ∘ₗ (TensorProduct.mk R (M ⊗[R] N) (P ⊗[R] Q)).flip v))
    (fun p₁ p₂ hp x₁ hx₁ x₂ hx₂ => ?_) hu
  refine GP.tensorProduct_piece_le_of_add_eq GQ
    (C := target.comap (e ∘ₗ TensorProduct.mk R (M ⊗[R] N) (P ⊗[R] Q) (x₁ ⊗ₜ x₂)))
    (fun q₁ q₂ hq y₁ hy₁ y₂ hy₂ => ?_) hv
  simp only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply, e,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, target]
  rw [add_zero, ← hpq, ← hp, ← hq, add_add_add_comm]
  exact InternalGrading.tmul_mem_tensorProduct _ _
    (InternalGrading.tmul_mem_tensorProduct GM GP hx₁ hy₁)
    (InternalGrading.tmul_mem_tensorProduct GN GQ hx₂ hy₂)

/-- The comultiplication of a tensor product of graded coalgebras whose comultiplications preserve
the gradings preserves the total grading, for gradings by any additive commutative monoid;
`Coalgebra.isHomogeneous_comul_tensorProduct` is the case of `ℤ`-gradings. -/
theorem isHomogeneous_comul_tensorProduct [Coalgebra R C] [Coalgebra R D]
    (GC : InternalGrading R C ι) (GD : InternalGrading R D ι)
    (hC : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) GC.piece
      (GC.tensorProduct GC).piece 0)
    (hD : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := D)) GD.piece
      (GD.tensorProduct GD).piece 0) :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C ⊗[R] D))
      (GC.tensorProduct GD).piece
      ((GC.tensorProduct GD).tensorProduct (GC.tensorProduct GD)).piece 0 := by
  have hdef : Coalgebra.comul (R := R) (A := C ⊗[R] D) =
      (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R) (A := C))
          (Coalgebra.comul (R := R) (A := D)) :=
    TensorProduct.ext' fun x y => by
      simp [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
  rw [hdef]
  simpa using (isHomogeneous_tensorTensorTensorComm GC GC GD GD).comp (hC.tensorProduct hD)

end TensorProduct

section Recursion

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Ring A] [Algebra R A] (G : InternalGrading R C ℕ)
  (hΔ : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) G.piece
    (G.tensorProduct G).piece 0)
include hΔ

/-- **The Bogoliubov recursion has a unique solution.** On a coalgebra with an `ℕ`-grading
preserved by the comultiplication, for linear maps `c` and `b` with `b` vanishing in degree zero
and any linear map `S` of the coefficients, the equation `Y = c - S ∘ (Y * b)` has exactly one
solution `Y` in the convolution algebra. -/
theorem existsUnique_sub_comp_convMul_eq (S : A →ₗ[R] A) (c b : WithConv (C →ₗ[R] A))
    (hb : G.piece 0 ≤ LinearMap.ker b.ofConv) :
    ∃! Y : WithConv (C →ₗ[R] A), c - toConv (S ∘ₗ (Y * b).ofConv) = Y := by
  obtain ⟨f, hf, hu⟩ := existsUnique_eq_of_eqOn_piece G
    (fun f => (c - toConv (S ∘ₗ (toConv f * b).ofConv)).ofConv) fun n f g hfg x hx => by
      have hvan : ∀ i < n, G.piece i ≤ LinearMap.ker (toConv f - toConv g).ofConv :=
        fun i hi y hy => by simpa [sub_eq_zero] using hfg i hi hy
      have h := piece_le_ker_convMul G hΔ hvan (q := 1) (fun j hj => by
        rwa [Nat.lt_one_iff.mp hj]) (Nat.lt_succ_self n) hx
      simp only [LinearMap.mem_ker, sub_mul, ofConv_sub, LinearMap.sub_apply,
        sub_eq_zero] at h
      simp [h]
  exact ⟨toConv f, ofConv_injective hf, fun Y hY => ofConv_injective (hu Y.ofConv
    (by simpa using congrArg ofConv hY))⟩

end Recursion

section Birkhoff

variable {R H A : Type*} [CommRing R] [Ring H] [Bialgebra R H] [CommRing A] [Algebra R A]
  (G : InternalGrading R H ℕ)
  (hΔ : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) G.piece
    (G.tensorProduct G).piece 0)
  (h₀ : G.piece 0 ≤ 1) {T : A →ₗ[R] A}

include h₀ in
/-- On a bialgebra whose degree-zero piece lies in the image of the scalars, `φ - η ∘ ε` vanishes
in degree zero for every algebra map `φ`. -/
private theorem piece_zero_le_ker_sub_one (φ : H →ₐ[R] A) :
    G.piece 0 ≤ LinearMap.ker (toConv φ.toLinearMap - 1).ofConv := fun x hx => by
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (h₀ hx)
  simp

/-- A solution of Bogoliubov's recursion sends `1` to `1`. -/
private theorem map_one_of_sub_comp_convMul_eq (φ : H →ₐ[R] A) {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) : Y.ofConv 1 = 1 := by
  rw [← hY]
  simp [LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

include h₀ in
/-- In the convolution algebra of `H ⊗ H`, `φ ⊠ φ - 1` vanishes in total degree zero. -/
private theorem piece_zero_le_ker_mulTensor_sub_one (φ : H →ₐ[R] A) :
    (G.tensorProduct G).piece 0 ≤ LinearMap.ker
      (WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) - 1).ofConv :=
  G.tensorProduct_piece_le_of_add_eq G fun p q hpq x hx y hy => by
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hpq
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (h₀ hx)
    obtain ⟨s, rfl⟩ := Submodule.mem_one.mp (h₀ hy)
    simp [mul_comm]

/-- If `Y` solves Bogoliubov's recursion for `φ`, then `Y ∘ μ` solves the recursion on `H ⊗ H` for
`φ ⊠ φ = φ ∘ μ`: precomposition with the multiplication `μ`, a coalgebra map, is a map of
convolution algebras and commutes with postcomposition with `T`. -/
private theorem convPrecomp_mulCoalgHom_eq (φ : H →ₐ[R] A) {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) :
    1 - toConv (T ∘ₗ ((Bialgebra.mulCoalgHom R H).convPrecomp Y *
      (WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) - 1)).ofConv) =
      (Bialgebra.mulCoalgHom R H).convPrecomp Y := by
  have hΦ : (Bialgebra.mulCoalgHom R H).convPrecomp (toConv φ.toLinearMap) =
      WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) := by
    rw [← AlgHom.toConv_toLinearMap_comp_mul']
    ext1
    rw [CoalgHom.convPrecomp_apply_ofConv, Bialgebra.toLinearMap_mulCoalgHom]
  have hpre : ∀ W : WithConv (H →ₗ[R] A), (Bialgebra.mulCoalgHom R H).convPrecomp
      (toConv (T ∘ₗ W.ofConv)) =
      toConv (T ∘ₗ ((Bialgebra.mulCoalgHom R H).convPrecomp W).ofConv) := fun W => by
    ext1
    rw [CoalgHom.convPrecomp_apply_ofConv, CoalgHom.convPrecomp_apply_ofConv, ofConv_toConv,
      ofConv_toConv, LinearMap.comp_assoc]
  conv_rhs => rw [← hY, map_sub, map_one, hpre, map_mul, map_sub, map_one, hΦ]

/-- If `Y` solves Bogoliubov's recursion for `φ` and `T` is a Rota–Baxter operator of weight `-1`,
then `Y ⊠ Y` solves the recursion on `H ⊗ H` for `φ ⊠ φ`. On `x ⊗ y`, writing `Y = η ∘ ε - T ∘ u`
with `u = Y * (φ - 1)`, this is the Rota–Baxter identity for `u x` and `u y`. -/
private theorem mulTensor_eq (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) :
    1 - toConv (T ∘ₗ (WithConv.mulTensor Y Y *
      (WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) - 1)).ofConv) =
      WithConv.mulTensor Y Y := by
  set u := Y * (toConv φ.toLinearMap - 1)
  have hYΦ : Y * toConv φ.toLinearMap = u + Y := by simp [u, mul_sub]
  have hYx : ∀ z, Y.ofConv z = algebraMap R A (Coalgebra.counit z) - T (u.ofConv z) :=
    fun z => by rw [← hY]; simp [u]
  have hTalg : ∀ (r : R) (a : A), T (algebraMap R A r * a) = algebraMap R A r * T a :=
    fun r a => by rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  have hRB : ∀ a b : A, T a * T b = T (T a * b + a * T b - a * b) := fun a b => by
    rw [hT.map_mul_map, neg_one_smul, sub_eq_add_neg]
  rw [mul_sub, mul_one, WithConv.mulTensor_convMul, hYΦ]
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [ofConv_sub, LinearMap.sub_apply, LinearMap.convOne_apply,
    LinearMap.comp_apply, WithConv.mulTensor_apply_tmul, ofConv_add, LinearMap.add_apply]
  rw [hYx x, hYx y]
  set ex := algebraMap R A (Coalgebra.counit x)
  set ey := algebraMap R A (Coalgebra.counit y)
  set a := u.ofConv x
  set b := u.ofConv y
  have harg : (a + (ex - T a)) * (b + (ey - T b)) - (ex - T a) * (ey - T b) =
      ex * b + ey * a - (T a * b + a * T b - a * b) := by ring
  rw [harg, map_sub, map_add, hTalg, hTalg, ← hRB]
  simp [ex, ey, TensorProduct.counit_tmul, map_mul]
  ring

include hΔ h₀ in
/-- **A solution of Bogoliubov's recursion is multiplicative.** If `Y = 1 - T ∘ (Y * (φ - 1))` for
an algebra map `φ` and a Rota–Baxter operator `T` of weight `-1`, then `Y (x * y) = Y x * Y y`:
`Y ∘ μ` and `Y ⊠ Y` both solve the recursion on `H ⊗ H` for `φ ⊠ φ`, whose solution is unique. -/
private theorem map_mul_of_sub_comp_convMul_eq (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) (x y : H) :
    Y.ofConv (x * y) = Y.ofConv x * Y.ofConv y := by
  obtain ⟨Z, -, hZ⟩ := existsUnique_sub_comp_convMul_eq (G.tensorProduct G)
    (isHomogeneous_comul_tensorProduct G G hΔ hΔ) T 1 _
    (piece_zero_le_ker_mulTensor_sub_one G h₀ φ)
  have h := (hZ _ (convPrecomp_mulCoalgHom_eq φ hY)).trans (hZ _ (mulTensor_eq hT φ hY)).symm
  simpa using congrArg (fun W => W.ofConv (x ⊗ₜ y)) h

/-- The convolution-algebra solution of Bogoliubov's recursion `Y = 1 - T ∘ (Y * (φ - 1))`. -/
private noncomputable def bogoliubovSolution (φ : H →ₐ[R] A) : WithConv (H →ₗ[R] A) :=
  (existsUnique_sub_comp_convMul_eq G hΔ T 1 (toConv φ.toLinearMap - 1)
    (piece_zero_le_ker_sub_one G h₀ φ)).exists.choose

private theorem bogoliubovSolution_spec (φ : H →ₐ[R] A) :
    1 - toConv (T ∘ₗ (bogoliubovSolution G hΔ h₀ (T := T) φ * (toConv φ.toLinearMap - 1)).ofConv) =
      bogoliubovSolution G hΔ h₀ (T := T) φ :=
  (existsUnique_sub_comp_convMul_eq G hΔ T 1 (toConv φ.toLinearMap - 1)
    (piece_zero_le_ker_sub_one G h₀ φ)).exists.choose_spec

/-- The **negative part** `φ₋` of the algebraic Birkhoff decomposition of a character `φ` of a
connected `ℕ`-graded bialgebra with respect to a Rota–Baxter operator `T` of weight `-1`: the
character determined by Bogoliubov's recursion `φ₋ = η ∘ ε - T ∘ (φ₋ * (φ - η ∘ ε))`, that is
`φ₋ x = -T (φ x + ∑ φ₋ x' * φ x'')` on the augmentation ideal, the sum over the reduced
coproduct. In renormalisation, with `T` the pole part, this is the counterterm map. -/
noncomputable def birkhoffNeg (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) : H →ₐ[R] A :=
  AlgHom.ofLinearMap (bogoliubovSolution G hΔ h₀ (T := T) φ).ofConv
    (map_one_of_sub_comp_convMul_eq φ (bogoliubovSolution_spec G hΔ h₀ φ))
    (map_mul_of_sub_comp_convMul_eq G hΔ h₀ hT φ (bogoliubovSolution_spec G hΔ h₀ φ))

/-- **Bogoliubov's recursion.** The negative part satisfies
`φ₋ = η ∘ ε - T ∘ (φ₋ * (φ - η ∘ ε))` in the convolution algebra. -/
theorem sub_comp_convMul_birkhoffNeg (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) :
    1 - toConv (T ∘ₗ (toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap *
      (toConv φ.toLinearMap - 1)).ofConv) = toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap := by
  rw [birkhoffNeg, AlgHom.toLinearMap_ofLinearMap, toConv_ofConv]
  exact bogoliubovSolution_spec G hΔ h₀ φ

/-- The negative part is the only linear map satisfying Bogoliubov's recursion. -/
theorem eq_birkhoffNeg_of_sub_comp_convMul_eq (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) :
    Y = toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap :=
  (existsUnique_sub_comp_convMul_eq G hΔ T 1 (toConv φ.toLinearMap - 1)
    (piece_zero_le_ker_sub_one G h₀ φ)).unique hY (sub_comp_convMul_birkhoffNeg G hΔ h₀ hT φ)

/-- Bogoliubov's recursion pointwise: `φ₋ x = ε x - T ((φ₋ * (φ - η ∘ ε)) x)`, which on the
augmentation ideal is `φ₋ x = -T (φ x + ∑ φ₋ x' * φ x'')`. -/
theorem birkhoffNeg_apply (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) (x : H) :
    birkhoffNeg G hΔ h₀ hT φ x = algebraMap R A (Coalgebra.counit x) -
      T ((toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap * (toConv φ.toLinearMap - 1)).ofConv x) :=
  (congrArg (fun W => W.ofConv x) (sub_comp_convMul_birkhoffNeg G hΔ h₀ hT φ)).symm

/-- The negative part sends the augmentation ideal into the range of `T`. -/
theorem birkhoffNeg_apply_mem_range (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) {x : H}
    (hx : Coalgebra.counit (R := R) x = 0) : birkhoffNeg G hΔ h₀ hT φ x ∈ LinearMap.range T := by
  rw [birkhoffNeg_apply, hx, map_zero, zero_sub, ← map_neg]
  exact LinearMap.mem_range_self T _

/-- The **positive part** `φ₊ = φ₋ * φ` of the algebraic Birkhoff decomposition, the convolution
product of the negative part with `φ`. In renormalisation, with `T` the pole part, this is the
renormalised character. -/
noncomputable def birkhoffPos (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) : H →ₐ[R] A :=
  (toConv (birkhoffNeg G hΔ h₀ hT φ) * toConv φ).ofConv

/-- The positive part is the convolution product `φ₋ * φ`. -/
theorem toConv_birkhoffPos (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) :
    toConv (birkhoffPos G hΔ h₀ hT φ).toLinearMap =
      toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap * toConv φ.toLinearMap := by
  rw [birkhoffPos]
  exact AlgHom.toLinearMap_convMul _ _

/-- The positive part is `φ₊ = η ∘ ε + (id - T) ∘ (φ₋ * (φ - η ∘ ε))`. -/
theorem birkhoffPos_apply (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) (x : H) :
    birkhoffPos G hΔ h₀ hT φ x = algebraMap R A (Coalgebra.counit x) +
      (LinearMap.id - T : A →ₗ[R] A) ((toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap *
        (toConv φ.toLinearMap - 1)).ofConv x) := by
  have hpos : toConv (birkhoffPos G hΔ h₀ hT φ).toLinearMap =
      toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap * (toConv φ.toLinearMap - 1) +
        toConv (birkhoffNeg G hΔ h₀ hT φ).toLinearMap := by
    rw [toConv_birkhoffPos, mul_sub, mul_one, sub_add_cancel]
  have h := congrArg (fun W => W.ofConv x) hpos
  simp only [AlgHom.toLinearMap_apply, ofConv_add, LinearMap.add_apply] at h
  rw [h, birkhoffNeg_apply, LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- If `T` is idempotent and `T 1 = 0`, the positive part takes values in the kernel of `T`, which
is the range of `id - T`. -/
theorem birkhoffPos_apply_mem_ker (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T)
    (hT₁ : T 1 = 0) (φ : H →ₐ[R] A) (x : H) : birkhoffPos G hΔ h₀ hT φ x ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, birkhoffPos_apply, map_add, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, ← mul_apply_eq_comp T T, hT'.eq, sub_self, add_zero, Algebra.algebraMap_eq_smul_one,
    map_smul, hT₁, smul_zero]

/-- **Uniqueness of the Birkhoff decomposition.** Let `T` be idempotent with `T 1 = 0`. If
characters `ψ₋` and `ψ₊` satisfy `ψ₊ = ψ₋ * φ`, `ψ₋` sends the augmentation ideal into the range of
`T` and `ψ₊` takes values in the kernel of `T`, then `ψ₋` is the negative part of `φ`. -/
theorem eq_birkhoffNeg (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T) (hT₁ : T 1 = 0)
    (φ : H →ₐ[R] A) {ψneg ψpos : H →ₐ[R] A}
    (h : toConv ψpos.toLinearMap = toConv ψneg.toLinearMap * toConv φ.toLinearMap)
    (hneg : ∀ x, Coalgebra.counit (R := R) x = 0 → ψneg x ∈ LinearMap.range T)
    (hpos : ∀ x, ψpos x ∈ LinearMap.ker T) : ψneg = birkhoffNeg G hΔ h₀ hT φ := by
  refine AlgHom.toLinearMap_injective (toConv_injective
    (eq_birkhoffNeg_of_sub_comp_convMul_eq G hΔ h₀ hT φ ?_))
  -- `ψ₋` solves Bogoliubov's recursion: `T ∘ (ψ₋ * (φ - 1)) = T ∘ (ψ₊ - ψ₋) = ψ₋ - η ∘ ε`.
  have hconv : toConv ψneg.toLinearMap * (toConv φ.toLinearMap - 1) =
      toConv ψpos.toLinearMap - toConv ψneg.toLinearMap := by
    rw [mul_sub, mul_one, h]
  refine ofConv_injective (LinearMap.ext fun x => ?_)
  have hy : ψneg (x - algebraMap R H (Coalgebra.counit x)) ∈ LinearMap.range T :=
    hneg _ (by simp)
  rw [LinearMap.IsIdempotentElem.mem_range_iff hT', map_sub, AlgHom.commutes, map_sub,
    Algebra.algebraMap_eq_smul_one, map_smul, hT₁, smul_zero, sub_zero] at hy
  simp [hconv, LinearMap.mem_ker.mp (hpos x), hy, Algebra.algebraMap_eq_smul_one]

/-- **Uniqueness of the Birkhoff decomposition**, positive part. Under the hypotheses of
`eq_birkhoffNeg`, `ψ₊` is the positive part of `φ`. -/
theorem eq_birkhoffPos (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T) (hT₁ : T 1 = 0)
    (φ : H →ₐ[R] A) {ψneg ψpos : H →ₐ[R] A}
    (h : toConv ψpos.toLinearMap = toConv ψneg.toLinearMap * toConv φ.toLinearMap)
    (hneg : ∀ x, Coalgebra.counit (R := R) x = 0 → ψneg x ∈ LinearMap.range T)
    (hpos : ∀ x, ψpos x ∈ LinearMap.ker T) : ψpos = birkhoffPos G hΔ h₀ hT φ := by
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  rw [h, toConv_birkhoffPos, eq_birkhoffNeg G hΔ h₀ hT hT' hT₁ φ h hneg hpos]

include hΔ h₀ in
/-- **The algebraic Birkhoff decomposition** (Connes–Kreimer). Let `H` be a connected `ℕ`-graded
bialgebra, `A` a commutative algebra and `T` an idempotent Rota–Baxter operator of weight `-1` on
`A` with `T 1 = 0`. Every character `φ : H →ₐ[R] A` factors uniquely as `φ₊ = φ₋ * φ` in the
convolution monoid, with characters `φ₋` sending the augmentation ideal into `T(A)` and `φ₊` taking
values in `ker T = (id - T)(A)`. The pair is `(birkhoffNeg, birkhoffPos)`. -/
theorem existsUnique_birkhoff (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T)
    (hT₁ : T 1 = 0) (φ : H →ₐ[R] A) :
    ∃! ψ : (H →ₐ[R] A) × (H →ₐ[R] A),
      toConv ψ.2.toLinearMap = toConv ψ.1.toLinearMap * toConv φ.toLinearMap ∧
        (∀ x, Coalgebra.counit (R := R) x = 0 → ψ.1 x ∈ LinearMap.range T) ∧
          ∀ x, ψ.2 x ∈ LinearMap.ker T :=
  ⟨(birkhoffNeg G hΔ h₀ hT φ, birkhoffPos G hΔ h₀ hT φ),
    ⟨toConv_birkhoffPos G hΔ h₀ hT φ, fun _ => birkhoffNeg_apply_mem_range G hΔ h₀ hT φ,
      birkhoffPos_apply_mem_ker G hΔ h₀ hT hT' hT₁ φ⟩,
    fun _ ⟨h, hneg, hpos⟩ => Prod.ext (eq_birkhoffNeg G hΔ h₀ hT hT' hT₁ φ h hneg hpos)
      (eq_birkhoffPos G hΔ h₀ hT hT' hT₁ φ h hneg hpos)⟩

end Birkhoff

end EpsilonEridani
