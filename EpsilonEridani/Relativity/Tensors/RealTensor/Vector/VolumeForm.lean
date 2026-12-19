/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Alternating.BilinMap
import EpsilonEridani.Relativity.Tensors.RealTensor.Metrics.LeviCivita
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BilinearContraction
public import Mathlib.LinearAlgebra.Determinant
public import PhyslibAlpha.Mathematics.LeviCivita.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The volume form of four-dimensional Minkowski space

The Levi-Civita tensor of `3 + 1`-dimensional Minkowski space as an alternating four-form on
Lorentz vectors, `minkowskiVolumeForm ![a, b, c, d] = ε_{μνρσ} a^μ b^ν c^ρ d^σ`.

The sign convention is that of Physlib's Levi-Civita tensor `realLorentzTensor.leviCivita`
(`Physlib.Relativity.Tensors.LeviCivita.Basic`), whose contravariant components are
`ε^{μνρσ} = leviCivitaSymbol (μ, ν, ρ, σ)`, so `ε^{0123} = +1`. This is also the convention of
Peskin–Schroeder, and the one in which the `γ₅` trace identity
`trace_γ5_mul_γ_mul_γ_mul_γ_mul_γ` reads `tr(γ₅ γ^μ γ^ν γ^ρ γ^σ) = -4i ε^{μνρσ}`. Lowering all
four indices with the `(+, -, -, -)` metric multiplies by `det η = -1`, so the covariant components
contracted here are `ε_{μνρσ} = -leviCivitaSymbol (μ, ν, ρ, σ)`
(`minkowskiVolumeForm_basisFin4_comp_eq_neg_leviCivitaSymbol`), and `ε_{0123} = -1`
(`minkowskiVolumeForm_basisFin4_eq_neg_one`): `minkowskiVolumeForm` is minus the determinant of the
components in the standard basis `e₀, e₁, e₂, e₃`.

The integer Levi-Civita symbols of
`EpsilonEridani.Relativity.Tensors.RealTensor.Metrics.LeviCivita` use the opposite convention:
`realLorentzTensor.leviCivita4UpInt`, documented there as the contravariant symbol, is
`-leviCivita4Int`, i.e. `ε^{0123} = -1`.

Every alternating four-form on Minkowski space is a multiple of this one
(`AlternatingMap.eq_smul_minkowskiVolumeForm`), so statements about contractions of the
Levi-Civita tensor that are even in `ε` do not depend on the convention.

The parity-odd tensor structures of scattering, and the transverse antisymmetric tensor of a
light-cone basis, are contractions of this form with two vectors (`AlternatingMap.bilinMap`).
The contraction with two vectors `a`, `b`, with its second remaining index raised by the Minkowski
metric, is the linear map `E = minkowskiVolumeForm.bilinMapRaise ![a, b] _`
(`AlternatingMap.bilinMapRaise`), characterised by `⟪E u, v⟫ₘ = ε(u, v, a, b)`
(`AlternatingMap.minkowskiProduct_bilinMapRaise`); it is the same construction as the raised
transverse antisymmetric tensor of a light-cone basis. Applying it twice is a polynomial identity in
Minkowski products (`minkowskiVolumeForm_bilinMapRaise_comp_self_apply`), the one-index contraction
of two Levi-Civita tensors. Its components `η^{μμ} ε(u, e_μ, a, b)` are
`AlternatingMap.bilinMapRaise_minkowskiProduct_apply`.

## Main definitions

* `EpsilonEridani.minkowskiVolumeForm`: the volume form `ε` of four-dimensional Minkowski space,
  with `ε^{0123} = +1`.

## Main statements

* `EpsilonEridani.minkowskiVolumeForm_apply`: `ε ![a, b, c, d]` as minus the determinant of the
  component matrix.
* `EpsilonEridani.minkowskiVolumeForm_eq_sum_timeComponent_mul_det`: its Laplace expansion along
  the time components.
* `EpsilonEridani.minkowskiVolumeForm_basisFin4_comp_eq_neg_leviCivitaSymbol`: the components
  `ε_{μνρσ} = -leviCivitaSymbol`.
* `EpsilonEridani.minkowskiVolumeForm_basisFin4_eq_neg_one`: `ε(e₀, e₁, e₂, e₃) = -1`.
* `AlternatingMap.eq_smul_minkowskiVolumeForm`: every alternating four-form on Minkowski space is a
  multiple of the volume form.
* `EpsilonEridani.minkowskiVolumeForm_bilinMapRaise_apply_inl`,
  `EpsilonEridani.minkowskiVolumeForm_bilinMapRaise_apply_inr_zero`, `_inr_one`, `_inr_two`: the
  components of the contraction `minkowskiVolumeForm.bilinMapRaise ![a, b] _` as `3 × 3` minors.
* `EpsilonEridani.minkowskiVolumeForm_bilinMapRaise_comp_self_apply`: the square of that
  contraction.
* The full double contraction of two volume forms is
  `minkowskiContract_minkowskiVolumeForm_bilinMap`.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Westview Press
  (1995), Notations and Conventions, for the sign convention `ε^{0123} = +1`.
-/

public section

namespace EpsilonEridani

open Lorentz Vector
open scoped Lorentz.Vector

/-- The volume form `ε` of four-dimensional Minkowski space, `ε(a, b, c, d) = ε_{μνρσ} a^μ b^ν c^ρ
d^σ` with `ε^{0123} = +1`, hence `ε_{0123} = -1`: minus the determinant of the components in the
standard basis. -/
noncomputable def minkowskiVolumeForm : Vector 3 [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  -basisFin4.det

/-- The volume form is minus the determinant in the standard basis `basisFin4`. -/
theorem minkowskiVolumeForm_def : minkowskiVolumeForm = -basisFin4.det := (rfl)

/-- The volume form as minus the determinant of the matrix of components, `(v j)^i` in row `i` and
column `j`. -/
theorem minkowskiVolumeForm_apply (v : Fin 4 → Vector 3) :
    minkowskiVolumeForm v = -Matrix.det (Matrix.of fun i j => v j (finSumFinEquiv.symm i)) := by
  rw [minkowskiVolumeForm_def, _root_.neg_apply, Module.Basis.det_apply, neg_inj]
  refine congrArg Matrix.det ?_
  ext i j
  simp [Module.Basis.toMatrix_apply]

/-- The Laplace expansion of the volume form along the time components: `ε(x, y, z, w)` is minus
the alternating sum of the time components times the `3 × 3` determinants of the spatial
components of the other three vectors. -/
theorem minkowskiVolumeForm_eq_sum_timeComponent_mul_det (x y z w : Vector 3) :
    minkowskiVolumeForm ![x, y, z, w] =
      -x (Sum.inl 0) * Matrix.det !![y (Sum.inr 0), z (Sum.inr 0), w (Sum.inr 0);
          y (Sum.inr 1), z (Sum.inr 1), w (Sum.inr 1);
          y (Sum.inr 2), z (Sum.inr 2), w (Sum.inr 2)]
      + y (Sum.inl 0) * Matrix.det !![x (Sum.inr 0), z (Sum.inr 0), w (Sum.inr 0);
          x (Sum.inr 1), z (Sum.inr 1), w (Sum.inr 1);
          x (Sum.inr 2), z (Sum.inr 2), w (Sum.inr 2)]
      - z (Sum.inl 0) * Matrix.det !![x (Sum.inr 0), y (Sum.inr 0), w (Sum.inr 0);
          x (Sum.inr 1), y (Sum.inr 1), w (Sum.inr 1);
          x (Sum.inr 2), y (Sum.inr 2), w (Sum.inr 2)]
      + w (Sum.inl 0) * Matrix.det !![x (Sum.inr 0), y (Sum.inr 0), z (Sum.inr 0);
          x (Sum.inr 1), y (Sum.inr 1), z (Sum.inr 1);
          x (Sum.inr 2), y (Sum.inr 2), z (Sum.inr 2)] := by
  -- The index bookkeeping of the Laplace expansion, tabulated on `Fin 4`.
  have hsuccAbove : ∀ (j : Fin 4) (k : Fin 3),
      Fin.succAbove j k = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] j k := by
    decide
  have hsucc : ∀ k : Fin 3, Fin.succ k = ![1, 2, 3] k := by decide
  have hsign : ∀ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) = ![1, -1, 1, -1] j := by
    intro j
    fin_cases j <;> norm_num
  rw [minkowskiVolumeForm_apply, finSumFinEquiv_symm_fin_one_fin_three_eq_cons,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, hsuccAbove, hsucc,
    hsign, Matrix.cons_val]
  ring

/-- The components of the volume form in the standard basis: `ε_{μνρσ} = -leviCivitaSymbol (μ, ν,
ρ, σ)`, the covariant form of Physlib's `realLorentzTensor.leviCivita`, whose contravariant
components are `leviCivitaSymbol` (`realLorentzTensor.leviCivita_basis_repr_eq_leviCivitaSymbol`).
-/
theorem minkowskiVolumeForm_basisFin4_comp_eq_neg_leviCivitaSymbol (g : Fin 4 → Fin 4) :
    minkowskiVolumeForm (fun i => basisFin4 (g i)) = -(leviCivitaSymbol g : ℝ) := by
  rw [minkowskiVolumeForm_def, _root_.neg_apply, Module.Basis.det_apply, neg_inj,
    cast_leviCivitaSymbol, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply, Finsupp.single_apply, eq_comm]

/-- The normalisation of the volume form: `ε(e₀, e₁, e₂, e₃) = ε_{0123} = -1`. -/
@[simp]
theorem minkowskiVolumeForm_basisFin4_eq_neg_one : minkowskiVolumeForm basisFin4 = -1 := by
  rw [minkowskiVolumeForm_def, _root_.neg_apply, basisFin4.det_self]

/-- Every alternating four-form on four-dimensional Minkowski space is the multiple of the volume
form by minus its value `ε(e₀, e₁, e₂, e₃)` on the standard basis. -/
theorem _root_.AlternatingMap.eq_smul_minkowskiVolumeForm (ε : Vector 3 [⋀^Fin 4]→ₗ[ℝ] ℝ) :
    ε = -ε basisFin4 • minkowskiVolumeForm := by
  nth_rewrite 1 [ε.eq_smul_basis_det basisFin4]
  ext v
  simp [minkowskiVolumeForm_def]

/-! ### The volume form contracted with three vectors

The contraction `u ↦ ε_ν{}^μ{}_{ρσ} u^ν a^ρ b^σ` of the volume form with `a` and `b`, with its
second index raised by the Minkowski metric, is the general raised map
`minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct`
(`AlternatingMap.bilinMapRaise`), whose characteristic property, uniqueness, vanishing and
antisymmetry lemmas apply to it directly.

Up to sign, the `μ`-th component of `E u`, for `E = minkowskiVolumeForm.bilinMapRaise ![a, b] _`,
is the `3 × 3` minor of the component matrix of `(u, a, b)` with row `μ` deleted. -/

/-- The time component of `E u`: the minor with the time row deleted. -/
theorem minkowskiVolumeForm_bilinMapRaise_apply_inl (a b u : Vector 3) :
    minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct u
        (Sum.inl 0) =
      u (Sum.inr 0) * (a (Sum.inr 1) * b (Sum.inr 2) - a (Sum.inr 2) * b (Sum.inr 1))
        - u (Sum.inr 1) * (a (Sum.inr 0) * b (Sum.inr 2) - a (Sum.inr 2) * b (Sum.inr 0))
        + u (Sum.inr 2) * (a (Sum.inr 0) * b (Sum.inr 1) - a (Sum.inr 1) * b (Sum.inr 0)) := by
  rw [AlternatingMap.bilinMapRaise_minkowskiProduct_apply,
    minkowskiVolumeForm_eq_sum_timeComponent_mul_det]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, basis_apply,
    minkowskiMatrix.inl_0_inl_0, reduceCtorEq, ↓reduceIte, Fin.isValue]
  ring

/-- The first spatial component of `E u`: the minor with row `1` deleted. -/
theorem minkowskiVolumeForm_bilinMapRaise_apply_inr_zero (a b u : Vector 3) :
    minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct u
        (Sum.inr 0) =
      u (Sum.inl 0) * (a (Sum.inr 1) * b (Sum.inr 2) - a (Sum.inr 2) * b (Sum.inr 1))
        - u (Sum.inr 1) * (a (Sum.inl 0) * b (Sum.inr 2) - a (Sum.inr 2) * b (Sum.inl 0))
        + u (Sum.inr 2) * (a (Sum.inl 0) * b (Sum.inr 1) - a (Sum.inr 1) * b (Sum.inl 0)) := by
  rw [AlternatingMap.bilinMapRaise_minkowskiProduct_apply,
    minkowskiVolumeForm_eq_sum_timeComponent_mul_det]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, basis_apply,
    minkowskiMatrix.inr_i_inr_i, Sum.inr.injEq, reduceCtorEq, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  ring

/-- The second spatial component of `E u`: minus the minor with row `2` deleted. -/
theorem minkowskiVolumeForm_bilinMapRaise_apply_inr_one (a b u : Vector 3) :
    minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct u
        (Sum.inr 1) =
      -(u (Sum.inl 0) * (a (Sum.inr 0) * b (Sum.inr 2) - a (Sum.inr 2) * b (Sum.inr 0))
        - u (Sum.inr 0) * (a (Sum.inl 0) * b (Sum.inr 2) - a (Sum.inr 2) * b (Sum.inl 0))
        + u (Sum.inr 2) * (a (Sum.inl 0) * b (Sum.inr 0) - a (Sum.inr 0) * b (Sum.inl 0))) := by
  rw [AlternatingMap.bilinMapRaise_minkowskiProduct_apply,
    minkowskiVolumeForm_eq_sum_timeComponent_mul_det]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, basis_apply,
    minkowskiMatrix.inr_i_inr_i, Sum.inr.injEq, reduceCtorEq, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  ring

/-- The third spatial component of `E u`: the minor with row `3` deleted. -/
theorem minkowskiVolumeForm_bilinMapRaise_apply_inr_two (a b u : Vector 3) :
    minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct u
        (Sum.inr 2) =
      u (Sum.inl 0) * (a (Sum.inr 0) * b (Sum.inr 1) - a (Sum.inr 1) * b (Sum.inr 0))
        - u (Sum.inr 0) * (a (Sum.inl 0) * b (Sum.inr 1) - a (Sum.inr 1) * b (Sum.inl 0))
        + u (Sum.inr 1) * (a (Sum.inl 0) * b (Sum.inr 0) - a (Sum.inr 0) * b (Sum.inl 0)) := by
  rw [AlternatingMap.bilinMapRaise_minkowskiProduct_apply,
    minkowskiVolumeForm_eq_sum_timeComponent_mul_det]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, basis_apply,
    minkowskiMatrix.inr_i_inr_i, Sum.inr.injEq, reduceCtorEq, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  ring

/-- The square of `E = minkowskiVolumeForm.bilinMapRaise ![a, b] _` for arbitrary `a`, `b`: the
contraction of two Levi-Civita tensors over one index, as a polynomial identity in Minkowski
products. -/
theorem minkowskiVolumeForm_bilinMapRaise_comp_self_apply (a b u : Vector 3) :
    minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct
        (minkowskiVolumeForm.bilinMapRaise ![a, b] nondegenerate_toBilinForm_minkowskiProduct u) =
      (⟪a, a⟫ₘ * ⟪b, b⟫ₘ - ⟪a, b⟫ₘ ^ 2) • u - (⟪a, a⟫ₘ * ⟪b, u⟫ₘ) • b
        + ⟪a, b⟫ₘ • (⟪a, u⟫ₘ • b + ⟪b, u⟫ₘ • a) - (⟪b, b⟫ₘ * ⟪a, u⟫ₘ) • a := by
  ext μ
  rcases μ with i | j <;> [fin_cases i; fin_cases j] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      minkowskiVolumeForm_bilinMapRaise_apply_inl,
      minkowskiVolumeForm_bilinMapRaise_apply_inr_zero,
      minkowskiVolumeForm_bilinMapRaise_apply_inr_one,
      minkowskiVolumeForm_bilinMapRaise_apply_inr_two, minkowskiProduct_toCoord,
      Fin.sum_univ_three, apply_add, apply_sub, apply_smul] <;>
    ring

/-- Double contraction of the two Levi-Civita tensors with four external vectors.
The minus sign comes from the Lorentzian metric. -/
theorem minkowskiContract_minkowskiVolumeForm_bilinMap (a b c d : Vector 3) :
    minkowskiContract (minkowskiVolumeForm.bilinMap ![a, b])
      (minkowskiVolumeForm.bilinMap ![c, d]) =
      -2 * (⟪a, c⟫ₘ * ⟪b, d⟫ₘ - ⟪a, d⟫ₘ * ⟪b, c⟫ₘ) := by
  classical
  -- First use `realLorentzTensor.leviCivita4UpInt_contract_two` on basis vectors.
  let e := (finSumFinEquiv (m := 1) (n := 3)).symm
  let η (i : Fin 4) := minkowskiMatrix (e i) (e i)
  have hη (i : Fin 4) : (realLorentzTensor.metricDiagSignInt i : ℝ) = η i := by
    fin_cases i <;> norm_num [realLorentzTensor.metricDiagSignInt_eq_if_zero, η, e,
      finSumFinEquiv_symm_fin_one_fin_three_eq_cons]
  have hComp (i j k l : Fin 4) :
      minkowskiVolumeForm.bilinMap ![basisFin4 k, basisFin4 l] (basisFin4 i) (basisFin4 j) =
        (realLorentzTensor.leviCivita4UpInt i j k l : ℝ) := by
    rw [AlternatingMap.bilinMap_apply]
    have hTuple : Matrix.vecCons (basisFin4 i) (Matrix.vecCons (basisFin4 j)
        ![basisFin4 k, basisFin4 l]) = fun n => basisFin4 (![i, j, k, l] n) := by
      ext n
      fin_cases n <;> rfl
    rw [hTuple, minkowskiVolumeForm_basisFin4_comp_eq_neg_leviCivitaSymbol,
      realLorentzTensor.leviCivita4UpInt_eq_neg, Int.cast_neg, neg_inj]
    -- Both integer symbols are the determinant of the same Kronecker-delta matrix.
    congr 1
  have hRaise (i j k l : Fin 4) : η i * η j *
      (realLorentzTensor.leviCivita4UpInt i j k l : ℝ) =
        η k * η l * (realLorentzTensor.leviCivita4Int i j k l : ℝ) := by
    have h := congrArg (Int.castRingHom ℝ)
      (realLorentzTensor.metricDiagSignInt_mul_leviCivita4Int i j k l)
    simp only [map_mul, map_neg, Int.coe_castRingHom, hη] at h
    rw [realLorentzTensor.leviCivita4UpInt_eq_neg, Int.cast_neg]
    have hk : η k * η k = 1 := minkowskiMatrix.η_apply_mul_η_apply_diag (e k)
    have hl : η l * η l = 1 := minkowskiMatrix.η_apply_mul_η_apply_diag (e l)
    calc
      _ = -(η k * η l) * (η i * η j * η k * η l *
          (realLorentzTensor.leviCivita4Int i j k l : ℝ)) := by
        calc
          _ = -(η i * η j * (realLorentzTensor.leviCivita4Int i j k l : ℝ)) *
              (η k * η k) * (η l * η l) := by rw [hk, hl]; ring
          _ = _ := by ring
      _ = _ := by rw [h]; ring
  have hBasis (k l m n : Fin 4) :
      minkowskiContract (minkowskiVolumeForm.bilinMap ![basisFin4 k, basisFin4 l])
        (minkowskiVolumeForm.bilinMap ![basisFin4 m, basisFin4 n]) =
        -2 * (⟪basisFin4 k, basisFin4 m⟫ₘ * ⟪basisFin4 l, basisFin4 n⟫ₘ -
          ⟪basisFin4 k, basisFin4 n⟫ₘ * ⟪basisFin4 l, basisFin4 m⟫ₘ) := by
    rw [LinearMap.BilinForm.minkowskiContract_apply]
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, η i * η j *
          ((realLorentzTensor.leviCivita4UpInt i j k l : ℝ) *
            (realLorentzTensor.leviCivita4UpInt i j m n : ℝ)) := by
        symm
        refine Fintype.sum_equiv e _ _ fun i => ?_
        refine Fintype.sum_equiv e _ _ fun j => ?_
        simp only [← hComp, η, basisFin4_apply, e]
      _ = η k * η l * ∑ i : Fin 4, ∑ j : Fin 4,
          (realLorentzTensor.leviCivita4UpInt i j m n : ℝ) *
            (realLorentzTensor.leviCivita4Int i j k l : ℝ) := by
        simp only [Finset.mul_sum, ← _root_.mul_assoc, hRaise]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        have h := congrArg (Int.castRingHom ℝ)
          (realLorentzTensor.leviCivita4UpInt_contract_two m n k l)
        simp only [map_sum, map_mul, map_sub, map_neg, Int.coe_castRingHom,
          Int.cast_ofNat, Int.cast_ite, Int.cast_one, Int.cast_zero] at h
        rw [h]
        simp only [basisFin4_apply, minkowskiProduct_basis_left, basis_apply,
          Equiv.apply_eq_iff_eq, e, η, eq_comm (a := m) (b := k), eq_comm (a := n) (b := l),
          eq_comm (a := m) (b := l), eq_comm (a := n) (b := k)]
        ring
  -- Extend the basis identity by linearity in each of the four external vectors.
  have hUpdate (u v x : Vector 3) : Function.update ![u, v] 0 x = ![x, v] := by
    ext i
    fin_cases i <;> rfl
  let E : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] LinearMap.BilinForm ℝ (Vector 3) :=
    LinearMap.mk₂ ℝ (fun u v => minkowskiVolumeForm.bilinMap ![u, v])
      (fun u w v => by
        simpa only [hUpdate] using minkowskiVolumeForm.bilinMap_update_add ![u, v] 0 u w)
      (fun r u v => by
        simpa only [hUpdate] using minkowskiVolumeForm.bilinMap_update_smul ![u, v] 0 r u)
      (fun u v w => minkowskiVolumeForm.bilinMap_pair_add_snd u v w)
      (fun r u v => minkowskiVolumeForm.bilinMap_pair_smul_snd u v r)
  -- The difference of the two contractions is a multilinear map in the external vectors.
  let D : (Fin 4 → Vector 3) →ₘₗ[ℝ] ℝ :=
    { toFun := fun v => minkowskiContract (E (v 0) (v 1)) (E (v 2) (v 3)) -
        -2 * (⟪v 0, v 2⟫ₘ * ⟪v 1, v 3⟫ₘ - ⟪v 0, v 3⟫ₘ * ⟪v 1, v 2⟫ₘ)
      map_update_add' := by
        intro _ v i x y
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp (disch := omega) only [Function.update_self, Function.update_of_ne,
            map_add, LinearMap.add_apply, _root_.add_apply] <;> ring
      map_update_smul' := by
        intro _ v i r x
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp (disch := omega) only [Function.update_self, Function.update_of_ne,
            map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul,
            RingHom.id_apply] <;> ring }
  have hD : D = 0 := Module.Basis.ext_multilinear (fun _ => basisFin4) fun v => by
    simpa only [D, E, MultilinearMap.coe_mk, LinearMap.mk₂_apply, _root_.zero_apply,
      sub_eq_zero] using hBasis (v 0) (v 1) (v 2) (v 3)
  simpa only [D, E, MultilinearMap.coe_mk, LinearMap.mk₂_apply, _root_.zero_apply,
    sub_eq_zero, Matrix.cons_val] using DFunLike.congr_fun hD ![a, b, c, d]

end EpsilonEridani
