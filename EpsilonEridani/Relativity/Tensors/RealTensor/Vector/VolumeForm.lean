/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Alternating.BilinMap
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BilinearContraction
public import Mathlib.LinearAlgebra.Determinant
public import PhyslibAlpha.Mathematics.LeviCivita.Basic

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
  simp [Module.Basis.toMatrix_apply, Finsupp.single_apply]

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
  have h (u v : Vector 3) (i j : Fin 1 ⊕ Fin 3) :
      minkowskiMatrix j j * minkowskiVolumeForm.bilinMap ![u, v] (basis i) (basis j) =
        minkowskiVolumeForm.bilinMapRaise ![u, v] nondegenerate_toBilinForm_minkowskiProduct
          (basis i) j := by
    rw [AlternatingMap.bilinMapRaise_minkowskiProduct_apply, AlternatingMap.bilinMap_apply]
  rw [minkowskiContract_apply]
  calc
    _ = ∑ i : Fin 1 ⊕ Fin 3, ∑ j : Fin 1 ⊕ Fin 3, minkowskiMatrix i i *
        minkowskiMatrix j j *
          (minkowskiVolumeForm.bilinMapRaise ![a, b]
            nondegenerate_toBilinForm_minkowskiProduct (basis i) j *
          minkowskiVolumeForm.bilinMapRaise ![c, d]
            nondegenerate_toBilinForm_minkowskiProduct (basis i) j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [← h, ← h]
      have hη := minkowskiMatrix.η_apply_mul_η_apply_diag j
      linear_combination -(minkowskiMatrix i i * minkowskiMatrix j j *
        (minkowskiVolumeForm.bilinMap ![a, b] (basis i) (basis j) *
          minkowskiVolumeForm.bilinMap ![c, d] (basis i) (basis j))) * hη
    _ = _ := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
        minkowskiVolumeForm_bilinMapRaise_apply_inl,
        minkowskiVolumeForm_bilinMapRaise_apply_inr_zero,
        minkowskiVolumeForm_bilinMapRaise_apply_inr_one,
        minkowskiVolumeForm_bilinMapRaise_apply_inr_two,
        basis_apply, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i,
        reduceCtorEq, Sum.inr.injEq, Fin.reduceEq, ↓reduceIte, Fin.isValue,
        minkowskiProduct_toCoord]
      ring

end EpsilonEridani
