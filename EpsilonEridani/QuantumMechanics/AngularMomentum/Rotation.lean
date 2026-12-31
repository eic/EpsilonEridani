/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic
public import EpsilonEridani.QuantumMechanics.AngularMomentum.NormalizedBasisExtensions
public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
public import PhyslibAlpha.QuantumMechanics.AngularMomentum.Addition
import TauCeti.RepresentationTheory.Continuous.Unitary.Hom
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.RepresentationTheory.SU2.MatrixElement.Infinitesimal

/-!
# Integer-spin rotation matrices

For integer spin, the even symmetric power of the spinor representation descends from
`SU(2)` to `SO(3)`. The construction uses Tau Ceti's unitary model and reverses its
weight order to match `magneticBasis`. Differentiating the matrix entries along the Pauli
coordinate curves identifies the infinitesimal action with the standard Cartesian generators.
The derivatives use Tau Ceti's `hasDerivAt_matrixElement_eulerMiddleX`,
`hasDerivAt_matrixElement_eulerMiddle` and `hasDerivAt_matrixElement_torusExp`. The comparison
uses PhyslibAlpha's `normSq_succ` and the standard `ρE`, `ρF` and `ρH` actions in the
normalized weight basis.
-/

public section

namespace EpsilonEridani

open Matrix TauCeti TauCeti.SU2

private theorem exists_rotationModel (J : ℕ) :
    ∃ ρ : ContRepresentation ℂ (specialOrthogonalGroup (Fin 3) ℝ)
        (EuclideanSpace ℂ (Fin (2 * J + 1))),
      Continuous ρ ∧ ρ.IsUnitary ∧ ∀ g : SU2, ρ (toSO3 g) = unitaryModel (2 * J) g := by
  obtain ⟨ρ, hc, hu, h⟩ := exists_unitaryModel_eq_comp_pauliRotation (2 * J) (even_two_mul J)
  refine ⟨ρ, hc, hu, fun g ↦ ?_⟩
  have hg := coe_toSO3 g ▸ (toSO3 g).property
  have he : (⟨pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g), hg⟩ :
      specialOrthogonalGroup (Fin 3) ℝ) = toSO3 g := Subtype.ext (coe_toSO3 g).symm
  exact he ▸ h g hg

/-- The integer-spin rotation in the magnetic basis ordered by `m = J - i`. -/
noncomputable def magneticRotation (J : ℕ) :
    specialOrthogonalGroup (Fin 3) ℝ →* unitaryGroup (Fin (2 * J + 1)) ℂ :=
  let h := (exists_rotationModel J).choose_spec
  let r := reindexStarAlgEquiv ℂ ℂ (Fin.revPerm : Fin (2 * J + 1) ≃ _)
  let reindex : Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℂ →⋆*
      Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℂ :=
    ⟨r.toMonoidHom, map_star r⟩
  (Unitary.map reindex).toMonoidHom.comp (h.2.1.toMatrixUnitaryGroupHom h.1).toMonoidHom

/-- On a spinor lift, a magnetic entry is the corresponding entry of the unitary model with
both indices reversed. -/
theorem magneticRotation_toSO3_apply (J : ℕ) (g : SU2) (i j : Fin (2 * J + 1)) :
    (magneticRotation J (toSO3 g)).val i j = matrixElement (2 * J) (Fin.rev i) (Fin.rev j) g := by
  let h := (exists_rotationModel J).choose_spec
  change ((h.2.1.toMatrixUnitaryGroupHom h.1 (toSO3 g)).val) (Fin.rev i) (Fin.rev j) = _
  rw [ContRepresentation.IsUnitary.coe_toMatrixUnitaryGroupHom_apply,
    (exists_rotationModel J).choose_spec.2.2 g, matrixElement_eq_apply,
    ContinuousLinearMap.toEuclideanCLM_symm_apply_single]

section Generators

open scoped Matrix.Norms.Operator
open Complex

private noncomputable def axisCurve : Fin 3 → ℝ → SU2 :=
  ![eulerMiddleX, eulerMiddle, fun t ↦ torusExp (t / 2)]

private theorem axisCurve_zero (i : Fin 3) : axisCurve i 0 = 1 := by
  fin_cases i <;> simp [axisCurve, eulerMiddleX_zero, eulerMiddle_zero, torusExp_zero]

private noncomputable def axisDerivative (d : ℕ) (i : Fin 3) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  ![lieMatrixX d, lieMatrixY d, lieMatrixZ d] i

private theorem hasDerivAt_axisCurve_entry (d : ℕ) (i : Fin 3) (a b : Fin (d + 1)) :
    HasDerivAt (fun t ↦ matrixElement d a b (axisCurve i t)) (axisDerivative d i a b) 0 := by
  fin_cases i
  · exact hasDerivAt_matrixElement_eulerMiddleX d a b
  · exact hasDerivAt_matrixElement_eulerMiddle d a b
  · exact hasDerivAt_matrixElement_torusExp d a b

private theorem hasDerivAt_coe_axisCurve (i : Fin 3) :
    HasDerivAt (fun t ↦ (axisCurve i t : Matrix (Fin 2) (Fin 2) ℂ))
      ((I / 2) • pauli (Pi.single i 1)) 0 := by
  refine hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ ?_
  have h := hasDerivAt_axisCurve_entry 1 i (Fin.rev a) (Fin.rev b)
  simp only [matrixElement_spinHalf, Fin.rev_rev] at h
  convert h using 1
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [axisDerivative, lieMatrixX_apply, lieMatrixY_apply, lieMatrixZ_def,
      magneticWeight_def, pauli_apply, Matrix.smul_apply, Complex.I_sq] <;> ring_nf <;>
    norm_num [Complex.I_sq]

private noncomputable def entryMatrix (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j ↦ entrySum d (Fin.rev i) (Fin.rev j) A

private theorem entryMatrix_coe (J : ℕ) (g : SU2) :
    entryMatrix (2 * J) g = (magneticRotation J (toSO3 g)).val := by
  ext i j
  exact ((magneticRotation_toSO3_apply J g i j).trans (matrixElement_eq_entrySum _ _ _ _)).symm

private theorem differentiable_entryMatrix (d : ℕ) : Differentiable ℝ (entryMatrix d) := by
  refine differentiable_pi.mpr fun i ↦ differentiable_pi.mpr fun j ↦ ?_
  simp only [entryMatrix, Matrix.of_apply, entrySum_def]
  apply Differentiable.fun_sum
  intro s _
  split_ifs
  · fun_prop
  · fun_prop

private noncomputable def generatorDerivative (d : ℕ) :
    (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ where
  toFun b := fderiv ℝ (entryMatrix d) 1 ((I / 2) • pauli b)
  map_add' x y := by rw [map_add, smul_add, map_add]
  map_smul' t x := by
    rw [pauli.map_smul, smul_comm (I / 2 : ℂ) t, map_smul, RingHom.id_apply]

private theorem hasDerivAt_entryMatrix_axisCurve (d : ℕ) (i : Fin 3) :
    HasDerivAt (fun t ↦ entryMatrix d (axisCurve i t))
      (generatorDerivative d (Pi.single i 1)) 0 := by
  have h : HasFDerivAt (entryMatrix d) (fderiv ℝ (entryMatrix d) 1) (axisCurve i 0) := by
    rw [axisCurve_zero]
    exact (differentiable_entryMatrix d 1).hasFDerivAt
  exact h.comp_hasDerivAt 0 (hasDerivAt_coe_axisCurve i)

private theorem generatorDerivative_single (d : ℕ) (i : Fin 3) :
    generatorDerivative d (Pi.single i 1) =
      (axisDerivative d i).submatrix Fin.rev Fin.rev := by
  refine (hasDerivAt_entryMatrix_axisCurve d i).unique
    (hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ ?_)
  simpa only [entryMatrix, Matrix.of_apply, submatrix_apply, matrixElement_eq_entrySum] using
    hasDerivAt_axisCurve_entry d i (Fin.rev a) (Fin.rev b)

private theorem magneticRotation_generatorDerivative (J : ℕ) (g : SU2) (b : Fin 3 → ℝ) :
    Unitary.conjStarAlgAut ℂ _ (magneticRotation J (toSO3 g)) (generatorDerivative (2 * J) b) =
      generatorDerivative (2 * J) ((toSO3 g).val *ᵥ b) := by
  let R := magneticRotation J (toSO3 g)
  let F := generatorDerivative (2 * J)
  change (R.val * F b * star R.val) = F ((toSO3 g).val *ᵥ b)
  let S : Matrix (Fin 2) (Fin 2) ℂ := g
  let U := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g
  have hrot (x : Fin 3 → ℝ) : S * ((I / 2) • pauli x) * star S =
      (I / 2) • pauli ((toSO3 g).val *ᵥ x) := by
    rw [mul_smul_comm, smul_mul_assoc, coe_toSO3]
    congr 1
    exact (pauli_pauliRotation_mulVec U x).symm
  have hS : S * star S = 1 := Unitary.mul_star_self_of_mem U.property
  have haxis (i : Fin 3) : R.val * F (Pi.single i 1) * star R.val =
      F ((toSO3 g).val *ᵥ Pi.single i 1) := by
    have h₁ := ((hasDerivAt_entryMatrix_axisCurve (2 * J) i).const_mul R.val).mul_const
      (star R.val)
    have hs := ((hasDerivAt_coe_axisCurve i).const_mul S).mul_const (star S)
    rw [hrot] at hs
    have h : HasFDerivAt (entryMatrix (2 * J)) (fderiv ℝ (entryMatrix (2 * J)) 1)
        (S * (axisCurve i 0) * star S) := by
      simpa only [axisCurve_zero, Submonoid.coe_one, mul_one, hS] using
        (differentiable_entryMatrix (2 * J) 1).hasFDerivAt
    have h₂ := h.comp_hasDerivAt 0 hs
    refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_))
    have hInv : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = star S := rfl
    rw [← hInv]
    calc
      _ = (magneticRotation J (toSO3 (g * axisCurve i t * g⁻¹))).val := by
        simp only [entryMatrix_coe, map_mul, map_inv, Submonoid.coe_mul]
        rfl
      _ = _ := (entryMatrix_coe J (g * axisCurve i t * g⁻¹)).symm
  have hb : ∑ i : Fin 3, b i • Pi.single i 1 = b := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [← hb]
  conv_rhs => rw [← hb]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, haxis]

open PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.AngularMomentumRepresentation

private theorem magneticBasis_repr_v (d : ℕ) (i j : Fin (d + 1)) :
    (magneticBasis d).repr (StandardSl2Module.v (K := ℂ) j) i =
      if i = j then (Real.sqrt (normSq d j) : ℂ) else 0 := by
  have hs : (Real.sqrt (normSq d j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ j.isLt)))
  have hv : StandardSl2Module.v (K := ℂ) j =
      (Real.sqrt (normSq d j) : ℂ) • magneticBasis d j := by
    rw [magneticBasis_apply, smul_smul, mul_inv_cancel₀ hs, one_smul]
    rfl
  rw [hv, map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h]

private theorem sqrt_normSq_succ_cast (d a : ℕ) :
    (Real.sqrt (normSq d (a + 1)) : ℂ) =
      (Real.sqrt (normSq d a) : ℂ) * (Real.sqrt ((a + 1) * (d - a) : ℕ) : ℂ) := by
  rw [normSq_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

private theorem toMatrix_rhoE (d : ℕ) :
    LinearMap.toMatrix (magneticBasis d) (magneticBasis d) ρE = loweringMatrix d := by
  ext i j
  rw [LinearMap.toMatrix_apply, loweringMatrix_apply, magneticBasis_apply]
  change (magneticBasis d).repr ((ρE : Module.End ℂ (StandardSl2Module ℂ d))
    (_ • StandardSl2Module.v j)) i = _
  rw [map_smul]
  by_cases hj : 0 < (j : ℕ)
  · rw [ρE_v_pos j hj, map_smul, map_smul, smul_apply, smul_apply,
      magneticBasis_repr_v]
    have he : i = (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (d + 1)) ↔
        (i : ℕ) + 1 = j := by simp only [Fin.ext_iff]; omega
    rw [if_congr he rfl rfl]
    split_ifs with hij
    · have hcast : (Real.sqrt (normSq d j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ j.isLt)))
      simp only [smul_eq_mul]
      have hsub : d - (j : ℕ) + 1 = d - i := by have := j.isLt; omega
      have hratio : (Real.sqrt (normSq d j) : ℂ) =
          (Real.sqrt (normSq d i) : ℂ) * (Real.sqrt ((j : ℕ) * (d - i) : ℕ) : ℂ) := by
        rw [← hij, sqrt_normSq_succ_cast]
      have hq : (Real.sqrt ((j : ℕ) * (d - i) : ℕ) : ℂ) ^ 2 =
          ((j : ℕ) * (d - i) : ℕ) := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg ((j : ℕ) * (d - i)))
      have hcoef : (((j : ℕ) : ℂ) * (d - ((j : ℕ) : ℂ) + 1)) =
          (Real.sqrt ((j : ℕ) * (d - i) : ℕ) : ℂ) ^ 2 := by
        rw [hq, Nat.cast_mul, Nat.cast_sub (by have := i.isLt; omega)]
        have hij' : ((i : ℕ) : ℂ) + 1 = ((j : ℕ) : ℂ) := by exact_mod_cast hij
        rw [← hij']
        ring
      have hprev : (j : ℕ) - 1 = i := by omega
      rw [hcoef, hprev]
      push_cast at hratio ⊢
      calc
        _ = (Real.sqrt (normSq d j) : ℂ)⁻¹ *
            ((Real.sqrt (normSq d j) : ℂ) * (Real.sqrt ((j : ℕ) * (d - i) : ℕ) : ℂ)) := by
          push_cast
          rw [hratio]
          ring
        _ = _ := by
          rw [← mul_assoc, inv_mul_cancel₀ hcast, one_mul]
          exact_mod_cast congrArg (fun t : ℕ ↦ Real.sqrt (j.val * t : ℕ)) hsub.symm
    · simp
  · have hj0 : j = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos hj)
    subst j
    have hzero : (ρE : Module.End ℂ (StandardSl2Module ℂ d)) (StandardSl2Module.v 0) = 0 :=
      ρE_v_zero
    rw [hzero, smul_zero, map_zero]
    simp

private theorem toMatrix_rhoF (d : ℕ) :
    LinearMap.toMatrix (magneticBasis d) (magneticBasis d) ρF = raisingMatrix d := by
  ext i j
  rw [LinearMap.toMatrix_apply, raisingMatrix_apply, magneticBasis_apply]
  change (magneticBasis d).repr ((ρF : Module.End ℂ (StandardSl2Module ℂ d))
    (_ • StandardSl2Module.v j)) i = _
  rw [map_smul]
  by_cases hj : (j : ℕ) < d
  · rw [ρF_v_lt j hj, map_smul, smul_apply, magneticBasis_repr_v]
    simp only [Fin.ext_iff]
    split_ifs
    · have hs : (Real.sqrt (normSq d j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos hj.le))
      rw [sqrt_normSq_succ_cast, mul_comm ((j : ℕ) + 1), smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hs, one_mul]
      push_cast
      rfl
    · simp
  · have hlast : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
    subst j
    rw [ρF_v_last, smul_zero, map_zero, ite_eq_right (by have := i.isLt; simp; omega)]
    simp

private theorem generatorDerivative_single_eq (d : ℕ) (i : Fin 3) :
    generatorDerivative d (Pi.single i 1) = I •
      LinearMap.toMatrix (magneticBasis d) (magneticBasis d)
        ((standard d).Jalong (Pi.single i 1)) := by
  rw [generatorDerivative_single]
  have hl : (loweringMatrix d).submatrix Fin.rev Fin.rev = raisingMatrix d := by
    rw [loweringMatrix_eq_submatrix]
    ext a b
    simp
  have hr : (raisingMatrix d).submatrix Fin.rev Fin.rev = loweringMatrix d :=
    (loweringMatrix_eq_submatrix d).symm
  fin_cases i
  · change (lieMatrixX d).submatrix Fin.rev Fin.rev =
      I • LinearMap.toMatrix (magneticBasis d) (magneticBasis d)
        ((standard d).Jalong (Pi.single 0 1))
    rw [Jalong_single_zero, show (standard d).Jx = stdJx d from rfl, stdJx,
      map_smul, map_add, toMatrix_rhoE, toMatrix_rhoF, lieMatrixX_eq]
    change (I / 2) • ((loweringMatrix d).submatrix Fin.rev Fin.rev +
      (raisingMatrix d).submatrix Fin.rev Fin.rev) = _
    rw [hl, hr, add_comm (raisingMatrix d) (loweringMatrix d), smul_smul, mul_one_div]
  · change (lieMatrixY d).submatrix Fin.rev Fin.rev =
      I • LinearMap.toMatrix (magneticBasis d) (magneticBasis d)
        ((standard d).Jalong (Pi.single 1 1))
    rw [Jalong_single_one, show (standard d).Jy = stdJy d from rfl, stdJy,
      map_smul, map_sub, toMatrix_rhoE, toMatrix_rhoF, lieMatrixY_eq]
    change (1 / 2 : ℂ) • ((raisingMatrix d).submatrix Fin.rev Fin.rev -
      (loweringMatrix d).submatrix Fin.rev Fin.rev) = _
    rw [hl, hr, smul_smul]
    congr 1
    rw [← mul_div_assoc, mul_neg, I_mul_I, neg_neg]
  · change (lieMatrixZ d).submatrix Fin.rev Fin.rev =
      I • LinearMap.toMatrix (magneticBasis d) (magneticBasis d)
        ((standard d).Jalong (Pi.single 2 1))
    rw [Jalong_single_two, standard_Jz, map_smul, smul_smul]
    ext a b
    rw [submatrix_apply, lieMatrixZ_def, diagonal_apply, Matrix.smul_apply,
      LinearMap.toMatrix_apply, magneticBasis_apply, map_smul]
    change _ = _ * (magneticBasis d).repr (_ • (ρH : Module.End ℂ
      (StandardSl2Module ℂ d)) (StandardSl2Module.v b)) a
    rw [ρH_v]
    simp only [map_smul, smul_apply, magneticBasis_repr_v, Fin.rev_inj, smul_eq_mul]
    split_ifs with he
    · subst a
      have hb := b.isLt
      have hrev : (Fin.rev b : ℕ) = d - b := by simp [Fin.val_rev]
      have hs : (Real.sqrt (normSq d b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ hb)))
      rw [magneticWeight_def, hrev, Nat.cast_sub (Nat.le_of_lt_succ hb)]
      push_cast
      field_simp
      ring
    · simp

private theorem generatorDerivative_eq (d : ℕ) (b : Fin 3 → ℝ) :
    generatorDerivative d b = I • LinearMap.toMatrix (magneticBasis d) (magneticBasis d)
      ((standard d).Jalong b) := by
  have h : b = b 0 • Pi.single 0 1 + b 1 • Pi.single 1 1 + b 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  simp only [generatorDerivative_single_eq, Jalong_single_zero, Jalong_single_one,
    Jalong_single_two]
  rw [Jalong_def]
  simp only [map_add, map_smul, smul_add, smul_comm (I : ℂ)]
  rfl

/-- Conjugation by the integer-spin magnetic matrix takes the generator along an axis to
the generator along the rotated axis. -/
theorem magneticRotation_Jalong (J : ℕ) (g : specialOrthogonalGroup (Fin 3) ℝ)
    (b : Fin 3 → ℝ) :
    Unitary.conjStarAlgAut ℂ _ (magneticRotation J g)
        (LinearMap.toMatrix (magneticBasis (2 * J)) (magneticBasis (2 * J))
          ((standard (2 * J)).Jalong b)) =
      LinearMap.toMatrix (magneticBasis (2 * J)) (magneticBasis (2 * J))
        ((standard (2 * J)).Jalong (g.val *ᵥ b)) := by
  obtain ⟨g, rfl⟩ := toSO3_surjective g
  simpa only [generatorDerivative_eq, map_smul, smul_right_inj I_ne_zero] using
    magneticRotation_generatorDerivative J g b

end Generators

end EpsilonEridani
