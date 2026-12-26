/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.MatrixNormal.PDF

/-!
# Gaussian integrals of a positive definite form in several vector variables

Let `A` be a positive definite real matrix indexed by a finite type `ι`, and let `V` be a Euclidean
space of dimension `d`. For a family `b` of vectors of `V`, this file evaluates the Gaussian
integral over families `k : ι → V`,

`∫ k, exp (-∑ i, ∑ j, A i j * ⟪k i, k j⟫ + 2 * ∑ i, ⟪b i, k i⟫) =
  π ^ (card ι * d / 2) * (det A) ^ (-d / 2) * exp (∑ i, ∑ j, A⁻¹ i j * ⟪b i, b j⟫)`.

The quadratic form is that of `A ⊗ 1`, so the determinant enters once for each dimension of `V`.
Integrals of this kind arise in perturbation theory, with one vector variable for each loop
momentum.

## Main results

* `Matrix.IsSymm.sum_mul_inner_sub`: completing the square for a family of vectors.
* `Matrix.PosDef.integrable_exp_neg_sum_mul_inner_add` and
  `Matrix.PosDef.integral_exp_neg_sum_mul_inner_add`: integrability and value of the Gaussian.

The normalisation is that of TauCeti's matrix normal density,
`TauCeti.Probability.integral_matrixNormalPDFReal_eq_one`, read in an orthonormal basis of `V`.
-/

public section

open MeasureTheory Module Real
open scoped RealInnerProductSpace

namespace Matrix

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : Matrix ι ι ℝ}

/-- **Completing the square** for a family of vectors: if `A c = b` for a symmetric matrix `A`, the
quadratic form of `A` at `k - c` is its value at `k` minus twice the pairing of `b` with `k`, up to
the constant `∑ i, ⟪b i, c i⟫`. -/
theorem IsSymm.sum_mul_inner_sub (hA : A.IsSymm) {b c : ι → V} (h : ∀ i, ∑ j, A i j • c j = b i)
    (k : ι → V) :
    ∑ i, ∑ j, A i j * ⟪k i - c i, k j - c j⟫ =
      ∑ i, ∑ j, A i j * ⟪k i, k j⟫ - 2 * ∑ i, ⟪b i, k i⟫ + ∑ i, ⟪b i, c i⟫ := by
  have hb (v : ι → V) : ∑ i, ∑ j, A i j * ⟪v i, c j⟫ = ∑ i, ⟪b i, v i⟫ :=
    Finset.sum_congr rfl fun i _ => by
      simp only [real_inner_comm (v i), ← h i, inner_sum, real_inner_smul_right]
  have hb' : ∑ i, ∑ j, A i j * ⟪c i, k j⟫ = ∑ i, ⟪b i, k i⟫ := by
    rw [Finset.sum_comm, ← hb k]
    simp only [hA.apply, real_inner_comm]
  simp only [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib, hb, hb']
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [DecidableEq ι]

/-- The coordinates of a family of vectors in an orthonormal basis, as a matrix. -/
private noncomputable def coordinates (k : ι → V) : Matrix ι (Fin (finrank ℝ V)) ℝ :=
  Matrix.of fun i => WithLp.ofLp ((stdOrthonormalBasis ℝ V).repr (k i))

omit [Fintype ι] [MeasurableSpace V] [BorelSpace V] [DecidableEq ι] in
private theorem coordinates_sub (k c : ι → V) :
    coordinates (k - c) = coordinates k - coordinates c := by
  ext
  simp [coordinates]

omit [DecidableEq ι] in
private theorem measurePreserving_coordinates :
    MeasurePreserving (coordinates : (ι → V) → Matrix ι (Fin (finrank ℝ V)) ℝ) :=
  (volume_preserving_ofMeasurableEquiv _ _ _).comp <| volume_preserving_pi fun _ =>
    (PiLp.volume_preserving_ofLp _).comp (stdOrthonormalBasis ℝ V).measurePreserving_repr

omit [MeasurableSpace V] [BorelSpace V] [DecidableEq ι] in
private theorem trace_coordinates (A : Matrix ι ι ℝ) (k : ι → V) :
    ((coordinates k)ᵀ * A * coordinates k).trace = ∑ i, ∑ j, A i j * ⟪k i, k j⟫ := by
  have hinner (i j : ι) : ⟪k i, k j⟫ = ∑ a, coordinates k i a * coordinates k j a := by
    rw [← (stdOrthonormalBasis ℝ V).repr.inner_map_map, PiLp.inner_apply]
    simp [coordinates, mul_comm]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hinner,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- The normalising constant of the matrix normal density with row covariance `(2 A)⁻¹` and `d`
independent columns. -/
private theorem matrixNormal_normalization {a : ℝ} (ha : 0 < a) (n d : ℕ) :
    (2 * π) ^ (-((n : ℝ) * d) / 2) * ((2 ^ n * a)⁻¹) ^ (-(d : ℝ) / 2) =
      ((π ^ n / a) ^ (d / 2 : ℝ))⁻¹ := by
  have hexp : -((n : ℝ) * d) / 2 = n * (-(d : ℝ) / 2) := by ring
  rw [hexp, rpow_mul (by positivity), rpow_natCast, ← mul_rpow (by positivity) (by positivity),
    ← rpow_neg (by positivity), ← neg_div]
  congr 1
  rw [mul_pow]
  field_simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gaussian of `A` centred at `c`, in coordinates, is a constant multiple of a matrix normal
density with row covariance `(2 A)⁻¹` and independent columns. -/
private theorem matrixNormalPDFReal_coordinates (hA : A.PosDef) (c k : ι → V) :
    TauCeti.Probability.matrixNormalPDFReal (coordinates c) ((2 : ℝ) • A)⁻¹ 1 (coordinates k) =
      ((π ^ Fintype.card ι / A.det) ^ (finrank ℝ V / 2 : ℝ))⁻¹ *
        rexp (-∑ i, ∑ j, A i j * ⟪k i - c i, k j - c j⟫) := by
  have h2A : ((2 : ℝ) • A).PosDef := hA.smul two_pos
  have htrace : ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ)⁻¹ *
      (coordinates k - coordinates c)ᵀ * ((2 : ℝ) • A)⁻¹⁻¹ *
        (coordinates k - coordinates c)).trace =
      2 * ∑ i, ∑ j, A i j * ⟪k i - c i, k j - c j⟫ := by
    rw [inv_one, Matrix.one_mul, nonsing_inv_nonsing_inv _ h2A.det_pos.ne'.isUnit,
      ← coordinates_sub, trace_coordinates]
    simp [mul_assoc, ← Finset.mul_sum]
  rw [TauCeti.Probability.matrixNormalPDFReal_of_posDef _ _ h2A.inv .one, htrace, det_one,
    one_rpow, mul_one, det_nonsing_inv, Ring.inverse_eq_inv', det_smul, Fintype.card_fin,
    matrixNormal_normalization hA.det_pos]
  congr 2
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The exponent of the Gaussian with linear term `b`, after completing the square. -/
private theorem exp_neg_sum_mul_inner_add_eq (hA : A.PosDef) (b k : ι → V) :
    rexp (-∑ i, ∑ j, A i j * ⟪k i, k j⟫ + 2 * ∑ i, ⟪b i, k i⟫) =
      (π ^ Fintype.card ι / A.det) ^ (finrank ℝ V / 2 : ℝ) *
        rexp (∑ i, ∑ j, A⁻¹ i j * ⟪b i, b j⟫) *
          TauCeti.Probability.matrixNormalPDFReal (coordinates fun i => ∑ j, A⁻¹ i j • b j)
            ((2 : ℝ) • A)⁻¹ 1 (coordinates k) := by
  have hdet := hA.det_pos
  have hsolve (i : ι) : ∑ j, A i j • ∑ l, A⁻¹ j l • b l = b i := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, mul_nonsing_inv _ hdet.ne'.isUnit]
    simp [Matrix.one_apply]
  have hsymm : A.IsSymm := by simpa using hA.isHermitian
  have hconst : (π ^ Fintype.card ι / A.det) ^ (finrank ℝ V / 2 : ℝ) ≠ 0 := by positivity
  rw [matrixNormalPDFReal_coordinates hA, hsymm.sum_mul_inner_sub hsolve, mul_right_comm,
    mul_inv_cancel_left₀ hconst, ← exp_add]
  simp only [inner_sum, real_inner_smul_right]
  congr 1
  ring

omit [DecidableEq ι] in
/-- The Gaussian of a positive definite matrix `A` in the vectors `k i`, with linear term `b`, is
integrable. -/
theorem PosDef.integrable_exp_neg_sum_mul_inner_add (hA : A.PosDef) (b : ι → V) :
    Integrable fun k : ι → V =>
      rexp (-∑ i, ∑ j, A i j * ⟪k i, k j⟫ + 2 * ∑ i, ⟪b i, k i⟫) := by
  classical
  simp only [exp_neg_sum_mul_inner_add_eq hA b]
  exact (measurePreserving_coordinates.integrable_comp_of_integrable
    (TauCeti.Probability.integrable_matrixNormalPDFReal _ _ _)).const_mul _

/-- **The Gaussian integral of a positive definite quadratic form in vector variables.** The
determinant of `A` enters once for each dimension of `V`. -/
theorem PosDef.integral_exp_neg_sum_mul_inner_add (hA : A.PosDef) (b : ι → V) :
    ∫ k : ι → V, rexp (-∑ i, ∑ j, A i j * ⟪k i, k j⟫ + 2 * ∑ i, ⟪b i, k i⟫) =
      (π ^ Fintype.card ι / A.det) ^ (finrank ℝ V / 2 : ℝ) *
        rexp (∑ i, ∑ j, A⁻¹ i j * ⟪b i, b j⟫) := by
  simp only [exp_neg_sum_mul_inner_add_eq hA b]
  have hint := TauCeti.Probability.integral_matrixNormalPDFReal_eq_one
    (coordinates fun i => ∑ j, A⁻¹ i j • b j) (hA.smul (two_pos (α := ℝ))).inv
    (.one : (1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ).PosDef)
  rw [← measurePreserving_coordinates.map_eq, integral_map
    measurePreserving_coordinates.aemeasurable (by fun_prop)] at hint
  rw [integral_const_mul, hint, mul_one]

end Matrix
