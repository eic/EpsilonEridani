/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.CliffordAlgebraExtensions
public import Physlib.Relativity.Fermions.Dirac.Slash
public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm
import EpsilonEridani.Mathematics.Algebra.Ring.Regular
import PhyslibAlpha.Mathematics.LeviCivita.Basic
import TauCeti.Algebra.Ring.Commute

/-!
# Chirality, Dirac slash traces, and spin reflections

The chirality matrix anticommutes with a slash and commutes with the product of two slashes.
Two slashes between opposite chiral projectors give zero.
The trace of four slashes with a chirality insertion is expressed in terms of the
Minkowski volume form, using the existing four-slash trace identity and PhyslibAlpha's
`sum_leviCivitaSymbol_mul_prod`. With the slash convention of
`spaceTime.γ.Slash.slash` and the volume form normalized by ε₀₁₂₃ = −1,
the coefficient is `4 i`.

These identities are used in massless chiral-current spin traces. We also relate the
upper-component slash in `spaceTime.γ.Slash` to Physlib’s lowered-component slash by
similarity, so the trace identities apply in the latter convention as well.

The spin tensor times `i` is half the commutator of two slashes in reverse order
(`I_smul_endEquivMatrix_sigmaMatrix`). The lowered-index slash is linear, so it takes negations
and differences to negations and differences (`diracSlash_neg`, `diracSlash_sub`).

Lowered-component slashes of orthogonal vectors anticommute. For a non-null vector `e`,
the spin-reflection matrix `/e γ⁵` is invertible and commutes with the slash of any vector
orthogonal to `e`. These identities determine reflection parity for massive Dirac structures.
Matrices of opposite reflection parity can sum to zero only when both vanish.

See Peskin and Schroeder, *An Introduction to Quantum Field Theory*, §5.1.
-/

public section

noncomputable section

namespace EpsilonEridani

open spaceTime spaceTime.γ.Slash Lorentz Complex Matrix

/-- The slash coordinates are the Lorentz vector components reindexed by `finSumFinEquiv`
and coerced to `ℂ`. -/
theorem coord_eq_apply_finSumFinEquiv_symm (v : Vector 3) (i : Fin 4) :
    coord v i = (v (finSumFinEquiv.symm i) : ℂ) := by
  rw [finSumFinEquiv_symm_fin_one_fin_three_eq_cons, coord]
  fin_cases i <;> rfl

/-- The chirality matrix anticommutes with every slashed Lorentz vector. -/
theorem gamma5_mul_slash (a : Vector 3) : γ5 * slash a = -(slash a * γ5) := by
  simp only [slash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    spaceTime.γ5_mul_γ, smul_neg, Finset.sum_neg_distrib]

/-- The chirality matrix commutes with an even product of two slashes. -/
theorem gamma5_mul_slash_mul_slash (a b : Vector 3) :
    γ5 * (slash a * slash b) = (slash a * slash b) * γ5 := by
  rw [← mul_assoc, gamma5_mul_slash, neg_mul, mul_assoc, gamma5_mul_slash, mul_neg, neg_neg,
    mul_assoc]

/-- Two slashes preserve chirality, so projection onto opposite chiralities gives zero. -/
@[simp]
theorem rightChiralProjector_mul_slash_mul_slash_mul_leftChiralProjector_eq_zero
    (k v : Vector 3) :
    rightChiralProjector * (slash k * slash v * leftChiralProjector) = 0 := by
  have hc : rightChiralProjector * (slash k * slash v) =
      (slash k * slash v) * rightChiralProjector := by
    rw [rightChiralProjector_eq]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
      gamma5_mul_slash_mul_slash]
  rw [← mul_assoc, hc, mul_rightChiralProjector_mul_leftChiralProjector]

/-- For a purely left-handed charged-current vertex, the right-handed incoming fermion
trace vanishes. The unit-normalized vertex is `(slash v) P_L`. -/
theorem trace_rightChiralProjector_mul_slash_mul_leftChiralProjector_eq_zero
    (k k' v w : Vector 3) :
    Matrix.trace (rightChiralProjector * (slash k * slash v * leftChiralProjector) *
      (slash k' * slash w * leftChiralProjector)) = 0 := by
  simp

/-- The trace of four slashes with a chirality insertion is `4 i ε(a,b,c,d)` for the
Minkowski volume form in the convention ε₀₁₂₃ = −1. -/
theorem gamma5_slash_mul_slash_mul_slash_mul_slash_trace_eq_volumeForm
    (a b c d : Vector 3) :
    Matrix.trace (γ5 * slash a * slash b * slash c * slash d) =
      4 * I * (minkowskiVolumeForm ![a, b, c, d] : ℂ) := by
  rw [spaceTime.γ.Trace.gamma5_slash_mul_slash_mul_slash_mul_slash_trace,
    minkowskiVolumeForm_apply, ofReal_neg]
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => coord (![a, b, c, d] i) j
  have h := sum_leviCivitaSymbol_mul_prod M id
  rw [leviCivitaSymbol_id, Int.cast_one, mul_one] at h
  have hdet : M.det =
      (Matrix.det (Matrix.of fun i j => (![a, b, c, d] j) (finSumFinEquiv.symm i)) : ℝ) := by
    let R : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => (![a, b, c, d] j) (finSumFinEquiv.symm i)
    have hR : Mᵀ = Complex.ofRealHom.mapMatrix R := by
      ext i j
      simpa only [M, R, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Complex.ofRealHom_eq_coe] using
        coord_eq_apply_finSumFinEquiv_symm (![a, b, c, d] j) i
    rw [← Matrix.det_transpose M, hR]
    exact (Complex.ofRealHom.map_det R).symm
  rw [hdet] at h
  rw [← h]
  -- Expand the sum over four-tuples by separating out each successive coordinate.
  simp_rw [← (Fin.consEquiv (fun _ : Fin 4 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 3 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 2 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp only [Fintype.sum_unique, Fin.prod_univ_four, M, Matrix.of_apply, id_eq, Fin.cons_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  -- The empty tail has no entries.
  rw [mul_neg, ← neg_mul, ← neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [← mul_assoc]
  rfl

/-! ### Traces in the lowered-index slash convention -/

/-- Physlib's slash contracts the lowered components of a vector. Conjugation by `γ⁰`
relates it to `spaceTime.γ.Slash.slash`, which contracts the upper components. -/
theorem diracSlash_eq_gamma0_mul_slash_mul_gamma0 (v : Vector 3) :
    Fermion.Dirac.Slash.slash v = γ0 * slash v * γ0 := by
  rw [Fermion.Dirac.Slash.slash_eq_sum, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one, Fin.sum_univ_three, slash, Fin.sum_univ_four, coord,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    γ_zero, γ_one, γ_two, γ_three, minkowskiMatrix.inl_0_inl_0,
    minkowskiMatrix.inr_i_inr_i, one_mul, neg_one_mul, Complex.ofReal_neg]
  -- The four summands are the four gamma matrices in the Dirac representation.
  rw [← spaceTime.γ0, ← spaceTime.γ1, ← spaceTime.γ2, ← spaceTime.γ3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spaceTime.γ0_eq, spaceTime.γ1_eq, spaceTime.γ2_eq, spaceTime.γ3_eq,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- In a product of slashes the intermediate time gammas cancel. -/
theorem diracSlashProd_eq_gamma0_mul_slashProd_mul_gamma0 (vs : List (Vector 3)) :
    Fermion.Dirac.Slash.slashProd vs = γ0 * slashProd vs * γ0 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [Fermion.Dirac.Slash.slashProd_cons, slashProd_cons,
      diracSlash_eq_gamma0_mul_slash_mul_gamma0, ih]
    simp only [mul_assoc, ← mul_assoc γ0 γ0, γ0_mul_γ0, one_mul]

/-- Traces of slash products agree in the two conventions, by similarity. -/
theorem trace_diracSlashProd (vs : List (Vector 3)) :
    trace (Fermion.Dirac.Slash.slashProd vs) = trace (slashProd vs) := by
  rw [diracSlashProd_eq_gamma0_mul_slashProd_mul_gamma0, trace_mul_cycle]
  simp

/-- A lowered-index slash is fixed by the Dirac adjoint. -/
@[simp]
theorem diracBar_diracSlash (v : Vector 3) :
    diracBar (Fermion.Dirac.Slash.slash v) = Fermion.Dirac.Slash.slash v := by
  rw [diracSlash_eq_gamma0_mul_slash_mul_gamma0]
  simp only [diracBar_mul, ← γ_zero, diracBar_γ]
  have h : diracBar (slash v) = slash v := by
    simp only [slash, Fin.sum_univ_four, diracBar_add, diracBar_smul, diracBar_γ]
    simp [coord]
  rw [h, mul_assoc]

/-- The lowered-index slash of a negated vector is the negated slash. -/
@[simp]
theorem diracSlash_neg (v : Vector 3) :
    Fermion.Dirac.Slash.slash (-v) = -Fermion.Dirac.Slash.slash v := by
  rw [← Fermion.Dirac.Slash.slashLinear_apply, map_neg, Fermion.Dirac.Slash.slashLinear_apply]

/-- The lowered-index slash of a difference is the difference of the slashes. -/
@[simp]
theorem diracSlash_sub (v w : Vector 3) :
    Fermion.Dirac.Slash.slash (v - w) =
      Fermion.Dirac.Slash.slash v - Fermion.Dirac.Slash.slash w := by
  simp only [← Fermion.Dirac.Slash.slashLinear_apply, map_sub]

/-- Chirality anticommutes with the lowered-index Dirac slash. -/
theorem gamma5_mul_diracSlash (v : Vector 3) :
    γ5 * Fermion.Dirac.Slash.slash v = -(Fermion.Dirac.Slash.slash v * γ5) := by
  rw [γ5_eq_endEquivMatrix, Fermion.Dirac.Slash.slash, ← map_mul, ← map_mul,
    Fermion.Dirac.gamma5_mul_gammaMatrix, map_neg]

open scoped Lorentz.Vector

/-- The anticommutator of the lowered-index slashes is twice the Minkowski pairing. -/
theorem diracSlash_anticomm (v w : Vector 3) :
    Fermion.Dirac.Slash.slash v * Fermion.Dirac.Slash.slash w +
      Fermion.Dirac.Slash.slash w * Fermion.Dirac.Slash.slash v =
        (2 * (⟪v, w⟫ₘ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := congrArg Fermion.Dirac.endEquivMatrix (Fermion.Dirac.gammaMatrix_anticomm v w)
  simpa only [Fermion.Dirac.Slash.slash, map_add, map_mul, map_one, map_smul,
    ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

/-- The lowered-index slashes of Minkowski-orthogonal vectors anticommute. -/
theorem diracSlash_mul_diracSlash_eq_neg_mul_of_minkowskiProduct_eq_zero
    {v w : Vector 3} (h : ⟪v, w⟫ₘ = 0) :
    Fermion.Dirac.Slash.slash v * Fermion.Dirac.Slash.slash w =
      -(Fermion.Dirac.Slash.slash w * Fermion.Dirac.Slash.slash v) := by
  have h' := congrArg Fermion.Dirac.endEquivMatrix
    (Fermion.Dirac.gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero h)
  simpa only [Fermion.Dirac.Slash.slash, map_mul, map_neg] using h'

/-- The square of the lowered-index slash is the Minkowski square. -/
theorem diracSlash_mul_self (v : Vector 3) :
    Fermion.Dirac.Slash.slash v * Fermion.Dirac.Slash.slash v =
      (⟪v, v⟫ₘ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := congrArg Fermion.Dirac.endEquivMatrix (Fermion.Dirac.gammaMatrix_mul_self v)
  simpa only [Fermion.Dirac.Slash.slash, map_mul, map_one, map_smul, ← Complex.coe_smul] using h

/-- The spin representative of reflection normal to `e`, up to normalization, is a unit
for every non-null normal. -/
theorem isUnit_diracSlash_mul_gamma5 {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) :
    IsUnit (Fermion.Dirac.Slash.slash e * γ5) := by
  rw [Fermion.Dirac.Slash.slash, γ5_eq_endEquivMatrix, ← map_mul]
  exact ((Fermion.Dirac.isUnit_gammaMatrix_of_minkowskiProduct_self_ne_zero he).mul
    Fermion.Dirac.isUnit_gamma5).map Fermion.Dirac.endEquivMatrix

local instance : HasUniqueDiv (Matrix (Fin 4) (Fin 4) ℂ) := .of_isTorsionFree ℂ _

/-- If an even matrix and an odd matrix under a spin reflection with non-null normal
sum to zero, both matrices vanish. -/
theorem eq_zero_and_eq_zero_of_reflection_parity {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    {x y : Matrix (Fin 4) (Fin 4) ℂ} (hx : Commute (Fermion.Dirac.Slash.slash e * γ5) x)
    (hy : (Fermion.Dirac.Slash.slash e * γ5) * y = -(y * (Fermion.Dirac.Slash.slash e * γ5)))
    (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have hy' : y * (Fermion.Dirac.Slash.slash e * γ5) =
      -((Fermion.Dirac.Slash.slash e * γ5) * y) := by rw [hy, neg_neg]
  have hsplit := (isUnit_diracSlash_mul_gamma5 he).isRegular.left
    |>.mul_add_eq_zero_iff_of_commute_of_anticommute (Commute.one_left _) hx.symm hy'
  simp only [one_mul] at hsplit
  exact hsplit.mp h

/-- The spin reflection normal to `e` commutes with the slash of a vector orthogonal to `e`. -/
theorem commute_diracSlash_mul_gamma5_diracSlash {e v : Vector 3} (h : ⟪e, v⟫ₘ = 0) :
    Commute (Fermion.Dirac.Slash.slash e * γ5) (Fermion.Dirac.Slash.slash v) :=
  TauCeti.commute_mul_of_mul_eq_neg_mul
    (diracSlash_mul_diracSlash_eq_neg_mul_of_minkowskiProduct_eq_zero h) (gamma5_mul_diracSlash v)

/-- The trace of one lowered-index slash vanishes. -/
@[simp]
theorem trace_diracSlash (v : Vector 3) : trace (Fermion.Dirac.Slash.slash v) = 0 := by
  simpa using trace_diracSlashProd [v]

/-- The trace of two lowered-index slashes is four times their Minkowski pairing. -/
theorem trace_diracSlash_mul_diracSlash (v w : Vector 3) :
    trace (Fermion.Dirac.Slash.slash v * Fermion.Dirac.Slash.slash w) = 4 * (⟪v, w⟫ₘ : ℂ) := by
  simpa [spaceTime.γ.Trace.slash_mul_slash_trace] using trace_diracSlashProd [v, w]

/-- The trace of three lowered-index slashes vanishes. -/
@[simp]
theorem trace_diracSlash_mul_diracSlash_mul_diracSlash (u v w : Vector 3) :
    trace (Fermion.Dirac.Slash.slash u * Fermion.Dirac.Slash.slash v *
      Fermion.Dirac.Slash.slash w) = 0 := by
  simpa [← mul_assoc, spaceTime.γ.Trace.slash_mul_slash_mul_slash_trace] using
    trace_diracSlashProd [u, v, w]

/-- The trace of four lowered-index slashes is the alternating sum of pair contractions. -/
theorem trace_diracSlash_mul_diracSlash_mul_diracSlash_mul_diracSlash (u v w z : Vector 3) :
    trace (Fermion.Dirac.Slash.slash u * Fermion.Dirac.Slash.slash v *
      Fermion.Dirac.Slash.slash w * Fermion.Dirac.Slash.slash z) =
      4 * ((⟪u, v⟫ₘ : ℂ) * ⟪w, z⟫ₘ - (⟪u, w⟫ₘ : ℂ) * ⟪v, z⟫ₘ +
        (⟪u, z⟫ₘ : ℂ) * ⟪v, w⟫ₘ) := by
  simpa [← mul_assoc, spaceTime.γ.Trace.slash_mul_slash_mul_slash_mul_slash_trace] using
    trace_diracSlashProd [u, v, w, z]

/-- The spin tensor in the Dirac representation, times `i`, is half the commutator of the
lowered-index slashes in reverse order, `i σ^{vw} = (/w /v - /v /w) / 2`: the image of
`I_smul_sigmaMatrix` under `Fermion.Dirac.endEquivMatrix`. -/
theorem I_smul_endEquivMatrix_sigmaMatrix (v w : Vector 3) :
    I • Fermion.Dirac.endEquivMatrix (sigmaMatrix v w) =
      (2⁻¹ : ℂ) • (Fermion.Dirac.Slash.slash w * Fermion.Dirac.Slash.slash v -
        Fermion.Dirac.Slash.slash v * Fermion.Dirac.Slash.slash w) := by
  rw [← map_smul, I_smul_sigmaMatrix]
  simp only [map_smul, map_sub, map_mul, Fermion.Dirac.Slash.slash]

end EpsilonEridani
