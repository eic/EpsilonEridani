/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Unitarity
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Matrix.Cayley
import EpsilonEridani.Mathematics.Analysis.Matrix.Analytic
import EpsilonEridani.Mathematics.Analysis.Matrix.DetOneSub
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Meromorphic.Basic

/-!
# The K-matrix parametrisation of a partial-wave amplitude

Fix a partial wave and a finite set `n` of open two-body channels with phase-space factors `ρ`,
and let `S = 1 + 2 i √ρ T √ρ` be the S-matrix of a T-matrix `T`
(`EpsilonEridani.QFT.Scattering.Amplitude.sMatrix`). The K-matrix parametrisation writes

`T = K (1 - i ρ K)⁻¹`

in terms of a matrix `K` (`kMatrixAmplitude (phaseSpaceMatrix ρ) K`). Its use is that unitarity
becomes a linear condition: for a Hermitian K-matrix, in particular a real symmetric one, and
non-negative phase-space factors, the S-matrix is unitary automatically. Conversely, for positive
phase-space factors, every amplitude with unitary S-matrix for which `1 + i ρ T` is invertible
comes from a unique Hermitian K-matrix, namely `K = T (1 + i ρ T)⁻¹`
(`kMatrixOfAmplitude (phaseSpaceMatrix ρ) T`).

The two maps `K ↦ K (1 - i D K)⁻¹` and `T ↦ T (1 + i D T)⁻¹` and the algebraic identities between
them are stated for an arbitrary complex matrix `D` in place of the phase-space matrix, so that
they apply also at complex energies, where the continued phase-space factors are complex.

The S-matrix of the parametrisation is the Cayley transform `(1 + i K') (1 - i K')⁻¹`
(`Matrix.cayley`) of the rescaled K-matrix `K' = √ρ K √ρ`. For a Hermitian `K` and non-negative
phase-space factors the matrix `1 - i ρ K` is always invertible, so a Hermitian K-matrix gives a
T-matrix at every point of the physical region. This is the real case of
`Matrix.isUnit_det_one_sub_I_smul_diagonal_mul`, which allows complex phase-space factors, zero or
of positive real part, and a `K` of non-negative imaginary part as a quadratic form. When moreover
`K` is invertible, `T⁻¹ = K⁻¹ - i ρ`, which is the form `Im T⁻¹ = -ρ` of unitarity
(`sMatrix_mem_unitaryGroup_iff_isHermitian`) with `K⁻¹ = T⁻¹ + i ρ` as the Hermitian part.

For uncoupled channels, with a diagonal K-matrix, the parametrisation acts entrywise, and the
K-matrix of the elastic amplitude `e^{iδ} sin δ / ρ` of phase shift `δ` is `tan δ / ρ`.

## Main definitions

* `kMatrixAmplitude D K`: the T-matrix `K (1 - i D K)⁻¹` of the K-matrix `K`.
* `kMatrixOfAmplitude D T`: the K-matrix `T (1 + i D T)⁻¹` of the T-matrix `T`.
* `poleKMatrix C sPole g s`: the K-matrix `C + ∑ₐ gₐ gₐ* / (sₐ - s)` with a constant background and
  finitely many bare poles.

## Main results

* `bijOn_kMatrixAmplitude`: the parametrisation is a bijection from the K-matrices with `1 - i D K`
  invertible onto the amplitudes with `1 + i D T` invertible, with inverse `kMatrixOfAmplitude D`
  (`invOn_kMatrixOfAmplitude_kMatrixAmplitude`, `kMatrixOfAmplitude_kMatrixAmplitude`,
  `kMatrixAmplitude_kMatrixOfAmplitude`); in particular the amplitude determines the K-matrix
  (`injOn_kMatrixAmplitude`).
* `inv_kMatrixAmplitude` and `inv_kMatrixOfAmplitude`: `T⁻¹ = K⁻¹ - i D` and `K⁻¹ = T⁻¹ + i D`, for
  `K` and `1 - i D K` (respectively `T` and `1 + i D T`) invertible.
* `kMatrixAmplitude_eq_mul_nonsing_inv`: the amplitudes of one K-matrix at two matrices `D` and
  `D'` are related by `T' = T (1 + i (D - D') T)⁻¹`, for `1 - i D K` invertible.
* `conjTranspose_kMatrixAmplitude`: `Tᴴ` is the amplitude of `Kᴴ` at `-Dᴴ`.
* `mul_kMatrixAmplitude_mul`: factors of the phase-space matrix are absorbed into the K-matrix,
  `H₁ T H₂ = K' (1 - i D K')⁻¹` for `K' = H₁ K H₂` and the amplitude `T` of `K` at `H₂ D H₁`.
* `im_star_dotProduct_poleKMatrix_mulVec`: for a Hermitian background, the imaginary part of the
  pole parametrisation as a quadratic form, which is zero or has the sign of `Im s`.
* `analyticAt_kMatrixAmplitude_apply` and `meromorphicAt_kMatrixAmplitude_apply`: for `D` and `K`
  analytic in a variable `s` the amplitude is analytic where `1 - i D K` is invertible, and for `D`
  and `K` meromorphic it is meromorphic, with no condition on `1 - i D K`.
* `analyticAt_poleKMatrix_apply` and `meromorphicAt_poleKMatrix_apply`: the pole parametrisation is
  analytic away from the bare poles and meromorphic everywhere.
* `isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul`: for Hermitian `K` and `ρ ≥ 0`, `1 - i ρ K` is
  invertible.
* `sMatrix_kMatrixAmplitude`: the S-matrix of `K (1 - i ρ K)⁻¹` is the Cayley transform of
  `√ρ K √ρ`.
* `sMatrix_kMatrixAmplitude_mem_unitaryGroup`: for `ρ ≥ 0`, a Hermitian K-matrix gives a unitary
  S-matrix, and `sMatrix_kMatrixAmplitude_map_ofReal_mem_unitaryGroup` the case of a real
  symmetric K-matrix.
* `isHermitian_kMatrixOfAmplitude_iff`: for Hermitian `D` and `1 + i D T` invertible, the K-matrix
  is Hermitian iff `T - Tᴴ = 2 i Tᴴ D T`; `kMatrixAmplitude_sub_conjTranspose_of_isHermitian` is
  the same relation for the amplitude of a Hermitian K-matrix, and
  `kMatrixAmplitude_sub_conjTranspose` its form `T - Tᴴ = i Tᴴ (D + Dᴴ) T` for any `D`.
* `sMatrix_mem_unitaryGroup_iff_isHermitian_kMatrixOfAmplitude`: for positive phase-space factors
  and `1 + i ρ T` invertible, the S-matrix of `T` is unitary iff its K-matrix `T (1 + i ρ T)⁻¹` is
  Hermitian.
* `kMatrixAmplitude_diagonal` and `kMatrixAmplitude_diagonal_tan`: uncoupled channels, and the
  K-matrix `tan δ / ρ` of a phase shift.

## References

* I. J. R. Aitchison, "The K-matrix formalism for overlapping resonances", *Nucl. Phys.* A189
  (1972) 417.
* S. U. Chung, J. Brose, R. Hackmann, E. Klempt, S. Spanier and C. Strassburger, "Partial wave
  analysis in K-matrix formalism", *Ann. Phys. (Leipzig)* 4 (1995) 404.
-/

public section

namespace EpsilonEridani.QFT.Scattering.Amplitude

open Complex ComplexConjugate Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The amplitude of a K-matrix and the K-matrix of an amplitude -/

/-- The partial-wave T-matrix `K (1 - i D K)⁻¹` of the K-matrix `K`. For the open channels `n`,
`D` is the phase-space matrix `phaseSpaceMatrix ρ`; then for a Hermitian `K` and non-negative
phase-space factors the S-matrix is unitary (`sMatrix_kMatrixAmplitude_mem_unitaryGroup`). A
complex `D` covers the continuation to complex energies. -/
noncomputable def kMatrixAmplitude (D K : Matrix n n ℂ) : Matrix n n ℂ :=
  K * (1 - I • (D * K))⁻¹

theorem kMatrixAmplitude_def (D K : Matrix n n ℂ) :
    kMatrixAmplitude D K = K * (1 - I • (D * K))⁻¹ :=
  (rfl)

@[simp]
theorem kMatrixAmplitude_zero (D : Matrix n n ℂ) : kMatrixAmplitude D 0 = 0 := by
  simp [kMatrixAmplitude_def]

/-- The K-matrix `T (1 + i D T)⁻¹` of the partial-wave T-matrix `T`, inverting `kMatrixAmplitude`
(`kMatrixOfAmplitude_kMatrixAmplitude`, `kMatrixAmplitude_kMatrixOfAmplitude`); it is the
parametrisation itself at `-D` (`kMatrixOfAmplitude_eq_kMatrixAmplitude_neg`). For the open
channels `n`, `D` is the phase-space matrix `phaseSpaceMatrix ρ`; then for positive phase-space
factors and `1 + i ρ T` invertible, the S-matrix of `T` is unitary iff this K-matrix is Hermitian
(`sMatrix_mem_unitaryGroup_iff_isHermitian_kMatrixOfAmplitude`). -/
noncomputable def kMatrixOfAmplitude (D T : Matrix n n ℂ) : Matrix n n ℂ :=
  T * (1 + I • (D * T))⁻¹

theorem kMatrixOfAmplitude_def (D T : Matrix n n ℂ) :
    kMatrixOfAmplitude D T = T * (1 + I • (D * T))⁻¹ :=
  (rfl)

private theorem one_sub_I_smul_neg_mul (D X : Matrix n n ℂ) :
    1 - I • (-D * X) = 1 + I • (D * X) := by
  rw [neg_mul, smul_neg, sub_neg_eq_add]

private theorem one_add_I_smul_neg_mul (D X : Matrix n n ℂ) :
    1 + I • (-D * X) = 1 - I • (D * X) := by
  rw [neg_mul, smul_neg, ← sub_eq_add_neg]

/-- The inverse map `T ↦ T (1 + i D T)⁻¹` is the K-matrix parametrisation at `-D`, so each of its
properties is that of `kMatrixAmplitude` at `-D`. -/
theorem kMatrixOfAmplitude_eq_kMatrixAmplitude_neg (D : Matrix n n ℂ) :
    kMatrixOfAmplitude D = kMatrixAmplitude (-D) := by
  funext T
  rw [kMatrixOfAmplitude_def, kMatrixAmplitude_def, one_sub_I_smul_neg_mul]

@[simp]
theorem kMatrixOfAmplitude_zero (D : Matrix n n ℂ) : kMatrixOfAmplitude D 0 = 0 := by
  rw [kMatrixOfAmplitude_eq_kMatrixAmplitude_neg, kMatrixAmplitude_zero]

/-- Where `1 - i D K` is invertible, the amplitude is characterised by
`T (1 - i D K) = K`. -/
theorem kMatrixAmplitude_mul_one_sub_I_smul {D K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (D * K)).det) :
    kMatrixAmplitude D K * (1 - I • (D * K)) = K := by
  rw [kMatrixAmplitude_def]
  exact nonsing_inv_mul_cancel_right _ K hK

/-- Where `1 + i D T` is invertible, the K-matrix is characterised by
`K (1 + i D T) = T`. -/
theorem kMatrixOfAmplitude_mul_one_add_I_smul {D T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (D * T)).det) :
    kMatrixOfAmplitude D T * (1 + I • (D * T)) = T := by
  rw [← one_sub_I_smul_neg_mul] at hT ⊢
  rw [kMatrixOfAmplitude_eq_kMatrixAmplitude_neg]
  exact kMatrixAmplitude_mul_one_sub_I_smul hT

/-- Where `1 - i D K` is invertible, `1 + i D T = (1 - i D K)⁻¹` for the amplitude
`T = K (1 - i D K)⁻¹`. -/
theorem one_add_I_smul_mul_kMatrixAmplitude {D K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (D * K)).det) :
    1 + I • (D * kMatrixAmplitude D K) = (1 - I • (D * K))⁻¹ := by
  -- `1 + M (1 - M)⁻¹ = (1 - M)⁻¹` for `M = i D K`.
  rw [kMatrixAmplitude_def, ← Matrix.mul_assoc, ← Matrix.smul_mul,
    one_add_mul_nonsing_inv_one_sub hK]

/-- Where `1 + i D T` is invertible, `1 - i D K = (1 + i D T)⁻¹` for the K-matrix
`K = T (1 + i D T)⁻¹`. -/
theorem one_sub_I_smul_mul_kMatrixOfAmplitude {D T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (D * T)).det) :
    1 - I • (D * kMatrixOfAmplitude D T) = (1 + I • (D * T))⁻¹ := by
  rw [← one_sub_I_smul_neg_mul] at hT
  rw [kMatrixOfAmplitude_eq_kMatrixAmplitude_neg, ← one_add_I_smul_neg_mul,
    ← one_sub_I_smul_neg_mul D T]
  exact one_add_I_smul_mul_kMatrixAmplitude hT

/-- Where `1 - i D K` is invertible, so is `1 + i D T` for the amplitude `T = K (1 - i D K)⁻¹`. -/
theorem isUnit_det_one_add_I_smul_mul_kMatrixAmplitude {D K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (D * K)).det) :
    IsUnit (1 + I • (D * kMatrixAmplitude D K)).det := by
  rw [one_add_I_smul_mul_kMatrixAmplitude hK]
  exact isUnit_nonsing_inv_det _ hK

/-- Where `1 + i D T` is invertible, so is `1 - i D K` for the K-matrix `K = T (1 + i D T)⁻¹`. -/
theorem isUnit_det_one_sub_I_smul_mul_kMatrixOfAmplitude {D T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (D * T)).det) :
    IsUnit (1 - I • (D * kMatrixOfAmplitude D T)).det := by
  rw [← one_sub_I_smul_neg_mul] at hT
  rw [kMatrixOfAmplitude_eq_kMatrixAmplitude_neg, ← one_add_I_smul_neg_mul]
  exact isUnit_det_one_add_I_smul_mul_kMatrixAmplitude hT

/-- **The inverse amplitude.** For an invertible K-matrix with `1 - i D K` invertible,
`T⁻¹ = K⁻¹ - i D`. -/
theorem inv_kMatrixAmplitude {D K : Matrix n n ℂ} (hK : IsUnit K.det)
    (hA : IsUnit (1 - I • (D * K)).det) :
    (kMatrixAmplitude D K)⁻¹ = K⁻¹ - I • D := by
  -- `T⁻¹ = (1 - i D K) K⁻¹`, and `D K K⁻¹ = D`.
  rw [kMatrixAmplitude_def, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hA]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    mul_nonsing_inv _ hK, Matrix.mul_one]

/-- **The inverse K-matrix.** For an invertible amplitude with `1 + i D T` invertible,
`K⁻¹ = T⁻¹ + i D`. -/
theorem inv_kMatrixOfAmplitude {D T : Matrix n n ℂ} (hT : IsUnit T.det)
    (hB : IsUnit (1 + I • (D * T)).det) :
    (kMatrixOfAmplitude D T)⁻¹ = T⁻¹ + I • D := by
  rw [← one_sub_I_smul_neg_mul] at hB
  rw [kMatrixOfAmplitude_eq_kMatrixAmplitude_neg, inv_kMatrixAmplitude hT hB, smul_neg,
    sub_neg_eq_add]

/-- **The K-matrix is determined by the amplitude.** Where `1 - i D K` is invertible,
`K = T (1 + i D T)⁻¹` for the amplitude `T = K (1 - i D K)⁻¹`. -/
theorem kMatrixOfAmplitude_kMatrixAmplitude {D K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (D * K)).det) :
    kMatrixOfAmplitude D (kMatrixAmplitude D K) = K := by
  rw [kMatrixOfAmplitude_def, one_add_I_smul_mul_kMatrixAmplitude hK,
    nonsing_inv_nonsing_inv _ hK, kMatrixAmplitude_mul_one_sub_I_smul hK]

/-- **Every amplitude with `1 + i D T` invertible has a K-matrix**, namely `T (1 + i D T)⁻¹`. -/
theorem kMatrixAmplitude_kMatrixOfAmplitude {D T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (D * T)).det) :
    kMatrixAmplitude D (kMatrixOfAmplitude D T) = T := by
  -- This is `kMatrixOfAmplitude_kMatrixAmplitude` at `-D`, as `kMatrixOfAmplitude (-D)` is
  -- `kMatrixAmplitude D`.
  rw [← one_sub_I_smul_neg_mul] at hT
  have h := kMatrixOfAmplitude_kMatrixAmplitude hT
  rwa [kMatrixOfAmplitude_eq_kMatrixAmplitude_neg, neg_neg,
    ← kMatrixOfAmplitude_eq_kMatrixAmplitude_neg] at h

/-- The K-matrix parametrisation and its inverse are inverse to each other on the K-matrices with
`1 - i D K` invertible and the amplitudes with `1 + i D T` invertible. -/
theorem invOn_kMatrixOfAmplitude_kMatrixAmplitude (D : Matrix n n ℂ) :
    Set.InvOn (kMatrixOfAmplitude D) (kMatrixAmplitude D) {K | IsUnit (1 - I • (D * K)).det}
      {T | IsUnit (1 + I • (D * T)).det} :=
  ⟨fun _ hK ↦ kMatrixOfAmplitude_kMatrixAmplitude hK,
    fun _ hT ↦ kMatrixAmplitude_kMatrixOfAmplitude hT⟩

/-- The K-matrix parametrisation is a bijection from the K-matrices with `1 - i D K` invertible
onto the amplitudes with `1 + i D T` invertible, with inverse `kMatrixOfAmplitude D`. -/
theorem bijOn_kMatrixAmplitude (D : Matrix n n ℂ) :
    Set.BijOn (kMatrixAmplitude D) {K | IsUnit (1 - I • (D * K)).det}
      {T | IsUnit (1 + I • (D * T)).det} :=
  (invOn_kMatrixOfAmplitude_kMatrixAmplitude D).bijOn
    (fun _ hK ↦ isUnit_det_one_add_I_smul_mul_kMatrixAmplitude hK)
    (fun _ hT ↦ isUnit_det_one_sub_I_smul_mul_kMatrixOfAmplitude hT)

/-- The K-matrix is determined by its amplitude, among the K-matrices with `1 - i D K` invertible;
by `isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul` these include every Hermitian `K` when `D` is
the phase-space matrix of non-negative phase-space factors. -/
theorem injOn_kMatrixAmplitude (D : Matrix n n ℂ) :
    Set.InjOn (kMatrixAmplitude D) {K | IsUnit (1 - I • (D * K)).det} :=
  (bijOn_kMatrixAmplitude D).injOn

/-- **Factors of the phase-space matrix are absorbed into the K-matrix.** If `T` is the amplitude of
`K` at `H₂ D H₁`, then `H₁ T H₂` is the amplitude of `H₁ K H₂` at `D`, for rectangular `H₁` and
`H₂`. For diagonal `D` and `H₁ = H₂ = √h` this moves a weight `h` of the phase-space factors, which
may depend on the energy, into the K-matrix. -/
theorem mul_kMatrixAmplitude_mul {m : Type*} [Fintype m] [DecidableEq m] (D : Matrix m m ℂ)
    (H₁ : Matrix m n ℂ) (H₂ : Matrix n m ℂ) (K : Matrix n n ℂ) :
    H₁ * kMatrixAmplitude (H₂ * D * H₁) K * H₂ = kMatrixAmplitude D (H₁ * K * H₂) := by
  -- `A H₂ = H₂ B` for `A = 1 - i H₂ D H₁ K` and `B = 1 - i D H₁ K H₂`, invertible together.
  have hdet : (1 - I • (H₂ * D * H₁ * K)).det = (1 - I • (D * (H₁ * K * H₂))).det := by
    have h := det_one_sub_mul_comm H₂ (I • (D * H₁ * K))
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using h
  have hinv : (1 - I • (H₂ * D * H₁ * K))⁻¹ * H₂ = H₂ * (1 - I • (D * (H₁ * K * H₂)))⁻¹ :=
    nonsing_inv_mul_eq_mul_nonsing_inv_of_mul_eq_mul (by rw [hdet]) (by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc])
  simp only [kMatrixAmplitude_def, Matrix.mul_assoc] at hinv ⊢
  rw [hinv]

/-- **One K-matrix at two phase-space matrices.** The amplitudes `T = K (1 - i D K)⁻¹` and
`T' = K (1 - i D' K)⁻¹` of the same K-matrix are related by `T' = T (1 + i (D - D') T)⁻¹`, wherever
`1 - i D K` is invertible. The K-matrix has dropped out of the relation. -/
theorem kMatrixAmplitude_eq_mul_nonsing_inv {D K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (D * K)).det) (D' : Matrix n n ℂ) :
    kMatrixAmplitude D' K =
      kMatrixAmplitude D K * (1 + I • ((D - D') * kMatrixAmplitude D K))⁻¹ := by
  -- `1 + i (D - D') T = (1 - i D' K) (1 - i D K)⁻¹`.
  have h : 1 + I • ((D - D') * kMatrixAmplitude D K) =
      (1 - I • (D' * K)) * (1 - I • (D * K))⁻¹ := by
    rw [Matrix.sub_mul, smul_sub, ← add_sub_assoc, one_add_I_smul_mul_kMatrixAmplitude hK,
      kMatrixAmplitude_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hK, ← Matrix.mul_assoc,
    kMatrixAmplitude_mul_one_sub_I_smul hK, kMatrixAmplitude_def]

/-- The conjugate transpose of the amplitude of `K` at `D` is the amplitude of `Kᴴ` at `-Dᴴ`. -/
theorem conjTranspose_kMatrixAmplitude (D K : Matrix n n ℂ) :
    (kMatrixAmplitude D K)ᴴ = kMatrixAmplitude (-Dᴴ) Kᴴ := by
  have h : (1 - I • (D * K))ᴴ = 1 + I • (Kᴴ * Dᴴ) := by
    simp [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]
  have hdet : (1 + I • (Kᴴ * Dᴴ)).det = (1 + I • (Dᴴ * Kᴴ)).det := by
    rw [← Matrix.mul_smul, det_one_add_mul_comm, Matrix.smul_mul]
  rw [kMatrixAmplitude_def, kMatrixAmplitude_def, conjTranspose_mul, conjTranspose_nonsing_inv, h,
    one_sub_I_smul_neg_mul]
  -- `(1 + i Kᴴ Dᴴ)⁻¹ Kᴴ = Kᴴ (1 + i Dᴴ Kᴴ)⁻¹`, both sides vanishing in the singular case.
  refine nonsing_inv_mul_eq_mul_nonsing_inv_of_mul_eq_mul (by rw [hdet]) ?_
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-! ### Regularity in the energy variable -/

/-- If `D` and `K` have entries analytic at `s` and `1 - i D K` is invertible there, the amplitude
`K (1 - i D K)⁻¹` has entries analytic at `s`. -/
theorem analyticAt_kMatrixAmplitude_apply {D K : ℂ → Matrix n n ℂ} {s : ℂ}
    (hD : ∀ i j, AnalyticAt ℂ (fun z ↦ D z i j) s) (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (hdet : IsUnit (1 - I • (D s * K s)).det) (i j : n) :
    AnalyticAt ℂ (fun z ↦ kMatrixAmplitude (D z) (K z) i j) s := by
  simp only [kMatrixAmplitude_def]
  refine AnalyticAt.matrix_mul_apply hK
    (AnalyticAt.matrix_inv_apply (fun k l ↦ ?_) hdet.ne_zero) i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact analyticAt_const.sub (analyticAt_const.mul (AnalyticAt.matrix_mul_apply hD hK k l))

/-- If `D` and `K` have entries meromorphic at `s`, so has the amplitude `K (1 - i D K)⁻¹`. The
matrix `1 - i D K` may be singular at `s`. -/
theorem meromorphicAt_kMatrixAmplitude_apply {D K : ℂ → Matrix n n ℂ} {s : ℂ}
    (hD : ∀ i j, MeromorphicAt (fun z ↦ D z i j) s) (hK : ∀ i j, MeromorphicAt (fun z ↦ K z i j) s)
    (i j : n) : MeromorphicAt (fun z ↦ kMatrixAmplitude (D z) (K z) i j) s := by
  simp only [kMatrixAmplitude_def]
  refine TauCeti.meromorphicAt_matrix_mul_apply hK
    (MeromorphicAt.matrix_inv_apply fun k l ↦ ?_) i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (MeromorphicAt.const _ s).sub ((MeromorphicAt.const _ s).mul
    (TauCeti.meromorphicAt_matrix_mul_apply hD hK k l))

/-! ### Invertibility of `1 - i ρ K` -/

/-- For a Hermitian K-matrix the rescaled K-matrix `√ρ K √ρ` is Hermitian. -/
theorem isHermitian_sqrtPhaseSpaceMatrix_mul_mul (ρ : n → ℝ) {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    (sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ).IsHermitian := by
  simpa only [conjTranspose_sqrtPhaseSpaceMatrix] using
    isHermitian_mul_mul_conjTranspose (sqrtPhaseSpaceMatrix ρ) hK

/-- By the Weinstein–Aronszajn identity, for non-negative phase-space factors
`det (1 - i ρ K) = det (1 - i √ρ K √ρ)`. -/
theorem det_one_sub_I_smul_phaseSpaceMatrix_mul {ρ : n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (K : Matrix n n ℂ) :
    (1 - I • (phaseSpaceMatrix ρ * K)).det =
      (1 - I • (sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ)).det := by
  rw [← sqrtPhaseSpaceMatrix_mul_self hρ, Matrix.mul_assoc, ← Matrix.smul_mul,
    det_one_sub_mul_comm, Matrix.mul_smul]

/-- For a Hermitian K-matrix and non-negative phase-space factors, `1 - i ρ K` is invertible: the
amplitude `K (1 - i ρ K)⁻¹` is defined everywhere on the physical region. -/
theorem isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul {ρ : n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det := by
  rw [phaseSpaceMatrix_def]
  refine isUnit_det_one_sub_I_smul_diagonal_mul (fun i hi ↦ ?_) fun v ↦ ?_
  · rw [ofReal_re]
    exact (hρ i).lt_of_ne' (ofReal_ne_zero.1 hi)
  · exact (hK.im_star_dotProduct_mulVec_self v).ge

/-! ### The S-matrix of a K-matrix -/

/-- For non-negative phase-space factors, the rescaled amplitude `√ρ T √ρ` of a K-matrix is
`K' (1 - i K')⁻¹` for the rescaled K-matrix `K' = √ρ K √ρ`. -/
theorem sqrtPhaseSpaceMatrix_mul_kMatrixAmplitude_mul_sqrtPhaseSpaceMatrix {ρ : n → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (K : Matrix n n ℂ) :
    sqrtPhaseSpaceMatrix ρ * kMatrixAmplitude (phaseSpaceMatrix ρ) K * sqrtPhaseSpaceMatrix ρ =
      sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ *
        (1 - I • (sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ))⁻¹ := by
  have h := mul_kMatrixAmplitude_mul 1 (sqrtPhaseSpaceMatrix ρ) (sqrtPhaseSpaceMatrix ρ) K
  rwa [Matrix.mul_one, sqrtPhaseSpaceMatrix_mul_self hρ, kMatrixAmplitude_def 1,
    Matrix.one_mul] at h

/-- **The S-matrix of a K-matrix is a Cayley transform.** For non-negative phase-space factors and
`1 - i ρ K` invertible, the S-matrix of `K (1 - i ρ K)⁻¹` is the Cayley transform
`(1 + i K') (1 - i K')⁻¹` of `K' = √ρ K √ρ`. -/
theorem sMatrix_kMatrixAmplitude {ρ : n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det) :
    sMatrix ρ (kMatrixAmplitude (phaseSpaceMatrix ρ) K) =
      cayley (sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ) := by
  rw [det_one_sub_I_smul_phaseSpaceMatrix_mul hρ] at hK
  set K' := sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ
  rw [sMatrix_def, sqrtPhaseSpaceMatrix_mul_kMatrixAmplitude_mul_sqrtPhaseSpaceMatrix hρ,
    cayley_def]
  -- `1 + 2 i K' (1 - i K')⁻¹ = ((1 - i K') + 2 i K') (1 - i K')⁻¹`.
  calc 1 + (2 * I) • (K' * (1 - I • K')⁻¹)
      = (1 - I • K' + (2 * I) • K') * (1 - I • K')⁻¹ := by
        rw [Matrix.add_mul, mul_nonsing_inv _ hK, Matrix.smul_mul]
    _ = (1 + I • K') * (1 - I • K')⁻¹ := by
        congr 1
        module

/-- **Unitarity of the K-matrix parametrisation.** For non-negative phase-space factors, the
S-matrix of the amplitude `K (1 - i ρ K)⁻¹` of a Hermitian K-matrix `K` is unitary. -/
theorem sMatrix_kMatrixAmplitude_mem_unitaryGroup {ρ : n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    sMatrix ρ (kMatrixAmplitude (phaseSpaceMatrix ρ) K) ∈ unitaryGroup n ℂ := by
  rw [sMatrix_kMatrixAmplitude hρ (isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul hρ hK)]
  exact (isHermitian_sqrtPhaseSpaceMatrix_mul_mul ρ hK).cayley_mem_unitaryGroup

/-- **Unitarity for a real symmetric K-matrix.** For non-negative phase-space factors, the
S-matrix of the amplitude `K (1 - i ρ K)⁻¹` of a real symmetric K-matrix `K` is unitary. -/
theorem sMatrix_kMatrixAmplitude_map_ofReal_mem_unitaryGroup {ρ : n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {K : Matrix n n ℝ} (hK : K.IsSymm) :
    sMatrix ρ (kMatrixAmplitude (phaseSpaceMatrix ρ) (K.map (↑))) ∈ unitaryGroup n ℂ :=
  sMatrix_kMatrixAmplitude_mem_unitaryGroup hρ
    ((isHermitian_iff_isSymm.2 hK).map _ fun x ↦ (conj_ofReal x).symm)

/-- **Hermiticity of the K-matrix in quadratic form.** For a Hermitian `D` and `1 + i D T`
invertible, the K-matrix `T (1 + i D T)⁻¹` is Hermitian iff `T - Tᴴ = 2 i Tᴴ D T`; for the
phase-space matrix of positive phase-space factors this is unitarity
(`sMatrix_mem_unitaryGroup_iff`). -/
theorem isHermitian_kMatrixOfAmplitude_iff {D T : Matrix n n ℂ} (hD : D.IsHermitian)
    (hT : IsUnit (1 + I • (D * T)).det) :
    (kMatrixOfAmplitude D T).IsHermitian ↔ T - Tᴴ = (2 * I) • (Tᴴ * D * T) := by
  have hBH : IsUnit (1 + I • (D * T))ᴴ.det := by rwa [det_conjTranspose, isUnit_star]
  -- With `B = 1 + i D T`, `K = T B⁻¹` is Hermitian iff `Tᴴ B = Bᴴ T`.
  rw [kMatrixOfAmplitude_def, IsHermitian, conjTranspose_mul, conjTranspose_nonsing_inv,
    nonsing_inv_mul_eq_mul_nonsing_inv_iff_mul_eq_mul hBH hT]
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hD.eq,
    star_def, conj_I, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor <;> intro h
  · linear_combination (norm := module) -h
  · linear_combination (norm := module) -h

/-- For a Hermitian K-matrix and any `D`, the amplitude `T = K (1 - i D K)⁻¹` satisfies
`T - Tᴴ = i Tᴴ (D + Dᴴ) T`. Only the Hermitian part of `D` enters, so an imaginary phase-space
factor, that of a closed channel, does not contribute. Where `1 - i D K` is singular, `T` is zero by
the convention for the inverse, and both sides vanish. -/
theorem kMatrixAmplitude_sub_conjTranspose (D : Matrix n n ℂ) {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    kMatrixAmplitude D K - (kMatrixAmplitude D K)ᴴ =
      I • ((kMatrixAmplitude D K)ᴴ * (D + Dᴴ) * kMatrixAmplitude D K) := by
  by_cases hA : IsUnit (1 - I • (D * K)).det
  · set T := kMatrixAmplitude D K with hTdef
    have hT : T = K + I • (K * D * T) := by
      conv_lhs => rw [hTdef, kMatrixAmplitude_def, ← one_add_I_smul_mul_kMatrixAmplitude hA]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
    have hTH : Tᴴ = K - I • (Tᴴ * Dᴴ * K) := by
      conv_lhs => rw [hT]
      simp [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, hK.eq, Matrix.mul_assoc,
        sub_eq_add_neg]
    -- Insert `Tᴴ` in `Tᴴ D T` and `T` in `Tᴴ Dᴴ T`; the terms with both `D` and `Dᴴ` cancel.
    have h₁ : Tᴴ * D * T = K * D * T - I • (Tᴴ * Dᴴ * K * D * T) := by
      conv_lhs => rw [hTH]
      simp only [Matrix.sub_mul, Matrix.smul_mul]
    have h₂ : Tᴴ * Dᴴ * T = Tᴴ * Dᴴ * K + I • (Tᴴ * Dᴴ * K * D * T) := by
      conv_lhs => rhs; rw [hT]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂]
    linear_combination (norm := module) hT - hTH
  · simp [kMatrixAmplitude_def, nonsing_inv_apply_not_isUnit _ hA]

/-- For Hermitian `D` and `K`, the amplitude `T = K (1 - i D K)⁻¹` satisfies
`T - Tᴴ = 2 i Tᴴ D T`; for the phase-space matrix of positive phase-space factors this is unitarity
(`sMatrix_mem_unitaryGroup_iff`). -/
theorem kMatrixAmplitude_sub_conjTranspose_of_isHermitian {D K : Matrix n n ℂ}
    (hD : D.IsHermitian) (hK : K.IsHermitian) :
    kMatrixAmplitude D K - (kMatrixAmplitude D K)ᴴ =
      (2 * I) • ((kMatrixAmplitude D K)ᴴ * D * kMatrixAmplitude D K) := by
  rw [kMatrixAmplitude_sub_conjTranspose D hK, hD.eq, ← two_smul ℂ D, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_comm I]

/-- **Unitarity is Hermiticity of the K-matrix.** For positive phase-space factors and a T-matrix
with `1 + i ρ T` invertible, the S-matrix of `T` is unitary iff its K-matrix `T (1 + i ρ T)⁻¹` is
Hermitian. -/
theorem sMatrix_mem_unitaryGroup_iff_isHermitian_kMatrixOfAmplitude {ρ : n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (phaseSpaceMatrix ρ * T)).det) :
    sMatrix ρ T ∈ unitaryGroup n ℂ ↔ (kMatrixOfAmplitude (phaseSpaceMatrix ρ) T).IsHermitian := by
  rw [sMatrix_mem_unitaryGroup_iff hρ, isHermitian_kMatrixOfAmplitude_iff
    (isHermitian_phaseSpaceMatrix ρ) hT]

/-! ### Bare poles -/

/-- The pole parametrisation of the K-matrix, `K(s) = C + ∑ₐ gₐ gₐ* / (sₐ - s)`: a constant
background `C` and finitely many bare poles, the pole `a` at the real position `sPole a` of the
variable `s` with the couplings `g a i` to the channels `i`. In the variable `s` of squared energy,
`sPole a` is the square of the bare mass. At `s = sPole a` the term of the pole `a` is zero, by the
convention `0⁻¹ = 0`. -/
noncomputable def poleKMatrix {r : Type*} [Fintype r] (C : Matrix n n ℂ) (sPole : r → ℝ)
    (g : r → n → ℂ) (s : ℂ) : Matrix n n ℂ :=
  C + ∑ a, ((sPole a : ℂ) - s)⁻¹ • vecMulVec (g a) (star (g a))

section Pole

variable {r : Type*} [Fintype r]

omit [Fintype n] [DecidableEq n] in
theorem poleKMatrix_def (C : Matrix n n ℂ) (sPole : r → ℝ) (g : r → n → ℂ) (s : ℂ) :
    poleKMatrix C sPole g s = C + ∑ a, ((sPole a : ℂ) - s)⁻¹ • vecMulVec (g a) (star (g a)) :=
  (rfl)

omit [Fintype n] [DecidableEq n] in
theorem poleKMatrix_apply (C : Matrix n n ℂ) (sPole : r → ℝ) (g : r → n → ℂ) (s : ℂ) (i j : n) :
    poleKMatrix C sPole g s i j = C i j + ∑ a, ((sPole a : ℂ) - s)⁻¹ * (g a i * star (g a j)) := by
  simp [poleKMatrix_def, Matrix.sum_apply, vecMulVec_apply]

omit [Fintype n] [DecidableEq n] in
/-- For a Hermitian background, the pole parametrisation satisfies `K(s*) = K(s)ᴴ`. -/
theorem poleKMatrix_conj {C : Matrix n n ℂ} (hC : C.IsHermitian) (sPole : r → ℝ) (g : r → n → ℂ)
    (s : ℂ) : poleKMatrix C sPole g (conj s) = (poleKMatrix C sPole g s)ᴴ := by
  simp [poleKMatrix_def, conjTranspose_add, conjTranspose_sum, conjTranspose_smul, hC.eq,
    conjTranspose_vecMulVec]

omit [Fintype n] [DecidableEq n] in
/-- For a Hermitian background, the pole parametrisation is Hermitian at real `s`. -/
theorem isHermitian_poleKMatrix_ofReal {C : Matrix n n ℂ} (hC : C.IsHermitian) (sPole : r → ℝ)
    (g : r → n → ℂ) (x : ℝ) : (poleKMatrix C sPole g x).IsHermitian := by
  rw [IsHermitian, ← poleKMatrix_conj hC, conj_ofReal]

omit [Fintype n] [DecidableEq n] in
/-- The entries of the pole parametrisation are analytic away from the bare poles. -/
theorem analyticAt_poleKMatrix_apply (C : Matrix n n ℂ) {sPole : r → ℝ} (g : r → n → ℂ) {s : ℂ}
    (hs : ∀ a, s ≠ sPole a) (i j : n) : AnalyticAt ℂ (fun z ↦ poleKMatrix C sPole g z i j) s := by
  simp only [poleKMatrix_apply]
  exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun a _ ↦
    ((analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.2 (hs a).symm)).mul analyticAt_const)

omit [Fintype n] [DecidableEq n] in
/-- The entries of the pole parametrisation are meromorphic everywhere, including at the bare
poles. -/
theorem meromorphicAt_poleKMatrix_apply (C : Matrix n n ℂ) (sPole : r → ℝ) (g : r → n → ℂ) (s : ℂ)
    (i j : n) : MeromorphicAt (fun z ↦ poleKMatrix C sPole g z i j) s := by
  simp only [poleKMatrix_apply]
  exact (MeromorphicAt.const _ s).add (MeromorphicAt.fun_sum fun a _ ↦
    ((MeromorphicAt.const _ s).sub (MeromorphicAt.id s)).inv.mul (MeromorphicAt.const _ s))

omit [DecidableEq n] in
/-- For a Hermitian background, the imaginary part of the pole parametrisation, as a quadratic form,
is `Im s · ∑ₐ |gₐ* v|² / |sₐ - s|²`. It is zero or has the sign of `Im s`. -/
theorem im_star_dotProduct_poleKMatrix_mulVec {C : Matrix n n ℂ} (hC : C.IsHermitian)
    (sPole : r → ℝ) (g : r → n → ℂ) (s : ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ poleKMatrix C sPole g s *ᵥ v).im =
      s.im * ∑ a, normSq (star (g a) ⬝ᵥ v) / normSq (sPole a - s) := by
  have hterm (a : r) : star v ⬝ᵥ (vecMulVec (g a) (star (g a)) *ᵥ v) =
      (normSq (star (g a) ⬝ᵥ v) : ℂ) := by
    rw [vecMulVec_mulVec, dotProduct_smul, normSq_eq_conj_mul_self, ← star_def, star_dotProduct]
    simp
  have hC0 : (star v ⬝ᵥ C *ᵥ v).im = 0 := hC.im_star_dotProduct_mulVec_self v
  rw [poleKMatrix_def, add_mulVec, dotProduct_add, add_im, hC0, zero_add, sum_mulVec,
    dotProduct_sum, im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, hterm, smul_eq_mul, im_mul_ofReal, inv_im, sub_im, ofReal_im,
    zero_sub, neg_neg, div_mul_eq_mul_div, mul_div_assoc]

omit [DecidableEq n] in
/-- For a Hermitian background, the imaginary part of the pole parametrisation, as a quadratic form,
is non-negative in the upper half-plane and non-positive in the lower half-plane. -/
theorem im_mul_im_star_dotProduct_poleKMatrix_mulVec_nonneg {C : Matrix n n ℂ}
    (hC : C.IsHermitian) (sPole : r → ℝ) (g : r → n → ℂ) (s : ℂ) (v : n → ℂ) :
    0 ≤ s.im * (star v ⬝ᵥ poleKMatrix C sPole g s *ᵥ v).im := by
  rw [im_star_dotProduct_poleKMatrix_mulVec hC, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _)
    (Finset.sum_nonneg fun a _ ↦ div_nonneg (normSq_nonneg _) (normSq_nonneg _))

end Pole

/-! ### Uncoupled channels -/

/-- **Uncoupled channels.** Where every `1 - i dᵢ kᵢ ≠ 0`, the amplitude of a diagonal K-matrix
for a diagonal `D` is diagonal, channel by channel `kᵢ / (1 - i dᵢ kᵢ)`. -/
theorem kMatrixAmplitude_diagonal {d k : n → ℂ} (hk : ∀ i, 1 - I * d i * k i ≠ 0) :
    kMatrixAmplitude (diagonal d) (diagonal k) = diagonal fun i ↦ k i / (1 - I * d i * k i) := by
  have h : (1 : Matrix n n ℂ) - I • (diagonal d * diagonal k) =
      diagonal fun i ↦ 1 - I * d i * k i := by
    rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [kMatrixAmplitude_def, h,
    inv_eq_right_inv (B := diagonal fun i ↦ (1 - I * d i * k i)⁻¹)
      (by rw [diagonal_mul_diagonal, ← diagonal_one]; simp_rw [mul_inv_cancel₀ (hk _)]),
    diagonal_mul_diagonal]
  simp_rw [div_eq_mul_inv]

/-- **The K-matrix of a phase shift is `tan δ / ρ`.** For uncoupled channels, the diagonal
K-matrix `tan δᵢ / ρᵢ` has as amplitude the diagonal matrix of the phase-shift amplitudes
`e^{iδᵢ} sin δᵢ / ρᵢ`, wherever `cos δᵢ ≠ 0` in the channels with `ρᵢ ≠ 0`. In a channel with
`ρᵢ = 0` both entries are `0` (by the convention `x / 0 = 0`). -/
theorem kMatrixAmplitude_diagonal_tan {ρ : n → ℝ} {δ : n → ℂ}
    (hδ : ∀ i, ρ i ≠ 0 → cos (δ i) ≠ 0) :
    kMatrixAmplitude (phaseSpaceMatrix ρ) (diagonal fun i ↦ tan (δ i) / ρ i) =
      diagonal fun i ↦ phaseShiftAmplitude (ρ i) (δ i) := by
  -- `e^{iδ} (cos δ - i sin δ) = 1` (`hexp`), so `e^{iδ} = (cos δ - i sin δ)⁻¹`; with `hden` and
  -- `tan δ = sin δ / cos δ` both sides of the entry identity become the same product.
  have hexp (z : ℂ) : exp (z * I) * (cos z - I * sin z) = 1 := by
    rw [mul_comm I, cos_sub_sin_I, ← exp_add]
    simp
  have hsub (i : n) : cos (δ i) - I * sin (δ i) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (hexp (δ i))
  have hden (i : n) (hρi : (ρ i : ℂ) ≠ 0) :
      1 - I * ρ i * (tan (δ i) / ρ i) = (cos (δ i) - I * sin (δ i)) / cos (δ i) := by
    rw [tan_eq_sin_div_cos]
    field_simp [hρi, hδ i (ofReal_ne_zero.1 hρi)]
  -- In a channel with `ρᵢ = 0` the denominator is `1` and both entries vanish.
  have hk (i : n) : 1 - I * ρ i * (tan (δ i) / ρ i) ≠ 0 := by
    by_cases hρi : (ρ i : ℂ) = 0
    · simp [hρi]
    rw [hden i hρi]
    exact div_ne_zero (hsub i) (hδ i (ofReal_ne_zero.1 hρi))
  rw [phaseSpaceMatrix_def, kMatrixAmplitude_diagonal hk]
  congr 1
  funext i
  by_cases hρi : (ρ i : ℂ) = 0
  · simp [phaseShiftAmplitude_def, hρi]
  rw [phaseShiftAmplitude_def, hden i hρi, tan_eq_sin_div_cos,
    eq_inv_of_mul_eq_one_left (hexp (δ i))]
  field_simp [hδ i (ofReal_ne_zero.1 hρi)]

end EpsilonEridani.QFT.Scattering.Amplitude
