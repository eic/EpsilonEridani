/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Unitarity
public import TauCeti.Analysis.Matrix.Cayley
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The K-matrix parametrisation of a partial-wave amplitude

Fix a partial wave and a finite set `n` of open two-body channels with phase-space factors `ρ`,
and let `S = 1 + 2 i √ρ T √ρ` be the S-matrix of a T-matrix `T`
(`EpsilonEridani.QFT.Scattering.Amplitude.sMatrix`). The K-matrix parametrisation writes

`T = K (1 - i ρ K)⁻¹`

in terms of a matrix `K` (`kMatrixAmplitude ρ K`). Its use is that unitarity becomes a linear
condition: for a Hermitian K-matrix, in particular a real symmetric one, the S-matrix is unitary
automatically. Conversely, for positive phase-space factors, every amplitude with unitary
S-matrix for which `1 + i ρ T` is invertible comes from a unique Hermitian K-matrix, namely
`K = T (1 + i ρ T)⁻¹`.

The S-matrix of the parametrisation is the Cayley transform `(1 + i K') (1 - i K')⁻¹`
(`Matrix.cayley`) of the rescaled K-matrix `K' = √ρ K √ρ`. For a Hermitian `K` and non-negative
phase-space factors the matrix `1 - i ρ K` is always invertible, since by the Weinstein–Aronszajn
identity its determinant is that of `1 - i K'` and `K'` has real eigenvalues; so a Hermitian
K-matrix gives a T-matrix at every point of the physical region. When moreover `K` is invertible,
`T⁻¹ = K⁻¹ - i ρ`, which is the form `Im T⁻¹ = -ρ` of unitarity
(`sMatrix_mem_unitaryGroup_iff_isHermitian`) with `K⁻¹ = T⁻¹ + i ρ` as the Hermitian part.

For uncoupled channels, with a diagonal K-matrix, the parametrisation acts entrywise, and the
K-matrix of the elastic amplitude `e^{iδ} sin δ / ρ` of phase shift `δ` is `tan δ / ρ`.

## Main definitions

* `kMatrixAmplitude ρ K`: the T-matrix `K (1 - i ρ K)⁻¹` of the K-matrix `K`.

## Main results

* `isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul`: for Hermitian `K` and `ρ ≥ 0`, `1 - i ρ K` is
  invertible.
* `sMatrix_kMatrixAmplitude`: the S-matrix of `K (1 - i ρ K)⁻¹` is the Cayley transform of
  `√ρ K √ρ`.
* `sMatrix_kMatrixAmplitude_mem_unitaryGroup`: a Hermitian K-matrix gives a unitary S-matrix.
* `inv_kMatrixAmplitude`: `T⁻¹ = K⁻¹ - i ρ` for invertible `K`.
* `kMatrixAmplitude_mul_inv_one_add_I_smul`: `K = T (1 + i ρ T)⁻¹`, so that the K-matrix is
  determined by the amplitude (`kMatrixAmplitude_injOn`), and
  `kMatrixAmplitude_mul_inv_one_add_I_smul_eq_self`: every `T` with `1 + i ρ T` invertible is the
  amplitude of `T (1 + i ρ T)⁻¹`.
* `sMatrix_mem_unitaryGroup_iff_isHermitian_mul_inv_one_add_I_smul`: for positive phase-space
  factors and `1 + i ρ T` invertible, the S-matrix of `T` is unitary iff its K-matrix
  `T (1 + i ρ T)⁻¹` is Hermitian.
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

open Complex Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The amplitude of a K-matrix -/

/-- The partial-wave T-matrix `K (1 - i ρ K)⁻¹` of the K-matrix `K`, for the open channels `n`
with phase-space factors `ρ`. For a Hermitian `K` its S-matrix is unitary
(`sMatrix_kMatrixAmplitude_mem_unitaryGroup`). -/
noncomputable def kMatrixAmplitude (ρ : n → ℝ) (K : Matrix n n ℂ) : Matrix n n ℂ :=
  K * (1 - I • (phaseSpaceMatrix ρ * K))⁻¹

theorem kMatrixAmplitude_def (ρ : n → ℝ) (K : Matrix n n ℂ) :
    kMatrixAmplitude ρ K = K * (1 - I • (phaseSpaceMatrix ρ * K))⁻¹ :=
  (rfl)

@[simp]
theorem kMatrixAmplitude_zero (ρ : n → ℝ) : kMatrixAmplitude ρ 0 = 0 := by
  simp [kMatrixAmplitude_def]

/-- Where `1 - i ρ K` is invertible, the amplitude is characterised by
`T (1 - i ρ K) = K`. -/
theorem kMatrixAmplitude_mul_one_sub_I_smul {ρ : n → ℝ} {K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det) :
    kMatrixAmplitude ρ K * (1 - I • (phaseSpaceMatrix ρ * K)) = K := by
  rw [kMatrixAmplitude_def]
  exact nonsing_inv_mul_cancel_right _ K hK

/-! ### Invertibility of `1 - i ρ K` -/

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
  rw [det_one_sub_I_smul_phaseSpaceMatrix_mul hρ]
  have h := isHermitian_mul_mul_conjTranspose (sqrtPhaseSpaceMatrix ρ) hK
  rw [conjTranspose_sqrtPhaseSpaceMatrix] at h
  exact h.isUnit_det_one_sub_I_smul

/-! ### The S-matrix of a K-matrix -/

/-- The rescaled amplitude `√ρ T √ρ` of a K-matrix is `K' (1 - i K')⁻¹` for the rescaled
K-matrix `K' = √ρ K √ρ`. -/
theorem sqrtPhaseSpaceMatrix_mul_kMatrixAmplitude_mul_sqrtPhaseSpaceMatrix {ρ : n → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (K : Matrix n n ℂ) :
    sqrtPhaseSpaceMatrix ρ * kMatrixAmplitude ρ K * sqrtPhaseSpaceMatrix ρ =
      sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ *
        (1 - I • (sqrtPhaseSpaceMatrix ρ * K * sqrtPhaseSpaceMatrix ρ))⁻¹ := by
  rw [kMatrixAmplitude_def]
  set R := sqrtPhaseSpaceMatrix ρ with hR
  set A := 1 - I • (phaseSpaceMatrix ρ * K)
  set B := 1 - I • (R * K * R)
  -- `A R = R B`, and `A` and `B` are invertible together, so `A⁻¹ R = R B⁻¹`.
  have hAR : A * R = R * B := by
    simp only [A, B, ← sqrtPhaseSpaceMatrix_mul_self hρ, ← hR, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hinv : A⁻¹ * R = R * B⁻¹ := by
    by_cases hA : IsUnit A.det
    · have hB : IsUnit B.det := by rwa [← det_one_sub_I_smul_phaseSpaceMatrix_mul hρ]
      calc A⁻¹ * R = A⁻¹ * (R * B) * B⁻¹ := by
            rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hB]
        _ = R * B⁻¹ := by rw [← hAR, nonsing_inv_mul_cancel_left _ _ hA]
    · have hB : ¬IsUnit B.det := by rwa [← det_one_sub_I_smul_phaseSpaceMatrix_mul hρ]
      rw [nonsing_inv_apply_not_isUnit _ hA, nonsing_inv_apply_not_isUnit _ hB, Matrix.zero_mul,
        Matrix.mul_zero]
  simp only [Matrix.mul_assoc, hinv]

/-- **The S-matrix of a K-matrix is a Cayley transform.** For non-negative phase-space factors and
`1 - i ρ K` invertible, the S-matrix of `K (1 - i ρ K)⁻¹` is the Cayley transform
`(1 + i K') (1 - i K')⁻¹` of `K' = √ρ K √ρ`. -/
theorem sMatrix_kMatrixAmplitude {ρ : n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det) :
    sMatrix ρ (kMatrixAmplitude ρ K) =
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
    sMatrix ρ (kMatrixAmplitude ρ K) ∈ unitaryGroup n ℂ := by
  rw [sMatrix_kMatrixAmplitude hρ (isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul hρ hK)]
  have h := isHermitian_mul_mul_conjTranspose (sqrtPhaseSpaceMatrix ρ) hK
  rw [conjTranspose_sqrtPhaseSpaceMatrix] at h
  exact h.cayley_mem_unitaryGroup

/-- **The inverse amplitude.** For an invertible K-matrix with `1 - i ρ K` invertible,
`T⁻¹ = K⁻¹ - i ρ`. -/
theorem inv_kMatrixAmplitude {ρ : n → ℝ} {K : Matrix n n ℂ} (hK : IsUnit K.det)
    (hA : IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det) :
    (kMatrixAmplitude ρ K)⁻¹ = K⁻¹ - I • phaseSpaceMatrix ρ := by
  rw [kMatrixAmplitude_def, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hA, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ hK, Matrix.mul_one]

/-! ### Recovering the K-matrix from the amplitude -/

/-- If `A = 1 + c ρ K` is invertible, then `1 - c ρ (K A⁻¹) = A⁻¹`. With `c = -i` this is
`1 + i ρ T = (1 - i ρ K)⁻¹`; with `c = i` it inverts the parametrisation. -/
private theorem one_sub_smul_phaseSpaceMatrix_mul_mul_inv {ρ : n → ℝ} {c : ℂ} {K : Matrix n n ℂ}
    (hA : IsUnit (1 + c • (phaseSpaceMatrix ρ * K)).det) :
    1 - c • (phaseSpaceMatrix ρ * (K * (1 + c • (phaseSpaceMatrix ρ * K))⁻¹)) =
      (1 + c • (phaseSpaceMatrix ρ * K))⁻¹ := by
  set A := 1 + c • (phaseSpaceMatrix ρ * K)
  calc 1 - c • (phaseSpaceMatrix ρ * (K * A⁻¹))
      = (A - c • (phaseSpaceMatrix ρ * K)) * A⁻¹ := by
        rw [Matrix.sub_mul, mul_nonsing_inv _ hA, Matrix.smul_mul, Matrix.mul_assoc]
    _ = A⁻¹ := by rw [add_sub_cancel_right, Matrix.one_mul]

/-- Where `1 - i ρ K` is invertible, `1 + i ρ T = (1 - i ρ K)⁻¹` for the amplitude
`T = K (1 - i ρ K)⁻¹`. -/
theorem one_add_I_smul_phaseSpaceMatrix_mul_kMatrixAmplitude {ρ : n → ℝ} {K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det) :
    1 + I • (phaseSpaceMatrix ρ * kMatrixAmplitude ρ K) =
      (1 - I • (phaseSpaceMatrix ρ * K))⁻¹ := by
  have h : (1 : Matrix n n ℂ) - I • (phaseSpaceMatrix ρ * K) =
      1 + (-I) • (phaseSpaceMatrix ρ * K) := by
    rw [neg_smul, sub_eq_add_neg]
  rw [h] at hK ⊢
  have h' := one_sub_smul_phaseSpaceMatrix_mul_mul_inv hK
  rw [neg_smul, sub_neg_eq_add] at h'
  rw [kMatrixAmplitude_def, h, h']

/-- **The K-matrix is determined by the amplitude.** Where `1 - i ρ K` is invertible, so is
`1 + i ρ T` for `T = K (1 - i ρ K)⁻¹`, and `K = T (1 + i ρ T)⁻¹`. -/
theorem kMatrixAmplitude_mul_inv_one_add_I_smul {ρ : n → ℝ} {K : Matrix n n ℂ}
    (hK : IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det) :
    kMatrixAmplitude ρ K * (1 + I • (phaseSpaceMatrix ρ * kMatrixAmplitude ρ K))⁻¹ = K := by
  rw [one_add_I_smul_phaseSpaceMatrix_mul_kMatrixAmplitude hK, nonsing_inv_nonsing_inv _ hK,
    kMatrixAmplitude_mul_one_sub_I_smul hK]

/-- The K-matrix is determined by its amplitude, among the K-matrices with `1 - i ρ K` invertible;
by `isUnit_det_one_sub_I_smul_phaseSpaceMatrix_mul` these include every Hermitian `K` when the
phase-space factors are non-negative. -/
theorem kMatrixAmplitude_injOn (ρ : n → ℝ) :
    Set.InjOn (kMatrixAmplitude ρ) {K | IsUnit (1 - I • (phaseSpaceMatrix ρ * K)).det} := by
  intro K hK K' hK' h
  rw [← kMatrixAmplitude_mul_inv_one_add_I_smul hK, h, kMatrixAmplitude_mul_inv_one_add_I_smul hK']

/-- **Every amplitude with `1 + i ρ T` invertible has a K-matrix**, namely `T (1 + i ρ T)⁻¹`. -/
theorem kMatrixAmplitude_mul_inv_one_add_I_smul_eq_self {ρ : n → ℝ} {T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (phaseSpaceMatrix ρ * T)).det) :
    kMatrixAmplitude ρ (T * (1 + I • (phaseSpaceMatrix ρ * T))⁻¹) = T := by
  rw [kMatrixAmplitude_def, one_sub_smul_phaseSpaceMatrix_mul_mul_inv hT,
    nonsing_inv_nonsing_inv _ hT]
  exact nonsing_inv_mul_cancel_right _ T hT

/-- **Unitarity is Hermiticity of the K-matrix.** For positive phase-space factors and a T-matrix
with `1 + i ρ T` invertible, the S-matrix of `T` is unitary iff its K-matrix `T (1 + i ρ T)⁻¹` is
Hermitian. -/
theorem sMatrix_mem_unitaryGroup_iff_isHermitian_mul_inv_one_add_I_smul {ρ : n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {T : Matrix n n ℂ}
    (hT : IsUnit (1 + I • (phaseSpaceMatrix ρ * T)).det) :
    sMatrix ρ T ∈ unitaryGroup n ℂ ↔
      (T * (1 + I • (phaseSpaceMatrix ρ * T))⁻¹).IsHermitian := by
  set B := 1 + I • (phaseSpaceMatrix ρ * T)
  constructor
  · rw [sMatrix_mem_unitaryGroup_iff hρ]
    intro h
    have hBH : IsUnit Bᴴ.det := by rwa [det_conjTranspose, isUnit_star]
    -- `Tᴴ B = Bᴴ T` is the quadratic form `T - Tᴴ = 2 i Tᴴ ρ T` of unitarity.
    have key : Tᴴ * B = Bᴴ * T := by
      simp only [B, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_phaseSpaceMatrix, star_def, conj_I, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at h ⊢
      linear_combination (norm := module) -h
    rw [IsHermitian, conjTranspose_mul, conjTranspose_nonsing_inv]
    calc Bᴴ⁻¹ * Tᴴ = Bᴴ⁻¹ * (Tᴴ * B) * B⁻¹ := by
          rw [Matrix.mul_assoc Bᴴ⁻¹, mul_nonsing_inv_cancel_right _ _ hT]
      _ = T * B⁻¹ := by rw [key, nonsing_inv_mul_cancel_left _ _ hBH]
  · intro hK
    rw [← kMatrixAmplitude_mul_inv_one_add_I_smul_eq_self hT]
    exact sMatrix_kMatrixAmplitude_mem_unitaryGroup (fun i ↦ (hρ i).le) hK

/-! ### Uncoupled channels -/

/-- **Uncoupled channels.** The amplitude of a diagonal K-matrix is diagonal, channel by channel
`kᵢ / (1 - i ρᵢ kᵢ)`. -/
theorem kMatrixAmplitude_diagonal {ρ : n → ℝ} {k : n → ℂ} (hk : ∀ i, 1 - I * ρ i * k i ≠ 0) :
    kMatrixAmplitude ρ (diagonal k) = diagonal fun i ↦ k i / (1 - I * ρ i * k i) := by
  have h : (1 : Matrix n n ℂ) - I • (phaseSpaceMatrix ρ * diagonal k) =
      diagonal fun i ↦ 1 - I * ρ i * k i := by
    rw [phaseSpaceMatrix_def, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul,
      diagonal_sub]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [kMatrixAmplitude_def, h,
    inv_eq_right_inv (B := diagonal fun i ↦ (1 - I * ρ i * k i)⁻¹)
      (by rw [diagonal_mul_diagonal, ← diagonal_one]; simp_rw [mul_inv_cancel₀ (hk _)]),
    diagonal_mul_diagonal]
  simp_rw [div_eq_mul_inv]

/-- **The K-matrix of a phase shift is `tan δ / ρ`.** For uncoupled channels with non-zero
phase-space factors, the diagonal K-matrix `tan δᵢ / ρᵢ` has as amplitude the diagonal matrix of
the phase-shift amplitudes `e^{iδᵢ} sin δᵢ / ρᵢ`, wherever `cos δᵢ ≠ 0`. -/
theorem kMatrixAmplitude_diagonal_tan {ρ : n → ℝ} (hρ : ∀ i, ρ i ≠ 0) {δ : n → ℂ}
    (hδ : ∀ i, cos (δ i) ≠ 0) :
    kMatrixAmplitude ρ (diagonal fun i ↦ tan (δ i) / ρ i) =
      diagonal fun i ↦ phaseShiftAmplitude (ρ i) (δ i) := by
  -- With `e^{iδ} = cos δ + i sin δ`, `1 - i tan δ = e^{-iδ} / cos δ` and `e^{iδ} e^{-iδ} = 1`.
  have hexp (z : ℂ) : exp (z * I) * (cos z - I * sin z) = 1 := by
    rw [exp_mul_I]
    linear_combination (-(sin z ^ 2) : ℂ) * I_sq + sin_sq_add_cos_sq z
  have hsub (i : n) : cos (δ i) - I * sin (δ i) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (hexp (δ i))
  have hden (i : n) :
      1 - I * ρ i * (tan (δ i) / ρ i) = (cos (δ i) - I * sin (δ i)) / cos (δ i) := by
    have hρi : (ρ i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hρ i)
    have hc := hδ i
    rw [tan_eq_sin_div_cos]
    field_simp
  have hk (i : n) : 1 - I * ρ i * (tan (δ i) / ρ i) ≠ 0 := by
    rw [hden i]
    exact div_ne_zero (hsub i) (hδ i)
  rw [kMatrixAmplitude_diagonal hk]
  congr 1
  funext i
  have hρi : (ρ i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hρ i)
  have hc := hδ i
  rw [phaseShiftAmplitude_def, hden i, tan_eq_sin_div_cos, div_div_eq_mul_div,
    div_eq_div_iff (hsub i) hρi]
  field_simp
  linear_combination -sin (δ i) * hexp (δ i)

end EpsilonEridani.QFT.Scattering.Amplitude
