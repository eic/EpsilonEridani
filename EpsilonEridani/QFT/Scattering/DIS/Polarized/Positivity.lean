/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.PhotonAbsorption
public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import Physlib.Relativity.PauliMatrices.SelfAdjoint
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Positivity bounds on the polarised virtual-photon asymmetries

In the photon frame `PhotonFrame` of a spin-half target, the forward virtual-photon–nucleon
amplitudes are labelled by a photon polarisation, one of `e₁`, `e₂` and the longitudinal
polarisation `ε_L` (`PhotonFrame.polarization`), and by a nucleon helicity `±1/2` along the photon
axis `e₃`. Write the hadronic tensor of a target with rest-frame spin `s` as `W + i A(S)`, where
`W` is the spin-independent part, `S = s₁ e₁ + s₂ e₂ + s₃ e₃` is the spin four-vector and
`A : V →ₗ[ℝ] Bilin V` is the real spin-dependent part with the factor `i` divided out, as for
`fromG1G2`. The matrix of the forward amplitudes in the basis (photon polarisation) ⊗ (nucleon
helicity) is then

```text
comptonMatrix W A = W ⊗ 1 + i ∑ₖ A(eₖ) ⊗ σₖ,
```

with `σₖ` the Pauli matrices (`PhotonFrame.comptonMatrix`): taking its partial trace against the
matrix `(1 + s·σ)/2`, the nucleon density matrix when `‖s‖ ≤ 1`, recovers the tensor `W + i A(S)`
on the photon polarisations (`PhotonFrame.partialTraceRight_comptonMatrix_mul_one_kronecker`).
This matrix is the Gram matrix of the transition amplitudes `⟨X| J·ε |N, h⟩` summed over final
states `X`, so the probability interpretation of the forward amplitudes makes it positive
semidefinite. That is the single physical hypothesis of this module,
carried as `(B.comptonMatrix W A).PosSemidef`, in the style of `PDF.SpinDensity`; for a symmetric
`W` and alternating `A` the matrix is Hermitian (`PhotonFrame.isHermitian_comptonMatrix`), so only
positivity is assumed. Averaging over the nucleon spin leaves the unpolarised helicity matrix
of `Inclusive.HelicityMatrix`.

## Main results

For arbitrary `W` and `A`, positive semidefiniteness gives:

* `PhotonFrame.sigmaT_nonneg_of_posSemidef`, `PhotonFrame.sigmaL_nonneg_of_posSemidef`:
  `σ_T ≥ 0` and `σ_L ≥ 0`.
* `PhotonFrame.abs_sigmaTTPrime_le_sigmaT`: `|σ_TT'| ≤ σ_T` for target spin along the photon. The
  photon states `e₁ ∓ i e₂` on a nucleon of helicity `+1/2` are absorbed with probabilities
  `σ_T ± σ_TT'`.
* `PhotonFrame.sq_sub_le_two_mul_sigmaT_add_sigmaTTPrime_mul_sigmaL`: the photon state
  `e₁ − i e₂` on nucleon helicity `+1/2` and the longitudinal photon on nucleon helicity `−1/2`
  carry the same angular-momentum projection along the photon axis and interfere through the
  transverse-spin part of `A`; the Cauchy–Schwarz inequality for this pair bounds the interference
  by `2 (σ_T + σ_TT') σ_L`.

For the decomposed tensor, with `W` satisfying `IsF1F2Decomposition` and
`A = fromG1G2LinearMap g B.basis.det K g₁ g₂` in the orientation of the frame:

* `PhotonFrame.abs_sub_gammaSq_mul_le_sigmaT` and `PhotonFrame.abs_A1_le_one`:
  `|g₁ − γ² g₂| ≤ σ_T`, that is `|A₁| ≤ 1`.
* `PhotonFrame.two_mul_sq_gamma_mul_add_le` and `PhotonFrame.sq_A2_le`:
  `2 γ² (g₁ + g₂)² ≤ (σ_T + g₁ − γ² g₂) σ_L`, that is the refined bound
  `A₂² ≤ R (1 + A₁) / 2` with `R = σ_L / σ_T`. This is the improved bound of Soffer and Teryaev; the
  factor `1/2` reflects the normalisation of `PhotonFrame.sigmaLTPrime` as a single antisymmetric
  entry, and the sign in `1 + A₁` is that of the orientation `B.basis.det` used by
  `PhotonFrame.A1`.
* `PhotonFrame.abs_A2_le_sqrt`: the weaker bound `|A₂| ≤ √R`, which follows since `A₁ ≤ 1`.
* `PhotonFrame.abs_g2_le`: substituting both bounds into the inversion
  `g₂ = F₁ (A₂/γ − A₁)/(1 + γ²)` (`PhotonFrame.g1_eq_and_g2_eq_of_asymmetries`) bounds `g₂` by
  `F₁ (√R/γ + 1)/(1 + γ²)`; the frame supplies `γ > 0`.

Every statement is at one kinematic point.

## References

* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1, §§2–3.
* J. Soffer and O. V. Teryaev, *Improved positivity bound for deep inelastic scattering on
  transversely polarized nucleon*, arXiv:hep-ph/9906455 (1999).
* J. Soffer and O. V. Teryaev, *Positivity constraints and flavor dependence of higher twists*,
  Phys. Lett. B **490** (2000) 106, arXiv:hep-ph/0005132.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

open Kinematics Tensors.Hadronic Matrix Complex PauliMatrix
open scoped Kronecker ComplexOrder
open Module (Basis)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace PhotonFrame

variable {g : Bilin V} {K : DisKinematics V} (B : PhotonFrame g K)

/-- The photon polarisation vectors of the frame: the transverse directions `e₁`, `e₂` and the
longitudinal polarisation `ε_L`. -/
def polarization : Fin 3 → V := ![B.basis 1, B.basis 2, B.longitudinalPhoton]

@[simp] lemma polarization_zero : B.polarization 0 = B.basis 1 := (rfl)
@[simp] lemma polarization_one : B.polarization 1 = B.basis 2 := (rfl)
@[simp] lemma polarization_two : B.polarization 2 = B.longitudinalPhoton := (rfl)

/-- The matrix of forward virtual-photon–nucleon amplitudes in the basis (photon polarisation)
⊗ (nucleon helicity along `e₃`), built from the spin-independent part `W` and the spin-dependent
part `A` of the hadronic tensor: `W ⊗ 1 + i ∑ₖ A(eₖ) ⊗ σₖ`, with the tensors evaluated on the
photon polarisations `PhotonFrame.polarization`. -/
def comptonMatrix (W : Bilin V) (A : V →ₗ[ℝ] Bilin V) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  (of fun a b => (W (B.polarization a) (B.polarization b) : ℂ)) ⊗ₖ 1 +
    I • ∑ k : Fin 3,
      (of fun a b => (A (B.basis k.succ) (B.polarization a) (B.polarization b) : ℂ)) ⊗ₖ
        pauliMatrix (Sum.inr k)

/-- The entries of `comptonMatrix`. -/
@[simp low] lemma comptonMatrix_apply (W : Bilin V) (A : V →ₗ[ℝ] Bilin V) (a b : Fin 3)
    (h h' : Fin 2) :
    B.comptonMatrix W A (a, h) (b, h') =
      W (B.polarization a) (B.polarization b) * (1 : Matrix (Fin 2) (Fin 2) ℂ) h h' +
        I * ∑ k : Fin 3, A (B.basis k.succ) (B.polarization a) (B.polarization b) *
          pauliMatrix (Sum.inr k) h h' := by
  simp [comptonMatrix, Matrix.sum_apply]

/-- The partial trace of `comptonMatrix` against the matrix `(1 + s·σ)/2`, the nucleon density
matrix of rest-frame spin `s` when `‖s‖ ≤ 1`, is the hadronic tensor `W + i A(S)` of the spin
four-vector `S = ∑ₖ sₖ eₖ`, evaluated on the photon polarisations. -/
theorem partialTraceRight_comptonMatrix_mul_one_kronecker (W : Bilin V) (A : V →ₗ[ℝ] Bilin V)
    (s : Fin 3 → ℝ) :
    partialTraceRight (B.comptonMatrix W A *
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ ((1 / 2 : ℂ) • (1 + vectorMatrix s)))) =
      of fun a b => (W (B.polarization a) (B.polarization b) : ℂ) +
        I * A (∑ k : Fin 3, s k • B.basis k.succ) (B.polarization a) (B.polarization b) := by
  have h₁ : trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / 2 : ℂ) • (1 + vectorMatrix s))) = 1 := by
    simp [trace_vectorMatrix]
  have hσ (k : Fin 3) :
      trace (pauliMatrix (Sum.inr k) * ((1 / 2 : ℂ) • (1 + vectorMatrix s))) = (s k : ℂ) := by
    have h₀ := trace_pauliMatrix_mul_pauliMatrix (Sum.inl 0) (Sum.inr k)
    rw [pauliMatrix_inl_zero_eq_one, Matrix.one_mul] at h₀
    simp [vectorMatrix, Matrix.mul_add, trace_sum, h₀, KroneckerDelta.kroneckerDelta,
      Finset.mul_sum]
    ring
  have hsum (f : Fin 3 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
      partialTraceRight (∑ k, f k) = ∑ k, partialTraceRight (f k) :=
    map_sum (AddMonoidHom.mk' partialTraceRight partialTraceRight_add) f _
  rw [comptonMatrix, Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, partialTraceRight_add,
    partialTraceRight_smul, hsum]
  simp only [← mul_kronecker_mul, Matrix.mul_one, partialTraceRight_kronecker, h₁, hσ, one_smul]
  ext a b
  simp [Matrix.sum_apply, map_sum, Finset.mul_sum]

/-- For a symmetric spin-independent part and an alternating spin-dependent part,
`comptonMatrix` is Hermitian. -/
theorem isHermitian_comptonMatrix {W : Bilin V} {A : V →ₗ[ℝ] Bilin V} (hW : W.IsSymm)
    (hA : ∀ s, (A s).IsAlt) : (B.comptonMatrix W A).IsHermitian := by
  have hW' : (of fun a b => (W (B.polarization a) (B.polarization b) : ℂ))ᴴ =
      of fun a b => (W (B.polarization a) (B.polarization b) : ℂ) := by
    ext a b
    simp [hW.eq (B.polarization a)]
  have hA' (k : Fin 3) :
      (of fun a b => (A (B.basis k.succ) (B.polarization a) (B.polarization b) : ℂ))ᴴ =
        (-1 : ℂ) • of fun a b =>
          (A (B.basis k.succ) (B.polarization a) (B.polarization b) : ℂ) := by
    ext a b
    simp [← (hA _).neg_eq (B.polarization a)]
  rw [IsHermitian, comptonMatrix, conjTranspose_add, conjTranspose_smul, conjTranspose_sum]
  simp only [conjTranspose_kronecker, conjTranspose_one, hW', hA', pauliMatrix_selfAdjoint,
    smul_kronecker, ← Finset.smul_sum, smul_smul, star_def, conj_I]
  norm_num

/-- Real part of the quadratic form of the Compton matrix on the state `(e₁ ∓ i e₂) ⊗ |+⟩`. -/
private lemma re_transverse (W : Bilin V) (A : V →ₗ[ℝ] Bilin V) (t : ℝ) :
    re (star (fun i : Fin 3 × Fin 2 => ![1, -t * I, 0] i.1 * ![1, 0] i.2) ⬝ᵥ
        B.comptonMatrix W A *ᵥ fun i => ![1, -t * I, 0] i.1 * ![1, 0] i.2) =
      W (B.basis 1) (B.basis 1) + t ^ 2 * W (B.basis 2) (B.basis 2) +
        2 * t * B.sigmaTTPrime (A (B.basis 3)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    comptonMatrix_apply, pauliMatrix]
  ring

/-- Real part of the quadratic form of the Compton matrix on the state `ε_L ⊗ |−⟩`. -/
private lemma re_longitudinal (W : Bilin V) (A : V →ₗ[ℝ] Bilin V) :
    re (star (fun i : Fin 3 × Fin 2 => ![0, 0, 1] i.1 * ![0, 1] i.2) ⬝ᵥ
        B.comptonMatrix W A *ᵥ fun i => ![0, 0, 1] i.1 * ![0, 1] i.2) =
      B.sigmaL W := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    comptonMatrix_apply, pauliMatrix]

/-- Real part of the interference of `(e₁ − i t e₂) ⊗ |+⟩` with `ε_L ⊗ |−⟩`. -/
private lemma re_interference (W : Bilin V) (A : V →ₗ[ℝ] Bilin V) (t : ℝ) :
    re (star (fun i : Fin 3 × Fin 2 => ![1, -t * I, 0] i.1 * ![1, 0] i.2) ⬝ᵥ
        B.comptonMatrix W A *ᵥ fun i => ![0, 0, 1] i.1 * ![0, 1] i.2) =
      A (B.basis 2) (B.basis 1) B.longitudinalPhoton -
        t * A (B.basis 1) (B.basis 2) B.longitudinalPhoton := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    comptonMatrix_apply, pauliMatrix]
  ring

variable {B} {W : Bilin V} {A : V →ₗ[ℝ] Bilin V}

/-- Positivity of the forward amplitudes makes the longitudinal absorption `σ_L` nonnegative. -/
theorem sigmaL_nonneg_of_posSemidef (hH : (B.comptonMatrix W A).PosSemidef) :
    0 ≤ B.sigmaL W := by
  have h := hH.re_dotProduct_nonneg
    (fun i : Fin 3 × Fin 2 => ![0, 0, 1] i.1 * ![0, 1] i.2)
  rwa [RCLike.re_to_complex, B.re_longitudinal] at h

/-- The transverse helicity difference for target spin along the photon is bounded by the
transverse absorption, `|σ_TT'| ≤ σ_T`: the photon states `e₁ ∓ i e₂` on nucleon helicity `+1/2`
are absorbed with the nonnegative probabilities `σ_T ± σ_TT'`. -/
theorem abs_sigmaTTPrime_le_sigmaT (hH : (B.comptonMatrix W A).PosSemidef) :
    |B.sigmaTTPrime (A (B.basis 3))| ≤ B.sigmaT W := by
  have h₁ := hH.re_dotProduct_nonneg
    (fun i : Fin 3 × Fin 2 => ![1, -((1 : ℝ) : ℂ) * I, 0] i.1 * ![1, 0] i.2)
  have h₂ := hH.re_dotProduct_nonneg
    (fun i : Fin 3 × Fin 2 => ![1, -((-1 : ℝ) : ℂ) * I, 0] i.1 * ![1, 0] i.2)
  rw [RCLike.re_to_complex, B.re_transverse] at h₁ h₂
  rw [sigmaT_apply, abs_le]
  constructor <;> linarith

/-- Positivity of the forward amplitudes makes the transverse absorption `σ_T` nonnegative. -/
theorem sigmaT_nonneg_of_posSemidef (hH : (B.comptonMatrix W A).PosSemidef) :
    0 ≤ B.sigmaT W :=
  (abs_nonneg _).trans (abs_sigmaTTPrime_le_sigmaT hH)

/-- The Cauchy–Schwarz bound on the longitudinal-transverse interference. The photon state
`e₁ − i e₂` on nucleon helicity `+1/2`, absorbed with probability `2 (σ_T + σ_TT')`, and the
longitudinal photon on nucleon helicity `−1/2`, absorbed with probability `σ_L`, interfere through
the transverse-spin parts `A(e₁)` and `A(e₂)`; the real part of the interference is the left-hand
side before squaring. -/
theorem sq_sub_le_two_mul_sigmaT_add_sigmaTTPrime_mul_sigmaL
    (hH : (B.comptonMatrix W A).PosSemidef) :
    (A (B.basis 2) (B.basis 1) B.longitudinalPhoton -
        A (B.basis 1) (B.basis 2) B.longitudinalPhoton) ^ 2 ≤
      2 * (B.sigmaT W + B.sigmaTTPrime (A (B.basis 3))) * B.sigmaL W := by
  set x : Fin 3 × Fin 2 → ℂ := fun i => ![1, -((1 : ℝ) : ℂ) * I, 0] i.1 * ![1, 0] i.2 with hx
  set y : Fin 3 × Fin 2 → ℂ := fun i => ![0, 0, 1] i.1 * ![0, 1] i.2 with hy
  have hcs := hH.normSq_star_dotProduct_mulVec_le x y
  have hre : re (star x ⬝ᵥ B.comptonMatrix W A *ᵥ y) ^ 2 ≤
      RCLike.normSq (star x ⬝ᵥ B.comptonMatrix W A *ᵥ y) := by
    rw [RCLike.normSq_to_complex, normSq_apply]
    nlinarith [sq_nonneg (im (star x ⬝ᵥ B.comptonMatrix W A *ᵥ y))]
  rw [RCLike.re_to_complex, RCLike.re_to_complex, hx, hy, B.re_transverse,
    B.re_longitudinal] at hcs
  rw [hx, hy, B.re_interference, one_mul] at hre
  rw [sigmaT_apply]
  nlinarith

/-! ### The decomposed tensor -/

variable (B) in
/-- For the decomposed spin-dependent tensor, the longitudinal-target spin `e₃` gives the
transverse helicity difference `g₁ − γ² g₂`. -/
private lemma sigmaTTPrime_fromG1G2LinearMap (g₁ g₂ : ℝ) :
    B.sigmaTTPrime (fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 3)) =
      g₁ - K.gammaSq g * g₂ := by
  have h := fromG1G2LinearMap_apply_S B.basis.det B.longitudinalTarget g₁ g₂
  simp only [longitudinalTarget_toDisKinematics, longitudinalTarget_S] at h
  rw [h, B.sigmaTTPrime_fromG1G2]

variable (B) in
/-- For the decomposed spin-dependent tensor, the transverse-spin interference entering the
Compton matrix is twice `σ_LT' = γ (g₁ + g₂)`. -/
private lemma interference_fromG1G2LinearMap (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 2) (B.basis 1) B.longitudinalPhoton -
        fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1) (B.basis 2) B.longitudinalPhoton =
      2 * (K.gamma g * (g₁ + g₂)) := by
  have hq (i : Fin 4) (hi : i ≠ 0) (hi' : i ≠ 3) : g (B.basis i) K.q = 0 := by
    rw [B.isSymm.eq]; exact B.apply_q_basis_eq_zero hi hi'
  have h₁ : fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 1) (B.basis 2)
      B.longitudinalPhoton = -(K.gamma g * (g₁ + g₂)) := by
    have h := B.sigmaLTPrime_fromG1G2 g₁ g₂
    rw [B.sigmaLTPrime_eq_of_isAlt (isAlt_fromG1G2 _ _ _ _), ← (isAlt_fromG1G2 _ _ _ _).neg_eq,
      ← fromG1G2LinearMap_apply_S] at h
    simp only [transverseTarget_toDisKinematics, transverseTarget_S] at h
    linarith
  have h₂ : fromG1G2LinearMap g B.basis.det K g₁ g₂ (B.basis 2) (B.basis 1)
      B.longitudinalPhoton = K.gamma g * (g₁ + g₂) := by
    rw [fromG1G2LinearMap_apply_of_apply_q_eq_zero _ _ _ _ _ (hq 2 (by decide) (by decide))]
    simp only [LinearMap.smul_apply, smul_eq_mul, spinStructureOneLinearMap_apply,
      AlternatingMap.bilinMap_apply]
    rw [B.sqrt_M2_eq, B.p_dot_q, B.gamma_eq]
    have h : B.basis.det ![B.basis 1, B.longitudinalPhoton, K.q, B.basis 2] =
        Real.sqrt (K.Q2 g) := by
      have hσ : ![B.basis 1, B.longitudinalPhoton, K.q, B.basis 2] =
          ![B.longitudinalPhoton, B.basis 2, K.q, B.basis 1] ∘
            (Equiv.swap 0 1 * Equiv.swap 0 3 : Equiv.Perm (Fin 4)) := by
        ext i; fin_cases i <;> rfl
      rw [← B.det_longitudinalPhoton_basis_two_q_basis_one, hσ, AlternatingMap.map_perm]
      simp [Equiv.Perm.sign_mul]
    rw [h]
    field_simp [B.mass_pos.ne', B.energy_pos.ne']
  rw [h₁, h₂]
  ring

variable {F1 F2c g₁ g₂ : ℝ}

/-- For the decomposed spin-dependent tensor, `|g₁ − γ² g₂| ≤ σ_T`. -/
theorem abs_sub_gammaSq_mul_le_sigmaT
    (hH : (B.comptonMatrix W (fromG1G2LinearMap g B.basis.det K g₁ g₂)).PosSemidef) :
    |g₁ - K.gammaSq g * g₂| ≤ B.sigmaT W := by
  rw [← B.sigmaTTPrime_fromG1G2LinearMap]
  exact abs_sigmaTTPrime_le_sigmaT hH

/-- For the decomposed spin-dependent tensor, the longitudinal-transverse interference
`σ_LT' = γ (g₁ + g₂)` obeys `2 σ_LT'² ≤ (σ_T + σ_TT') σ_L` with `σ_TT' = g₁ − γ² g₂`. -/
theorem two_mul_sq_gamma_mul_add_le
    (hH : (B.comptonMatrix W (fromG1G2LinearMap g B.basis.det K g₁ g₂)).PosSemidef) :
    2 * (K.gamma g * (g₁ + g₂)) ^ 2 ≤ (B.sigmaT W + (g₁ - K.gammaSq g * g₂)) * B.sigmaL W := by
  have h := sq_sub_le_two_mul_sigmaT_add_sigmaTTPrime_mul_sigmaL hH
  rw [B.interference_fromG1G2LinearMap, B.sigmaTTPrime_fromG1G2LinearMap] at h
  nlinarith

/-- A nonzero `F₁` of a decomposed tensor with positive forward amplitudes is positive. -/
private lemma F1_pos (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0)
    (hH : (B.comptonMatrix W A).PosSemidef) : 0 < F1 := by
  refine lt_of_le_of_ne ?_ (Ne.symm hF)
  rw [← B.sigmaT_eq_F1 hW]
  exact sigmaT_nonneg_of_posSemidef hH

/-- The virtual-photon asymmetry `A₁` of the decomposed tensor satisfies `|A₁| ≤ 1`. -/
theorem abs_A1_le_one (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0)
    (hH : (B.comptonMatrix W (fromG1G2LinearMap g B.basis.det K g₁ g₂)).PosSemidef) :
    |B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
        (by rwa [B.sigmaT_add_eq_F1 hW (isAlt_fromG1G2 _ _ _ _)])| ≤ 1 := by
  have hF0 := F1_pos hW hF hH
  rw [B.A1_eq hW hF, abs_div, abs_of_pos hF0, div_le_one hF0, ← B.sigmaT_eq_F1 hW]
  exact abs_sub_gammaSq_mul_le_sigmaT hH

/-- The refined positivity bound on the virtual-photon asymmetry `A₂` of the decomposed tensor,
`A₂² ≤ R (1 + A₁) / 2` with `R = σ_L / F₁`, in the form given by Soffer and Teryaev. -/
theorem sq_A2_le (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0)
    (hH : (B.comptonMatrix W (fromG1G2LinearMap g B.basis.det K g₁ g₂)).PosSemidef) :
    B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
        (by rwa [B.sigmaT_add_eq_F1 hW (isAlt_fromG1G2 _ _ _ _)]) ^ 2 ≤
      B.sigmaL W / F1 * (1 + B.A1 (W + fromG1G2 B.basis.det B.longitudinalTarget g₁ g₂)
        (by rwa [B.sigmaT_add_eq_F1 hW (isAlt_fromG1G2 _ _ _ _)])) / 2 := by
  have hF0 := F1_pos hW hF hH
  have h := two_mul_sq_gamma_mul_add_le hH
  rw [B.sigmaT_eq_F1 hW] at h
  rw [B.A1_eq hW hF, B.A2_eq hW hF, div_pow, div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-- The positivity bound `|A₂| ≤ √R` on the virtual-photon asymmetry `A₂` of the decomposed
tensor, with `R = σ_L / F₁`. It follows from `sq_A2_le` because `A₁ ≤ 1`. -/
theorem abs_A2_le_sqrt (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0)
    (hH : (B.comptonMatrix W (fromG1G2LinearMap g B.basis.det K g₁ g₂)).PosSemidef) :
    |B.A2 (W + fromG1G2 B.basis.det B.transverseTarget g₁ g₂)
        (by rwa [B.sigmaT_add_eq_F1 hW (isAlt_fromG1G2 _ _ _ _)])| ≤
      √(B.sigmaL W / F1) := by
  have hR : 0 ≤ B.sigmaL W / F1 :=
    div_nonneg (sigmaL_nonneg_of_posSemidef hH) (F1_pos hW hF hH).le
  have h₁ := (abs_le.mp (B.abs_A1_le_one hW hF hH)).2
  have h₂ := B.sq_A2_le hW hF hH
  exact Real.abs_le_sqrt (by nlinarith)

/-- The positivity bound on `g₂` of the decomposed tensor, obtained by substituting
`|A₁| ≤ 1` and `|A₂| ≤ √R` into the inversion `g₂ = F₁ (A₂/γ − A₁)/(1 + γ²)`, with
`R = σ_L / F₁`. The bound degenerates as `γ → 0`. -/
theorem abs_g2_le (hW : IsF1F2Decomposition g K W F1 F2c) (hF : F1 ≠ 0)
    (hH : (B.comptonMatrix W (fromG1G2LinearMap g B.basis.det K g₁ g₂)).PosSemidef) :
    |g₂| ≤ F1 * (√(B.sigmaL W / F1) / K.gamma g + 1) / (1 + K.gammaSq g) := by
  have hF0 := F1_pos hW hF hH
  have hγ := B.gamma_pos
  have ha₁ := B.abs_A1_le_one hW hF hH
  have ha₂ := B.abs_A2_le_sqrt hW hF hH
  have h1 : 0 < 1 + K.gammaSq g := by rw [← B.gamma_sq]; positivity
  obtain ⟨-, h⟩ := B.g1_eq_and_g2_eq_of_asymmetries hW hF g₁ g₂
  rw [h, abs_div, abs_mul, abs_of_pos hF0, abs_of_pos h1]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hF0.le) h1.le
  refine (abs_sub _ _).trans (add_le_add ?_ ha₁)
  rw [abs_div, abs_of_pos hγ]
  exact div_le_div_of_nonneg_right ha₂ hγ.le

end PhotonFrame

end EpsilonEridani.QFT.Scattering.DIS.Polarized
