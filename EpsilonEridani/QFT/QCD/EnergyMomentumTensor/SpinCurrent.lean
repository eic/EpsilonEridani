/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.QuarkPart
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Dirac spin current and the quark Belinfante improvement

For the symmetrized Dirac Lagrangian the spin current, with all indices lowered, is
`S_{κμν} = (i/8) ψ̄ {γ_κ, [γ_μ, γ_ν]} ψ`. It is completely antisymmetric in its three
indices. On the Dirac equation in a background gauge field its divergence is
`∂^κ S_{κμν} = K_{νμ} - K_{μν}`, where `K` is the gauge-invariant kinetic tensor.
Consequently its half-divergence improves the kinetic tensor to `quarkPart`.
The canonical tensor with ordinary derivatives also requires the gauge-field improvement.

We use the same Clifford and Dirac conjugation conventions as `QuarkPart.lean`.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex ComplexConjugate

variable {n m : Type*} [Fintype m]

/-- The matrix of the Dirac spin-current bilinear, before the factor `1/8`. -/
private def spinMatrix (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (κ μ ν : n) :
    Matrix m m ℂ :=
  I • (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) + (γ μ * γ ν - γ ν * γ μ) * γ κ))

/-- The Dirac spin current `S_{κμν} = Re (i ψ̄ {γ_κ, [γ_μ, γ_ν]} ψ)/8`, with lower
indices. The real part is redundant for Dirac-self-adjoint gamma matrices. -/
def quarkSpinCurrent (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) :
    n → Matrix n n ℝ :=
  fun κ => Matrix.of fun μ ν => (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ ψ).re / 8

/-- The entries of the spin current in terms of the Dirac bilinear. -/
lemma quarkSpinCurrent_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (κ μ ν : n) : quarkSpinCurrent β γ ψ κ μ ν =
      (I * (star ψ ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ ψ)).re / 8 := by
  simp [quarkSpinCurrent, spinMatrix, smul_mulVec, dotProduct_smul]

variable {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ}

/-- The spin current is antisymmetric in its last two indices. -/
theorem quarkSpinCurrent_swap_last (ψ : m → ℂ) (κ μ ν : n) :
    quarkSpinCurrent β γ ψ κ ν μ = -quarkSpinCurrent β γ ψ κ μ ν := by
  have h : spinMatrix β γ κ ν μ = -spinMatrix β γ κ μ ν := by
    simp only [spinMatrix, ← neg_sub (γ μ * γ ν) (γ ν * γ μ), mul_neg, neg_mul,
      ← neg_add, smul_neg]
  simp [quarkSpinCurrent, h, neg_mulVec, dotProduct_neg, neg_div]

/-- The spin current vanishes when its last two indices agree. -/
@[simp]
theorem quarkSpinCurrent_apply_self_right (ψ : m → ℂ) (κ μ : n) :
    quarkSpinCurrent β γ ψ κ μ μ = 0 := by
  simp [quarkSpinCurrent_apply]

variable [DecidableEq m]

/-- The spin current is antisymmetric in its first two indices by the Clifford relation. -/
theorem quarkSpinCurrent_swap_first {g : Matrix n n ℝ}
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (ψ : m → ℂ) (κ μ ν : n) :
    quarkSpinCurrent β γ ψ μ κ ν = -quarkSpinCurrent β γ ψ κ μ ν := by
  have h : spinMatrix β γ μ κ ν + spinMatrix β γ κ μ ν = 0 := by
    simp only [spinMatrix, ← smul_add, ← mul_add]
    have he : γ μ * (γ κ * γ ν - γ ν * γ κ) + (γ κ * γ ν - γ ν * γ κ) * γ μ +
        (γ κ * (γ μ * γ ν - γ ν * γ μ) + (γ μ * γ ν - γ ν * γ μ) * γ κ) =
        (γ μ * γ κ + γ κ * γ μ) * γ ν - γ ν * (γ μ * γ κ + γ κ * γ μ) := by
      noncomm_ring
    rw [he, hcliff]
    simp
  simp [quarkSpinCurrent, eq_neg_of_add_eq_zero_left h, neg_mulVec, dotProduct_neg, neg_div]

/-- The spin current vanishes when its first two indices agree, as required of the
Belinfante superpotential. -/
theorem quarkSpinCurrent_apply_self_left {g : Matrix n n ℝ}
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (ψ : m → ℂ) (κ ν : n) : quarkSpinCurrent β γ ψ κ κ ν = 0 := by
  have h := quarkSpinCurrent_swap_first (β := β) hcliff ψ κ κ ν
  linarith

/-- The matrix of the spin-current bilinear is Hermitian for Dirac-self-adjoint gamma matrices. -/
private theorem isHermitian_spinMatrix (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian) (κ μ ν : n) :
    (spinMatrix β γ κ μ ν).IsHermitian := by
  have hγH (ρ : n) : (γ ρ)ᴴ = β * γ ρ * β :=
    conjTranspose_eq_mul_mul_of_isHermitian_mul hβ hββ (hβγ ρ)
  have hcancel (X : Matrix m m ℂ) : β * (β * X) = X := by
    rw [← Matrix.mul_assoc, hββ, one_mul]
  simp only [IsHermitian, spinMatrix, Matrix.mul_add, Matrix.mul_sub, sub_mul,
    conjTranspose_smul,
    Complex.star_def, conj_I, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, hγH,
    hβ.eq, Matrix.mul_assoc, hcancel, hββ, mul_one, neg_smul]
  rw [← smul_neg]
  congr 1
  abel

/-- For Dirac-self-adjoint gamma matrices, the complex spin-current bilinear is real. -/
theorem ofReal_quarkSpinCurrent_apply (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian) (ψ : m → ℂ) (κ μ ν : n) :
    (quarkSpinCurrent β γ ψ κ μ ν : ℂ) =
      I * (star ψ ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ ψ) / 8 := by
  have hH := isHermitian_spinMatrix hβ hββ hβγ κ μ ν
  have hr := Complex.conj_eq_iff_re.mp (hH.star_dotProduct_mulVec_comm ψ ψ)
  simp only [quarkSpinCurrent, Matrix.of_apply, ofReal_div, ofReal_ofNat]
  rw [hr]
  simp [spinMatrix, smul_mulVec, dotProduct_smul]

omit [DecidableEq m] in
/-- The line derivative of the spin current is twice the real part of its bilinear with the
field derivative in the right slot (including the normalization `1/8`). -/
private theorem hasLineDerivAt_quarkSpinCurrent_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : E → m → ℂ} {x v : E} {dψ : m → ℂ}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (κ μ ν : n) (hH : (spinMatrix β γ κ μ ν).IsHermitian) :
    HasLineDerivAt ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν)
      ((star (ψ x) ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ dψ).re / 4) x v := by
  let H := spinMatrix β γ κ μ ν
  have hb : IsBilinearMap ℝ fun (u w : m → ℂ) => (star u ⬝ᵥ H *ᵥ w).re :=
    { add_left _ _ _ := by simp [star_add, add_dotProduct]
      smul_left _ _ _ := by simp [star_smul, smul_dotProduct, Complex.real_smul]
      add_right _ _ _ := by simp [mulVec_add, dotProduct_add]
      smul_right _ _ _ := by simp [mulVec_smul, dotProduct_smul, Complex.real_smul] }
  have hu : HasDerivAt (fun t : ℝ => ψ (x + t • v)) dψ 0 := hasDerivAt_pi.mpr hψ
  have hd := (hb.toContinuousBilinearMap.hasDerivAt_of_bilinear
    (fun _ => hu) (fun _ => hu)).div_const 8
  have he : (star dψ ⬝ᵥ H *ᵥ ψ x).re = (star (ψ x) ⬝ᵥ H *ᵥ dψ).re := by
    rw [← hH.star_dotProduct_mulVec_comm (ψ x) dψ, Complex.star_def, conj_re]
  have htwo (z : ℝ) : (z + z) / 8 = z / 4 := by ring
  simpa only [HasLineDerivAt, IsBilinearMap.toContinuousBilinearMap_apply, zero_smul, add_zero,
    quarkSpinCurrent, Matrix.of_apply, he, htwo, H] using hd

variable [Fintype n] [DecidableEq n]

/-- On the Dirac equation the contracted variation of the spin current along the covariant
field derivatives gives the antisymmetric part of the kinetic tensor. -/
private theorem sum_spinMatrix_eq_quarkKinetic_sub {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hβ : β.IsHermitian) (hββ : β * β = 1) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ) (μ ν : n) :
    (∑ ρ, ∑ κ, g⁻¹ ρ κ * (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ Dψ ρ).re / 4) =
      quarkKinetic β γ ψ Dψ ν μ - quarkKinetic β γ ψ Dψ μ ν := by
  let C := γ μ * γ ν - γ ν * γ μ
  have hC : Commute M C := ((hMγ μ).mul_right (hMγ ν)).sub_right ((hMγ ν).mul_right (hMγ μ))
  have hβC : (β * C)ᴴ = -(β * C) := by
    have hγH (ρ : n) : (γ ρ)ᴴ = β * γ ρ * β :=
      conjTranspose_eq_mul_mul_of_isHermitian_mul hβ hββ (hβγ ρ)
    simp only [C, mul_sub, conjTranspose_sub, conjTranspose_mul, hγH, hβ.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc β β, hββ, one_mul, mul_one]
    noncomm_ring
  have hMβ : Mᴴ * β = β * M := by simpa only [conjTranspose_mul, hβ.eq] using hM.eq
  have hCM : (β * C * M)ᴴ = -(β * C * M) := by
    rw [conjTranspose_mul, hβC, mul_neg, ← Matrix.mul_assoc, hMβ, Matrix.mul_assoc β M, hC.eq,
      ← Matrix.mul_assoc]
  have hz : (star ψ ⬝ᵥ (β * C * M) *ᵥ ψ).re = 0 :=
    re_star_dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg hCM ψ
  have hraise (ρ : n) : ∑ κ, (g⁻¹ ρ κ : ℂ) • spinMatrix β γ κ μ ν =
      I • (β * (gammaUp g γ ρ * C + C * gammaUp g γ ρ)) := by
    simp only [spinMatrix, C, gammaUp_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, smul_comm _ I, ← Finset.smul_sum]
  have hsum : ∑ ρ, (gammaUp g γ ρ * C + C * gammaUp g γ ρ) *ᵥ Dψ ρ =
      (2 : ℂ) • C *ᵥ (∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ) +
        (4 : ℂ) • (γ ν *ᵥ Dψ μ - γ μ *ᵥ Dψ ν) := by
    have hp (ρ : n) : gammaUp g γ ρ * C + C * gammaUp g γ ρ =
        (2 : ℂ) • (C * gammaUp g γ ρ) + (4 * (1 : Matrix n n ℝ) ρ μ : ℂ) • γ ν -
          (4 * (1 : Matrix n n ℝ) ρ ν : ℂ) • γ μ := by
      have h : gammaUp g γ ρ * C - C * gammaUp g γ ρ =
          (4 * (1 : Matrix n n ℝ) ρ μ : ℂ) • γ ν -
            (4 * (1 : Matrix n n ℝ) ρ ν : ℂ) • γ μ :=
        gammaUp_mul_commutator_sub_commutator_mul_gammaUp hdet hcliff ρ μ ν
      linear_combination (norm := module) h
    simp only [hp, add_mulVec, sub_mulVec, smul_mulVec, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum, ← mulVec_mulVec, ← mulVec_sum]
    simp [Matrix.one_apply, apply_ite, ite_smul, ← smul_sub, add_sub_assoc]
  have hcontract : (∑ ρ, ∑ κ, g⁻¹ ρ κ * (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ Dψ ρ).re / 4) =
      (I * (star ψ ⬝ᵥ β *ᵥ (∑ ρ, (gammaUp g γ ρ * C + C * gammaUp g γ ρ) *ᵥ Dψ ρ))).re / 4 := by
    simp only [← Finset.sum_div, ← re_ofReal_mul, ← re_sum]
    simp only [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← dotProduct_sum,
      ← sum_mulVec, hraise]
    simp only [smul_mulVec, ← Finset.smul_sum, dotProduct_smul, smul_eq_mul]
    simp only [← mulVec_mulVec, ← mulVec_sum]
  rw [hcontract, hsum, sum_gammaUp_mulVec_eq_of_diracEq hdirac]
  simp only [quarkKinetic_apply_of_isHermitian ψ Dψ ν μ (hβγ ν),
    quarkKinetic_apply_of_isHermitian ψ Dψ μ ν (hβγ μ), mulVec_add, mulVec_sub,
    mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, mulVec_mulVec, smul_eq_mul]
  simp only [← Matrix.mul_assoc, mul_add, mul_sub, add_re, sub_re]
  -- The mass term vanishes by anti-Hermiticity; the remaining two terms are the kinetic tensor.
  norm_num [mul_re, mul_im, hz]
  ring

/-- The divergence of the Dirac spin current is the antisymmetric part of the quark kinetic
tensor on the Dirac equation in a background colour connection `A`. The ordinary derivatives
`dψ` enter the divergence, while the kinetic tensor uses the covariant derivatives
`Dψ ρ = ∂_ρ ψ + A_ρ ψ`. The colour connection is anti-Hermitian and commutes with the spin
matrices and Dirac conjugation. -/
theorem sum_lineDeriv_quarkSpinCurrent_eq_quarkKinetic_sub {g : Matrix n n ℝ}
    (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {x : n → ℝ} {dψ Dψ : n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ, (A ρ)ᴴ = -A ρ) (hAβ : ∀ ρ, Commute (A ρ) β)
    (hAγ : ∀ ρ μ, Commute (A ρ) (γ μ)) (hDψ : ∀ ρ, Dψ ρ = dψ ρ + A ρ *ᵥ ψ x)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ x) (μ ν : n) :
    ∑ ρ, ∑ κ, g⁻¹ ρ κ *
      lineDeriv ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν) x (Pi.single ρ 1) =
        quarkKinetic β γ (ψ x) Dψ ν μ - quarkKinetic β γ (ψ x) Dψ μ ν := by
  rw [← sum_spinMatrix_eq_quarkKinetic_sub hdet hβ hββ hβγ hcliff hM hMγ hdirac μ ν]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
  have hH := isHermitian_spinMatrix hβ hββ hβγ κ μ ν
  have hC : Commute (A ρ) (γ μ * γ ν - γ ν * γ μ) :=
    ((hAγ ρ μ).mul_right (hAγ ρ ν)).sub_right ((hAγ ρ ν).mul_right (hAγ ρ μ))
  have hcomm : Commute (A ρ) (spinMatrix β γ κ μ ν) :=
    ((hAβ ρ).mul_right (((hAγ ρ κ).mul_right hC).add_right
      (hC.mul_right (hAγ ρ κ)))).smul_right I
  have hHA : (spinMatrix β γ κ μ ν * A ρ)ᴴ = -(spinMatrix β γ κ μ ν * A ρ) := by
    rw [conjTranspose_mul, hH.eq, hA, neg_mul, hcomm.eq]
  have hzero : (star (ψ x) ⬝ᵥ (spinMatrix β γ κ μ ν * A ρ) *ᵥ ψ x).re = 0 :=
    re_star_dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg hHA (ψ x)
  -- The infinitesimal colour rotation makes no contribution to the derivative.
  rw [(hasLineDerivAt_quarkSpinCurrent_apply (hψ ρ) κ μ ν hH).lineDeriv, hDψ ρ,
    mulVec_add, dotProduct_add, add_re, mulVec_mulVec, hzero, add_zero, mul_div_assoc]

/-- The quark Belinfante improvement is half the divergence of its explicit spin current.
This symmetrizes the gauge-invariant kinetic tensor on solutions of the Dirac equation. -/
theorem quarkPart_eq_quarkKinetic_add_spinCurrent_divergence {g : Matrix n n ℝ}
    (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {x : n → ℝ} {dψ Dψ : n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ, (A ρ)ᴴ = -A ρ) (hAβ : ∀ ρ, Commute (A ρ) β)
    (hAγ : ∀ ρ μ, Commute (A ρ) (γ μ)) (hDψ : ∀ ρ, Dψ ρ = dψ ρ + A ρ *ᵥ ψ x)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ x) (μ ν : n) :
    quarkPart β γ (ψ x) Dψ μ ν = quarkKinetic β γ (ψ x) Dψ μ ν +
      (∑ ρ, ∑ κ, g⁻¹ ρ κ *
        lineDeriv ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν) x (Pi.single ρ 1)) / 2 := by
  rw [quarkPart_apply, sum_lineDeriv_quarkSpinCurrent_eq_quarkKinetic_sub hdet hβ hββ hβγ hcliff
    hM hMγ hψ hA hAβ hAγ hDψ hdirac]
  ring

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
