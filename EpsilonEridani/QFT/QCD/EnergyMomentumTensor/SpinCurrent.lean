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
`S_{κμν} = (i/8) ψ‾ {γ_κ, [γ_μ, γ_ν]} ψ`. It is completely antisymmetric in its three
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

/-- The Dirac spin current `S_{κμν} = Re (i ψ‾ {γ_κ, [γ_μ, γ_ν]} ψ)/8`, with lower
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

variable [DecidableEq m] in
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

variable [DecidableEq m] in
/-- The spin current vanishes when its first two indices agree, as required of the
Belinfante superpotential. -/
theorem quarkSpinCurrent_apply_self_left {g : Matrix n n ℝ}
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (ψ : m → ℂ) (κ ν : n) : quarkSpinCurrent β γ ψ κ κ ν = 0 := by
  have h := quarkSpinCurrent_swap_first (β := β) hcliff ψ κ κ ν
  linarith

/-- The matrix of the spin-current bilinear is Hermitian for Dirac-self-adjoint gamma matrices. -/
private theorem isHermitian_spinMatrix (hβ : β.IsHermitian)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian) (κ μ ν : n) :
    (spinMatrix β γ κ μ ν).IsHermitian := by
  let C := γ μ * γ ν - γ ν * γ μ
  have hC : (β * C)ᴴ = -(β * C) :=
    conjTranspose_mul_sub_mul_eq_neg_of_isHermitian_mul hβ (hβγ μ) (hβγ ν)
  have hCβ : Cᴴ * β = -(β * C) := by
    simpa only [conjTranspose_mul, hβ.eq] using hC
  have hγβ : (γ κ)ᴴ * β = β * γ κ := by
    simpa only [conjTranspose_mul, hβ.eq] using (hβγ κ).eq
  have hanti : (β * (γ κ * C + C * γ κ))ᴴ = -(β * (γ κ * C + C * γ κ)) := by
    simp only [Matrix.mul_add, conjTranspose_add, conjTranspose_mul, hβ.eq, Matrix.mul_assoc,
      hCβ, hγβ, mul_neg]
    rw [← Matrix.mul_assoc Cᴴ β (γ κ), hCβ, ← Matrix.mul_assoc (γ κ)ᴴ β C, hγβ]
    noncomm_ring
  change (I • (β * (γ κ * C + C * γ κ)))ᴴ = _
  rw [conjTranspose_smul, Complex.star_def, conj_I, hanti, neg_smul, smul_neg, neg_neg]
  rfl

/-- For Dirac-self-adjoint gamma matrices, the complex spin-current bilinear is real. -/
theorem ofReal_quarkSpinCurrent_apply (hβ : β.IsHermitian)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian) (ψ : m → ℂ) (κ μ ν : n) :
    (quarkSpinCurrent β γ ψ κ μ ν : ℂ) =
      I * (star ψ ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ ψ) / 8 := by
  have hH := isHermitian_spinMatrix hβ hβγ κ μ ν
  have hr := Complex.conj_eq_iff_re.mp (hH.star_dotProduct_mulVec_comm ψ ψ)
  simp only [quarkSpinCurrent, Matrix.of_apply, ofReal_div, ofReal_ofNat]
  rw [hr]
  simp [spinMatrix, smul_mulVec, dotProduct_smul]

/-- The line derivative of the spin current is twice the real part of its bilinear with the
field derivative in the right slot (including the normalization `1/8`). -/
theorem hasLineDerivAt_quarkSpinCurrent_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : E → m → ℂ} {x v : E} {dψ : m → ℂ}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (hβ : β.IsHermitian) (hβγ : ∀ μ, (β * γ μ).IsHermitian) (κ μ ν : n) :
    HasLineDerivAt ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν)
      ((I * (star (ψ x) ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ dψ)).re / 4) x v := by
  let H := spinMatrix β γ κ μ ν
  have hH : H.IsHermitian := isHermitian_spinMatrix hβ hβγ κ μ ν
  have hb : IsBilinearMap ℝ fun (u w : m → ℂ) => (star u ⬝ᵥ H *ᵥ w).re :=
    { add_left _ _ _ := by simp [star_add, add_dotProduct]
      smul_left _ _ _ := by simp [star_smul, smul_dotProduct, Complex.real_smul]
      add_right _ _ _ := by simp [mulVec_add, dotProduct_add]
      smul_right _ _ _ := by simp [mulVec_smul, dotProduct_smul, Complex.real_smul] }
  -- `HasLineDerivAt` is by definition `HasDerivAt` along the line `t ↦ x + t • v`.
  have hu : HasDerivAt (fun t : ℝ => ψ (x + t • v)) dψ 0 := hasDerivAt_pi.mpr hψ
  have hd := (hb.toContinuousBilinearMap.hasDerivAt_of_bilinear
    (fun _ => hu) (fun _ => hu)).div_const 8
  have he : (star dψ ⬝ᵥ H *ᵥ ψ x).re = (star (ψ x) ⬝ᵥ H *ᵥ dψ).re := by
    rw [← hH.star_dotProduct_mulVec_comm (ψ x) dψ, Complex.star_def, conj_re]
  have htwo (z : ℝ) : (z + z) / 8 = z / 4 := by ring
  simp only [IsBilinearMap.toContinuousBilinearMap_apply, zero_smul, add_zero, he, htwo] at hd
  simpa only [HasLineDerivAt, quarkSpinCurrent_apply, H, spinMatrix, smul_mulVec,
    dotProduct_smul, smul_eq_mul] using hd

/-- A matrix commuting with every gamma matrix also commutes with their commutators. -/
private theorem commute_gamma_commutator {X : Matrix m m ℂ}
    (hX : ∀ μ, Commute X (γ μ)) (μ ν : n) :
    Commute X (γ μ * γ ν - γ ν * γ μ) :=
  ((hX μ).mul_right (hX ν)).sub_right ((hX ν).mul_right (hX μ))

variable [Fintype n] [DecidableEq n]

/-- Raising the first spin-current index replaces its first gamma matrix by the raised one. -/
private theorem sum_smul_spinMatrix (g : Matrix n n ℝ) (ρ μ ν : n) :
    ∑ κ, (g⁻¹ ρ κ : ℂ) • spinMatrix β γ κ μ ν =
      I • (β * (gammaUp g γ ρ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * gammaUp g γ ρ)) := by
  simp only [spinMatrix, gammaUp_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, smul_comm _ I, ← Finset.smul_sum]

variable [DecidableEq m]

/-- Contracting the raised gamma anticommutator with field derivatives reduces to the contracted
Dirac operator and two uncontracted derivatives by the Clifford relation. -/
private theorem sum_gammaUp_anticommutator_mulVec {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (Dψ : n → m → ℂ) (μ ν : n) :
    let C := γ μ * γ ν - γ ν * γ μ
    ∑ ρ, (gammaUp g γ ρ * C + C * gammaUp g γ ρ) *ᵥ Dψ ρ =
      (2 : ℂ) • C *ᵥ (∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ) +
        (4 : ℂ) • (γ ν *ᵥ Dψ μ - γ μ *ᵥ Dψ ν) := by
  let C := γ μ * γ ν - γ ν * γ μ
  change ∑ ρ, (gammaUp g γ ρ * C + C * gammaUp g γ ρ) *ᵥ Dψ ρ =
      (2 : ℂ) • C *ᵥ (∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ) +
        (4 : ℂ) • (γ ν *ᵥ Dψ μ - γ μ *ᵥ Dψ ν)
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

/-- On the Dirac equation the contracted variation of the spin current along the covariant
field derivatives gives the antisymmetric part of the kinetic tensor. -/
private theorem sum_spinMatrix_eq_quarkKinetic_sub {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hβ : β.IsHermitian) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ) (μ ν : n) :
    (∑ ρ, ∑ κ, g⁻¹ ρ κ * (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ Dψ ρ).re / 4) =
      quarkKinetic β γ ψ Dψ ν μ - quarkKinetic β γ ψ Dψ μ ν := by
  let C := γ μ * γ ν - γ ν * γ μ
  have hC : Commute M C := commute_gamma_commutator hMγ μ ν
  have hβC : (β * C)ᴴ = -(β * C) :=
    conjTranspose_mul_sub_mul_eq_neg_of_isHermitian_mul hβ (hβγ μ) (hβγ ν)
  have hMβ : Mᴴ * β = β * M := by simpa only [conjTranspose_mul, hβ.eq] using hM.eq
  have hCM : (β * C * M)ᴴ = -(β * C * M) := by
    rw [conjTranspose_mul, hβC, mul_neg, ← Matrix.mul_assoc, hMβ, Matrix.mul_assoc β M, hC.eq,
      ← Matrix.mul_assoc]
  have hz : (star ψ ⬝ᵥ (β * C * M) *ᵥ ψ).re = 0 :=
    Matrix.re_star_dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg hCM ψ
  have hcontract :
      (∑ ρ, ∑ κ, (g⁻¹ ρ κ : ℂ) * (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ Dψ ρ)) =
        I * (star ψ ⬝ᵥ β *ᵥ (∑ ρ, (gammaUp g γ ρ * C + C * gammaUp g γ ρ) *ᵥ Dψ ρ)) := by
    calc
      _ = ∑ ρ, star ψ ⬝ᵥ (∑ κ, (g⁻¹ ρ κ : ℂ) • spinMatrix β γ κ μ ν) *ᵥ Dψ ρ := by
        simp [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul]
      _ = _ := by
        simp only [sum_smul_spinMatrix, C, mulVec_mulVec, smul_mulVec, dotProduct_smul,
          smul_eq_mul, mulVec_sum, dotProduct_sum, Finset.mul_sum]
  have hreal := congrArg (fun z : ℂ => z.re / 4) hcontract
  simp only [re_sum, re_ofReal_mul, Finset.sum_div] at hreal
  rw [hreal, sum_gammaUp_anticommutator_mulVec hdet hcliff,
    sum_gammaUp_mulVec_eq_of_diracEq hdirac]
  simp only [quarkKinetic_apply_of_isHermitian ψ Dψ ν μ (hβγ ν),
    quarkKinetic_apply_of_isHermitian ψ Dψ μ ν (hβγ μ), mulVec_add, mulVec_sub,
    mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, mulVec_mulVec, smul_eq_mul]
  simp only [← Matrix.mul_assoc]
  let z := star ψ ⬝ᵥ (β * C * M) *ᵥ ψ
  let u := star ψ ⬝ᵥ (β * γ ν) *ᵥ Dψ μ
  let w := star ψ ⬝ᵥ (β * γ μ) *ᵥ Dψ ν
  change (I * (2 * (-I * z) + 4 * (u - w))).re / 4 = (I * u).re - (I * w).re
  have he : I * (2 * (-I * z) + 4 * (u - w)) = 2 * z + 4 * (I * u) - 4 * (I * w) := by
    linear_combination -2 * z * I_mul_I
  rw [he, sub_re, add_re]
  simp only [← ofReal_ofNat, re_ofReal_mul]
  rw [show z.re = 0 from hz]
  -- After the mass term vanishes, (2 * 0 + 4 * Re(iu) - 4 * Re(iw)) / 4 = Re(iu) - Re(iw).
  ring

/-- The divergence of the Dirac spin current is the antisymmetric part of the quark kinetic
tensor on the Dirac equation in a background colour connection `A`. The ordinary derivatives
`dψ` enter the divergence, while the kinetic tensor uses the covariant derivatives
`Dψ ρ = ∂_ρ ψ + A_ρ ψ`. Multiplication by `β` makes the colour connection
skew-Hermitian, and the connection commutes with the gamma matrices. -/
theorem tensorDivergence_tensorPartialDeriv_quarkSpinCurrent {g : Matrix n n ℝ}
    (hdet : IsUnit g.det) (hβ : β.IsHermitian)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {x : n → ℝ} {dψ Dψ : n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ, (β * A ρ)ᴴ = -(β * A ρ))
    (hAγ : ∀ ρ μ, Commute (A ρ) (γ μ)) (hDψ : ∀ ρ, Dψ ρ = dψ ρ + A ρ *ᵥ ψ x)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ x) (μ ν : n) :
    tensorDivergence g
      (tensorPartialDeriv (fun y => Matrix.of fun κ ν => quarkSpinCurrent β γ (ψ y) κ μ ν) x) ν =
        quarkKinetic β γ (ψ x) Dψ ν μ - quarkKinetic β γ (ψ x) Dψ μ ν := by
  rw [← sum_spinMatrix_eq_quarkKinetic_sub hdet hβ hβγ hcliff hM hMγ hdirac μ ν]
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
  have hH := isHermitian_spinMatrix hβ hβγ κ μ ν
  let C := γ μ * γ ν - γ ν * γ μ
  let B := γ κ * C + C * γ κ
  have hC : Commute (A ρ) C := commute_gamma_commutator (hAγ ρ) μ ν
  have hcomm : Commute (A ρ) B :=
    ((hAγ ρ κ).mul_right hC).add_right (hC.mul_right (hAγ ρ κ))
  have hAβ : (A ρ)ᴴ * β = -(β * A ρ) := by
    simpa only [conjTranspose_mul, hβ.eq] using hA ρ
  have hHA : (spinMatrix β γ κ μ ν * A ρ)ᴴ = -(spinMatrix β γ κ μ ν * A ρ) := by
    rw [conjTranspose_mul, hH.eq]
    change (A ρ)ᴴ * (I • (β * B)) = -((I • (β * B)) * A ρ)
    rw [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, hAβ, neg_mul,
      Matrix.mul_assoc β (A ρ), hcomm.eq, ← Matrix.mul_assoc, smul_neg]
  have hzero : (star (ψ x) ⬝ᵥ (spinMatrix β γ κ μ ν * A ρ) *ᵥ ψ x).re = 0 :=
    Matrix.re_star_dotProduct_mulVec_self_eq_zero_of_conjTranspose_eq_neg hHA (ψ x)
  -- The infinitesimal colour rotation makes no contribution to the derivative.
  have hd := (hasLineDerivAt_quarkSpinCurrent_apply (hψ ρ) hβ hβγ κ μ ν).lineDeriv
  have hd' : lineDeriv ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν) x (Pi.single ρ 1) =
      (star (ψ x) ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ dψ ρ).re / 4 := by
    simpa only [spinMatrix, smul_mulVec, dotProduct_smul, smul_eq_mul] using hd
  rw [hd', hDψ ρ,
    mulVec_add, dotProduct_add, add_re, mulVec_mulVec, hzero, add_zero, mul_div_assoc]

/-- The quark Belinfante improvement is half the divergence of its explicit spin current.
This symmetrizes the gauge-invariant kinetic tensor on solutions of the Dirac equation. -/
theorem quarkPart_eq_quarkKinetic_add_tensorDivergence_tensorPartialDeriv_quarkSpinCurrent_div_two
    {g : Matrix n n ℝ}
    (hdet : IsUnit g.det) (hβ : β.IsHermitian)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {x : n → ℝ} {dψ Dψ : n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ, (β * A ρ)ᴴ = -(β * A ρ))
    (hAγ : ∀ ρ μ, Commute (A ρ) (γ μ)) (hDψ : ∀ ρ, Dψ ρ = dψ ρ + A ρ *ᵥ ψ x)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ x) (μ ν : n) :
    quarkPart β γ (ψ x) Dψ μ ν = quarkKinetic β γ (ψ x) Dψ μ ν +
      tensorDivergence g
        (tensorPartialDeriv (fun y => Matrix.of fun κ ν => quarkSpinCurrent β γ (ψ y) κ μ ν) x)
        ν / 2 := by
  rw [quarkPart_apply, tensorDivergence_tensorPartialDeriv_quarkSpinCurrent hdet hβ hβγ hcliff
    hM hMγ hψ hA hAγ hDψ hdirac]
  ring

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
