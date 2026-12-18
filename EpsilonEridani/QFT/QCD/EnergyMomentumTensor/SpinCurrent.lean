/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.QuarkPart
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Dirac spin current and the quark Belinfante improvement

For the symmetrized Dirac Lagrangian the spin current, with all indices lowered, is
`S_{κμν} = Re (i ψ‾ {γ_κ, [γ_μ, γ_ν]} ψ)/8`. Under the Clifford relation it is completely
antisymmetric in its three indices. On the Dirac equation in a background gauge field its
divergence is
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
indices. The real part is redundant when `β`, `β * γ κ`, `β * γ μ` and `β * γ ν` are
Hermitian. -/
def quarkSpinCurrent (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) :
    n → Matrix n n ℝ :=
  fun κ => Matrix.of fun μ ν => (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ ψ).re / 8

/-- The spin current as a family of matrices of real Dirac bilinears. -/
lemma quarkSpinCurrent_def (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) :
    quarkSpinCurrent β γ ψ = fun κ => Matrix.of fun μ ν =>
      (I * (star ψ ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ ψ)).re / 8 := by
  funext κ
  ext μ ν
  simp [quarkSpinCurrent, spinMatrix, smul_mulVec, dotProduct_smul]

/-- The entries of the spin current in terms of the Dirac bilinear. -/
lemma quarkSpinCurrent_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (κ μ ν : n) : quarkSpinCurrent β γ ψ κ μ ν =
      (I * (star ψ ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ ψ)).re / 8 := by
  simp only [quarkSpinCurrent_def, Matrix.of_apply]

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

/-- The spin current is antisymmetric in its first two indices when their gamma
anticommutator commutes with the third gamma matrix, as holds by the Clifford relation. -/
theorem quarkSpinCurrent_swap_first (ψ : m → ℂ) (κ μ ν : n)
    (hcomm : Commute (γ μ * γ κ + γ κ * γ μ) (γ ν)) :
    quarkSpinCurrent β γ ψ μ κ ν = -quarkSpinCurrent β γ ψ κ μ ν := by
  have h : spinMatrix β γ μ κ ν + spinMatrix β γ κ μ ν = 0 := by
    simp only [spinMatrix, ← smul_add, ← mul_add]
    have he : γ μ * (γ κ * γ ν - γ ν * γ κ) + (γ κ * γ ν - γ ν * γ κ) * γ μ +
        (γ κ * (γ μ * γ ν - γ ν * γ μ) + (γ μ * γ ν - γ ν * γ μ) * γ κ) =
        (γ μ * γ κ + γ κ * γ μ) * γ ν - γ ν * (γ μ * γ κ + γ κ * γ μ) := by
      noncomm_ring
    rw [he, hcomm.eq, sub_self, mul_zero, smul_zero]
  simp [quarkSpinCurrent, eq_neg_of_add_eq_zero_left h, neg_mulVec, dotProduct_neg, neg_div]

/-- The spin current vanishes when its first two indices agree and their gamma
anticommutator commutes with the third gamma matrix, as holds by the Clifford relation. -/
@[simp]
theorem quarkSpinCurrent_apply_self_left (ψ : m → ℂ) (κ ν : n)
    (hcomm : Commute (γ κ * γ κ + γ κ * γ κ) (γ ν)) :
    quarkSpinCurrent β γ ψ κ κ ν = 0 := by
  have h := quarkSpinCurrent_swap_first (β := β) ψ κ κ ν hcomm
  linarith

variable [DecidableEq m] in
/-- The Clifford relation for the first two gamma matrices gives antisymmetry of the spin
current in those indices. -/
theorem quarkSpinCurrent_swap_first_of_clifford {g : Matrix n n ℝ}
    (ψ : m → ℂ) (κ μ ν : n)
    (hcliff : γ μ * γ κ + γ κ * γ μ = (2 * g μ κ : ℂ) • 1) :
    quarkSpinCurrent β γ ψ μ κ ν = -quarkSpinCurrent β γ ψ κ μ ν := by
  apply quarkSpinCurrent_swap_first
  rw [hcliff]
  exact (Commute.one_left _).smul_left _

variable [DecidableEq m] in
/-- The spin current vanishes when the first two indices agree by the Clifford relation at
that index. The metric appears only in the hypothesis, so `simp` cannot infer it. Use
`simp [quarkSpinCurrent_apply_self_left_of_clifford (g := g), hcliff]` with the metric and
the Clifford hypothesis supplied explicitly. -/
theorem quarkSpinCurrent_apply_self_left_of_clifford {g : Matrix n n ℝ}
    (ψ : m → ℂ) (κ ν : n) (hcliff : γ κ * γ κ + γ κ * γ κ = (2 * g κ κ : ℂ) • 1) :
    quarkSpinCurrent β γ ψ κ κ ν = 0 := by
  apply quarkSpinCurrent_apply_self_left
  rw [hcliff]
  exact (Commute.one_left _).smul_left _

/-- The matrix of the spin-current bilinear is Hermitian for Hermitian `β` and
Dirac-self-adjoint gamma matrices. -/
private theorem isHermitian_spinMatrix (hβ : β.IsHermitian)
    {κ μ ν : n} (hβγκ : (β * γ κ).IsHermitian)
    (hβγμ : (β * γ μ).IsHermitian) (hβγν : (β * γ ν).IsHermitian) :
    (spinMatrix β γ κ μ ν).IsHermitian := by
  let C := γ μ * γ ν - γ ν * γ μ
  have hC : (β * C)ᴴ = -(β * C) :=
    conjTranspose_mul_sub_mul_eq_neg_of_isHermitian_mul hβ hβγμ hβγν
  have hCβ : Cᴴ * β = -(β * C) := by
    simpa only [conjTranspose_mul, hβ.eq] using hC
  have hγβ : (γ κ)ᴴ * β = β * γ κ := by
    simpa only [conjTranspose_mul, hβ.eq] using hβγκ.eq
  have hanti : (β * (γ κ * C + C * γ κ))ᴴ = -(β * (γ κ * C + C * γ κ)) := by
    simp only [Matrix.mul_add, conjTranspose_add, conjTranspose_mul, hβ.eq, Matrix.mul_assoc,
      hCβ, hγβ, mul_neg]
    rw [← Matrix.mul_assoc Cᴴ β (γ κ), hCβ, ← Matrix.mul_assoc (γ κ)ᴴ β C, hγβ]
    noncomm_ring
  have hskew : β * (γ κ * C + C * γ κ) ∈ skewAdjoint (Matrix m m ℂ) := by
    simpa only [skewAdjoint.mem_iff, star_eq_conjTranspose] using hanti
  simpa only [spinMatrix, C] using
    (Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint.mpr hskew).isHermitian

/-- The complex spin-current bilinear is real when `β`, `β * γ κ`, `β * γ μ` and `β * γ ν`
are Hermitian. -/
theorem ofReal_quarkSpinCurrent_apply (hβ : β.IsHermitian)
    {κ μ ν : n} (hβγκ : (β * γ κ).IsHermitian)
    (hβγμ : (β * γ μ).IsHermitian) (hβγν : (β * γ ν).IsHermitian) (ψ : m → ℂ) :
    (quarkSpinCurrent β γ ψ κ μ ν : ℂ) =
      I * (star ψ ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ ψ) / 8 := by
  have hH := isHermitian_spinMatrix hβ hβγκ hβγμ hβγν
  have hr := Complex.conj_eq_iff_re.mp (hH.star_dotProduct_mulVec_comm ψ ψ)
  simp only [quarkSpinCurrent, Matrix.of_apply, ofReal_div, ofReal_ofNat]
  rw [hr]
  simp [spinMatrix, smul_mulVec, dotProduct_smul]

/-- The line derivative of the spin current is twice the real part of its bilinear with the
field derivative in the right slot (including the normalization `1/8`). -/
theorem hasLineDerivAt_quarkSpinCurrent_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : E → m → ℂ} {x v : E} {dψ : m → ℂ}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (hβ : β.IsHermitian) {κ μ ν : n} (hβγκ : (β * γ κ).IsHermitian)
    (hβγμ : (β * γ μ).IsHermitian) (hβγν : (β * γ ν).IsHermitian) :
    HasLineDerivAt ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν)
      ((I * (star (ψ x) ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ dψ)).re / 4) x v := by
  let H := spinMatrix β γ κ μ ν
  have hH : H.IsHermitian := isHermitian_spinMatrix hβ hβγκ hβγμ hβγν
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

variable [Fintype n] [DecidableEq n]

/-- Raising the first spin-current index replaces its first gamma matrix by the raised one. -/
private theorem sum_smul_spinMatrix (g : Matrix n n ℝ) (ρ μ ν : n) :
    ∑ κ, (g⁻¹ ρ κ : ℂ) • spinMatrix β γ κ μ ν =
      I • (β * (gammaUp g γ ρ * (γ μ * γ ν - γ ν * γ μ) +
        (γ μ * γ ν - γ ν * γ μ) * gammaUp g γ ρ)) := by
  simp only [spinMatrix, gammaUp_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, smul_comm _ I, ← Finset.smul_sum]

variable [DecidableEq m]

/-- On the Dirac equation the contracted variation of the spin current along the covariant
field derivatives gives the antisymmetric part of the kinetic tensor. -/
private theorem sum_spinMatrix_eq_quarkKinetic_sub {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hβ : β.IsHermitian) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian)
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ) (μ ν : n)
    (hMγ : Commute M (γ μ * γ ν - γ ν * γ μ)) :
    (∑ ρ, ∑ κ, g⁻¹ ρ κ * (star ψ ⬝ᵥ spinMatrix β γ κ μ ν *ᵥ Dψ ρ).re / 4) =
      quarkKinetic β γ ψ Dψ ν μ - quarkKinetic β γ ψ Dψ μ ν := by
  let C := γ μ * γ ν - γ ν * γ μ
  have hβC : (β * C)ᴴ = -(β * C) :=
    conjTranspose_mul_sub_mul_eq_neg_of_isHermitian_mul hβ (hβγ μ) (hβγ ν)
  have hMβ : Mᴴ * β = β * M := by simpa only [conjTranspose_mul, hβ.eq] using hM.eq
  have hCM : (β * C * M)ᴴ = -(β * C * M) := by
    rw [conjTranspose_mul, hβC, mul_neg, ← Matrix.mul_assoc, hMβ, Matrix.mul_assoc β M, hMγ.eq,
      ← Matrix.mul_assoc]
  have hskew : β * C * M ∈ skewAdjoint (Matrix m m ℂ) := by
    simpa only [skewAdjoint.mem_iff, star_eq_conjTranspose] using hCM
  have hz : (star ψ ⬝ᵥ (β * C * M) *ᵥ ψ).re = 0 := by
    have h := (IsSelfAdjoint.I_smul_of_mem_skewAdjoint (K := ℂ) hskew).isHermitian
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.I_to_complex,
      RCLike.im_eq_complex_im, Complex.I_mul_im] using h.im_star_dotProduct_mulVec_self ψ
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
  set z := star ψ ⬝ᵥ (β * C * M) *ᵥ ψ
  set u := star ψ ⬝ᵥ (β * γ ν) *ᵥ Dψ μ
  set w := star ψ ⬝ᵥ (β * γ μ) *ᵥ Dψ ν
  have he : I * (2 * (-I * z) + 4 * (u - w)) = 2 * z + 4 * (I * u) - 4 * (I * w) := by
    linear_combination -2 * z * I_mul_I
  rw [he, sub_re, add_re]
  simp only [← ofReal_ofNat, re_ofReal_mul]
  rw [hz]
  -- After the mass term vanishes, (2 * 0 + 4 * Re(iu) - 4 * Re(iw)) / 4 = Re(iu) - Re(iw).
  ring

/-- The divergence of the Dirac spin current is the antisymmetric part of the quark kinetic
tensor on the Dirac equation in a background colour connection `A`. The ordinary derivatives
`dψ` enter the divergence, while the kinetic tensor uses the covariant derivatives
`Dψ ρ = ∂_ρ ψ + A_ρ ψ`. Multiplication by `β` makes the colour connection
skew-Hermitian, and the connection commutes with the gamma matrices. The mass matrix commutes
with the gamma commutator at the displayed indices. -/
theorem tensorDivergence_tensorPartialDeriv_quarkSpinCurrent {g : Matrix n n ℝ}
    (hdet : IsUnit g.det) (hβ : β.IsHermitian)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian)
    {ψ : (n → ℝ) → m → ℂ} {x : n → ℝ} {dψ Dψ : n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ, (β * A ρ)ᴴ = -(β * A ρ))
    (hAγ : ∀ ρ μ, Commute (A ρ) (γ μ)) (hDψ : ∀ ρ, Dψ ρ = dψ ρ + A ρ *ᵥ ψ x)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ x) (μ ν : n)
    (hMγ : Commute M (γ μ * γ ν - γ ν * γ μ)) :
    tensorDivergence g
      (tensorPartialDeriv (fun y => Matrix.of fun κ ν => quarkSpinCurrent β γ (ψ y) κ μ ν) x) ν =
        quarkKinetic β γ (ψ x) Dψ ν μ - quarkKinetic β γ (ψ x) Dψ μ ν := by
  rw [← sum_spinMatrix_eq_quarkKinetic_sub hdet hβ hβγ hcliff hM hdirac μ ν hMγ]
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
  have hH := isHermitian_spinMatrix hβ (hβγ κ) (hβγ μ) (hβγ ν)
  set C := γ μ * γ ν - γ ν * γ μ with hC_def
  set B := γ κ * C + C * γ κ with hB_def
  have hC : Commute (A ρ) C :=
    ((hAγ ρ μ).mul_right (hAγ ρ ν)).sub_right ((hAγ ρ ν).mul_right (hAγ ρ μ))
  have hcomm : Commute (A ρ) B :=
    ((hAγ ρ κ).mul_right hC).add_right (hC.mul_right (hAγ ρ κ))
  have hAβ : (A ρ)ᴴ * β = -(β * A ρ) := by
    simpa only [conjTranspose_mul, hβ.eq] using hA ρ
  have hHA : (spinMatrix β γ κ μ ν * A ρ)ᴴ = -(spinMatrix β γ κ μ ν * A ρ) := by
    rw [conjTranspose_mul, hH.eq]
    unfold spinMatrix
    rw [← hC_def, ← hB_def]
    rw [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, hAβ, neg_mul,
      Matrix.mul_assoc β (A ρ), hcomm.eq, ← Matrix.mul_assoc, smul_neg]
  have hskew : spinMatrix β γ κ μ ν * A ρ ∈ skewAdjoint (Matrix m m ℂ) := by
    simpa only [skewAdjoint.mem_iff, star_eq_conjTranspose] using hHA
  have hzero : (star (ψ x) ⬝ᵥ (spinMatrix β γ κ μ ν * A ρ) *ᵥ ψ x).re = 0 := by
    have h := (IsSelfAdjoint.I_smul_of_mem_skewAdjoint (K := ℂ) hskew).isHermitian
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.I_to_complex,
      RCLike.im_eq_complex_im, Complex.I_mul_im] using h.im_star_dotProduct_mulVec_self (ψ x)
  -- The infinitesimal colour rotation makes no contribution to the derivative.
  have hd := (hasLineDerivAt_quarkSpinCurrent_apply (hψ ρ) hβ (hβγ κ) (hβγ μ) (hβγ ν)).lineDeriv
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
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian)
    {ψ : (n → ℝ) → m → ℂ} {x : n → ℝ} {dψ Dψ : n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ, (β * A ρ)ᴴ = -(β * A ρ))
    (hAγ : ∀ ρ μ, Commute (A ρ) (γ μ)) (hDψ : ∀ ρ, Dψ ρ = dψ ρ + A ρ *ᵥ ψ x)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ x) (μ ν : n)
    (hMγ : Commute M (γ μ * γ ν - γ ν * γ μ)) :
    quarkPart β γ (ψ x) Dψ μ ν = quarkKinetic β γ (ψ x) Dψ μ ν +
      tensorDivergence g
        (tensorPartialDeriv (fun y => Matrix.of fun κ ν => quarkSpinCurrent β γ (ψ y) κ μ ν) x)
        ν / 2 := by
  rw [quarkPart_apply, tensorDivergence_tensorPartialDeriv_quarkSpinCurrent hdet hβ hβγ hcliff
    hM hψ hA hAγ hDψ hdirac μ ν hMγ]
  ring

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
