/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Isometry
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace
public import EpsilonEridani.Mathematics.Calculus.TensorPartialDeriv
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Divergence
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The quark part of the symmetric energy-momentum tensor

The quark part of the symmetric, gauge-invariant (Belinfante) energy-momentum tensor of QCD is,
with all indices lowered,

  `T_q{}_{μν} = (1/4) ψ‾ (γ_μ i D↔_ν + γ_ν i D↔_μ) ψ`,

where `D↔_ν = D→_ν - D←_ν` is the covariant derivative acting to the right minus the one acting
to the left, `ψ‾ D←_ν = (D_ν ψ)‾`. Its entries are bilinear in the field `ψ` and its covariant
derivatives `D_ν ψ` at one spacetime point, so its symmetry, its trace and its invariance
properties are pointwise statements, which this file proves. The definitions below take the real
part of these bilinears, which equals them when each `β * γ μ` is Hermitian. The tensor is built
from `ψ` and `D_ν ψ` only, and that is what makes it gauge invariant.

The file also computes the divergence of the quark part on solutions of the Dirac equation: it is
the force density `Re (ψ‾ γ^ρ i F_{ρν} ψ)` that the curvature `F_{ρν} = [D_ρ, D_ν]` exerts on the
quark field, so the quark part alone is not conserved. Together with the divergence of the gluon
part (`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.tensorDivergence_tensorPartialDeriv_gluonPart`)
this gives the conservation of the total tensor
(`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.tensorDivergence_tensorPartialDeriv_total_eq_zero`).

## Conventions

Tensors with two lower indices on a spacetime with index type `n` are matrices `Matrix n n ℝ`,
as in `EpsilonEridani.Electromagnetism.EnergyMomentumTensor`. The metric is `g`, its inverse is
`g⁻¹`, and the trace `T^μ{}_μ` of a tensor `T` is `trace (g⁻¹ * T)`.

The quark field at a point is a vector `ψ : m → ℂ`. The index type `m` carries the spin index
together with the colour and flavour indices, so the sum over flavours in `T_q` is part of the
contraction. The covariant derivatives at the point form a family `Dψ : n → m → ℂ`, where
`Dψ ν` is `D_ν ψ`. The gamma matrices with a lower index form a family
`γ : n → Matrix m m ℂ`, and the Dirac conjugate is `ψ‾ = ψ† β` for a matrix `β`, which is `γ⁰`
in the Dirac representation. So `ψ‾ Γ χ` is `star ψ ⬝ᵥ (β * Γ) *ᵥ χ`. The physical case has
each `β * γ μ` Hermitian, as `γ⁰ γ_μ` is (`spaceTime.isHermitian_γ0_mul_γDown`). That
hypothesis is assumed exactly where it is used: it makes the bilinears `ψ‾ γ_μ i D↔_ν ψ` real.

A transformation acts on the field by `ψ ↦ S *ᵥ ψ`. A gauge transformation `U` acts on `D_ν ψ`
in the same way, which is the defining property of the covariant derivative. A Lorentz
transformation, with matrix `Λ` acting on lower indices by `T ↦ Λᵀ * T * Λ`, also acts on the
index of `D_ν ψ`.

For the divergence, the second covariant derivatives at the point form a family
`DDψ : n → n → m → ℂ` with `DDψ ρ ν = D_ρ D_ν ψ`, and the curvature of the connection acts on the
field through matrices `X : n → n → Matrix m m ℂ` by the Ricci identity
`D_ρ D_μ ψ - D_μ D_ρ ψ = X ρ μ *ᵥ ψ`. The gamma matrices satisfy the Clifford relation
`γ_μ γ_ν + γ_ν γ_μ = 2 g_{μν}`. Partial derivatives of a field on the coordinate space `n → ℝ`
are taken as in `EpsilonEridani.tensorPartialDeriv`, and the divergence `∂^μ X_{μν}` is
`EpsilonEridani.tensorDivergence`.

## Main definitions

* `quarkKinetic β γ ψ Dψ`: the gauge-invariant, unsymmetrised (kinetic) tensor, the real part
  of `(1/2) ψ‾ γ_μ i D↔_ν ψ`.
* `quarkPart β γ ψ Dψ`: the quark part `T_q`, the symmetric part of `quarkKinetic`.
* `diracOpApply g γ Dψ`: the value `i γ^μ D_μ ψ` of the Dirac operator.
* `quarkForceDensity g β γ ψ X`: the force density `Re (ψ‾ γ^ρ i X_{ρν} ψ)` of a curvature `X` on
  the quark field.
* `quarkColorCurrent β γ T ψ`: the colour current `J^a_μ = - Re (ψ‾ γ_μ i T_a ψ)` for colour
  generators `T_a`.

## Main statements

* `isSymm_quarkPart`: `T_q` is symmetric, for any field and without equations of motion.
* `quarkKinetic_apply_of_isHermitian`: `(1/2) ψ‾ γ_μ i D↔_ν ψ = Re (ψ‾ γ_μ i D_ν ψ)`.
* `ofReal_quarkPart_apply`: `(T_q{}_{μν} : ℂ) = (1/4) ψ‾ (γ_μ i D↔_ν + γ_ν i D↔_μ) ψ`, the formula
  above, when `β * γ μ` and `β * γ ν` are Hermitian.
* `quarkPart_apply_of_isHermitian`:
  `T_q{}_{μν} = (Re (ψ‾ γ_μ i D_ν ψ) + Re (ψ‾ γ_ν i D_μ ψ)) / 2`, the Hermitian working form of
  the same entries.
* `quarkPart_equivariant`: `T_q` transforms as a tensor when `ψ‾ γ_μ ψ` transforms as a vector.
* `quarkPart_mulVec`: `T_q` is invariant under a transformation `U` acting on `ψ` and on
  `D_ν ψ` that preserves the bilinears `ψ‾ γ_μ χ`. A colour rotation, unitary and commuting with
  each `β * γ μ`, does this (`quarkPart_mulVec_of_mem_unitaryGroup`, and
  `quarkKinetic_mulVec_of_mem_unitaryGroup` for the kinetic tensor).
* `trace_quarkPart`: `T_q^μ{}_μ = Re (ψ‾ i γ^μ D_μ ψ)`.
* `trace_quarkPart_of_diracEq`: on solutions of the Dirac equation `i γ^μ D_μ ψ = M ψ`, the
  trace is the classical value `Re (ψ‾ M ψ)`, in any spacetime dimension. For a mass matrix
  diagonal in flavour this is `Σ_q m_q ψ‾_q ψ_q`.
* `hasLineDerivAt_quarkPart_apply`: the quark part is differentiable along a line, with
  derivative its variation, by bilinearity (`isBilinearMap_quarkKinetic_apply`).
* `quarkPart_add_mulVec_add_quarkPart_add_mulVec`: infinitesimal gauge invariance, so partial
  derivatives of the field may be replaced by covariant ones.
* `tensorDivergence_quarkPart_add_quarkPart`: pointwise, on solutions of the Dirac equation and
  its covariant derivative, the divergence of the variation of `T_q` along the covariant
  derivatives is `quarkForceDensity`. The divergence along the first index of the kinetic tensor
  uses only the Dirac equation; along the second index it also needs the Clifford relation.
* `tensorDivergence_tensorPartialDeriv_quarkPart`: for a quark field on spacetime,
  `∂^μ T_q{}_{μν} = Re (ψ‾ γ^ρ i F_{ρν} ψ)`, a named operator that is not zero: the quark part
  alone is not conserved.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* D. Z. Freedman, I. J. Muzinich and E. J. Weinberg, *Ann. Phys.* **87** (1974) 95.
* X. Ji, *Phys. Rev. Lett.* **78** (1997) 610, arXiv:hep-ph/9603249, for the quark part `T_q`.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235, for the kinetic
  tensor.
* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory* (1995), §15.2 and
  §16.1, for the covariant derivative, its curvature and the Yang–Mills equation with a quark
  source.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace QCD
namespace EnergyMomentumTensor

open Matrix Complex ComplexConjugate

variable {n m : Type*} [Fintype m]

/-- The gauge-invariant kinetic tensor
`(1/2) ψ‾ γ_μ i D↔_ν ψ = (i/2) (ψ‾ γ_μ D_ν ψ - (D_ν ψ)‾ γ_μ ψ)` of a quark field `ψ` with covariant
derivatives `Dψ ν = D_ν ψ`, with lower indices; it is not symmetric. It is real when each
`β * γ μ` is Hermitian (`ofReal_quarkKinetic_apply`), and this definition takes its real part. -/
def quarkKinetic (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    Matrix n n ℝ :=
  of fun μ ν => (I * (star ψ ⬝ᵥ (β * γ μ) *ᵥ Dψ ν - star (Dψ ν) ⬝ᵥ (β * γ μ) *ᵥ ψ)).re / 2

lemma quarkKinetic_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) (μ ν : n) :
    quarkKinetic β γ ψ Dψ μ ν =
      (I * (star ψ ⬝ᵥ (β * γ μ) *ᵥ Dψ ν - star (Dψ ν) ⬝ᵥ (β * γ μ) *ᵥ ψ)).re / 2 := (rfl)

/-- The quark part `T_q{}_{μν} = (1/4) ψ‾ (γ_μ i D↔_ν + γ_ν i D↔_μ) ψ` of the symmetric,
gauge-invariant energy-momentum tensor, with lower indices: the symmetric part of the kinetic
tensor `quarkKinetic`. Its entries are the real part of this expression, which equals it when
each `β * γ μ` is Hermitian (`ofReal_quarkPart_apply`). -/
def quarkPart (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    Matrix n n ℝ :=
  (1 / 2 : ℝ) • (quarkKinetic β γ ψ Dψ + (quarkKinetic β γ ψ Dψ)ᵀ)

lemma quarkPart_def (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkPart β γ ψ Dψ = (1 / 2 : ℝ) • (quarkKinetic β γ ψ Dψ + (quarkKinetic β γ ψ Dψ)ᵀ) :=
  (rfl)

/-- The entries of the quark part are the symmetrized entries of the kinetic tensor. -/
lemma quarkPart_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ)
    (μ ν : n) :
    quarkPart β γ ψ Dψ μ ν = (quarkKinetic β γ ψ Dψ μ ν + quarkKinetic β γ ψ Dψ ν μ) / 2 := by
  rw [quarkPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- The quark part is symmetric. This is an identity: it uses neither the equations of motion
nor any property of the gamma matrices. -/
@[simp]
theorem isSymm_quarkPart (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) : (quarkPart β γ ψ Dψ).IsSymm :=
  (isSymm_add_transpose_self _).smul _

/-- For `z : ℂ`, `(i/2) (z - conj z)` has real part `Re (i z)`: the step in which the
derivative acting to the left contributes the complex conjugate of the one acting to the
right. -/
private lemma re_I_mul_sub_conj_div_two (z : ℂ) : (I * (z - conj z)).re / 2 = (I * z).re := by
  simp only [mul_re, I_re, I_im, sub_re, sub_im, conj_re, conj_im]
  ring

/-- For `z : ℂ`, `i (z - conj z)` is real. -/
private lemma ofReal_re_I_mul_sub_conj (z : ℂ) :
    ((I * (z - conj z)).re : ℂ) = I * (z - conj z) := by
  rw [← conj_eq_iff_re]
  simp only [map_mul, map_sub, conj_I, conj_conj]
  ring

variable {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ}

/-- A real factor commutes past `I` and out of the real part: the real-linearity step of the
index computations below. -/
private lemma re_I_mul_ofReal_mul (r : ℝ) (z : ℂ) : (I * (r * z)).re = r * (I * z).re := by
  rw [mul_left_comm, re_ofReal_mul]

/-- The real-linearity step shared by the index computations below: real coefficients `c α`
common to both terms of `(i/2) (ψ‾ Γ χ - χ‾ Γ ψ)` come out of the real part. -/
private lemma re_I_mul_sum_sub_sum_div_two {ι : Type*} [Fintype ι] (c : ι → ℝ) (a b : ι → ℂ) :
    (I * (∑ α, (c α : ℂ) * a α - ∑ α, (c α : ℂ) * b α)).re / 2 =
      ∑ α, c α * ((I * (a α - b α)).re / 2) := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, re_sum, re_I_mul_ofReal_mul,
    div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- When `β * γ μ` is Hermitian, `(i/2) (ψ‾ γ_μ D_ν ψ - (D_ν ψ)‾ γ_μ ψ)` is real, so taking
the real part in `quarkKinetic` loses nothing. -/
theorem ofReal_quarkKinetic_apply (ψ : m → ℂ) (Dψ : n → m → ℂ) (μ ν : n)
    (hγ : (β * γ μ).IsHermitian) :
    (quarkKinetic β γ ψ Dψ μ ν : ℂ) =
      I * (star ψ ⬝ᵥ (β * γ μ) *ᵥ Dψ ν - star (Dψ ν) ⬝ᵥ (β * γ μ) *ᵥ ψ) / 2 := by
  rw [quarkKinetic_apply, ofReal_div, ofReal_ofNat, ← hγ.star_dotProduct_mulVec_comm ψ (Dψ ν),
    RCLike.star_def, ofReal_re_I_mul_sub_conj]

/-- When `β * γ μ` is Hermitian, `(1/2) ψ‾ γ_μ i D↔_ν ψ = Re (ψ‾ γ_μ i D_ν ψ)`: the
derivative acting to the left contributes the complex conjugate of the one acting to the
right. -/
theorem quarkKinetic_apply_of_isHermitian (ψ : m → ℂ) (Dψ : n → m → ℂ) (μ ν : n)
    (hγ : (β * γ μ).IsHermitian) :
    quarkKinetic β γ ψ Dψ μ ν = (star ψ ⬝ᵥ (β * γ μ) *ᵥ (I • Dψ ν)).re := by
  rw [quarkKinetic_apply, ← hγ.star_dotProduct_mulVec_comm ψ (Dψ ν), mulVec_smul,
    dotProduct_smul, smul_eq_mul, RCLike.star_def, re_I_mul_sub_conj_div_two]

/-- When `β * γ μ` and `β * γ ν` are Hermitian, the entries of `quarkPart` are the ℂ-valued
Ji expression `(1/4) ψ‾ (γ_μ i D↔_ν + γ_ν i D↔_μ) ψ` of its docstring, so taking the real part
in `quarkKinetic` loses nothing. -/
theorem ofReal_quarkPart_apply (ψ : m → ℂ) (Dψ : n → m → ℂ) (μ ν : n)
    (hγμ : (β * γ μ).IsHermitian) (hγν : (β * γ ν).IsHermitian) :
    (quarkPart β γ ψ Dψ μ ν : ℂ) =
      (I * (star ψ ⬝ᵥ (β * γ μ) *ᵥ Dψ ν - star (Dψ ν) ⬝ᵥ (β * γ μ) *ᵥ ψ) / 2 +
        I * (star ψ ⬝ᵥ (β * γ ν) *ᵥ Dψ μ - star (Dψ μ) ⬝ᵥ (β * γ ν) *ᵥ ψ) / 2) / 2 := by
  rw [quarkPart_apply, ofReal_div, ofReal_add, ofReal_ofNat,
    ofReal_quarkKinetic_apply ψ Dψ μ ν hγμ, ofReal_quarkKinetic_apply ψ Dψ ν μ hγν]

/-- When `β * γ μ` and `β * γ ν` are Hermitian, the entries of `quarkPart` are the real
symmetrized bilinears `(Re (ψ‾ γ_μ i D_ν ψ) + Re (ψ‾ γ_ν i D_μ ψ)) / 2`: the Hermitian
working form of `ofReal_quarkPart_apply`. -/
theorem quarkPart_apply_of_isHermitian (ψ : m → ℂ) (Dψ : n → m → ℂ) (μ ν : n)
    (hγμ : (β * γ μ).IsHermitian) (hγν : (β * γ ν).IsHermitian) :
    quarkPart β γ ψ Dψ μ ν =
      ((star ψ ⬝ᵥ (β * γ μ) *ᵥ (I • Dψ ν)).re +
        (star ψ ⬝ᵥ (β * γ ν) *ᵥ (I • Dψ μ)).re) / 2 := by
  rw [quarkPart_apply, quarkKinetic_apply_of_isHermitian ψ Dψ μ ν hγμ,
    quarkKinetic_apply_of_isHermitian ψ Dψ ν μ hγν]

/-- The kinetic tensor is invariant under a transformation `U` of the field and its
covariant derivatives that preserves the bilinears `ψ‾ γ_μ χ`. A colour gauge transformation,
unitary and commuting with `β` and with the gamma matrices, is such a transformation
(`commute_unitary_iff_star_left_conjugate`). -/
theorem quarkKinetic_mulVec {U : Matrix m m ℂ} (hU : ∀ μ, Uᴴ * (β * γ μ) * U = β * γ μ)
    (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkKinetic β γ (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) = quarkKinetic β γ ψ Dψ := by
  ext μ ν
  simp only [quarkKinetic_apply, star_mulVec_dotProduct_mulVec_mulVec, hU]

/-- The kinetic tensor is invariant under a colour rotation: a unitary `U` commuting with each
`β * γ μ` (for instance, commuting with `β` and with the gamma matrices), acting on the field and
its covariant derivatives. -/
theorem quarkKinetic_mulVec_of_mem_unitaryGroup [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ unitaryGroup m ℂ) (h : ∀ μ, Commute U (β * γ μ)) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkKinetic β γ (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) = quarkKinetic β γ ψ Dψ :=
  quarkKinetic_mulVec (fun μ => (commute_unitary_iff_star_left_conjugate hU).mp (h μ)) ψ Dψ

/-- The quark part is gauge invariant: it is unchanged by a transformation `U` of the field and
its covariant derivatives that preserves the bilinears `ψ‾ γ_μ χ`, such as a colour rotation. -/
theorem quarkPart_mulVec {U : Matrix m m ℂ} (hU : ∀ μ, Uᴴ * (β * γ μ) * U = β * γ μ)
    (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkPart β γ (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) = quarkPart β γ ψ Dψ := by
  rw [quarkPart_def, quarkPart_def, quarkKinetic_mulVec hU]

/-- The quark part is invariant under a colour rotation: a unitary `U` commuting with each
`β * γ μ` (for instance, commuting with `β` and with the gamma matrices), acting on the field and
its covariant derivatives. -/
theorem quarkPart_mulVec_of_mem_unitaryGroup [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ unitaryGroup m ℂ) (h : ∀ μ, Commute U (β * γ μ)) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkPart β γ (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) = quarkPart β γ ψ Dψ :=
  quarkPart_mulVec (fun μ => (commute_unitary_iff_star_left_conjugate hU).mp (h μ)) ψ Dψ

variable [Fintype n]

/-- The kinetic tensor is real-linear in the covariant derivatives: replacing `D_ν ψ` by
`Σ_α c_{αν} D_α ψ` multiplies it on the right by `c`. -/
theorem quarkKinetic_sum_smul (ψ : m → ℂ) (Dψ : n → m → ℂ) (c : Matrix n n ℝ) :
    quarkKinetic β γ ψ (fun ν => ∑ α, (c α ν : ℂ) • Dψ α) = quarkKinetic β γ ψ Dψ * c := by
  ext μ ν
  simp only [quarkKinetic_apply, Matrix.mul_apply, mulVec_sum, mulVec_smul, dotProduct_sum,
    dotProduct_smul, star_sum, star_smul, sum_dotProduct, smul_dotProduct, Complex.star_def,
    conj_ofReal, smul_eq_mul, re_I_mul_sum_sub_sum_div_two]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- When the bilinears `ψ‾ γ_μ χ` transform as a vector under `S`, `Sᴴ β γ_μ S = Λ_{αμ} β γ_α`,
transforming the field and its covariant derivatives by `S` transforms the first index of the
kinetic tensor, `K ↦ Λᵀ * K`. -/
theorem quarkKinetic_mulVec_eq_transpose_mul {S : Matrix m m ℂ} {Λ : Matrix n n ℝ}
    (hS : ∀ μ, Sᴴ * (β * γ μ) * S = ∑ α, (Λ α μ : ℂ) • (β * γ α)) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) :
    quarkKinetic β γ (S *ᵥ ψ) (fun ν => S *ᵥ Dψ ν) = Λᵀ * quarkKinetic β γ ψ Dψ := by
  ext μ ν
  simp only [quarkKinetic_apply, Matrix.mul_apply, transpose_apply,
    star_mulVec_dotProduct_mulVec_mulVec, hS, sum_mulVec, smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, re_I_mul_sum_sub_sum_div_two]

/-- The kinetic tensor transforms with two lower indices, `K ↦ Λᵀ * K * Λ`, when the
field transforms by `S` and the bilinears `ψ‾ γ_μ χ` transform as a vector under `S`,
`Sᴴ β γ_μ S = Λ_{αμ} β γ_α`. -/
theorem quarkKinetic_equivariant {S : Matrix m m ℂ} {Λ : Matrix n n ℝ}
    (hS : ∀ μ, Sᴴ * (β * γ μ) * S = ∑ α, (Λ α μ : ℂ) • (β * γ α)) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) :
    quarkKinetic β γ (S *ᵥ ψ) (fun ν => ∑ α, (Λ α ν : ℂ) • S *ᵥ Dψ α) =
      Λᵀ * quarkKinetic β γ ψ Dψ * Λ := by
  rw [quarkKinetic_sum_smul, quarkKinetic_mulVec_eq_transpose_mul hS]

/-- The quark part transforms as a tensor with two lower indices when the bilinears
`ψ‾ γ_μ χ` transform as a vector under the transformation `S` of the field. -/
theorem quarkPart_equivariant {S : Matrix m m ℂ} {Λ : Matrix n n ℝ}
    (hS : ∀ μ, Sᴴ * (β * γ μ) * S = ∑ α, (Λ α μ : ℂ) • (β * γ α)) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) :
    quarkPart β γ (S *ᵥ ψ) (fun ν => ∑ α, (Λ α ν : ℂ) • S *ᵥ Dψ α) =
      Λᵀ * quarkPart β γ ψ Dψ * Λ := by
  simp only [quarkPart_def, quarkKinetic_equivariant hS, transpose_mul, transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

variable [DecidableEq n]

/-- The value `i γ^μ D_μ ψ = i g^{μν} γ_ν D_μ ψ` of the Dirac operator applied to a field with
covariant derivatives `Dψ`. -/
def diracOpApply (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (Dψ : n → m → ℂ) : m → ℂ :=
  I • ∑ μ, ∑ ν, (g⁻¹ μ ν : ℂ) • γ ν *ᵥ Dψ μ

lemma diracOpApply_def (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (Dψ : n → m → ℂ) :
    diracOpApply g γ Dψ = I • ∑ μ, ∑ ν, (g⁻¹ μ ν : ℂ) • γ ν *ᵥ Dψ μ := (rfl)

/-- The trace `(1/2) g^{μν} ψ‾ γ_ν i D↔_μ ψ` of the kinetic tensor is `Re (ψ‾ i γ^μ D_μ ψ)`. -/
theorem trace_quarkKinetic (hγ : ∀ μ, (β * γ μ).IsHermitian) (g : Matrix n n ℝ)
    (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    trace (g⁻¹ * quarkKinetic β γ ψ Dψ) = (star ψ ⬝ᵥ β *ᵥ diracOpApply g γ Dψ).re := by
  simp only [trace, diag, Matrix.mul_apply,
    fun μ ν => quarkKinetic_apply_of_isHermitian ψ Dψ μ ν (hγ μ), diracOpApply_def,
    mulVec_smul, mulVec_sum, mulVec_mulVec, dotProduct_smul, dotProduct_sum, Finset.smul_sum,
    smul_eq_mul, re_sum, re_I_mul_ofReal_mul]

/-- The trace `T_q^μ{}_μ = Re (ψ‾ i γ^μ D_μ ψ)` of the quark part, for a symmetric metric. -/
theorem trace_quarkPart {g : Matrix n n ℝ} (hg : g.IsSymm) (hγ : ∀ μ, (β * γ μ).IsHermitian)
    (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    trace (g⁻¹ * quarkPart β γ ψ Dψ) = (star ψ ⬝ᵥ β *ᵥ diracOpApply g γ Dψ).re := by
  rw [quarkPart_def, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add,
    hg.inv.trace_mul_transpose, trace_quarkKinetic hγ, smul_eq_mul]
  ring

/-- On solutions of the Dirac equation `i γ^μ D_μ ψ = M ψ` with mass matrix `M`, the trace of
the quark part is the classical value `Re (ψ‾ M ψ)`, that is `Σ_q m_q ψ‾_q ψ_q` for a mass matrix
diagonal in flavour. This holds in every spacetime dimension. -/
theorem trace_quarkPart_of_diracEq {g : Matrix n n ℝ} (hg : g.IsSymm)
    (hγ : ∀ μ, (β * γ μ).IsHermitian) {M : Matrix m m ℂ} {ψ : m → ℂ} {Dψ : n → m → ℂ}
    (h : diracOpApply g γ Dψ = M *ᵥ ψ) :
    trace (g⁻¹ * quarkPart β γ ψ Dψ) = (star ψ ⬝ᵥ (β * M) *ᵥ ψ).re := by
  rw [trace_quarkPart hg hγ, h, mulVec_mulVec]

/-! ### Derivatives -/

omit [Fintype n] [DecidableEq n] in
/-- The entries of the kinetic tensor are real-bilinear in the field and its covariant
derivatives. -/
theorem isBilinearMap_quarkKinetic_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (μ ν : n) :
    IsBilinearMap ℝ fun (ψ : m → ℂ) (Dψ : n → m → ℂ) => quarkKinetic β γ ψ Dψ μ ν where
  add_left _ _ _ := by
    simp only [quarkKinetic_apply, star_add, add_dotProduct, mulVec_add, dotProduct_add]
    rw [← add_div, ← add_re]
    ring_nf
  smul_left c _ _ := by
    simp only [quarkKinetic_apply, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
      star_trivial, smul_eq_mul]
    rw [← smul_sub, real_smul, re_I_mul_ofReal_mul, mul_div_assoc]
  add_right _ _ _ := by
    simp only [quarkKinetic_apply, Pi.add_apply, star_add, add_dotProduct, mulVec_add,
      dotProduct_add]
    rw [← add_div, ← add_re]
    ring_nf
  smul_right c _ _ := by
    simp only [quarkKinetic_apply, Pi.smul_apply, star_smul, smul_dotProduct, mulVec_smul,
      dotProduct_smul, star_trivial, smul_eq_mul]
    rw [← smul_sub, real_smul, re_I_mul_ofReal_mul, mul_div_assoc]

omit [Fintype n] [DecidableEq n] in
/-- The kinetic tensor of a field `ψ` with covariant derivatives `Dψ` along a line: if the
components of `ψ` and of `Dψ` have line derivatives `dψ` and `dDψ` at `x` along `v`, then each
entry of the kinetic tensor has line derivative `K(dψ, Dψ) + K(ψ, dDψ)` there, by bilinearity. -/
theorem hasLineDerivAt_quarkKinetic_apply [Finite n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : E → m → ℂ} {Dψ : E → n → m → ℂ} {x v : E} {dψ : m → ℂ} {dDψ : n → m → ℂ}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (hDψ : ∀ ν i, HasLineDerivAt ℝ (fun y => Dψ y ν i) (dDψ ν i) x v) (μ ν : n) :
    HasLineDerivAt ℝ (fun y => quarkKinetic β γ (ψ y) (Dψ y) μ ν)
      (quarkKinetic β γ dψ (Dψ x) μ ν + quarkKinetic β γ (ψ x) dDψ μ ν) x v := by
  -- a `Fintype` structure on `n` makes `n → m → ℂ` a normed space
  cases nonempty_fintype n
  -- `HasLineDerivAt` is by definition `HasDerivAt` along the line `t ↦ x + t • v`
  have hu : HasDerivAt (fun t : ℝ => ψ (x + t • v)) dψ 0 := hasDerivAt_pi.mpr hψ
  have hw : HasDerivAt (fun t : ℝ => Dψ (x + t • v)) dDψ 0 :=
    hasDerivAt_pi.mpr fun ν => hasDerivAt_pi.mpr (hDψ ν)
  simpa only [HasLineDerivAt, IsBilinearMap.toContinuousBilinearMap_apply, zero_smul, add_zero,
    add_comm] using (isBilinearMap_quarkKinetic_apply β γ μ ν).toContinuousBilinearMap
      |>.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hw)

omit [Fintype n] [DecidableEq n] in
/-- The line-derivative form of the bilinearity of the quark part: if the components of `ψ` and
of `Dψ` have line derivatives `dψ` and `dDψ` at `x` along `v`, then each entry of the quark part
has line derivative `T_q(dψ, Dψ) + T_q(ψ, dDψ)` there. -/
theorem hasLineDerivAt_quarkPart_apply [Finite n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : E → m → ℂ} {Dψ : E → n → m → ℂ} {x v : E} {dψ : m → ℂ} {dDψ : n → m → ℂ}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (hDψ : ∀ ν i, HasLineDerivAt ℝ (fun y => Dψ y ν i) (dDψ ν i) x v) (μ ν : n) :
    HasLineDerivAt ℝ (fun y => quarkPart β γ (ψ y) (Dψ y) μ ν)
      (quarkPart β γ dψ (Dψ x) μ ν + quarkPart β γ (ψ x) dDψ μ ν) x v := by
  simp only [quarkPart_apply, ← add_div]
  rw [add_add_add_comm]
  exact ((hasLineDerivAt_quarkKinetic_apply hψ hDψ μ ν).add
    (hasLineDerivAt_quarkKinetic_apply hψ hDψ ν μ)).div_const 2

omit [Fintype n] [DecidableEq n] in
/-- Infinitesimal gauge invariance of the kinetic tensor: its variation along the infinitesimal
transformation `ψ ↦ A ψ`, `D_ν ψ ↦ A D_ν ψ` vanishes when `A` is anti-self-adjoint for the
bilinears `ψ‾ γ_μ χ`, `Aᴴ β γ_μ = - β γ_μ A`. The adjoint action of the gauge potential `A_ρ` in a
colour representation, anti-Hermitian and commuting with `β` and the gamma matrices, is such an
`A`. -/
theorem quarkKinetic_mulVec_add_quarkKinetic_mulVec_eq_zero {A : Matrix m m ℂ}
    (hA : ∀ μ, Aᴴ * (β * γ μ) = -(β * γ μ * A)) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkKinetic β γ (A *ᵥ ψ) Dψ + quarkKinetic β γ ψ (fun ν => A *ᵥ Dψ ν) = 0 := by
  ext μ ν
  simp only [Matrix.add_apply, quarkKinetic_apply, Matrix.zero_apply, star_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, hA, neg_mulVec, dotProduct_neg, ← add_div, ← add_re]
  ring_nf
  simp

omit [Fintype n] [DecidableEq n] in
/-- The variation of the quark part at `(ψ, Dψ)` is unchanged when the direction is shifted by
an infinitesimal gauge transformation `A` of `(ψ, Dψ)`. Applied to the partial derivatives of a
quark field, it says that partial derivatives `∂_ρ ψ`, `∂_ρ D_ν ψ` may be replaced by the
gauge-covariant ones `D_ρ ψ = ∂_ρ ψ + A_ρ ψ`, `D_ρ D_ν ψ = ∂_ρ D_ν ψ + A_ρ D_ν ψ`. -/
theorem quarkPart_add_mulVec_add_quarkPart_add_mulVec {A : Matrix m m ℂ}
    (hA : ∀ μ, Aᴴ * (β * γ μ) = -(β * γ μ * A)) (ψ φ : m → ℂ) (Dψ χ : n → m → ℂ) :
    quarkPart β γ (φ + A *ᵥ ψ) Dψ + quarkPart β γ ψ (fun ν => χ ν + A *ᵥ Dψ ν) =
      quarkPart β γ φ Dψ + quarkPart β γ ψ χ := by
  have hK : quarkKinetic β γ (φ + A *ᵥ ψ) Dψ + quarkKinetic β γ ψ (fun ν => χ ν + A *ᵥ Dψ ν) =
      quarkKinetic β γ φ Dψ + quarkKinetic β γ ψ χ := by
    have h0 := quarkKinetic_mulVec_add_quarkKinetic_mulVec_eq_zero hA ψ Dψ
    ext μ ν
    have hB := isBilinearMap_quarkKinetic_apply β γ μ ν
    have := congrFun (congrFun h0 μ) ν
    simp only [Matrix.add_apply, Matrix.zero_apply] at this ⊢
    have hright := hB.add_right ψ χ fun ν => A *ᵥ Dψ ν
    rw [Pi.add_def] at hright
    beta_reduce at hright
    rw [hB.add_left, hright]
    linarith
  simp only [quarkPart_def, ← smul_add, add_add_add_comm _ (quarkKinetic β γ _ _)ᵀ,
    ← transpose_add, hK]

/-! ### The divergence -/

/-- The force density `Re (ψ‾ γ^ρ i F_{ρν} ψ) = g^{ρμ} Re (ψ‾ γ_μ i F_{ρν} ψ)` that a curvature
`F_{ρν}`, acting on the quark field as the matrices `X ρ ν`, exerts on the quark field `ψ`. For
the curvature `F_{ρν} = Σ_a F^a_{ρν} T_a` of a colour connection with generators `T_a` it is the
colour force density `F^a_{να} J^{a α}` on the colour current `quarkColorCurrent` of the quark
field (`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.quarkForceDensity_sum_smul`). -/
def quarkForceDensity (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (X : n → n → Matrix m m ℂ) : n → ℝ :=
  fun ν => ∑ ρ, ∑ μ, g⁻¹ ρ μ * (star ψ ⬝ᵥ (β * γ μ) *ᵥ (I • X ρ ν *ᵥ ψ)).re

lemma quarkForceDensity_apply (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (ψ : m → ℂ) (X : n → n → Matrix m m ℂ) (ν : n) :
    quarkForceDensity g β γ ψ X ν =
      ∑ ρ, ∑ μ, g⁻¹ ρ μ * (star ψ ⬝ᵥ (β * γ μ) *ᵥ (I • X ρ ν *ᵥ ψ)).re := (rfl)

omit [Fintype n] [DecidableEq n] in
/-- The colour current `J^a_μ = - Re (ψ‾ γ_μ i T_a ψ)` of a quark field `ψ` for colour generators
`T_a` acting on it. For the covariant derivative `D_μ = ∂_μ + A^a_μ T_a` and the Lagrangian
`ψ‾ (i γ^μ D_μ - M) ψ - (1/4) F^a_{μν} F^{a μν}`, the Yang–Mills equation reads
`D^μ F^a_{μν} = J^a_ν`; the curvature `F_{ρν} = Σ_a F^a_{ρν} T_a` exerts on the quark field the
force density `F^a_{να} J^{a α}`. -/
def quarkColorCurrent {ι : Type*} (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (T : ι → Matrix m m ℂ) (ψ : m → ℂ) : ι → n → ℝ :=
  fun a μ => -(star ψ ⬝ᵥ (β * γ μ) *ᵥ (I • T a *ᵥ ψ)).re

omit [Fintype n] [DecidableEq n] in
lemma quarkColorCurrent_apply {ι : Type*} (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (T : ι → Matrix m m ℂ) (ψ : m → ℂ) (a : ι) (μ : n) :
    quarkColorCurrent β γ T ψ a μ = -(star ψ ⬝ᵥ (β * γ μ) *ᵥ (I • T a *ᵥ ψ)).re := (rfl)

/-- The gamma matrices `γ^ρ = g^{ρμ} γ_μ` with an upper index. -/
private def gammaUp (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (ρ : n) : Matrix m m ℂ :=
  ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ

omit [DecidableEq n] in
/-- Real coefficients `c ρ μ` contracted with the bilinears `ψ‾ γ_μ φ_ρ` move inside. -/
private lemma sum_sum_dotProduct (ψ : m → ℂ) (c : Matrix n n ℝ) (φ : n → m → ℂ) :
    ∑ ρ, ∑ μ, (c ρ μ : ℂ) * (star ψ ⬝ᵥ (β * γ μ) *ᵥ φ ρ) =
      star ψ ⬝ᵥ β *ᵥ ∑ ρ, ∑ μ, (c ρ μ : ℂ) • γ μ *ᵥ φ ρ := by
  simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]

omit [DecidableEq n] in
/-- Real coefficients `c ρ μ` contracted with the bilinears `φ_ρ‾ γ_μ χ` move inside the
conjugated slot, since each `β γ_μ` is Hermitian. -/
private lemma sum_sum_star_dotProduct (hβγ : ∀ μ, (β * γ μ).IsHermitian) (c : Matrix n n ℝ)
    (φ : n → m → ℂ) (χ : m → ℂ) :
    ∑ ρ, ∑ μ, (c ρ μ : ℂ) * (star (φ ρ) ⬝ᵥ (β * γ μ) *ᵥ χ) =
      star (β *ᵥ ∑ ρ, ∑ μ, (c ρ μ : ℂ) • γ μ *ᵥ φ ρ) ⬝ᵥ χ := by
  simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, star_sum, star_smul, sum_dotProduct,
    smul_dotProduct, Complex.star_def, conj_ofReal, smul_eq_mul, star_mulVec, (hβγ _).eq,
    dotProduct_mulVec]

/-- `g^{ρμ} γ_μ v_ρ = γ^ρ v_ρ`. -/
private lemma sum_sum_smul_mulVec (g : Matrix n n ℝ) (v : n → m → ℂ) :
    ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ v ρ = ∑ ρ, gammaUp g γ ρ *ᵥ v ρ := by
  simp only [gammaUp, sum_mulVec, smul_mulVec]

/-- The Dirac equation `i γ^ρ D_ρ ψ = M ψ` solved for `γ^ρ D_ρ ψ`. -/
private lemma sum_sum_smul_mulVec_eq_of_diracEq {g : Matrix n n ℝ} {M : Matrix m m ℂ}
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (h : diracOpApply g γ Dψ = M *ᵥ ψ) :
    ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ Dψ ρ = -I • M *ᵥ ψ := by
  rw [← h, diracOpApply_def, smul_smul]
  simp

/-- The Dirac equation `i γ^ρ D_ρ ψ = M ψ` solved for `γ^ρ D_ρ ψ`, with `γ^ρ` raised. -/
private lemma sum_gammaUp_mulVec_eq_of_diracEq {g : Matrix n n ℝ} {M : Matrix m m ℂ}
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (h : diracOpApply g γ Dψ = M *ᵥ ψ) :
    ∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ = -I • M *ᵥ ψ := by
  rw [← sum_sum_smul_mulVec, sum_sum_smul_mulVec_eq_of_diracEq h]

/-- The divergence `∂^ρ K_{ρν}` of the kinetic tensor along its first index, pointwise: on
solutions of the Dirac equation `i γ^μ D_μ ψ = M ψ` whose covariant derivatives obey its covariant
derivative `i γ^μ D_ρ D_μ ψ = M D_ρ ψ`, with `β M` Hermitian, it is `Re (ψ‾ γ^ρ i [D_ρ, D_ν] ψ)`.
Here `Dψ ρ = D_ρ ψ`, `DDψ ρ ν = D_ρ D_ν ψ`, and the divergence is that of the variation
`K(D_ρ ψ, Dψ) + K(ψ, D_ρ Dψ)` of the kinetic tensor along the covariant derivatives. -/
private lemma tensorDivergence_quarkKinetic_add_quarkKinetic_apply
    (hβγ : ∀ μ, (β * γ μ).IsHermitian) {g : Matrix n n ℝ} {M : Matrix m m ℂ}
    (hM : (β * M).IsHermitian) {ψ : m → ℂ} {Dψ : n → m → ℂ} {DDψ : n → n → m → ℂ}
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ ρ) (ν : n) :
    tensorDivergence g (fun ρ => quarkKinetic β γ (Dψ ρ) Dψ + quarkKinetic β γ ψ (DDψ ρ)) ν =
      (star ψ ⬝ᵥ β *ᵥ ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ (I • (DDψ ρ ν - DDψ ν ρ))).re := by
  simp only [tensorDivergence_apply, Matrix.mul_apply, Matrix.add_apply,
    fun φ χ μ ν => quarkKinetic_apply_of_isHermitian (β := β) (γ := γ) φ χ μ ν (hβγ μ),
    mul_add, Finset.sum_add_distrib, ← re_ofReal_mul, ← re_sum]
  rw [← add_re, sum_sum_dotProduct, sum_sum_star_dotProduct hβγ,
    sum_sum_smul_mulVec_eq_of_diracEq hdirac]
  -- split off the derivative of the Dirac equation from the commutator `[D_ρ, D_ν]`
  have e1 : ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ (I • (DDψ ρ ν - DDψ ν ρ)) =
      ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ (I • DDψ ρ ν) -
        I • ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ DDψ ν ρ := by
    simp only [smul_sub, mulVec_sub, mulVec_smul, Finset.sum_sub_distrib, Finset.smul_sum,
      smul_comm I]
  -- the mass terms of the two halves cancel because `β M` is Hermitian
  have e2 : star (β *ᵥ (-I • M *ᵥ ψ)) ⬝ᵥ (I • Dψ ν) = -(star ψ ⬝ᵥ (β * M) *ᵥ Dψ ν) := by
    rw [mulVec_smul, mulVec_mulVec, star_smul, star_mulVec, hM.eq, smul_dotProduct,
      dotProduct_smul, ← dotProduct_mulVec]
    simp [smul_eq_mul, ← mul_assoc]
  rw [e1, sum_sum_smul_mulVec_eq_of_diracEq (hdirac' ν), e2, mulVec_sub, dotProduct_sub,
    smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, mulVec_mulVec, neg_add_eq_sub]

variable [DecidableEq m]

/-- The Clifford relation `{γ_μ, γ_ν} = 2 g_{μν}` with one index raised:
`{γ^ρ, γ_ν} = 2 δ^ρ_ν`. -/
private lemma gammaUp_mul_add_mul_gammaUp_of_clifford {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ρ ν : n) :
    gammaUp g γ ρ * γ ν + γ ν * gammaUp g γ ρ = (2 * (1 : Matrix n n ℝ) ρ ν : ℂ) • 1 := by
  rw [← nonsing_inv_mul g hdet, Matrix.mul_apply]
  simp only [gammaUp, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, hcliff, smul_smul, ← Finset.sum_smul, ofReal_sum,
    ofReal_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The Clifford relation with both indices raised: `{γ^ρ, γ^μ} = 2 g^{ρμ}`. -/
private lemma gammaUp_mul_gammaUp_add {g : Matrix n n ℝ} (hg : g.IsSymm) (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ρ μ : n) :
    gammaUp g γ ρ * gammaUp g γ μ + gammaUp g γ μ * gammaUp g γ ρ = (2 * g⁻¹ ρ μ : ℂ) • 1 := by
  have hμ : gammaUp g γ μ = ∑ α, (g⁻¹ μ α : ℂ) • γ α := (rfl)
  rw [hμ]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, gammaUp_mul_add_mul_gammaUp_of_clifford hdet hcliff,
    smul_smul, ← Finset.sum_smul]
  congr 1
  simp [Matrix.one_apply, hg.inv.apply μ ρ, apply_ite, mul_comm]

/-- The covariant d'Alembertian `D^μ D_μ ψ` on solutions of the Dirac equation
`i γ^μ D_μ ψ = M ψ` whose covariant derivatives obey `i γ^μ D_ρ D_μ ψ = M D_ρ ψ`: squaring the
Dirac operator with the Clifford relation gives `D^μ D_μ ψ = -M² ψ - (1/2) γ^ρ γ^μ [D_ρ, D_μ] ψ`. -/
private lemma sum_sum_smul_eq_of_diracEq {g : Matrix n n ℝ} (hg : g.IsSymm) (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hMγ : ∀ μ, Commute M (γ μ)) {ψ : m → ℂ} {Dψ : n → m → ℂ} {DDψ : n → n → m → ℂ}
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ ρ) :
    ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • DDψ ρ μ = -((M * M) *ᵥ ψ) -
      (1 / 2 : ℂ) • ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ (DDψ ρ μ - DDψ μ ρ) := by
  have hMΓ (ρ : n) : gammaUp g γ ρ * M = M * gammaUp g γ ρ :=
    (Commute.sum_right _ _ _ fun μ _ => (hMγ μ).smul_right _).eq.symm
  -- the square of the Dirac operator, computed from the Dirac equation and its derivative
  have hS1 : ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ DDψ ρ μ = -((M * M) *ᵥ ψ) :=
    calc ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ DDψ ρ μ
        = ∑ ρ, gammaUp g γ ρ *ᵥ ∑ μ, gammaUp g γ μ *ᵥ DDψ ρ μ := by
          simp only [mulVec_sum, mulVec_mulVec]
      _ = ∑ ρ, gammaUp g γ ρ *ᵥ (-I • M *ᵥ Dψ ρ) := by
          simp only [sum_gammaUp_mulVec_eq_of_diracEq (hdirac' _)]
      _ = -I • M *ᵥ ∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ := by
          simp only [mulVec_smul, mulVec_mulVec, hMΓ, mulVec_sum, Finset.smul_sum]
      _ = -((M * M) *ᵥ ψ) := by
          rw [sum_gammaUp_mulVec_eq_of_diracEq hdirac, mulVec_smul, smul_smul, mulVec_mulVec]
          simp
  -- the same square, computed from the Clifford relation
  have hS2 : ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ DDψ ρ μ =
      (2 : ℂ) • ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • DDψ ρ μ -
        ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ DDψ μ ρ := by
    have hL : ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • DDψ ρ μ = ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • DDψ μ ρ := by
      rw [Finset.sum_comm]
      simp only [hg.inv.apply]
    rw [hL, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [eq_sub_of_add_eq' (gammaUp_mul_gammaUp_add hg hdet hcliff ρ μ), sub_mulVec,
      smul_mulVec, one_mulVec, smul_smul]
  rw [← hS1]
  simp only [mulVec_sub, Finset.sum_sub_distrib]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • hS2

/-- The commutator of `γ_ν` with `γ^ρ γ^μ`, from the Clifford relation:
`[γ_ν, γ^ρ γ^μ] = 2 δ^ρ_ν γ^μ - 2 δ^μ_ν γ^ρ`. -/
private lemma gammaDown_mul_gammaUp_mul_gammaUp_sub {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ν ρ μ : n) :
    γ ν * gammaUp g γ ρ * gammaUp g γ μ - gammaUp g γ ρ * gammaUp g γ μ * γ ν =
      (2 * (1 : Matrix n n ℝ) ρ ν : ℂ) • gammaUp g γ μ -
        (2 * (1 : Matrix n n ℝ) μ ν : ℂ) • gammaUp g γ ρ := by
  have h (α : n) := eq_sub_of_add_eq' (gammaUp_mul_add_mul_gammaUp_of_clifford hdet hcliff α ν)
  rw [h ρ]
  simp only [sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc, h μ, mul_sub,
    mul_smul_comm, Matrix.mul_one]
  abel

/-- Contracted with an antisymmetric `X_{ρμ}`, `γ_ν γ^ρ γ^μ` splits into its part symmetrised
with `γ^ρ γ^μ γ_ν` and the commutator term `-2 γ^ρ X_{ρν}`. -/
private lemma sum_sum_gammaDown_mul_gammaUp_mul_gammaUp {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {X : n → n → Matrix m m ℂ}
    (hX : ∀ ρ μ, X μ ρ = -X ρ μ) (ν : n) :
    ∑ ρ, ∑ μ, γ ν * (gammaUp g γ ρ * gammaUp g γ μ) * X ρ μ =
      (1 / 2 : ℂ) • ∑ ρ, ∑ μ, (γ ν * gammaUp g γ ρ * gammaUp g γ μ +
        gammaUp g γ ρ * gammaUp g γ μ * γ ν) * X ρ μ - (2 : ℂ) • ∑ ρ, gammaUp g γ ρ * X ρ ν := by
  have h (ρ μ : n) : γ ν * (gammaUp g γ ρ * gammaUp g γ μ) =
      (1 / 2 : ℂ) • (γ ν * gammaUp g γ ρ * gammaUp g γ μ + gammaUp g γ ρ * gammaUp g γ μ * γ ν) +
      (1 / 2 : ℂ) • (γ ν * gammaUp g γ ρ * gammaUp g γ μ -
        gammaUp g γ ρ * gammaUp g γ μ * γ ν) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul, Matrix.mul_assoc]
    norm_num
  have hδ (f : n → Matrix m m ℂ) :
      ∑ ρ, (2 * (1 : Matrix n n ℝ) ρ ν : ℂ) • f ρ = (2 : ℂ) • f ν := by
    rw [Finset.sum_eq_single ν (fun ρ _ hρ => by simp [Matrix.one_apply_ne hρ]) (by simp)]
    simp
  simp only [h, gammaDown_mul_gammaUp_mul_gammaUp_sub hdet hcliff, add_mul, sub_mul,
    smul_mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  simp only [hδ, ← Finset.smul_sum, hX ν, mul_neg, Finset.sum_neg_distrib]
  module

/-- The symmetrised part `β (γ_ν γ^ρ γ^μ + γ^ρ γ^μ γ_ν) X_{ρμ}`, summed against an antisymmetric
anti-Hermitian `X_{ρμ}` commuting with `β` and the gamma matrices, is Hermitian when `β` is a
Hermitian involution and each `β γ_μ` is Hermitian, as for `β = γ⁰` and the Dirac matrices. -/
private lemma isHermitian_mul_sum_sum (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian) (g : Matrix n n ℝ) {X : n → n → Matrix m m ℂ}
    (hX : ∀ ρ μ, X μ ρ = -X ρ μ) (hXH : ∀ ρ μ, (X ρ μ)ᴴ = -X ρ μ)
    (hXβ : ∀ ρ μ, Commute (X ρ μ) β) (hXγ : ∀ ρ μ α, Commute (X ρ μ) (γ α)) (ν : n) :
    (β * ∑ ρ, ∑ μ, (γ ν * gammaUp g γ ρ * gammaUp g γ μ +
      gammaUp g γ ρ * gammaUp g γ μ * γ ν) * X ρ μ).IsHermitian := by
  have hββ' (Y : Matrix m m ℂ) : β * (β * Y) = Y := by rw [← Matrix.mul_assoc, hββ, one_mul]
  -- the gamma matrices are `β`-self-adjoint: `γ_αᴴ = β γ_α β`
  have hγH (α : n) : (γ α)ᴴ = β * γ α * β := by
    have := (hβγ α).eq
    rw [conjTranspose_mul, hβ.eq] at this
    rw [← this, Matrix.mul_assoc, hββ, mul_one]
  have hΓH (ρ : n) : (gammaUp g γ ρ)ᴴ = β * gammaUp g γ ρ * β := by
    simp only [gammaUp, conjTranspose_sum, conjTranspose_smul, hγH, Finset.mul_sum,
      Finset.sum_mul, Complex.star_def, conj_ofReal, mul_smul_comm, smul_mul_assoc]
  have h3 {A B C : Matrix m m ℂ} (hA : Aᴴ = β * A * β) (hB : Bᴴ = β * B * β)
      (hC : Cᴴ = β * C * β) : (β * (A * B * C))ᴴ = β * (C * B * A) := by
    simp only [conjTranspose_mul, hA, hB, hC, hβ.eq, Matrix.mul_assoc, hββ', hββ, mul_one]
  have hXΓ (ρ μ α : n) : Commute (X ρ μ) (gammaUp g γ α) :=
    Commute.sum_right _ _ _ fun κ _ => (hXγ ρ μ κ).smul_right _
  have hterm (ρ μ : n) : (β * ((γ ν * gammaUp g γ ρ * gammaUp g γ μ +
      gammaUp g γ ρ * gammaUp g γ μ * γ ν) * X ρ μ))ᴴ =
      β * ((γ ν * gammaUp g γ μ * gammaUp g γ ρ +
        gammaUp g γ μ * gammaUp g γ ρ * γ ν) * X μ ρ) := by
    have hc : Commute (X μ ρ) (β * (gammaUp g γ μ * gammaUp g γ ρ * γ ν +
        γ ν * gammaUp g γ μ * gammaUp g γ ρ)) :=
      (hXβ μ ρ).mul_right (Commute.add_right
        (((hXΓ μ ρ μ).mul_right (hXΓ μ ρ ρ)).mul_right (hXγ μ ρ ν))
        (((hXγ μ ρ ν).mul_right (hXΓ μ ρ μ)).mul_right (hXΓ μ ρ ρ)))
    rw [← Matrix.mul_assoc, conjTranspose_mul, hXH, Matrix.mul_add, conjTranspose_add,
      h3 (hγH ν) (hΓH ρ) (hΓH μ), h3 (hΓH ρ) (hΓH μ) (hγH ν), hX, neg_neg, ← Matrix.mul_add,
      hc.eq, add_comm, Matrix.mul_assoc]
  rw [IsHermitian, Finset.mul_sum, conjTranspose_sum]
  simp only [Finset.mul_sum, conjTranspose_sum, hterm]
  exact Finset.sum_comm

omit [DecidableEq m] in
/-- The contraction `g^{ρμ} (D_ρ ψ)‾ γ_ν i D_μ ψ` of the covariant derivatives with themselves is
`i` times a real number, so it has no real part. -/
private lemma re_sum_sum_mul_star_dotProduct_mulVec_smul_eq_zero {g : Matrix n n ℝ}
    (hg : g.IsSymm) {ν : n} (hβγ : (β * γ ν).IsHermitian) (Dψ : n → m → ℂ) :
    (∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) * (star (Dψ ρ) ⬝ᵥ (β * γ ν) *ᵥ (I • Dψ μ))).re = 0 := by
  set w := ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) * (star (Dψ ρ) ⬝ᵥ (β * γ ν) *ᵥ Dψ μ) with hw_def
  have hw : conj w = w := by
    simp only [hw_def, map_sum, map_mul, conj_ofReal, ← RCLike.star_def,
      hβγ.star_dotProduct_mulVec_comm]
    rw [Finset.sum_comm]
    simp only [hg.inv.apply]
  have : ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) * (star (Dψ ρ) ⬝ᵥ (β * γ ν) *ᵥ (I • Dψ μ)) = I * w := by
    simp only [hw_def, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [this, mul_re, I_re, I_im, conj_eq_iff_im.mp hw]
  simp

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- The mass term `β γ_ν M²` is Hermitian when `β` and `β γ_ν` and `β M` are, and `M` commutes
with `γ_ν`. -/
private lemma isHermitian_mul_mul_mul_self (hβ : β.IsHermitian) {ν : n}
    (hβγ : (β * γ ν).IsHermitian) {M : Matrix m m ℂ} (hM : (β * M).IsHermitian)
    (hMγ : Commute M (γ ν)) : (β * γ ν * (M * M)).IsHermitian := by
  have hMβ : Mᴴ * β = β * M := by simpa only [conjTranspose_mul, hβ.eq] using hM.eq
  have : β * γ ν * (M * M) = Mᴴ * (β * γ ν) * M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMβ, Matrix.mul_assoc β M, hMγ.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc]
  rw [this]
  exact isHermitian_conjTranspose_mul_mul M hβγ

/-- The divergence `∂^ρ K_{νρ}` of the kinetic tensor along its second index, pointwise, on
solutions of the Dirac equation and its covariant derivative, with `[D_ρ, D_μ] ψ = X_{ρμ} ψ`: it
is `Re (ψ‾ γ^ρ i X_{ρν} ψ)`, the same force density as the divergence along the first index. It
rests on the Clifford relation, which turns `D^μ D_μ ψ` into `-M² ψ` plus a curvature term. -/
private lemma tensorDivergence_transpose_quarkKinetic_add_quarkKinetic_apply {g : Matrix n n ℝ}
    (hg : g.IsSymm) (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ)) {X : n → n → Matrix m m ℂ}
    (hX : ∀ ρ μ, X μ ρ = -X ρ μ) (hXH : ∀ ρ μ, (X ρ μ)ᴴ = -X ρ μ)
    (hXβ : ∀ ρ μ, Commute (X ρ μ) β) (hXγ : ∀ ρ μ α, Commute (X ρ μ) (γ α)) {ψ : m → ℂ}
    {Dψ : n → m → ℂ} {DDψ : n → n → m → ℂ} (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ ρ)
    (hcurv : ∀ ρ μ, DDψ ρ μ - DDψ μ ρ = X ρ μ *ᵥ ψ) (ν : n) :
    tensorDivergence g (fun ρ => (quarkKinetic β γ (Dψ ρ) Dψ + quarkKinetic β γ ψ (DDψ ρ))ᵀ) ν =
      (star ψ ⬝ᵥ β *ᵥ ∑ ρ, gammaUp g γ ρ *ᵥ (I • X ρ ν *ᵥ ψ)).re := by
  simp only [tensorDivergence_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    fun φ χ μ => quarkKinetic_apply_of_isHermitian (β := β) (γ := γ) φ χ ν μ (hβγ ν),
    mul_add, Finset.sum_add_distrib, ← re_ofReal_mul, ← re_sum]
  -- the first term is `i` times a real number
  have hA := re_sum_sum_mul_star_dotProduct_mulVec_smul_eq_zero hg (hβγ ν) Dψ
  -- the second term is the covariant d'Alembertian `D^μ D_μ ψ`
  have hB : ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) * (star ψ ⬝ᵥ (β * γ ν) *ᵥ (I • DDψ ρ μ)) =
      star ψ ⬝ᵥ (β * γ ν) *ᵥ (I • ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • DDψ ρ μ) := by
    simp only [Finset.smul_sum, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_comm I]
  rw [hA, zero_add, hB, sum_sum_smul_eq_of_diracEq hg hdet hcliff hMγ hdirac hdirac']
  -- the mass term is `i` times a real number
  have h1 := isHermitian_mul_mul_mul_self hβ (hβγ ν) hM (hMγ ν)
  -- the field-strength term splits into `i` times a real number and the force density
  set A := ∑ ρ, ∑ μ, (γ ν * gammaUp g γ ρ * gammaUp g γ μ + gammaUp g γ ρ * gammaUp g γ μ * γ ν) *
    X ρ μ with hA_def
  set B := ∑ ρ, gammaUp g γ ρ * X ρ ν with hB_def
  have h2 : (β * A).IsHermitian := isHermitian_mul_sum_sum hβ hββ hβγ g hX hXH hXβ hXγ ν
  have hsum : ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ (X ρ μ *ᵥ ψ) =
      (∑ ρ, ∑ μ, gammaUp g γ ρ * gammaUp g γ μ * X ρ μ) *ᵥ ψ := by
    simp only [sum_mulVec, mulVec_mulVec]
  have hγsum : β * γ ν * ∑ ρ, ∑ μ, gammaUp g γ ρ * gammaUp g γ μ * X ρ μ =
      (1 / 2 : ℂ) • (β * A) - (2 : ℂ) • (β * B) := by
    rw [hA_def, hB_def, ← mul_smul_comm, ← mul_smul_comm, ← Matrix.mul_sub,
      ← sum_sum_gammaDown_mul_gammaUp_mul_gammaUp hdet hcliff hX ν]
    simp only [Finset.mul_sum, Matrix.mul_assoc]
  have hR : star ψ ⬝ᵥ β *ᵥ ∑ ρ, gammaUp g γ ρ *ᵥ (I • X ρ ν *ᵥ ψ) =
      I * (star ψ ⬝ᵥ (β * B) *ᵥ ψ) := by
    simp only [hB_def, mulVec_smul, ← Finset.smul_sum, dotProduct_smul, smul_eq_mul,
      mulVec_mulVec, ← sum_mulVec, Matrix.mul_sum]
  simp only [hcurv]
  rw [hsum, hR, mulVec_smul, mulVec_sub, mulVec_neg, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
    hγsum, dotProduct_smul, dotProduct_sub, dotProduct_neg, dotProduct_smul, sub_mulVec,
    smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  have e : I * (-(star ψ ⬝ᵥ (β * γ ν * (M * M)) *ᵥ ψ) - 1 / 2 * (1 / 2 *
      (star ψ ⬝ᵥ (β * A) *ᵥ ψ) - 2 * (star ψ ⬝ᵥ (β * B) *ᵥ ψ))) =
      -(I * (star ψ ⬝ᵥ (β * γ ν * (M * M)) *ᵥ ψ)) - I * (star ψ ⬝ᵥ (β * A) *ᵥ ψ) / 4 +
        I * (star ψ ⬝ᵥ (β * B) *ᵥ ψ) := by ring
  -- a Hermitian form takes real values, so `i` times it has no real part
  have hre {H : Matrix m m ℂ} (hH : H.IsHermitian) : (I * (star ψ ⬝ᵥ H *ᵥ ψ)).re = 0 := by
    simpa using hH.im_star_dotProduct_mulVec_self ψ
  rw [e, add_re, sub_re, neg_re, div_ofNat_re, hre h1, hre h2]
  simp

/-- **The divergence of the variation of the quark part**, pointwise. Let `ψ` solve the Dirac
equation `i γ^μ D_μ ψ = M ψ` with covariant derivatives `Dψ ρ = D_ρ ψ`, and let
`DDψ ρ ν = D_ρ D_ν ψ` obey its covariant derivative `i γ^μ D_ρ D_μ ψ = M D_ρ ψ` (which holds when
the Dirac equation holds near the point and `M` commutes with the connection) and the Ricci
identity `[D_ρ, D_μ] ψ = X_{ρμ} ψ`, which says that the matrices `X ρ μ` are the curvature of the
connection in the quark representation; for a connection with anti-Hermitian generators
commuting with `β` and the gamma matrices, `X` is antisymmetric, anti-Hermitian and commutes
with them. Let the gamma matrices satisfy the Clifford relation `{γ_μ, γ_ν} = 2 g_{μν}` for a
symmetric invertible metric, let `β` be a Hermitian involution with each `β γ_μ` Hermitian (as
`β = γ⁰` is), and let `β M` be Hermitian with `M` commuting with the gamma matrices. Then the
divergence of the variation `T_q(D_ρ ψ, Dψ) + T_q(ψ, D_ρ Dψ)` of the quark part along the
covariant derivatives is the force density `Re (ψ‾ γ^ρ i X_{ρν} ψ)` of the curvature on the quark
field (`quarkForceDensity`), which is not zero: the quark part alone is not conserved. -/
theorem tensorDivergence_quarkPart_add_quarkPart {g : Matrix n n ℝ} (hg : g.IsSymm)
    (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ)) {X : n → n → Matrix m m ℂ}
    (hX : ∀ ρ μ, X μ ρ = -X ρ μ) (hXH : ∀ ρ μ, (X ρ μ)ᴴ = -X ρ μ)
    (hXβ : ∀ ρ μ, Commute (X ρ μ) β) (hXγ : ∀ ρ μ α, Commute (X ρ μ) (γ α)) {ψ : m → ℂ}
    {Dψ : n → m → ℂ} {DDψ : n → n → m → ℂ} (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ ρ)
    (hcurv : ∀ ρ μ, DDψ ρ μ - DDψ μ ρ = X ρ μ *ᵥ ψ) :
    tensorDivergence g (fun ρ => quarkPart β γ (Dψ ρ) Dψ + quarkPart β γ ψ (DDψ ρ)) =
      quarkForceDensity g β γ ψ X := by
  funext ν
  have hf : (star ψ ⬝ᵥ β *ᵥ ∑ ρ, gammaUp g γ ρ *ᵥ (I • X ρ ν *ᵥ ψ)).re =
      quarkForceDensity g β γ ψ X ν := by
    rw [quarkForceDensity_apply, ← sum_sum_smul_mulVec, ← sum_sum_dotProduct, re_sum]
    simp only [re_sum, re_ofReal_mul]
  have hL := tensorDivergence_quarkKinetic_add_quarkKinetic_apply hβγ hM hdirac hdirac' ν
  simp only [hcurv, sum_sum_smul_mulVec] at hL
  have hR := tensorDivergence_transpose_quarkKinetic_add_quarkKinetic_apply hg hdet hβ hββ hβγ
    hcliff hM hMγ hX hXH hXβ hXγ hdirac hdirac' hcurv ν
  -- the quark part is the symmetric part of the kinetic tensor
  have hsplit : (fun ρ => quarkPart β γ (Dψ ρ) Dψ + quarkPart β γ ψ (DDψ ρ)) =
      (1 / 2 : ℝ) • ((fun ρ => quarkKinetic β γ (Dψ ρ) Dψ + quarkKinetic β γ ψ (DDψ ρ)) +
        fun ρ => (quarkKinetic β γ (Dψ ρ) Dψ + quarkKinetic β γ ψ (DDψ ρ))ᵀ) := by
    funext ρ
    simp only [quarkPart_def, Pi.smul_apply, Pi.add_apply, transpose_add, smul_add]
    abel
  rw [hsplit, map_smul, map_add, Pi.smul_apply, Pi.add_apply, hL, hR, hf, smul_eq_mul]
  ring

/-- **The divergence of the quark part of the energy-momentum tensor.** Let `ψ` be a quark field
on spacetime `n → ℝ` and `Dψ` a field of covariant derivatives, whose components have partial
derivatives `dψ ρ` and `dDψ ρ ν` at `x`. Let `Dψ x ρ = ∂_ρ ψ + A_ρ ψ` be the covariant derivatives
of `ψ` at `x` for a connection `A_ρ` anti-self-adjoint for the bilinears `ψ‾ γ_μ χ`, and
`DDψ ρ ν = ∂_ρ D_ν ψ + A_ρ D_ν ψ` the covariant derivatives of `Dψ`. Under the hypotheses of
`tensorDivergence_quarkPart_add_quarkPart` at `x` (the Dirac equation and its covariant
derivative, the Ricci identity `[D_ρ, D_μ] ψ = X_{ρμ} ψ`, and the algebraic conditions on `β`, the
gamma matrices, `M` and `X`),

  `∂^μ T_q{}_{μν} = Re (ψ‾ γ^ρ i X_{ρν} ψ)`,

the force density `quarkForceDensity` that the curvature exerts on the quark field. The partial
derivatives of `T_q` are its variations along the covariant derivatives, by gauge invariance
(`quarkPart_add_mulVec_add_quarkPart_add_mulVec`). -/
theorem tensorDivergence_tensorPartialDeriv_quarkPart {g : Matrix n n ℝ} (hg : g.IsSymm)
    (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ)) {X : n → n → Matrix m m ℂ}
    (hX : ∀ ρ μ, X μ ρ = -X ρ μ) (hXH : ∀ ρ μ, (X ρ μ)ᴴ = -X ρ μ)
    (hXβ : ∀ ρ μ, Commute (X ρ μ) β) (hXγ : ∀ ρ μ α, Commute (X ρ μ) (γ α))
    {ψ : (n → ℝ) → m → ℂ} {Dψ : (n → ℝ) → n → m → ℂ} {x : n → ℝ} {dψ : n → m → ℂ}
    {dDψ : n → n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    (hDψ : ∀ ρ ν i, HasLineDerivAt ℝ (fun y => Dψ y ν i) (dDψ ρ ν i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ μ, (A ρ)ᴴ * (β * γ μ) = -(β * γ μ * A ρ))
    (hDψx : ∀ ρ, Dψ x ρ = dψ ρ + A ρ *ᵥ ψ x) {DDψ : n → n → m → ℂ}
    (hDD : ∀ ρ ν, DDψ ρ ν = dDψ ρ ν + A ρ *ᵥ Dψ x ν)
    (hdirac : diracOpApply g γ (Dψ x) = M *ᵥ ψ x)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ x ρ)
    (hcurv : ∀ ρ μ, DDψ ρ μ - DDψ μ ρ = X ρ μ *ᵥ ψ x) :
    tensorDivergence g (tensorPartialDeriv (fun y => quarkPart β γ (ψ y) (Dψ y)) x) =
      quarkForceDensity g β γ (ψ x) X := by
  -- the partial derivatives of the quark part are its variations along the covariant derivatives
  have hderiv : tensorPartialDeriv (fun y => quarkPart β γ (ψ y) (Dψ y)) x =
      fun ρ => quarkPart β γ (Dψ x ρ) (Dψ x) + quarkPart β γ (ψ x) (DDψ ρ) := by
    funext ρ
    rw [hDψx ρ, funext (hDD ρ), quarkPart_add_mulVec_add_quarkPart_add_mulVec (hA ρ)]
    exact tensorPartialDeriv_eq_of_hasLineDerivAt (hasLineDerivAt_quarkPart_apply (hψ ρ) (hDψ ρ))
  rw [hderiv]
  exact tensorDivergence_quarkPart_add_quarkPart hg hdet hβ hββ hβγ hcliff hM hMγ hX hXH hXβ hXγ
    hdirac hdirac' hcurv

end EnergyMomentumTensor
end QCD
end QFT
end EpsilonEridani
