/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Divergence
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Isometry
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace
public import EpsilonEridani.Relativity.MinkowskiMatrixExtensions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap

/-!
# The energy-momentum tensor of a field strength

The symmetric energy-momentum tensor of free Maxwell theory is, with all indices lowered,

  `T_{μν} = - F_{μα} g^{αβ} F_{νβ} + (1/4) g_{μν} F_{αβ} F^{αβ}`.

It is built from the field strength alone, so its symmetry, its trace and its transformation
under the metric-preserving group are statements about a quadratic function of the field
strength at one spacetime point; this file proves them pointwise. The same tensor, summed over
the colour index, is the gluon part of the energy-momentum tensor of QCD
(`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.gluonPart`).

## Conventions

Tensors with two lower indices on a spacetime with index type `n` are matrices
`Matrix n n ℝ`. The metric `g` is any matrix, its inverse `g⁻¹` is the one of
`Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, and a matrix `F` is a field strength
`F_{μν}`. Raising both indices of `F` is `g⁻¹ * F * g⁻¹`, so `F_{αβ} F^{αβ}` is
`trace (g⁻¹ * F * g⁻¹ * Fᵀ)` and the trace `T^μ{}_μ` of a tensor `T` is `trace (g⁻¹ * T)`.
A Lorentz transformation `Λ` acts on lower indices by `F ↦ Λᵀ * F * Λ` and preserves `g` when
`Λᵀ * g * Λ = g`.

The antisymmetry of `F` is assumed only where it is used: in the formula for the energy
density and in the divergence. Statements specific to the signature `(+, -, …, -)` use
Physlib's Minkowski matrix `η = diag(1, -1, …, -1)` on spacetime `Fin 1 ⊕ Fin d` of dimension
`d + 1`.

Derivatives are pointwise data too. The partial derivatives `∂_ρ X_{μν}` of a tensor field at a
point form a family `dX : n → Matrix n n ℝ` with `dX ρ = ∂_ρ X`, and its divergence
`∂^ρ X_{ρν} = g^{ρμ} ∂_ρ X_{μν}` is `EpsilonEridani.tensorDivergence g dX`. The invariant and the
energy-momentum tensor are quadratic maps (`QuadraticMap`) of the field strength, so their
derivatives along a field strength `F` with derivatives `G` are their polarisations
`fieldStrengthSqDeriv g F G` and `maxwellTensorDeriv g F G`, and the divergence of the tensor is
a statement about `F` and `G` at one point.

## Main definitions

* `fieldStrengthSq g`: the invariant `F_{αβ} F^{αβ}`, a quadratic form in the field strength.
* `fieldStrengthSqDeriv g F G`: its variation at `F` in the direction `G`, the polarisation
  `QuadraticMap.polarBilin` of `fieldStrengthSq g`, twice the invariant on the diagonal
  (Mathlib's `QuadraticMap.polar_self`).
* `maxwellTensor g`: the energy-momentum tensor, a quadratic map of the field strength.
* `maxwellTensorDeriv g F G`: its variation at `F` in the direction `G`, the polarisation
  `QuadraticMap.polarBilin` of `maxwellTensor g`, twice the tensor on the diagonal
  (`QuadraticMap.polar_self`).
* `forceDensity g F J`: the force density `F_{να} g^{αβ} J_β` of a field strength `F` on a
  current `J`.

## Main statements

* `isSymm_maxwellTensor`: the tensor is symmetric, for any `F`.
* `trace_maxwellTensor`: `T^μ{}_μ = (D / 4 - 1) F_{αβ} F^{αβ}` in spacetime dimension `D`.
* `maxwellTensor_equivariant`: the tensor transforms as a tensor under transformations
  preserving `g`.
* `maxwellTensor_minkowski_inl_inl`: the energy density
  `T_{00} = (1/2) Σ_i F_{0i}² + (1/4) Σ_{ij} F_{ij}²` of an antisymmetric field strength, which
  is non-negative (`maxwellTensor_minkowski_inl_inl_nonneg`).
* `hasDerivAt_maxwellTensor_apply`: the derivative of the tensor along a differentiable family of
  field strengths is `maxwellTensorDeriv`, by the chain rule for the Fréchet derivative
  `QuadraticMap.hasFDerivAt` (from TauCeti).
* `tensorDivergence_smul_fieldStrengthSqDeriv_eq_of_bianchi`: under the Bianchi identity the
  trace term and the `F g⁻¹ Gᵀ` term of the variation have the same divergence.
* `tensorDivergence_maxwellTensorDeriv`: for an antisymmetric `F`, the divergence of the
  variation of the tensor along antisymmetric `G ρ` obeying the Bianchi identity is minus the
  force density `forceDensity g F J = F_{να} J^α` with `J = ∂^ρ G_{ρ·}`, the
  negative of the Lorentz force density when `G ρ = ∂_ρ F`.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), §12.10, for the divergence
  of the symmetric stress tensor.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Electromagnetism

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The invariant and its variation -/

/-- The invariant `F_{αβ} F^{αβ}` of a field strength `F` with lower indices, the indices
being raised with the inverse metric `g⁻¹`. It is a quadratic form in `F`. -/
def fieldStrengthSq (g : Matrix n n ℝ) : QuadraticMap ℝ (Matrix n n ℝ) ℝ :=
  QuadraticMap.ofPolar (fun F => trace (g⁻¹ * F * g⁻¹ * Fᵀ))
    (by intros; simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      smul_eq_mul]; ring)
    (by intros; simp only [QuadraticMap.polar, transpose_add, Matrix.add_mul, Matrix.mul_add,
      trace_add]; ring)
    (by intros; simp only [QuadraticMap.polar, transpose_add, transpose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]; ring)

@[simp]
lemma fieldStrengthSq_apply (g F : Matrix n n ℝ) :
    fieldStrengthSq g F = trace (g⁻¹ * F * g⁻¹ * Fᵀ) := (rfl)

/-- The first-order variation `G_{αβ} F^{αβ} + F_{αβ} G^{αβ}` of the invariant `F_{αβ} F^{αβ}` at
a field strength `F` in the direction of a field strength `G`: the polarisation
`QuadraticMap.polarBilin` of the quadratic form `fieldStrengthSq g`. For a symmetric metric the
two terms are equal (`fieldStrengthSqDeriv_apply_of_isSymm`). -/
def fieldStrengthSqDeriv (g : Matrix n n ℝ) : LinearMap.BilinMap ℝ (Matrix n n ℝ) ℝ :=
  (fieldStrengthSq g).polarBilin

lemma fieldStrengthSqDeriv_eq_polarBilin (g : Matrix n n ℝ) :
    fieldStrengthSqDeriv g = (fieldStrengthSq g).polarBilin := (rfl)

@[simp]
lemma fieldStrengthSqDeriv_apply (g F G : Matrix n n ℝ) :
    fieldStrengthSqDeriv g F G = trace (g⁻¹ * G * g⁻¹ * Fᵀ) + trace (g⁻¹ * F * g⁻¹ * Gᵀ) := by
  simp only [fieldStrengthSqDeriv_eq_polarBilin, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, fieldStrengthSq_apply, transpose_add, Matrix.add_mul, Matrix.mul_add,
    trace_add]
  ring

/-- For a symmetric metric the two terms of the variation of the invariant are equal,
`G_{αβ} F^{αβ} = F_{αβ} G^{αβ}`, by `Matrix.IsSymm.trace_mul_mul_mul_transpose_comm`. -/
lemma fieldStrengthSqDeriv_apply_of_isSymm {g : Matrix n n ℝ} (hg : g.IsSymm) (F G : Matrix n n ℝ) :
    fieldStrengthSqDeriv g F G = 2 * trace (g⁻¹ * F * g⁻¹ * Gᵀ) := by
  rw [fieldStrengthSqDeriv_apply, hg.inv.trace_mul_mul_mul_transpose_comm G F, two_mul]

/-! ### The tensor and its variation -/

/-- The energy-momentum tensor `T_{μν} = - F_{μα} g^{αβ} F_{νβ} + (1/4) g_{μν} F_{αβ} F^{αβ}`
of a field strength `F`, with lower indices, as a quadratic map of `F`. It is the
energy-momentum tensor of free Maxwell theory and the gluon part of the QCD tensor for a single
colour component. -/
def maxwellTensor (g : Matrix n n ℝ) : QuadraticMap ℝ (Matrix n n ℝ) (Matrix n n ℝ) :=
  QuadraticMap.ofPolar (fun F => -(F * g⁻¹ * Fᵀ) + (fieldStrengthSq g F / 4) • g)
    (by intros; simp only [QuadraticMap.map_smul, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_eq_mul]; module)
    (by intros; simp only [QuadraticMap.polar, fieldStrengthSq_apply, transpose_add,
      Matrix.add_mul, Matrix.mul_add, trace_add]; module)
    (by intros; simp only [QuadraticMap.polar, fieldStrengthSq_apply, transpose_add,
      transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul]; module)

@[simp]
lemma maxwellTensor_apply (g F : Matrix n n ℝ) :
    maxwellTensor g F = -(F * g⁻¹ * Fᵀ) + (fieldStrengthSq g F / 4) • g := (rfl)

/-- The first-order variation of the energy-momentum tensor of a field strength `F` in the
direction of a field strength `G`,

  `δT_{μν} = - G_{μα} g^{αβ} F_{νβ} - F_{μα} g^{αβ} G_{νβ}
    + (1/4) g_{μν} (G_{αβ} F^{αβ} + F_{αβ} G^{αβ})`.

It is the polarisation `QuadraticMap.polarBilin` of the quadratic map `maxwellTensor g`, so
`QuadraticMap.map_add` makes it the cross term of `maxwellTensor g (F + G)`,
`QuadraticMap.polar_comm` makes it symmetric in `F` and `G`, and it is twice the tensor on the
diagonal (`QuadraticMap.polar_self`). It is the derivative of the tensor along any differentiable
family of field strengths (`hasDerivAt_maxwellTensor_apply`). -/
def maxwellTensorDeriv (g : Matrix n n ℝ) : LinearMap.BilinMap ℝ (Matrix n n ℝ) (Matrix n n ℝ) :=
  (maxwellTensor g).polarBilin

lemma maxwellTensorDeriv_eq_polarBilin (g : Matrix n n ℝ) :
    maxwellTensorDeriv g = (maxwellTensor g).polarBilin := (rfl)

@[simp]
lemma maxwellTensorDeriv_apply (g F G : Matrix n n ℝ) :
    maxwellTensorDeriv g F G = -(G * g⁻¹ * Fᵀ + F * g⁻¹ * Gᵀ) +
      (fieldStrengthSqDeriv g F G / 4) • g := by
  simp only [maxwellTensorDeriv_eq_polarBilin, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, maxwellTensor_apply, fieldStrengthSq_apply, fieldStrengthSqDeriv_apply,
    transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add]
  module

/-- The energy-momentum tensor of a field strength is symmetric for a symmetric metric,
whatever the field strength. -/
theorem isSymm_maxwellTensor {g : Matrix n n ℝ} (hg : g.IsSymm) (F : Matrix n n ℝ) :
    (maxwellTensor g F).IsSymm := by
  have hginv : (g⁻¹)ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, hg.eq]
  simp only [IsSymm, maxwellTensor_apply, transpose_add, transpose_neg, transpose_smul, hg.eq,
    transpose_mul, transpose_transpose, hginv, Matrix.mul_assoc]

/-- The trace `T^μ{}_μ = (D / 4 - 1) F_{αβ} F^{αβ}` of the energy-momentum tensor of a field
strength, in spacetime dimension `D = card n`. -/
theorem trace_maxwellTensor (g F : Matrix n n ℝ) :
    trace (g⁻¹ * maxwellTensor g F) = (Fintype.card n / 4 - 1) * fieldStrengthSq g F := by
  by_cases hg : IsUnit g.det
  · have hcyc : trace (g⁻¹ * (F * g⁻¹ * Fᵀ)) = fieldStrengthSq g F := by
      simp only [fieldStrengthSq_apply, Matrix.mul_assoc]
    simp only [maxwellTensor_apply, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul,
      nonsing_inv_mul g hg, trace_add, trace_neg, trace_smul, trace_one, hcyc, smul_eq_mul]
    ring
  · simp [fieldStrengthSq_apply, nonsing_inv_apply_not_isUnit g hg]

/-- The invariant `F_{αβ} F^{αβ}` is unchanged by a transformation preserving the metric. -/
theorem fieldStrengthSq_equivariant {g Λ : Matrix n n ℝ} (hΛ : Λᵀ * g * Λ = g)
    (F : Matrix n n ℝ) :
    fieldStrengthSq g (Λᵀ * F * Λ) = fieldStrengthSq g F := by
  have h (G : Matrix n n ℝ) : fieldStrengthSq g G = trace (g⁻¹ * (G * g⁻¹ * Gᵀ)) := by
    simp only [fieldStrengthSq_apply, Matrix.mul_assoc]
  rw [h, h, transpose_mul_mul_mul_inv_mul_transpose hΛ, trace_inv_mul_transpose_mul_mul hΛ]

/-- The energy-momentum tensor of a field strength transforms as a tensor with two lower
indices under a transformation preserving the metric. -/
theorem maxwellTensor_equivariant {g Λ : Matrix n n ℝ} (hΛ : Λᵀ * g * Λ = g)
    (F : Matrix n n ℝ) :
    maxwellTensor g (Λᵀ * F * Λ) = Λᵀ * maxwellTensor g F * Λ := by
  simp only [maxwellTensor_apply, fieldStrengthSq_equivariant hΛ,
    transpose_mul_mul_mul_inv_mul_transpose hΛ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hΛ]

/-! ### Derivatives and the divergence -/

/-- The force density `f_ν = F_{να} g^{αβ} J_β` that a field strength `F` with lower indices
exerts on a current `J` with a lower index. For the electromagnetic field strength and the
electric current it is the Lorentz force density `F_{να} J^α`. -/
def forceDensity {R : Type*} [CommRing R] (g F : Matrix n n R) (J : n → R) : n → R :=
  F *ᵥ g⁻¹ *ᵥ J

@[simp]
lemma forceDensity_def {R : Type*} [CommRing R] (g F : Matrix n n R) (J : n → R) :
    forceDensity g F J = F *ᵥ g⁻¹ *ᵥ J := (rfl)

/-- The energy-momentum tensor of a differentiable family of field strengths is differentiable,
with derivative the variation `maxwellTensorDeriv` in the direction of the derivative of the
family. Derivatives are taken entry by entry. This is the chain rule applied to the Fréchet
derivative `QuadraticMap.hasFDerivAt` of the quadratic map `maxwellTensor g`. -/
theorem hasDerivAt_maxwellTensor_apply (g : Matrix n n ℝ) {c : ℝ → Matrix n n ℝ}
    {c' : Matrix n n ℝ} {t : ℝ} (hc : ∀ i j, HasDerivAt (fun s => c s i j) (c' i j) t)
    (μ ν : n) :
    HasDerivAt (fun s => maxwellTensor g (c s) μ ν) (maxwellTensorDeriv g (c t) c' μ ν) t := by
  rw [maxwellTensorDeriv_eq_polarBilin, QuadraticMap.polarBilin_apply_apply]
  -- the chain rule for the quadratic map `maxwellTensor g`, read entry by entry: `Matrix n n ℝ`
  -- is by definition `n → n → ℝ`, and the elementwise norm is by definition the norm of that
  -- function type, so `hasDerivAt_pi` applies twice in each direction
  open scoped Matrix.Norms.Elementwise in
  have h := ((maxwellTensor g).hasFDerivAt (c t)).comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (hc i))
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    QuadraticMap.polarBilin_apply_apply] at h
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h μ) ν

omit [DecidableEq n] in
/-- The Bianchi identity contracted with an antisymmetric tensor. If `P` is antisymmetric and the
antisymmetric matrices `G ρ` obey `G_{ρμν} + G_{μνρ} + G_{νρμ} = 0`, then
`P^{ρβ} G_{νρβ} = 2 P^{ρβ} G_{ρνβ}`. For `P = F^{ρβ}` and the derivatives `G ρ = ∂_ρ F` of a field
strength derived from a potential, this is `F^{ρβ} ∂_ν F_{ρβ} = 2 F^{ρβ} ∂_ρ F_{νβ}`. -/
theorem sum_sum_mul_eq_two_mul_of_bianchi {R : Type*} [CommRing R] {P : Matrix n n R}
    (hP : Pᵀ = -P) {G : n → Matrix n n R} (hG : ∀ ρ, (G ρ)ᵀ = -G ρ)
    (hbianchi : ∀ ρ μ ν, G ρ μ ν + G μ ν ρ + G ν ρ μ = 0) (ν : n) :
    ∑ ρ, ∑ β, P ρ β * G ν ρ β = 2 * ∑ ρ, ∑ β, P ρ β * G ρ ν β := by
  -- by the Bianchi identity and antisymmetry, `G_{νρβ} = G_{ρνβ} - G_{βνρ}`
  have h1 (ρ β : n) : G ν ρ β = G ρ ν β - G β ν ρ := by
    linear_combination hbianchi ρ β ν - apply_eq_neg_of_transpose_eq_neg (hG ρ) ν β
  -- and the second term is the first with `ρ ↔ β`, which reverses the sign of `P`
  have h3 : ∑ ρ, ∑ β, P ρ β * G β ν ρ = -∑ ρ, ∑ β, P ρ β * G ρ ν β := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [apply_eq_neg_of_transpose_eq_neg hP β ρ]
    ring
  have h4 : ∑ ρ, ∑ β, P ρ β * G ν ρ β = ∑ ρ, ∑ β, (P ρ β * G ρ ν β - P ρ β * G β ν ρ) :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun β _ => by rw [h1, mul_sub]
  simp only [h4, Finset.sum_sub_distrib, h3]
  ring

/-- Under the Bianchi identity the trace term and the `F_{ρα} g^{αβ} G_{νβ}` term of the
variation of the energy-momentum tensor have the same divergence. Let `F` be antisymmetric and the
antisymmetric matrices `G ρ` obey `G_{ρμν} + G_{μνρ} + G_{νρμ} = 0`. Then, for a symmetric `g`,
the divergence of `(1/4) g_{ρν} δ(F_{αβ} F^{αβ})` along `G` equals that of `F_{ρα} g^{αβ} G_{νβ}`:
both are `F^{ρβ} G_{ρνβ}` (`sum_sum_mul_eq_two_mul_of_bianchi`). For a degenerate metric both
sides vanish, since then `g⁻¹ = 0`. -/
theorem tensorDivergence_smul_fieldStrengthSqDeriv_eq_of_bianchi {g : Matrix n n ℝ}
    (hg : g.IsSymm) {F : Matrix n n ℝ} (hF : Fᵀ = -F) {G : n → Matrix n n ℝ}
    (hG : ∀ ρ, (G ρ)ᵀ = -G ρ) (hbianchi : ∀ ρ μ ν, G ρ μ ν + G μ ν ρ + G ν ρ μ = 0) :
    tensorDivergence g (fun ρ => (fieldStrengthSqDeriv g F (G ρ) / 4) • g) =
      tensorDivergence g (fun ρ => F * g⁻¹ * (G ρ)ᵀ) := by
  by_cases hdet : IsUnit g.det
  swap
  · ext ν
    simp [nonsing_inv_apply_not_isUnit g hdet]
  -- `P = F^{ρβ}`, the field strength with raised indices, is antisymmetric
  set P := g⁻¹ * F * g⁻¹ with hP_def
  have hP : Pᵀ = -P := by
    simpa only [hg.inv.eq] using transpose_transpose_mul_mul_eq_neg hF g⁻¹
  funext ν
  -- the term `F_{ρα} g^{αβ} G_{νβ}` contracts to `F^{ρβ} G_{ρνβ}`
  have hB : ∑ ρ, (g⁻¹ * (F * g⁻¹ * (G ρ)ᵀ)) ρ ν = ∑ ρ, ∑ β, P ρ β * G ρ ν β := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [show g⁻¹ * (F * g⁻¹ * (G ρ)ᵀ) = P * (G ρ)ᵀ by simp only [hP_def, Matrix.mul_assoc],
      Matrix.mul_apply]
    simp only [transpose_apply]
  -- the trace term contracts with `g⁻¹ g = 1` to `(1/2) F^{ρβ} G_{νρβ}`
  have hC : fieldStrengthSqDeriv g F (G ν) = 2 * ∑ ρ, ∑ β, P ρ β * G ν ρ β := by
    rw [fieldStrengthSqDeriv_apply_of_isSymm hg, ← hP_def]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  simp only [tensorDivergence_apply, Matrix.mul_smul, nonsing_inv_mul g hdet, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hB, hC, sum_sum_mul_eq_two_mul_of_bianchi hP hG hbianchi]
  ring

/-- **The divergence of the variation of the energy-momentum tensor**, pointwise. Let `F` be an
antisymmetric field strength and `G ρ` antisymmetric matrices obeying the Bianchi identity
`G_{ρμν} + G_{μνρ} + G_{νρμ} = 0`, as the derivatives `G ρ = ∂_ρ F` of a field strength derived
from a potential, `F = dA`, do; for other `F` it is a genuine hypothesis. Then
the divergence of the variation of the energy-momentum tensor along them is minus the force
density `forceDensity g F J = F_{να} g^{αβ} J_β`, where `J = ∂^ρ G_{ρ·}` is the divergence of
`G`, which the inhomogeneous Maxwell equation identifies with the electric current; no field
equation is assumed. When `G ρ = ∂_ρ F` are the partial derivatives of a field strength,
the variation along them is `∂_ρ T` by `hasDerivAt_maxwellTensor_apply`, and the statement
becomes Maxwell's `∂^μ T_{μν} = - F_{να} J^α`, the negative of the Lorentz force density. For a
degenerate metric both sides vanish, since then `g⁻¹ = 0`. -/
theorem tensorDivergence_maxwellTensorDeriv {g : Matrix n n ℝ} (hg : g.IsSymm)
    {F : Matrix n n ℝ} (hF : Fᵀ = -F) {G : n → Matrix n n ℝ} (hG : ∀ ρ, (G ρ)ᵀ = -G ρ)
    (hbianchi : ∀ ρ μ ν, G ρ μ ν + G μ ν ρ + G ν ρ μ = 0) :
    tensorDivergence g (fun ρ => maxwellTensorDeriv g F (G ρ)) =
      -forceDensity g F (tensorDivergence g G) := by
  -- the term `- G_{ρα} g^{αβ} F_{νβ}` contracts to the force density, by
  -- `tensorDivergence_mul_right` and the symmetry of `g⁻¹`; the other two terms cancel under the
  -- Bianchi identity, by `tensorDivergence_smul_fieldStrengthSqDeriv_eq_of_bianchi`
  have hsplit : (fun ρ => maxwellTensorDeriv g F (G ρ)) =
      -(fun ρ => G ρ * (g⁻¹ * Fᵀ)) +
        ((fun ρ => (fieldStrengthSqDeriv g F (G ρ) / 4) • g) - fun ρ => F * g⁻¹ * (G ρ)ᵀ) := by
    funext ρ
    simp only [maxwellTensorDeriv_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      ← Matrix.mul_assoc]
    abel
  rw [hsplit, map_add, map_neg, map_sub, tensorDivergence_mul_right,
    tensorDivergence_smul_fieldStrengthSqDeriv_eq_of_bianchi hg hF hG hbianchi, sub_self,
    add_zero, forceDensity_def]
  -- `J ᵥ* (g⁻¹ Fᵀ) = F *ᵥ (g⁻¹)ᵀ *ᵥ J`, and `(g⁻¹)ᵀ = g⁻¹` for a symmetric metric
  rw [← vecMul_vecMul, vecMul_transpose, ← mulVec_transpose, hg.inv.eq]

/-! ### Minkowski spacetime -/

section Minkowski

open minkowskiMatrix

variable {d : ℕ}

/-- The energy density `T_{00} = (1/2) Σ_i F_{0i}² + (1/4) Σ_{ij} F_{ij}²` of an antisymmetric
field strength on Minkowski spacetime, i.e. `(E² + B²) / 2` in four dimensions. -/
theorem maxwellTensor_minkowski_inl_inl {F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hF : Fᵀ = -F) :
    maxwellTensor η F (Sum.inl 0) (Sum.inl 0) =
      (∑ i, F (Sum.inl 0) (Sum.inr i) ^ 2) / 2 +
        (∑ i, ∑ j, F (Sum.inr i) (Sum.inr j) ^ 2) / 4 := by
  have hanti := apply_eq_neg_of_transpose_eq_neg hF
  have h00 : F (Sum.inl 0) (Sum.inl 0) = 0 := by
    have := hanti (Sum.inl 0) (Sum.inl 0)
    linarith
  rw [maxwellTensor_apply, fieldStrengthSq_apply, minkowskiMatrix.inv_eq_self, as_diagonal]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, transpose_apply, trace, diag_apply, diagonal_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
    Sum.elim_inr, Pi.one_apply, Pi.neg_apply, Fin.default_eq_zero, h00,
    hanti (Sum.inr _) (Sum.inl 0)]
  simp only [mul_zero, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_sq,
    ← pow_two, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The energy density of an antisymmetric field strength on Minkowski spacetime is
non-negative. -/
theorem maxwellTensor_minkowski_inl_inl_nonneg {F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hF : Fᵀ = -F) : 0 ≤ maxwellTensor η F (Sum.inl 0) (Sum.inl 0) := by
  rw [maxwellTensor_minkowski_inl_inl hF]
  have h1 : 0 ≤ ∑ i, F (Sum.inl 0) (Sum.inr i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, ∑ j, F (Sum.inr i) (Sum.inr j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

end Minkowski

end Electromagnetism
end EpsilonEridani
