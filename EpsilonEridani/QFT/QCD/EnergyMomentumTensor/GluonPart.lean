/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import EpsilonEridani.Electromagnetism.EnergyMomentumTensor
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Algebra.CharP.Invertible

/-!
# The gluon part of the symmetric energy-momentum tensor

The gauge-field part of the symmetric, gauge-invariant (Belinfante) energy-momentum tensor of
QCD is, with all indices lowered,

  `T_g{}_{μν} = - F^a_{μα} g^{αβ} F^a_{νβ} + (1/4) g_{μν} F^a_{αβ} F^{a αβ}`,

summed over the colour index `a`. It is the colour sum of the energy-momentum tensor
`EpsilonEridani.Electromagnetism.maxwellTensor` of each component, so its symmetry, its trace
and its invariance properties are statements about a quadratic function of the field strengths
at one spacetime point; this file proves them pointwise.

## Conventions

The conventions for tensors, the metric `g` and its inverse are those of
`EpsilonEridani.Electromagnetism.EnergyMomentumTensor`. A colour multiplet of field strengths is
a family `F : ι → Matrix n n ℝ` indexed by a basis `ι` of the adjoint representation; a gauge
transformation acts on it by an orthogonal matrix `R : Matrix ι ι ℝ` (the adjoint action of a
compact gauge group is orthogonal in a basis orthonormal for its invariant form).

A multiplet field is a function `F : (n → ℝ) → ι → Matrix n n ℝ` of the spacetime coordinates.
Its partial derivatives at a point are a family `dF : n → ι → Matrix n n ℝ` (for a field of
single matrices, `EpsilonEridani.tensorPartialDeriv`), and its
gauge-covariant derivatives are `DF ρ = dF ρ + gaugeRotate (ω ρ) F` for antisymmetric matrices
`ω ρ`, the adjoint action of the gauge potential `A_ρ`.

## Main definitions

* `gluonFieldSq g`: the colour-summed invariant `F^a_{αβ} F^{a αβ}`, a quadratic form in the
  multiplet, with variation `gluonFieldSqDeriv g F G`; both are `QuadraticMap.pi` constructions.
* `gluonPart g`: the gluon part `T_g` of the energy-momentum tensor, a quadratic map of the
  multiplet.
* `gaugeRotate R F`: the multiplet `F` rotated by `R`, finitely for orthogonal `R` and
  infinitesimally for antisymmetric `R`.
* `gluonPartDeriv g F G`: the variation of `T_g` at `F` in the direction `G`, the polarisation
  `QuadraticMap.polarBilin` of `gluonPart g`.
* `gluonForceDensity g F J`: the colour-summed force density `Σ_a F^a_{να} J^{a α}`.

## Main statements

* `isSymm_gluonPart`: `T_g` is symmetric, without equations of motion and for any `F`.
* `trace_gluonPart`: `T_g^μ{}_μ = (D / 4 - 1) F^a_{αβ} F^{a αβ}` in spacetime dimension `D`.
* `trace_gluonPart_eq_zero_iff`: the trace vanishes exactly when `D = 4` or `F^a F^a = 0`, so
  the tracelessness of the classical gluon part is special to four dimensions.
* `gluonPart_gaugeRotate`: `T_g` is invariant under orthogonal rotations of the multiplet.
* `gluonPart_equivariant`: `T_g` transforms as a tensor under transformations preserving `g`.
* `hasDerivAt_gluonPart_apply`: the derivative of `T_g` along a differentiable family of
  multiplets is `gluonPartDeriv`. It is a symmetric tensor (`isSymm_gluonPartDeriv`) and has the
  trace (`trace_gluonPartDeriv`), gauge invariance (`gluonPartDeriv_gaugeRotate`) and
  transformation law (`gluonPartDeriv_equivariant`) of `T_g`; those of `T_g` are their diagonal
  cases, by `gluonPartDeriv_self`.
* `gluonPartDeriv_gaugeRotate_right_eq_zero_of_transpose_eq_neg`: infinitesimal gauge invariance,
  so partial derivatives of the multiplet may be replaced by gauge-covariant ones
  (`gluonPartDeriv_add_gaugeRotate_right_of_transpose_eq_neg`).
* `tensorDivergence_gluonPartDeriv`: the divergence of the variation of `T_g` along
  gauge-covariant derivatives obeying the Bianchi identity, pointwise.
* `tensorDivergence_tensorPartialDeriv_gluonPart`: for a multiplet whose covariant derivatives
  obey the Bianchi identity, the divergence of the gluon part is
  `∂^μ T_g{}_{μν} = - Σ_a F^a_{να} J^{a α}`, minus `gluonForceDensity`, where `J` abbreviates the
  covariant divergence `D^ρ F^a_{ρ·}` of `F`. This is an identity, not a consequence of the
  equations of motion; through the Yang–Mills equation `J` is the colour current, so the gluon
  part is not conserved by itself and this is the momentum it exchanges with the quarks.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* D. Z. Freedman, I. J. Muzinich and E. J. Weinberg, *Ann. Phys.* **87** (1974) 95.
* X. Ji, *Phys. Rev. D* **52** (1995) 271, arXiv:hep-ph/9502213, for the quark-gluon split.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace QCD
namespace EnergyMomentumTensor

open Matrix Electromagnetism

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-! ### The colour multiplet -/

/-- The colour-summed invariant `F^a_{αβ} F^{a αβ}` of a multiplet of field strengths, a quadratic
form in the multiplet: the gluon operator that appears in the trace of the gluon part
(`trace_gluonPart`). -/
def gluonFieldSq (g : Matrix n n ℝ) : QuadraticMap ℝ (ι → Matrix n n ℝ) ℝ :=
  QuadraticMap.pi fun _ => fieldStrengthSq g

@[simp]
lemma gluonFieldSq_apply (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) :
    gluonFieldSq g F = ∑ a, fieldStrengthSq g (F a) :=
  QuadraticMap.pi_apply _ F

/-- The first-order variation of the colour-summed invariant at a multiplet `F` in the direction
of a multiplet `G`: the polarisation `QuadraticMap.polarBilin` of `gluonFieldSq g`, the colour sum
of the variations `fieldStrengthSqDeriv` of its components (`gluonFieldSqDeriv_apply`). -/
def gluonFieldSqDeriv (g : Matrix n n ℝ) : LinearMap.BilinMap ℝ (ι → Matrix n n ℝ) ℝ :=
  (gluonFieldSq g).polarBilin

lemma gluonFieldSqDeriv_eq_polarBilin (g : Matrix n n ℝ) :
    gluonFieldSqDeriv (ι := ι) g = (gluonFieldSq g).polarBilin := (rfl)

@[simp]
lemma gluonFieldSqDeriv_apply (g : Matrix n n ℝ) (F G : ι → Matrix n n ℝ) :
    gluonFieldSqDeriv g F G = ∑ a, fieldStrengthSqDeriv g (F a) (G a) := by
  simp only [gluonFieldSqDeriv_eq_polarBilin, gluonFieldSq, fieldStrengthSqDeriv_eq_polarBilin,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.Ring.polar_pi]

/-- On the diagonal the variation of the colour-summed invariant is twice the invariant. -/
lemma gluonFieldSqDeriv_self (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) :
    gluonFieldSqDeriv g F F = 2 * gluonFieldSq g F := by
  rw [gluonFieldSqDeriv_eq_polarBilin, QuadraticMap.polarBilin_self, smul_eq_mul]

/-- The gluon part `T_g{}_{μν} = - F^a_{μα} g^{αβ} F^a_{νβ} + (1/4) g_{μν} F^a_{αβ} F^{a αβ}` of
the symmetric, gauge-invariant energy-momentum tensor, for a colour multiplet `F` of field
strengths with lower indices, as a quadratic map of the multiplet. -/
def gluonPart (g : Matrix n n ℝ) : QuadraticMap ℝ (ι → Matrix n n ℝ) (Matrix n n ℝ) :=
  QuadraticMap.pi fun _ => maxwellTensor g

@[simp]
lemma gluonPart_apply (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) :
    gluonPart g F = ∑ a, maxwellTensor g (F a) :=
  QuadraticMap.pi_apply _ F

/-- The first-order variation of the gluon part at a multiplet `F` of field strengths in the
direction of a multiplet `G`: the polarisation `QuadraticMap.polarBilin` of `gluonPart g`, the
colour sum `Σ_a δT(F^a; G^a)` of the variations `maxwellTensorDeriv` of its components
(`gluonPartDeriv_apply`). `QuadraticMap.map_add` and `QuadraticMap.polar_comm` make it the cross
term of `gluonPart g (F + G)` and symmetric in `F` and `G`, and it is twice the gluon part on the
diagonal (`gluonPartDeriv_self`). It is the derivative of the gluon part along a
differentiable family of multiplets (`hasDerivAt_gluonPart_apply`). -/
def gluonPartDeriv (g : Matrix n n ℝ) : LinearMap.BilinMap ℝ (ι → Matrix n n ℝ) (Matrix n n ℝ) :=
  (gluonPart g).polarBilin

lemma gluonPartDeriv_eq_polarBilin (g : Matrix n n ℝ) :
    gluonPartDeriv (ι := ι) g = (gluonPart g).polarBilin := (rfl)

@[simp]
lemma gluonPartDeriv_apply (g : Matrix n n ℝ) (F G : ι → Matrix n n ℝ) :
    gluonPartDeriv g F G = ∑ a, maxwellTensorDeriv g (F a) (G a) := by
  simp only [gluonPartDeriv_eq_polarBilin, gluonPart, maxwellTensorDeriv_eq_polarBilin,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.Ring.polar_pi]

/-- On the diagonal the variation of the gluon part is twice the gluon part. -/
lemma gluonPartDeriv_self (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) :
    gluonPartDeriv g F F = (2 : ℝ) • gluonPart g F := by
  rw [gluonPartDeriv_eq_polarBilin, QuadraticMap.polarBilin_self]

/-- The variation of the gluon part is a symmetric tensor for a symmetric metric. -/
theorem isSymm_gluonPartDeriv {g : Matrix n n ℝ} (hg : g.IsSymm) (F G : ι → Matrix n n ℝ) :
    (gluonPartDeriv g F G).IsSymm := by
  simp only [IsSymm, gluonPartDeriv_apply, transpose_sum, (isSymm_maxwellTensorDeriv hg _ _).eq]

/-- The gluon part is symmetric for a symmetric metric, the diagonal case of
`isSymm_gluonPartDeriv`. This is an identity: it uses neither the equations of motion nor the
antisymmetry of the field strength. -/
theorem isSymm_gluonPart {g : Matrix n n ℝ} (hg : g.IsSymm) (F : ι → Matrix n n ℝ) :
    (gluonPart g F).IsSymm := by
  have h := isSymm_gluonPartDeriv hg F F
  rw [gluonPartDeriv_self] at h
  simpa using h.smul (2⁻¹ : ℝ)

/-- The trace `T_g^μ{}_μ = (D / 4 - 1) F^a_{αβ} F^{a αβ}` of the gluon part in spacetime
dimension `D = card n`, as an algebraic identity in the natural number `D`. -/
theorem trace_gluonPart (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) :
    trace (g⁻¹ * gluonPart g F) = (Fintype.card n / 4 - 1) * gluonFieldSq g F := by
  simp only [gluonPart_apply, trace_sum, trace_maxwellTensor, gluonFieldSq_apply, Finset.mul_sum]

/-- The trace of the gluon part vanishes exactly in four spacetime dimensions or when
`F^a_{αβ} F^{a αβ} = 0`: tracelessness is special to four dimensions. -/
theorem trace_gluonPart_eq_zero_iff (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) :
    trace (g⁻¹ * gluonPart g F) = 0 ↔ Fintype.card n = 4 ∨ gluonFieldSq g F = 0 := by
  rw [trace_gluonPart, mul_eq_zero, sub_eq_zero, div_eq_one_iff_eq (by norm_num)]
  norm_cast

/-- The trace of the variation of the gluon part in spacetime dimension `D = card n`: the
variation of `T_g^μ{}_μ = (D / 4 - 1) F^a_{αβ} F^{a αβ}`. -/
theorem trace_gluonPartDeriv (g : Matrix n n ℝ) (F G : ι → Matrix n n ℝ) :
    trace (g⁻¹ * gluonPartDeriv g F G) = (Fintype.card n / 4 - 1) * gluonFieldSqDeriv g F G := by
  simp only [gluonPartDeriv_apply, trace_sum, trace_maxwellTensorDeriv, gluonFieldSqDeriv_apply,
    Finset.mul_sum]

/-- A colour multiplet rotated by `R : Matrix ι ι ℝ`, `F^a ↦ Σ_b R_{ab} F^b`, the linear action of
an arbitrary `R`. It is used for two actions of the gauge group. For an orthogonal `R` in the
adjoint representation it is a finite gauge rotation (`gluonPart_gaugeRotate`). For an
antisymmetric `R = ω` in the Lie algebra, such as the adjoint action of the gauge potential `A_ρ`,
it is an infinitesimal rotation, the generator `δF = ω F` of `F ↦ F + ε ω F`; it gives the
connection term of the gauge-covariant derivative
(`gluonPartDeriv_gaugeRotate_right_eq_zero_of_transpose_eq_neg`). -/
def gaugeRotate (R : Matrix ι ι ℝ) (F : ι → Matrix n n ℝ) : ι → Matrix n n ℝ :=
  fun a => ∑ b, R a b • F b

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma gaugeRotate_apply (R : Matrix ι ι ℝ) (F : ι → Matrix n n ℝ) (a : ι) :
    gaugeRotate R F a = ∑ b, R a b • F b := (rfl)

/-- The colour-summed contraction `F^a_{μα} g^{αβ} F^a_{νβ}` is invariant under orthogonal
rotations of the multiplet. -/
theorem sum_mul_inv_mul_transpose_gaugeRotate [DecidableEq ι] (g : Matrix n n ℝ)
    {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ) (F : ι → Matrix n n ℝ) :
    ∑ a, gaugeRotate R F a * g⁻¹ * (gaugeRotate R F a)ᵀ = ∑ a, F a * g⁻¹ * (F a)ᵀ := by
  let B : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    LinearMap.mk₂ ℝ (fun X Y => X * g⁻¹ * Yᵀ)
      (by intros; simp [Matrix.add_mul])
      (by intros; simp)
      (by intros; simp [Matrix.mul_add])
      (by intros; simp)
  exact B.sum_bilin_sum_smul_of_mem_orthogonalGroup hR F F

/-- The colour-summed invariant `F^a F^a` is invariant under orthogonal rotations of the
multiplet. -/
theorem gluonFieldSq_gaugeRotate [DecidableEq ι] (g : Matrix n n ℝ) {R : Matrix ι ι ℝ}
    (hR : R ∈ orthogonalGroup ι ℝ) (F : ι → Matrix n n ℝ) :
    gluonFieldSq g (gaugeRotate R F) = gluonFieldSq g F := by
  have h (G : ι → Matrix n n ℝ) :
      gluonFieldSq g G = trace (g⁻¹ * ∑ a, G a * g⁻¹ * (G a)ᵀ) := by
    simp only [gluonFieldSq_apply, fieldStrengthSq_apply, Matrix.mul_sum, trace_sum,
      Matrix.mul_assoc]
  rw [h, h, sum_mul_inv_mul_transpose_gaugeRotate g hR]

/-- The variation of the gluon part is invariant under orthogonal rotations of both multiplets. -/
theorem gluonPartDeriv_gaugeRotate [DecidableEq ι] (g : Matrix n n ℝ) {R : Matrix ι ι ℝ}
    (hR : R ∈ orthogonalGroup ι ℝ) (F G : ι → Matrix n n ℝ) :
    gluonPartDeriv g (gaugeRotate R F) (gaugeRotate R G) = gluonPartDeriv g F G := by
  simpa only [gluonPartDeriv_apply, gaugeRotate_apply] using
    (maxwellTensorDeriv g).sum_bilin_sum_smul_of_mem_orthogonalGroup hR F G

/-- The gluon part of the energy-momentum tensor is invariant under orthogonal rotations of the
multiplet, the diagonal case of `gluonPartDeriv_gaugeRotate`. -/
theorem gluonPart_gaugeRotate [DecidableEq ι] (g : Matrix n n ℝ) {R : Matrix ι ι ℝ}
    (hR : R ∈ orthogonalGroup ι ℝ) (F : ι → Matrix n n ℝ) :
    gluonPart g (gaugeRotate R F) = gluonPart g F := by
  have h := gluonPartDeriv_gaugeRotate g hR F F
  rw [gluonPartDeriv_self, gluonPartDeriv_self] at h
  exact smul_right_injective _ two_ne_zero h

/-- The colour-summed invariant `F^a F^a` is unchanged by a transformation preserving the
metric. -/
theorem gluonFieldSq_equivariant {g Λ : Matrix n n ℝ} (hΛ : Λᵀ * g * Λ = g)
    (F : ι → Matrix n n ℝ) :
    gluonFieldSq g (fun a => Λᵀ * F a * Λ) = gluonFieldSq g F := by
  simp only [gluonFieldSq_apply, fieldStrengthSq_equivariant hΛ]

/-- The variation of the gluon part transforms as a tensor with two lower indices under a
transformation preserving the metric. -/
theorem gluonPartDeriv_equivariant {g Λ : Matrix n n ℝ} (hΛ : Λᵀ * g * Λ = g)
    (F G : ι → Matrix n n ℝ) :
    gluonPartDeriv g (fun a => Λᵀ * F a * Λ) (fun a => Λᵀ * G a * Λ) =
      Λᵀ * gluonPartDeriv g F G * Λ := by
  simp only [gluonPartDeriv_apply, maxwellTensorDeriv_equivariant hΛ, Matrix.mul_sum,
    Matrix.sum_mul]

/-- The gluon part transforms as a tensor with two lower indices under a transformation
preserving the metric, the diagonal case of `gluonPartDeriv_equivariant`. -/
theorem gluonPart_equivariant {g Λ : Matrix n n ℝ} (hΛ : Λᵀ * g * Λ = g)
    (F : ι → Matrix n n ℝ) :
    gluonPart g (fun a => Λᵀ * F a * Λ) = Λᵀ * gluonPart g F * Λ := by
  have h := gluonPartDeriv_equivariant hΛ F F
  rw [gluonPartDeriv_self, gluonPartDeriv_self, Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ two_ne_zero h

/-! ### Derivatives and the divergence -/

/-- The gluon part of a differentiable family of multiplets is differentiable, with derivative
the variation `gluonPartDeriv` in the direction of the derivative of the family. Derivatives are
taken entry by entry. -/
theorem hasDerivAt_gluonPart_apply (g : Matrix n n ℝ) {c : ℝ → ι → Matrix n n ℝ}
    {c' : ι → Matrix n n ℝ} {t : ℝ} (hc : ∀ a i j, HasDerivAt (fun s => c s a i j) (c' a i j) t)
    (μ ν : n) :
    HasDerivAt (fun s => gluonPart g (c s) μ ν) (gluonPartDeriv g (c t) c' μ ν) t := by
  simp only [gluonPart_apply, gluonPartDeriv_apply, Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun a _ => hasDerivAt_maxwellTensor_apply g (hc a) μ ν

/-- Infinitesimal gauge invariance of the gluon part: its variation at `F` in the direction of
the infinitesimal rotation `F^a ↦ Σ_b ω_{ab} F^b` of `F` itself, in the right slot, by an
antisymmetric `ω` vanishes. The adjoint action of an element of the Lie algebra of a compact gauge
group is such an `ω`. -/
theorem gluonPartDeriv_gaugeRotate_right_eq_zero_of_transpose_eq_neg (g : Matrix n n ℝ)
    {ω : Matrix ι ι ℝ} (hω : ωᵀ = -ω) (F : ι → Matrix n n ℝ) :
    gluonPartDeriv g F (gaugeRotate ω F) = 0 := by
  simpa only [gluonPartDeriv_apply, gaugeRotate_apply] using
    (maxwellTensorDeriv g).sum_bilin_sum_smul_eq_zero_of_transpose_eq_neg
      (by simpa only [maxwellTensorDeriv_eq_polarBilin, QuadraticMap.polarBilin_apply_apply] using
        QuadraticMap.polar_comm (maxwellTensor g)) hω F

/-- The variation of the gluon part at `F` is unchanged when the direction, in the right slot, is
shifted by an infinitesimal gauge rotation of `F`. Applied to the derivatives of a multiplet, it
says that partial derivatives `∂_ρ F` may be replaced by gauge-covariant derivatives
`D_ρ F = ∂_ρ F + ω_ρ F`. -/
theorem gluonPartDeriv_add_gaugeRotate_right_of_transpose_eq_neg (g : Matrix n n ℝ)
    {ω : Matrix ι ι ℝ} (hω : ωᵀ = -ω) (F G : ι → Matrix n n ℝ) :
    gluonPartDeriv g F (G + gaugeRotate ω F) = gluonPartDeriv g F G := by
  rw [map_add, gluonPartDeriv_gaugeRotate_right_eq_zero_of_transpose_eq_neg g hω, add_zero]

/-- The force density `Σ_a F^a_{να} g^{αβ} J^a_β` that a colour multiplet `F` of field strengths
exerts on a colour multiplet `J` of currents, the colour sum of the force densities
`EpsilonEridani.Electromagnetism.forceDensity` of its components. -/
def gluonForceDensity (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) (J : ι → n → ℝ) : n → ℝ :=
  ∑ a, forceDensity g (F a) (J a)

@[simp]
lemma gluonForceDensity_def (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ) (J : ι → n → ℝ) :
    gluonForceDensity g F J = ∑ a, forceDensity g (F a) (J a) := (rfl)

/-- **The divergence of the variation of the gluon part**, pointwise. Let `F` be a multiplet of
antisymmetric field strengths and `DF ρ` multiplets of antisymmetric matrices obeying the Bianchi
identity `D_ρ F^a_{μν} + D_μ F^a_{νρ} + D_ν F^a_{ρμ} = 0`, as the gauge-covariant derivatives
of a multiplet of field strengths derived from a potential, `F = dA + A ∧ A`, do; for other `F`
it is a genuine hypothesis. Then the divergence of the variation of the gluon part along them
is minus the force density `gluonForceDensity g F J = Σ_a F^a_{να} g^{αβ} J^a_β`, where
`J^a = D^ρ F^a_{ρ·}` is the covariant divergence of `F`, which the Yang–Mills equation identifies
with the colour current; no field equation is assumed. -/
theorem tensorDivergence_gluonPartDeriv {g : Matrix n n ℝ} (hg : g.IsSymm)
    {F : ι → Matrix n n ℝ} (hF : ∀ a, (F a)ᵀ = -F a) {DF : n → ι → Matrix n n ℝ}
    (hDF : ∀ ρ a, (DF ρ a)ᵀ = -DF ρ a)
    (hbianchi : ∀ a ρ μ ν, DF ρ a μ ν + DF μ a ν ρ + DF ν a ρ μ = 0) :
    tensorDivergence g (fun ρ => gluonPartDeriv g F (DF ρ)) =
      -gluonForceDensity g F fun a => tensorDivergence g (fun ρ => DF ρ a) := by
  have h : (fun ρ => gluonPartDeriv g F (DF ρ)) =
      ∑ a, fun ρ => maxwellTensorDeriv g (F a) (DF ρ a) := by
    funext ρ
    simp only [gluonPartDeriv_apply, Finset.sum_apply]
  rw [h, map_sum, gluonForceDensity_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ =>
    tensorDivergence_maxwellTensorDeriv hg (hF a) (fun ρ => hDF ρ a) (hbianchi a)

/-- **The divergence of the gluon part of the energy-momentum tensor.** Let `F` be a multiplet of
antisymmetric field strengths on spacetime `n → ℝ`, with partial derivatives `dF ρ` at `x`, and
let `DF ρ = dF ρ + ω_ρ F` be its gauge-covariant derivatives for a connection acting by
antisymmetric matrices `ω ρ`. If `DF` obeys the Bianchi identity, then

  `∂^μ T_g{}_{μν} = - Σ_a F^a_{να} J^{a α}`,

minus the force density `gluonForceDensity g (F x) J`, where `J^a = D^ρ F^a_{ρ·}` is the
covariant divergence of `F`. The hypothesis `hYM` only names `J` as this divergence, so it is no
restriction on `F`; the Bianchi identity is the only genuine field hypothesis. Identifying `J`
with the colour current of the quarks, through the Yang–Mills equation `D^ρ F^a_{ρν} = J^a_ν`, is
the physical content supplied elsewhere: then the gluon part alone is not conserved, but
exchanges momentum with the quarks. In the abelian case `ι = Unit`, `ω = 0` this is
`∂^μ T_{μν} = - F_{να} J^α` for the Maxwell tensor, the negative of the Lorentz force density. -/
theorem tensorDivergence_tensorPartialDeriv_gluonPart {g : Matrix n n ℝ} (hg : g.IsSymm)
    {F : (n → ℝ) → ι → Matrix n n ℝ} (hF : ∀ y a, (F y a)ᵀ = -F y a)
    {x : n → ℝ}
    {dF : n → ι → Matrix n n ℝ}
    (hdF : ∀ ρ a i j, HasLineDerivAt ℝ (fun y => F y a i j) (dF ρ a i j) x (Pi.single ρ 1))
    {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ) {DF : n → ι → Matrix n n ℝ}
    (hD : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    (hbianchi : ∀ a ρ μ ν, DF ρ a μ ν + DF μ a ν ρ + DF ν a ρ μ = 0) {J : ι → n → ℝ}
    (hYM : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = J a) :
    tensorDivergence g (tensorPartialDeriv (fun y => gluonPart g (F y)) x) =
      -gluonForceDensity g (F x) J := by
  -- the partial derivatives of the gluon part are its variations along the covariant derivatives
  have hderiv : tensorPartialDeriv (fun y => gluonPart g (F y)) x =
      fun ρ => gluonPartDeriv g (F x) (DF ρ) := by
    funext ρ
    rw [hD, gluonPartDeriv_add_gaugeRotate_right_of_transpose_eq_neg g (hω ρ)]
    -- along the coordinate line through `x`, the chain rule `hasDerivAt_gluonPart_apply` applies
    refine tensorPartialDeriv_eq_of_hasLineDerivAt fun μ ν => ?_
    rw [hasLineDerivAt_iff_hasDerivAt]
    simpa only [zero_smul, add_zero] using hasDerivAt_gluonPart_apply g
      (fun a i j => hasLineDerivAt_iff_hasDerivAt.1 (hdF ρ a i j)) μ ν
  -- the partial derivatives of an antisymmetric field strength are antisymmetric
  have hdF_anti (ρ : n) (a : ι) : (dF ρ a)ᵀ = -dF ρ a :=
    transpose_eq_neg_of_hasLineDerivAt (fun y => hF y a) (hdF ρ a)
  have hDF_anti (ρ : n) (a : ι) : (DF ρ a)ᵀ = -DF ρ a := by
    simp only [hD, Pi.add_apply, gaugeRotate_apply, transpose_add, transpose_sum,
      transpose_smul, hdF_anti, hF, smul_neg, Finset.sum_neg_distrib, neg_add]
  rw [hderiv, tensorDivergence_gluonPartDeriv hg (hF x) hDF_anti hbianchi]
  simp only [hYM]

end EnergyMomentumTensor
end QCD
end QFT
end EpsilonEridani
