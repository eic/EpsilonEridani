/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Module

/-!
# Gamma matrices with a raised index

For a family of gamma matrices with a lower index, `γ : n → Matrix m m ℂ`, and a metric
`g : Matrix n n ℝ`, the gamma matrices with an upper index are `γ^ρ = g^{ρμ} γ_μ`
(`EpsilonEridani.gammaUp`). This file derives, from the Clifford relation
`γ_μ γ_ν + γ_ν γ_μ = 2 g_{μν}` for an invertible metric, its forms with raised indices and the
commutator `[γ_ν, γ^ρ γ^μ]` that the divergence of a Dirac bilinear needs. The family is
abstract: any representation of the Clifford algebra of `g`, in any spacetime dimension.

## Main definitions

* `gammaUp g γ ρ`: the gamma matrix `γ^ρ = g^{ρμ} γ_μ` with an upper index.

## Main statements

* `sum_gammaUp_mulVec`, `commute_gammaUp`, `conjTranspose_gammaUp`: the contraction
  `γ^ρ v_ρ`, commuting with every `γ^ρ`, and conjugate transposes.
* `conjTranspose_gammaUp_eq_mul_mul`: for a Hermitian involution `β` with each `β γ_μ`
  Hermitian, as for `β = γ⁰`, `(γ^ρ)ᴴ = β γ^ρ β`
  (from `Matrix.conjTranspose_eq_mul_mul_of_isHermitian_mul`).
* `gammaUp_mul_add_mul_gammaUp_of_clifford`: `{γ^ρ, γ_ν} = 2 δ^ρ_ν`.
* `gammaUp_mul_gammaUp_add`: `{γ^ρ, γ^μ} = 2 g^{ρμ}`, for a symmetric metric.
* `gammaDown_mul_gammaUp_mul_gammaUp_sub`: `[γ_ν, γ^ρ γ^μ] = 2 δ^ρ_ν γ^μ - 2 δ^μ_ν γ^ρ`.
* `gammaUp_mul_commutator_sub_commutator_mul_gammaUp`: `[γ^ρ, [γ_μ, γ_ν]]`
  gives `4 δ^ρ_μ γ_ν - 4 δ^ρ_ν γ_μ`.
* `sum_gammaUp_anticommutator_mulVec`: the contracted anticommutator of a raised gamma matrix
  with the commutator of two lowered gamma matrices reduces to the contracted Dirac operator
  and two uncontracted derivatives.
* `sum_sum_gammaDown_mul_gammaUp_mul_gammaUp`: contracted with an antisymmetric family
  `X_{ρμ}`, `γ_ν γ^ρ γ^μ` is its part symmetrised with `γ^ρ γ^μ γ_ν` minus `2 γ^ρ X_{ρν}`.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory* (1995), §3.2,
  for the Clifford relation.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix Complex ComplexConjugate

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The gamma matrices `γ^ρ = g^{ρμ} γ_μ` with an upper index, for gamma matrices `γ` with a lower
index and a metric `g`. -/
def gammaUp (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (ρ : n) : Matrix m m ℂ :=
  ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ

lemma gammaUp_def (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (ρ : n) :
    gammaUp g γ ρ = ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ := (rfl)

/-- Raising the index commutes with taking conjugate transposes, since the metric is real. -/
lemma conjTranspose_gammaUp (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (ρ : n) :
    (gammaUp g γ ρ)ᴴ = gammaUp g (fun μ => (γ μ)ᴴ) ρ := by
  simp only [gammaUp_def, conjTranspose_sum, conjTranspose_smul, Complex.star_def, conj_ofReal]

variable [Fintype m]

/-- Raising the index commutes with multiplying on both sides by fixed matrices. -/
lemma gammaUp_mul_mul (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (A B : Matrix m m ℂ) (ρ : n) :
    gammaUp g (fun μ => A * γ μ * B) ρ = A * gammaUp g γ ρ * B := by
  simp only [gammaUp_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- A matrix commuting with every `γ_μ` commutes with every `γ^ρ`. -/
theorem commute_gammaUp {γ : n → Matrix m m ℂ} {A : Matrix m m ℂ} (h : ∀ μ, Commute A (γ μ))
    (g : Matrix n n ℝ) (ρ : n) : Commute A (gammaUp g γ ρ) := by
  rw [gammaUp_def]
  exact Commute.sum_right _ _ _ fun μ _ => (h μ).smul_right _

omit [Fintype n] [DecidableEq n] in
/-- A matrix commuting with two gamma matrices also commutes with their commutator. -/
theorem commute_gamma_commutator {γ : n → Matrix m m ℂ} {X : Matrix m m ℂ} {μ ν : n}
    (hμ : Commute X (γ μ)) (hν : Commute X (γ ν)) :
    Commute X (γ μ * γ ν - γ ν * γ μ) :=
  (hμ.mul_right hν).sub_right (hν.mul_right hμ)

/-- The contraction `γ^ρ v_ρ` of the raised gamma matrices with a family of vectors is
`g^{ρμ} γ_μ v_ρ`. -/
lemma sum_gammaUp_mulVec (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (v : n → m → ℂ) :
    ∑ ρ, gammaUp g γ ρ *ᵥ v ρ = ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ v ρ := by
  simp only [gammaUp_def, sum_mulVec, smul_mulVec]

variable [DecidableEq m]

/-- For a Hermitian involution `β` with each `β γ_μ` Hermitian, the raised gamma matrices are
`β`-self-adjoint, `(γ^ρ)ᴴ = β γ^ρ β`. -/
theorem conjTranspose_gammaUp_eq_mul_mul {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ}
    (hβ : β.IsHermitian) (hββ : β * β = 1) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (g : Matrix n n ℝ) (ρ : n) : (gammaUp g γ ρ)ᴴ = β * gammaUp g γ ρ * β := by
  simp only [conjTranspose_gammaUp,
    fun μ => conjTranspose_eq_mul_mul_of_isHermitian_mul hβ hββ (hβγ μ), gammaUp_mul_mul]

variable {γ : n → Matrix m m ℂ}

/-- The Clifford relation `{γ_μ, γ_ν} = 2 g_{μν}` with one index raised:
`{γ^ρ, γ_ν} = 2 δ^ρ_ν`. -/
theorem gammaUp_mul_add_mul_gammaUp_of_clifford {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ρ ν : n) :
    gammaUp g γ ρ * γ ν + γ ν * gammaUp g γ ρ = (2 * (1 : Matrix n n ℝ) ρ ν : ℂ) • 1 := by
  rw [← nonsing_inv_mul g hdet, Matrix.mul_apply]
  simp only [gammaUp_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, hcliff, smul_smul, ← Finset.sum_smul, ofReal_sum,
    ofReal_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The Clifford relation with both indices raised: `{γ^ρ, γ^μ} = 2 g^{ρμ}`. -/
theorem gammaUp_mul_gammaUp_add {g : Matrix n n ℝ} (hg : g.IsSymm) (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ρ μ : n) :
    gammaUp g γ ρ * gammaUp g γ μ + gammaUp g γ μ * gammaUp g γ ρ = (2 * g⁻¹ ρ μ : ℂ) • 1 := by
  rw [gammaUp_def g γ μ]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, gammaUp_mul_add_mul_gammaUp_of_clifford hdet hcliff,
    smul_smul, ← Finset.sum_smul]
  congr 1
  simp [Matrix.one_apply, hg.inv.apply μ ρ, apply_ite, mul_comm]

/-- The commutator of `γ_ν` with `γ^ρ γ^μ`, from the Clifford relation:
`[γ_ν, γ^ρ γ^μ] = 2 δ^ρ_ν γ^μ - 2 δ^μ_ν γ^ρ`. -/
theorem gammaDown_mul_gammaUp_mul_gammaUp_sub {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ν ρ μ : n) :
    γ ν * gammaUp g γ ρ * gammaUp g γ μ - gammaUp g γ ρ * gammaUp g γ μ * γ ν =
      (2 * (1 : Matrix n n ℝ) ρ ν : ℂ) • gammaUp g γ μ -
        (2 * (1 : Matrix n n ℝ) μ ν : ℂ) • gammaUp g γ ρ := by
  have h (α : n) := eq_sub_of_add_eq' (gammaUp_mul_add_mul_gammaUp_of_clifford hdet hcliff α ν)
  rw [h ρ]
  simp only [sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc, h μ, mul_sub,
    mul_smul_comm, Matrix.mul_one]
  abel

/-- The commutator of a raised gamma matrix with the commutator of two lowered gamma matrices:
`[γ^ρ, [γ_μ, γ_ν]] = 4 δ^ρ_μ γ_ν - 4 δ^ρ_ν γ_μ`. -/
theorem gammaUp_mul_commutator_sub_commutator_mul_gammaUp {g : Matrix n n ℝ}
    (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) (ρ μ ν : n) :
    gammaUp g γ ρ * (γ μ * γ ν - γ ν * γ μ) -
      (γ μ * γ ν - γ ν * γ μ) * gammaUp g γ ρ =
        (4 * (1 : Matrix n n ℝ) ρ μ : ℂ) • γ ν -
          (4 * (1 : Matrix n n ℝ) ρ ν : ℂ) • γ μ := by
  calc
    _ = (gammaUp g γ ρ * γ μ + γ μ * gammaUp g γ ρ) * γ ν -
        γ μ * (gammaUp g γ ρ * γ ν + γ ν * gammaUp g γ ρ) -
        (gammaUp g γ ρ * γ ν + γ ν * gammaUp g γ ρ) * γ μ +
        γ ν * (gammaUp g γ ρ * γ μ + γ μ * gammaUp g γ ρ) := by noncomm_ring
    _ = _ := by
      simp only [gammaUp_mul_add_mul_gammaUp_of_clifford hdet hcliff, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
      module

/-- Contracting the raised gamma anticommutator with field derivatives reduces to the contracted
Dirac operator and two uncontracted derivatives by the Clifford relation. -/
theorem sum_gammaUp_anticommutator_mulVec {g : Matrix n n ℝ} (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (Dψ : n → m → ℂ) (μ ν : n) :
    let C := γ μ * γ ν - γ ν * γ μ
    ∑ ρ, (gammaUp g γ ρ * C + C * gammaUp g γ ρ) *ᵥ Dψ ρ =
      (2 : ℂ) • C *ᵥ (∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ) +
        (4 : ℂ) • (γ ν *ᵥ Dψ μ - γ μ *ᵥ Dψ ν) := by
  dsimp only
  set C := γ μ * γ ν - γ ν * γ μ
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

/-- Contracted with an antisymmetric `X_{ρμ}`, `γ_ν γ^ρ γ^μ` splits into its part symmetrised
with `γ^ρ γ^μ γ_ν` and the commutator term `-2 γ^ρ X_{ρν}`. -/
theorem sum_sum_gammaDown_mul_gammaUp_mul_gammaUp {g : Matrix n n ℝ} (hdet : IsUnit g.det)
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

end EpsilonEridani
