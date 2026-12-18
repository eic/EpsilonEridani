/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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

* `gammaUp_mul_add_mul_gammaUp_of_clifford`: `{γ^ρ, γ_ν} = 2 δ^ρ_ν`.
* `gammaUp_mul_gammaUp_add`: `{γ^ρ, γ^μ} = 2 g^{ρμ}`, for a symmetric metric.
* `gammaDown_mul_gammaUp_mul_gammaUp_sub`: `[γ_ν, γ^ρ γ^μ] = 2 δ^ρ_ν γ^μ - 2 δ^μ_ν γ^ρ`.
* `sum_sum_gammaDown_mul_gammaUp_mul_gammaUp`: contracted with an antisymmetric family
  `X_{ρμ}`, `γ_ν γ^ρ γ^μ` is its part symmetrised with `γ^ρ γ^μ γ_ν` minus `2 γ^ρ X_{ρν}`.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory* (1995), §3.2,
  for the Clifford relation.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix Complex

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The gamma matrices `γ^ρ = g^{ρμ} γ_μ` with an upper index, for gamma matrices `γ` with a lower
index and a metric `g`. -/
def gammaUp (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (ρ : n) : Matrix m m ℂ :=
  ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ

lemma gammaUp_def (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (ρ : n) :
    gammaUp g γ ρ = ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ := (rfl)

variable [Fintype m] [DecidableEq m] {γ : n → Matrix m m ℂ}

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
