/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.IndexRaising
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Dirac operator

For a family of gamma matrices with a lower index, `γ : n → Matrix m m ℂ`, and a metric
`g : Matrix n n ℝ`, the Dirac operator applied to a field whose covariant derivatives at a point
are `Dψ : n → m → ℂ` (with `Dψ μ = D_μ ψ`) has the value `i γ^μ D_μ ψ`
(`EpsilonEridani.diracOpApply`). This file states it with the raised gamma matrices
`EpsilonEridani.gammaUp`, solves the Dirac equation `i γ^μ D_μ ψ = M ψ` for `γ^μ D_μ ψ`, and
squares the Dirac operator with the Clifford relation `γ_μ γ_ν + γ_ν γ_μ = 2 g_{μν}`. The square
expresses the covariant d'Alembertian `D^μ D_μ ψ` of a solution through its mass matrix and the
commutators `[D_ρ, D_μ] ψ`, which is what the divergence of a Dirac bilinear such as an
energy-momentum tensor needs. The family of gamma matrices is abstract: any representation of the
Clifford algebra of `g`, in any spacetime dimension. The second covariant derivatives at the point
form a family `DDψ : n → n → m → ℂ` with `DDψ ρ μ = D_ρ D_μ ψ`.

## Main definitions

* `diracOpApply g γ Dψ`: the value `i γ^μ D_μ ψ` of the Dirac operator.

## Main statements

* `diracOpApply_eq_smul_sum_gammaUp`: the Dirac operator is `i γ^μ D_μ ψ` with the raised gamma
  matrices `gammaUp`.
* `sum_gammaUp_mulVec_eq_of_diracEq`, `sum_sum_smul_mulVec_eq_of_diracEq`: the Dirac equation
  `i γ^μ D_μ ψ = M ψ` solved for `γ^μ D_μ ψ = -i M ψ`.
* `sum_sum_smul_eq_of_diracEq`: on solutions of the Dirac equation whose covariant derivatives
  obey `i γ^μ D_ρ D_μ ψ = M D_ρ ψ`, with `M` commuting with the gamma matrices and a symmetric
  invertible metric, `D^μ D_μ ψ = -M² ψ - (1/2) γ^ρ γ^μ [D_ρ, D_μ] ψ`.

## References

* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory* (1995), §3.2, for
  the Dirac equation and the Clifford relation.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix Complex

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The value `i γ^μ D_μ ψ = i g^{μν} γ_ν D_μ ψ` of the Dirac operator applied to a field with
covariant derivatives `Dψ`. -/
def diracOpApply (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (Dψ : n → m → ℂ) : m → ℂ :=
  I • ∑ μ, ∑ ν, (g⁻¹ μ ν : ℂ) • γ ν *ᵥ Dψ μ

lemma diracOpApply_def (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ) (Dψ : n → m → ℂ) :
    diracOpApply g γ Dψ = I • ∑ μ, ∑ ν, (g⁻¹ μ ν : ℂ) • γ ν *ᵥ Dψ μ := (rfl)

/-- The Dirac operator is `i γ^μ D_μ ψ` with the raised gamma matrices `gammaUp`. -/
lemma diracOpApply_eq_smul_sum_gammaUp (g : Matrix n n ℝ) (γ : n → Matrix m m ℂ)
    (Dψ : n → m → ℂ) : diracOpApply g γ Dψ = I • ∑ μ, gammaUp g γ μ *ᵥ Dψ μ := by
  rw [diracOpApply_def, sum_gammaUp_mulVec]

variable {γ : n → Matrix m m ℂ}

/-- The Dirac equation `i γ^ρ D_ρ ψ = M ψ` solved for `γ^ρ D_ρ ψ`, with `γ^ρ` raised. -/
lemma sum_gammaUp_mulVec_eq_of_diracEq {g : Matrix n n ℝ} {M : Matrix m m ℂ}
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (h : diracOpApply g γ Dψ = M *ᵥ ψ) :
    ∑ ρ, gammaUp g γ ρ *ᵥ Dψ ρ = -I • M *ᵥ ψ := by
  rw [← h, diracOpApply_eq_smul_sum_gammaUp, smul_smul]
  simp

/-- The Dirac equation `i γ^ρ D_ρ ψ = M ψ` solved for `γ^ρ D_ρ ψ`. -/
lemma sum_sum_smul_mulVec_eq_of_diracEq {g : Matrix n n ℝ} {M : Matrix m m ℂ}
    {ψ : m → ℂ} {Dψ : n → m → ℂ} (h : diracOpApply g γ Dψ = M *ᵥ ψ) :
    ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • γ μ *ᵥ Dψ ρ = -I • M *ᵥ ψ := by
  rw [← sum_gammaUp_mulVec, sum_gammaUp_mulVec_eq_of_diracEq h]

variable [DecidableEq m]

/-- The covariant d'Alembertian `D^μ D_μ ψ` on solutions of the Dirac equation
`i γ^μ D_μ ψ = M ψ` whose covariant derivatives obey `i γ^μ D_ρ D_μ ψ = M D_ρ ψ`: squaring the
Dirac operator with the Clifford relation gives `D^μ D_μ ψ = -M² ψ - (1/2) γ^ρ γ^μ [D_ρ, D_μ] ψ`. -/
lemma sum_sum_smul_eq_of_diracEq {g : Matrix n n ℝ} (hg : g.IsSymm) (hdet : IsUnit g.det)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hMγ : ∀ μ, Commute M (γ μ)) {ψ : m → ℂ} {Dψ : n → m → ℂ} {DDψ : n → n → m → ℂ}
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ ρ) :
    ∑ ρ, ∑ μ, (g⁻¹ ρ μ : ℂ) • DDψ ρ μ = -((M * M) *ᵥ ψ) -
      (1 / 2 : ℂ) • ∑ ρ, ∑ μ, (gammaUp g γ ρ * gammaUp g γ μ) *ᵥ (DDψ ρ μ - DDψ μ ρ) := by
  have hMΓ (ρ : n) : gammaUp g γ ρ * M = M * gammaUp g γ ρ := (commute_gammaUp hMγ g ρ).eq.symm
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

end EpsilonEridani
