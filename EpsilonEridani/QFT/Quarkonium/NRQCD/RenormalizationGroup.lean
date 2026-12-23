/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Group.ConstantGenerator
public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting

/-!
# Renormalisation-group evolution of NRQCD coefficients

The operator truncation of a velocity power counting supplies a finite-dimensional real
coefficient space. The autonomous coefficient evolution assumes a constant anomalous-dimension
matrix in log μ (for example at frozen coupling).

The row of `γ` is the destination coefficient and the column is the source. If the coefficient
of each operator receives contributions only from coefficients of operators of equal or lower
total degree, `γ` is block lower triangular with respect to total degree. Under this hypothesis
the coefficients of every smaller truncation evolve autonomously by the corresponding principal
block of `γ`.

## References

* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, Section III.
-/

public section

noncomputable section

open EpsilonEridani.QFT.PerturbationTheory.Renormalization

namespace EpsilonEridani.QFT.Quarkonium.PowerCounting

variable {B : Type*} (P : PowerCounting B) {n : ℕ}

/-- Restricting the full coefficient evolution to a smaller truncation agrees with evolving the
restricted coefficients by the corresponding principal block for arbitrary initial coefficients,
when each coefficient receives contributions only from coefficients of equal or lower total degree
(`hγ`). -/
theorem constantRenormalizationGroup_apply_comp_inclusion
    (γ : Matrix (P.truncation n) (P.truncation n) ℝ)
    (hγ : γ.BlockTriangular (fun o => OrderDual.toDual (totalDegree (compositeDeg P.deg o))))
    {k : ℕ} (hk : k ≤ n) (c : P.truncation n → ℝ) (t : ℝ) :
    (constantRenormalizationGroup γ t c) ∘ Set.inclusion (P.truncation_mono hk) =
      constantRenormalizationGroup (γ.submatrix (Set.inclusion (P.truncation_mono hk))
        (Set.inclusion (P.truncation_mono hk))) t (c ∘ Set.inclusion (P.truncation_mono hk)) := by
  apply constantRenormalizationGroup_apply_comp_of_injective _ _ (Set.inclusion_injective _)
  intro i j hj
  have hij : totalDegree (compositeDeg P.deg (i : FreeMonoid B)) <
      totalDegree (compositeDeg P.deg j) :=
    lt_of_le_of_lt (P.mem_truncation.1 i.property)
      (lt_of_not_ge fun h => hj ⟨⟨j, P.mem_truncation.2 h⟩, rfl⟩)
  exact hγ (OrderDual.toDual_lt_toDual.2 (by simpa only [Set.coe_inclusion] using hij))

/-- If the coefficients through total degree `k` vanish, they remain zero under arbitrary scale
changes when the anomalous-dimension matrix has triangular mixing. -/
theorem constantRenormalizationGroup_apply_eq_zero_of_le
    (γ : Matrix (P.truncation n) (P.truncation n) ℝ)
    (hγ : γ.BlockTriangular (fun o => OrderDual.toDual (totalDegree (compositeDeg P.deg o))))
    {k : ℕ} (c : P.truncation n → ℝ)
    (hc : ∀ o : P.truncation n, totalDegree (compositeDeg P.deg o) ≤ k → c o = 0)
    (t : ℝ) (o : P.truncation n) (ho : totalDegree (compositeDeg P.deg o) ≤ k) :
    constantRenormalizationGroup γ t c o = 0 := by
  have hzero : c ∘ Set.inclusion (P.truncation_mono (min_le_right k n)) = 0 := by
    funext i
    exact hc _ ((P.mem_truncation.1 i.property).trans (min_le_left k n))
  let i : P.truncation (min k n) :=
    ⟨o, P.mem_truncation.2 (le_min ho (P.mem_truncation.1 o.property))⟩
  have hi : Set.inclusion (P.truncation_mono (min_le_right k n)) i = o :=
    Set.inclusion_right (P.truncation_mono (min_le_right k n)) o i.property
  have h := congrFun (P.constantRenormalizationGroup_apply_comp_inclusion γ hγ
    (min_le_right k n) c t) i
  rw [hzero, map_zero] at h
  simpa only [Function.comp_apply, Pi.zero_apply, hi] using h

end EpsilonEridani.QFT.Quarkonium.PowerCounting
