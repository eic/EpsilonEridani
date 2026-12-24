/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.ColumnSums
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mixing of the quark and gluon energy-momentum tensors

The two parts of the energy-momentum tensor form a column of operators in the order
(quark singlet, gluon), as in the singlet evolution matrix. A mixing matrix acts by scalar
linear combinations of these operators, using Mathlib's scoped `Matrix.Module` action.
In dimensional regularization the coefficients can depend on the subtraction scheme,
renormalization scale and regulator.

At a time with nonzero quark-gluon momentum exchange, a zero derivative of the mixed total
momentum forces the two column sums of a scalar mixing matrix to coincide. Normalization
against a nonzero bare translation charge at that time then fixes their common value to one.
Unit column sums imply preservation of the sum for any pair of operators on which the same
matrix acts, by `Matrix.Module.sum_smul_apply_of_one_vecMul_eq_one`.

Mathlib's `LinearMap.mapMatrixModule` makes each linear metric projection commute with
the action of a single scalar mixing matrix. Application to quantum QCD requires the translation
Ward identity, operator insertion counterterms, and a proof of sector separation in dimensional
regularization. The momentum-exchange input is the opposite-rate relation proved for
classical fields in `EpsilonEridani.QFT.QCD.EnergyMomentumTensor.MomentumExchange`.

## References

* J. C. Collins, A. Duncan and S. D. Joglekar, *Phys. Rev. D* **16** (1977) 438.
* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix
open scoped Matrix.Module

section Momentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ → Fin 2 → E} {t : ℝ} {F : E}

/-- If the quark and gluon momenta have opposite rates of change `F` and `-F`, the
mixed total has a rate proportional to the difference between the two column sums.
The coefficients are held fixed in physical time. -/
theorem hasDerivAt_sum_matrix_smul (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t) :
    HasDerivAt (fun s => ∑ a, (Z • P s) a)
      ((Z 0 0 + Z 1 0 - (Z 0 1 + Z 1 1)) • F) t := by
  simp only [Matrix.Module.sum_smul_apply_fin_two, sub_smul]
  simpa only [smul_neg, sub_eq_add_neg] using
    HasDerivAt.fun_add (hq.fun_const_smul (Z 0 0 + Z 1 0))
      (hg.fun_const_smul (Z 0 1 + Z 1 1))

/-- At a time with nonzero exchange rate, the mixed total has zero derivative if and only
if the column sums are equal. -/
theorem hasDerivAt_sum_matrix_smul_zero_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t)
    (hF : F ≠ 0) :
    HasDerivAt (fun s => ∑ a, (Z • P s) a) 0 t ↔
      Z 0 0 + Z 1 0 = Z 0 1 + Z 1 1 := by
  have hd := hasDerivAt_sum_matrix_smul Z hq hg
  constructor
  · intro h
    exact sub_eq_zero.mp ((smul_eq_zero_iff_left hF).mp (hd.unique h))
  · intro h
    simpa [h] using hd

/-- A zero derivative of the mixed translation charge and equality with the bare charge at the
given time characterize unit column sums. The regularized translation Ward identity is the
intended source of these charge-level conditions. Nonzero exchange detects the difference of
the column sums, and the nonzero total momentum detects their common normalization. This
lets `Matrix.Module.sum_smul_apply_of_one_vecMul_eq_one` promote the charge-level conditions
at one time to preservation of the sum for any pair of bare operators acted on by `Z`. -/
theorem hasDerivAt_sum_matrix_smul_zero_and_eq_iff_one_vecMul_eq_one (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t)
    (hF : F ≠ 0) (hP : P t 0 + P t 1 ≠ 0) :
    (HasDerivAt (fun s => ∑ a, (Z • P s) a) 0 t ∧
      ∑ a, (Z • P t) a = ∑ b, P t b) ↔
      (1 : Fin 2 → ℝ) ᵥ* Z = 1 := by
  constructor
  · rintro ⟨hcons, hnorm⟩
    have heq := (hasDerivAt_sum_matrix_smul_zero_iff Z hq hg hF).mp hcons
    rw [Matrix.Module.sum_smul_apply_fin_two, ← heq, ← smul_add, Fin.sum_univ_two] at hnorm
    have hqcol : Z 0 0 + Z 1 0 = 1 :=
      smul_left_injective ℝ hP (by simpa only [one_smul] using hnorm)
    funext b
    simp only [Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul, Fin.sum_univ_two]
    fin_cases b
    · exact hqcol
    · exact heq.symm.trans hqcol
  · intro hZ
    have h (s : ℝ) := Matrix.Module.sum_smul_apply_of_one_vecMul_eq_one Z (P s) hZ
    refine ⟨?_, h t⟩
    simpa only [h, Fin.sum_univ_two, add_neg_cancel] using HasDerivAt.fun_add hq hg

end Momentum

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
