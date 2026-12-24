/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixing of the quark and gluon energy-momentum tensors

The two parts of the energy-momentum tensor form a column of operators in the order
(quark singlet, gluon), as in the singlet evolution matrix. A mixing matrix acts by scalar
linear combinations of these operators, using Mathlib's `endVecRingEquivMatrixEnd`.
In dimensional regularization the coefficients can depend on the subtraction scheme,
renormalization scale and regulator.

At a time with nonzero quark-gluon momentum exchange, a zero derivative of the mixed total
momentum forces the two column sums of a scalar mixing matrix to coincide. Normalization
against a nonzero bare translation charge then fixes their common value to one.
Consequently the sum of the mixed operators is the original total. For a mixing matrix
of the simple-pole form `1 + (a / ε) • P`, this means that the pole matrix `P` has zero
column sums (when `a / ε ≠ 0`).

By `map_mixParts`, each linear metric projection commutes with the action of a single
scalar mixing matrix. Application to quantum QCD requires the translation Ward identity,
operator insertion counterterms, and a proof of sector separation in dimensional
regularization. The momentum-exchange input is the opposite-rate relation proved for
classical fields in `EpsilonEridani.QFT.QCD.EnergyMomentumTensor.MomentumExchange`.

## References

* J. C. Collins, A. Duncan and S. D. Joglekar, *Phys. Rev. D* **16** (1977) 438.
* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix MeasureTheory

private theorem one_vecMul_eq_one_iff_forall_sum {n : Type*} [Fintype n]
    (Z : Matrix n n ℝ) : (1 : n → ℝ) ᵥ* Z = 1 ↔ ∀ b, ∑ a, Z a b = 1 := by
  simp only [funext_iff, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul]

section Mixing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]

/-- The action of a real mixing matrix on a finite family of operators, with the column index
labelling the input operator. In quark-gluon mixing, index `0` is the quark singlet and
index `1` is the gluon. -/
def mixParts : Matrix n n ℝ →+* Module.End ℝ (n → V) :=
  (endVecRingEquivMatrixEnd n ℝ V).symm.toRingHom.comp
    (algebraMap ℝ (Module.End ℝ V)).mapMatrix

/-- Each mixed part is the linear combination of the bare parts specified by its row. -/
theorem mixParts_apply (Z : Matrix n n ℝ) (T : n → V) (a : n) :
    mixParts Z T a = ∑ b, Z a b • T b := by
  -- The inverse equivalence applies each endomorphism entry to its input component.
  change (∑ b, (algebraMap ℝ (Module.End ℝ V)) (Z a b) (T b)) = _
  simp only [Module.algebraMap_end_apply]

/-- Each mixed part is the linear combination of the two bare parts in its row. -/
@[simp low]
lemma mixParts_apply_fin_two (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → V) (a : Fin 2) :
    mixParts Z T a = Z a 0 • T 0 + Z a 1 • T 1 := by
  rw [mixParts_apply, Fin.sum_univ_two]

/-- On real matrix elements or other real parts, the mixing is ordinary matrix-vector
multiplication, with the same convention as the singlet evolution matrix. -/
theorem mixParts_eq_mulVec (Z : Matrix n n ℝ) (T : n → ℝ) :
    mixParts Z T = Z *ᵥ T := by
  ext a
  simp only [mixParts_apply, Matrix.mulVec_apply_eq_sum, smul_eq_mul]

/-- A linear operation on the operators (for instance taking a matrix element or a trace)
commutes with mixing. -/
theorem map_mixParts (L : V →ₗ[ℝ] W) (Z : Matrix n n ℝ) (T : n → V) (a : n) :
    L (mixParts Z T a) = mixParts Z (fun b => L (T b)) a := by
  simp only [mixParts_apply, map_sum, LinearMap.map_smul]

/-- The total of the mixed quark and gluon operators is weighted by the two column sums. -/
theorem sum_mixParts (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → V) :
    ∑ a, mixParts Z T a =
      (Z 0 0 + Z 1 0) • T 0 + (Z 0 1 + Z 1 1) • T 1 := by
  simp only [Fin.sum_univ_two, mixParts_apply_fin_two, add_smul]
  abel

/-- Column sums of one preserve the sum of the operators in every representation. -/
theorem sum_mixParts_eq (Z : Matrix n n ℝ) (T : n → V)
    (hZ : (1 : n → ℝ) ᵥ* Z = 1) : ∑ a, mixParts Z T a = ∑ b, T b := by
  have h := (one_vecMul_eq_one_iff_forall_sum Z).mp hZ
  simp only [mixParts_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, one_smul]

end Mixing

/-- Spatial integration of a time-row component commutes with mixing whenever all the
bare components are integrable. This identifies the mixed charges with the same linear
combination of the bare charges. The statement also works for vector-valued components. -/
theorem integral_mixParts {n X E : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure X}
    (Z : Matrix n n ℝ) (T : X → n → E) (hT : ∀ b, Integrable (fun x => T x b) ν) (a : n) :
    ∫ x, mixParts Z (T x) a ∂ν = mixParts Z (fun b => ∫ x, T x b ∂ν) a := by
  simp only [mixParts_apply]
  rw [integral_finsetSum _ (fun b _ => (hT b).fun_smul (Z a b))]
  simp only [integral_smul]

section Momentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ → Fin 2 → E} {t : ℝ} {F : E}

/-- If the quark and gluon momenta have opposite rates of change `F` and `-F`, the
mixed total has a rate proportional to the difference between the two column sums.
The coefficients are held fixed in physical time. -/
theorem hasDerivAt_sum_mixParts (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t) :
    HasDerivAt (fun s => ∑ a, mixParts Z (P s) a)
      ((Z 0 0 + Z 1 0 - (Z 0 1 + Z 1 1)) • F) t := by
  simp only [sum_mixParts, sub_smul]
  simpa only [smul_neg, sub_eq_add_neg] using
    HasDerivAt.fun_add (hq.fun_const_smul (Z 0 0 + Z 1 0))
      (hg.fun_const_smul (Z 0 1 + Z 1 1))

/-- At a time with nonzero exchange rate, the mixed total has zero derivative if and only
if the column sums are equal. Their common value is fixed by charge normalization. -/
theorem hasDerivAt_sum_mixParts_zero_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t)
    (hF : F ≠ 0) :
    HasDerivAt (fun s => ∑ a, mixParts Z (P s) a) 0 t ↔
      Z 0 0 + Z 1 0 = Z 0 1 + Z 1 1 := by
  have hd := hasDerivAt_sum_mixParts Z hq hg
  constructor
  · intro h
    exact sub_eq_zero.mp ((smul_eq_zero_iff_left hF).mp (hd.unique h))
  · intro h
    simpa [h] using hd

/-- A zero derivative of the mixed translation charge and equality with the bare charge at the
given time characterize unit column sums. In the forward implication, equality of the charges
is the charge-level normalization supplied by the translation Ward identity. The resulting
operator normalization via `sum_mixParts_eq` is conditional on this input. Nonzero exchange
detects the difference of the column sums, and the nonzero total momentum detects their common
normalization. The momentum rates can be supplied componentwise by the local field equations. -/
theorem hasDerivAt_sum_mixParts_zero_and_eq_iff_one_vecMul_eq_one (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t)
    (hF : F ≠ 0) (hP : P t 0 + P t 1 ≠ 0) :
    (HasDerivAt (fun s => ∑ a, mixParts Z (P s) a) 0 t ∧
      ∑ a, mixParts Z (P t) a = ∑ b, P t b) ↔
      (1 : Fin 2 → ℝ) ᵥ* Z = 1 := by
  constructor
  · rintro ⟨hcons, hnorm⟩
    have heq := (hasDerivAt_sum_mixParts_zero_iff Z hq hg hF).mp hcons
    rw [sum_mixParts, ← heq, ← smul_add, Fin.sum_univ_two] at hnorm
    have hqcol : Z 0 0 + Z 1 0 = 1 :=
      smul_left_injective ℝ hP (by simpa only [one_smul] using hnorm)
    refine (one_vecMul_eq_one_iff_forall_sum Z).mpr fun b => ?_
    fin_cases b <;> simpa [Fin.sum_univ_two, ← heq] using hqcol
  · intro hZ
    have h (s : ℝ) := sum_mixParts_eq Z (P s) hZ
    refine ⟨?_, h t⟩
    simpa only [h, Fin.sum_univ_two, add_neg_cancel] using HasDerivAt.fun_add hq hg

end Momentum

/-- The simple-pole truncation of the mixing matrix in dimensional regularization,
`Z = 1 + (a / ε) P`, for a pole matrix `P`, coupling expansion parameter `a`, and
regulator `ε`. This is the matrix through first order in `a`. -/
def simplePoleMixingMatrix (P : Matrix (Fin 2) (Fin 2) ℝ) (a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (a / ε) • P

/-- The simple-pole mixing matrix is the identity plus the scaled pole matrix. -/
theorem simplePoleMixingMatrix_def (P : Matrix (Fin 2) (Fin 2) ℝ) (a ε : ℝ) :
    simplePoleMixingMatrix P a ε = 1 + (a / ε) • P := by
  simp only [simplePoleMixingMatrix]

private theorem one_vecMul_one_add_smul_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    (1 : n → ℝ) ᵥ* (1 + c • M) = 1 ↔ (1 : n → ℝ) ᵥ* M = 0 := by
  simp [vecMul_add, vecMul_smul, hc]

/-- Unit column sums of a simple-pole mixing matrix at nonzero coupling and regulator
are equivalent to zero column sums of its pole matrix. -/
theorem one_vecMul_simplePoleMixingMatrix_eq_one_iff
    (P : Matrix (Fin 2) (Fin 2) ℝ) {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    (1 : Fin 2 → ℝ) ᵥ* simplePoleMixingMatrix P a ε = 1 ↔ (1 : Fin 2 → ℝ) ᵥ* P = 0 := by
  rw [simplePoleMixingMatrix_def, one_vecMul_one_add_smul_eq_one_iff P (div_ne_zero ha hε)]

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
