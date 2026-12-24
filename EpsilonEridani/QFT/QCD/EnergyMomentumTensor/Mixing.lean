/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Total
public import EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixing of the quark and gluon energy-momentum tensors

The two parts of the energy-momentum tensor form a column of operators in the order
(quark singlet, gluon), as in the singlet evolution matrix. A mixing matrix acts by scalar
linear combinations of these operators. In dimensional regularization the coefficients
can depend on the subtraction scheme, renormalization scale and regulator.

Conservation of the total momentum alone forces the two column sums of a scalar mixing
matrix to coincide, provided that there is nonzero quark-gluon momentum exchange. The
normalization of the total translation charge then fixes their common value to one.
Consequently the sum of the mixed operators is the original total. For a mixing matrix
of the simple-pole form `1 + (a / ε) • P`, this means that the pole matrix `P` has zero
column sums (when `a / ε ≠ 0`).

By `map_mixParts`, each metric projection commutes with the action of a single scalar mixing
matrix. The separate-sector ansatz additionally assumes independent mixing matrices for the
trace and traceless parts. The regulator enters the mixing coefficients, and the projections
use the fixed dimension `D = Fintype.card n` of the tensor index type. Application to quantum
QCD requires the operator insertion counterterms, a proof of sector separation, and the
translation Ward identity in the chosen regularization. The momentum-exchange input is the
opposite-rate relation proved for classical fields in
`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.MomentumExchange`.

## References

* J. C. Collins, A. Duncan and S. D. Joglekar, *Phys. Rev. D* **16** (1977) 438.
* Y. Hatta, A. Rajan and K. Tanaka, *JHEP* **12** (2018) 008, arXiv:1810.05116.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix MeasureTheory
open EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization

section Mixing

variable {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]

/-- The action of a quark-gluon mixing matrix `Z` on a pair of operators `T`. Index `0`
is the quark singlet, and index `1` the gluon. The column index is the input operator. -/
def mixParts (Z : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → V) →ₗ[ℝ] (Fin 2 → V) :=
  LinearMap.pi fun a => ∑ b, Z a b • LinearMap.proj b

/-- Each mixed part is the linear combination of the two bare parts in its row. -/
lemma mixParts_apply (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → V) (a : Fin 2) :
    mixParts Z T a = Z a 0 • T 0 + Z a 1 • T 1 := by
  simp [mixParts, Fin.sum_univ_two]

/-- Identity mixing leaves both parts unchanged. -/
@[simp]
theorem mixParts_one (T : Fin 2 → V) : mixParts 1 T = T := by
  funext a
  simp [mixParts, Matrix.one_apply]

/-- On real matrix elements or other real parts, the mixing is ordinary matrix-vector
multiplication, with the same convention as the singlet evolution matrix. -/
theorem mixParts_eq_mulVec (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) :
    mixParts Z T = Z *ᵥ T := by
  ext a
  simp [mixParts_apply, mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]

/-- A linear operation on the operators (for instance taking a matrix element or a trace)
commutes with quark-gluon mixing. -/
theorem map_mixParts (L : V →ₗ[ℝ] W) (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → V)
    (a : Fin 2) : L (mixParts Z T a) = mixParts Z (fun b => L (T b)) a := by
  simp [mixParts_apply]

/-- The total of the mixed quark and gluon operators is weighted by the two column sums. -/
theorem sum_mixParts (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → V) :
    mixParts Z T 0 + mixParts Z T 1 =
      (Z 0 0 + Z 1 0) • T 0 + (Z 0 1 + Z 1 1) • T 1 := by
  simp only [mixParts_apply, add_smul]
  abel

/-- Column sums of one preserve the sum of the two operators in every representation. -/
theorem sum_mixParts_eq (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → V)
    (hZ : (1 : Fin 2 → ℝ) ᵥ* Z = 1) : mixParts Z T 0 + mixParts Z T 1 = T 0 + T 1 := by
  have h (b : Fin 2) : Z 0 b + Z 1 b = 1 := by
    simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun hZ b
  simp [sum_mixParts, h]

end Mixing

/-- Spatial integration of a time-row component commutes with mixing whenever the two
bare components are integrable. This identifies the mixed charges with the same linear
combination of the bare charges. The statement also works for vector-valued components. -/
theorem integral_mixParts {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure X} (Z : Matrix (Fin 2) (Fin 2) ℝ) (T : X → Fin 2 → E)
    (hT : ∀ b, Integrable (fun x => T x b) ν) (a : Fin 2) :
    ∫ x, mixParts Z (T x) a ∂ν = mixParts Z (fun b => ∫ x, T x b ∂ν) a := by
  simp only [mixParts_apply]
  rw [integral_add ((hT 0).fun_smul _) ((hT 1).fun_smul _), integral_smul, integral_smul]

section Momentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ → Fin 2 → E} {t : ℝ} {F : E}

/-- If the quark and gluon momenta have opposite rates of change `F` and `-F`, the
mixed total has a rate proportional to the difference between the two column sums.
The coefficients are held fixed in physical time. -/
theorem hasDerivAt_sum_mixParts (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t) :
    HasDerivAt (fun s => mixParts Z (P s) 0 + mixParts Z (P s) 1)
      ((Z 0 0 + Z 1 0 - (Z 0 1 + Z 1 1)) • F) t := by
  simp only [sum_mixParts, sub_smul]
  simpa only [smul_neg, sub_eq_add_neg] using
    HasDerivAt.fun_add (hq.fun_const_smul (Z 0 0 + Z 1 0))
      (hg.fun_const_smul (Z 0 1 + Z 1 1))

/-- At a nonzero exchange rate, conservation of the mixed total is equivalent to equality
of the column sums. The common value is not fixed by conservation alone. -/
theorem sum_mixParts_conserved_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t)
    (hF : F ≠ 0) :
    HasDerivAt (fun s => mixParts Z (P s) 0 + mixParts Z (P s) 1) 0 t ↔
      Z 0 0 + Z 1 0 = Z 0 1 + Z 1 1 := by
  have hd := hasDerivAt_sum_mixParts Z hq hg
  constructor
  · intro h
    exact sub_eq_zero.mp ((smul_eq_zero_iff_left hF).mp (hd.unique h))
  · intro h
    simpa [h] using hd

/-- The conservation and normalization conditions on the mixed translation charge characterize
the allowed column sums. In the forward implication, the equality of the mixed and bare charges
is the charge-level normalization supplied by the translation Ward identity. The resulting
operator normalization via `sum_mixParts_eq` is conditional on this input. Nonzero exchange
detects the difference of the column sums, and the nonzero total momentum detects their common
normalization. The momentum rates can be supplied componentwise by the local field equations. -/
theorem sum_mixParts_conserved_normalized_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : HasDerivAt (fun s => P s 0) F t) (hg : HasDerivAt (fun s => P s 1) (-F) t)
    (hF : F ≠ 0) (hP : P t 0 + P t 1 ≠ 0) :
    (HasDerivAt (fun s => mixParts Z (P s) 0 + mixParts Z (P s) 1) 0 t ∧
      mixParts Z (P t) 0 + mixParts Z (P t) 1 = P t 0 + P t 1) ↔
      (1 : Fin 2 → ℝ) ᵥ* Z = 1 := by
  constructor
  · rintro ⟨hcons, hnorm⟩
    have heq := (sum_mixParts_conserved_iff Z hq hg hF).mp hcons
    rw [sum_mixParts, ← heq, ← smul_add] at hnorm
    have hqcol : Z 0 0 + Z 1 0 = 1 :=
      smul_left_injective ℝ hP (by simpa only [one_smul] using hnorm)
    ext b
    fin_cases b <;> simp [vecMul, dotProduct, Fin.sum_univ_two, ← heq, hqcol]
  · intro hZ
    have h (s : ℝ) := sum_mixParts_eq Z (P s) hZ
    refine ⟨?_, h t⟩
    simpa only [h, add_neg_cancel] using HasDerivAt.fun_add hq hg

end Momentum

/-- The simple-pole truncation of the mixing matrix in dimensional regularization,
`Z = 1 + (a / ε) P`, for a pole matrix `P` at scheme `S` and scale `μ` and a coupling
expansion parameter `a`. This is the matrix through first order in `a`. -/
def simplePoleMixingMatrix
    (P : RenormalizationScheme → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ)
    (S : RenormalizationScheme) (μ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (a / ε) • P S μ

/-- The evaluated simple-pole matrix, including its identity term. -/
lemma simplePoleMixingMatrix_def
    (P : RenormalizationScheme → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ)
    (S : RenormalizationScheme) (μ ε : ℝ) :
    simplePoleMixingMatrix P a S μ ε = 1 + (a / ε) • P S μ := (rfl)

/-- Unit column sums of a simple-pole mixing matrix at nonzero coupling and regulator
are equivalent to zero column sums of its pole matrix. -/
theorem one_vecMul_simplePoleMixingMatrix_eq_one_iff
    (P : RenormalizationScheme → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (S : RenormalizationScheme)
    (μ : ℝ) {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    (1 : Fin 2 → ℝ) ᵥ* simplePoleMixingMatrix P a S μ ε = 1 ↔
      (1 : Fin 2 → ℝ) ᵥ* P S μ = 0 := by
  simp [simplePoleMixingMatrix_def, vecMul_add, vecMul_smul, div_ne_zero ha hε]

section Tensor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A fixed-dimensional renormalization ansatz for the bare quark and gluon tensors `T`
with lower indices. It assumes separate scalar mixing matrices for the trace and traceless
sectors. The scheme `S`, scale `μ` and regulator `ε` parameterize the coefficients, while
the metric projections use `D = Fintype.card n`. -/
def renormalizedTensorParts (g : Matrix n n ℝ)
    (Ztrace Ztraceless : RenormalizationScheme → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (S : RenormalizationScheme) (μ ε : ℝ) (T : Fin 2 → Matrix n n ℝ) :
    Fin 2 → Matrix n n ℝ :=
  mixParts (Ztrace S μ ε) (fun b => tracePart g (T b)) +
    mixParts (Ztraceless S μ ε) (fun b => tracelessPart g (T b))

variable (g : Matrix n n ℝ)
  (Ztrace Ztraceless : RenormalizationScheme → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
  (S : RenormalizationScheme) (μ ε : ℝ) (T : Fin 2 → Matrix n n ℝ)

/-- The tensor pair is formed from the trace-sector and traceless-sector combinations. -/
lemma renormalizedTensorParts_apply (a : Fin 2) :
    renormalizedTensorParts g Ztrace Ztraceless S μ ε T a =
      mixParts (Ztrace S μ ε) (fun b => tracePart g (T b)) a +
        mixParts (Ztraceless S μ ε) (fun b => tracelessPart g (T b)) a := (rfl)

/-- A common matrix for both sectors acts on the full tensors. -/
@[simp]
theorem renormalizedTensorParts_same (a : Fin 2) :
    renormalizedTensorParts g Ztrace Ztrace S μ ε T a = mixParts (Ztrace S μ ε) T a := by
  rw [renormalizedTensorParts_apply]
  simp only [mixParts_apply, add_add_add_comm, ← smul_add, tracePart_add_tracelessPart_apply]

/-- The trace projection of the ansatz recovers its trace-sector combination. -/
@[simp]
theorem tracePart_renormalizedTensorParts (a : Fin 2) :
    tracePart g (renormalizedTensorParts g Ztrace Ztraceless S μ ε T a) =
      mixParts (Ztrace S μ ε) (fun b => tracePart g (T b)) a := by
  rw [renormalizedTensorParts_apply, map_add, map_mixParts, map_mixParts]
  simp [mixParts_apply]

/-- The traceless projection of the ansatz recovers its traceless-sector combination. -/
@[simp]
theorem tracelessPart_renormalizedTensorParts (a : Fin 2) :
    tracelessPart g (renormalizedTensorParts g Ztrace Ztraceless S μ ε T a) =
      mixParts (Ztraceless S μ ε) (fun b => tracelessPart g (T b)) a := by
  rw [renormalizedTensorParts_apply, map_add, map_mixParts, map_mixParts]
  simp [mixParts_apply]

/-- For separately normalized mixing matrices in the trace and traceless sectors,
the sum of the mixed quark and gluon tensors in the ansatz is the bare total. -/
theorem sum_renormalizedTensorParts_eq
    (htrace : (1 : Fin 2 → ℝ) ᵥ* Ztrace S μ ε = 1)
    (htraceless : (1 : Fin 2 → ℝ) ᵥ* Ztraceless S μ ε = 1) :
    renormalizedTensorParts g Ztrace Ztraceless S μ ε T 0 +
      renormalizedTensorParts g Ztrace Ztraceless S μ ε T 1 = T 0 + T 1 := by
  simp only [renormalizedTensorParts_apply]
  rw [add_add_add_comm, sum_mixParts_eq _ _ htrace, sum_mixParts_eq _ _ htraceless,
    add_add_add_comm, tracePart_add_tracelessPart_apply, tracePart_add_tracelessPart_apply]

/-- For the quark and gluon tensors constructed from the QCD fields, separately unit-normalized
trace and traceless mixing matrices give the same total as the original field expression. -/
theorem sum_renormalizedTensorParts_eq_total {m ι : Type*} [Fintype m] [Fintype ι]
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ)
    (F : ι → Matrix n n ℝ)
    (htrace : (1 : Fin 2 → ℝ) ᵥ* Ztrace S μ ε = 1)
    (htraceless : (1 : Fin 2 → ℝ) ᵥ* Ztraceless S μ ε = 1) :
    renormalizedTensorParts g Ztrace Ztraceless S μ ε ![quarkPart β γ ψ Dψ, gluonPart g F] 0 +
      renormalizedTensorParts g Ztrace Ztraceless S μ ε ![quarkPart β γ ψ Dψ, gluonPart g F] 1 =
        total g β γ ψ Dψ F := by
  rw [sum_renormalizedTensorParts_eq g Ztrace Ztraceless S μ ε _ htrace htraceless, total_def]
  simp

end Tensor

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
