/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.RingTheory.Idempotents
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import EpsilonEridani.Mathematics.Data.Matrix.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import EpsilonEridani.Mathematics.RingTheory.Idempotents

/-!
# The singlet solution of leading-order DGLAP evolution in moment space

In moment space the leading-order evolution of the quark singlet `Σ` and the gluon `g` is the
two-component linear system `∂_τ (Σ, g) = γ^S(N) (Σ, g)`, with the singlet anomalous-dimension
matrix `γ^S(N)` of `Kernel.AnomalousDimension` and `τ` the integrated coupling
`∫ α_s / (2π)` of `MomentSpace.momentEvolution`. Its solution is the matrix exponential
`exp (τ γ^S(N))`, which this file computes in closed form.

The eigenvalues of `γ^S(N)` are the roots of its characteristic polynomial,

  `γ_±(N) = (tr γ^S(N) ± √(disc γ^S(N))) / 2`,
  `disc γ^S(N) = (γ_qq(N) - γ_gg(N))² + 4 · 2 n_f γ_qg(N) · γ_gq(N)`,

with the principal branch of the complex square root (`gammaPlus`, `gammaMinus`). Away from the
zero set of the discriminant they are distinct, the spectral projectors

  `P_± = (γ^S - γ_∓) / (γ_± - γ_∓)`

(`singletProjPlus`, `singletProjMinus`) are a complete pair of orthogonal idempotents with
`γ^S = γ_+ P_+ + γ_- P_-`, and

  `exp (τ γ^S(N)) = exp (τ γ_+(N)) P_+(N) + exp (τ γ_-(N)) P_-(N)`.

On the zero set of the discriminant the two eigenvalues coincide, `γ^S - γ_+` squares to zero,
and the exponential is that of a Jordan block, `exp (τ γ_+) (1 + τ (γ^S - γ_+))`. Neither case
needs a general theory of diagonalisation: the projectors are exhibited explicitly.

At the momentum index `N = 2` the left null vector `(1, 1)` of `γ^S(2)` (the momentum sum rule)
forces a vanishing eigenvalue: for `2 C_F + n_f T_F > 0`,
`γ_+(2) = 0` and `γ_-(2) = -(4/3) C_F - (2/3) n_f T_F < 0`. The `γ_-` mode therefore dies out
as `τ → ∞`, and every initial condition flows to `P_+(2)` applied to it: the total momentum
`Σ + g` is redistributed into the fixed partition with gluon fraction
`4 C_F / (4 C_F + 2 n_f T_F)` (`asymptoticGluonFraction`), the eigenvector of `γ^S(2)` with
eigenvalue zero.

## Main definitions

* `gammaPlus`, `gammaMinus`: the eigenvalues `γ_±(N)` of `γ^S(N)`.
* `singletProjPlus`, `singletProjMinus`: the spectral projectors `P_±(N)`.
* `asymptoticGluonFraction`: the gluon momentum fraction `4 C_F / (4 C_F + 2 n_f T_F)`.

## Main statements

* `charpoly_gammaS`: the characteristic polynomial of `γ^S(N)` is `(X - γ_+) (X - γ_-)`.
* `gammaPlus_eq_gammaMinus_iff`: the eigenvalues coincide exactly on the zero set of
  `disc γ^S(N)`, computed in `discr_gammaS` from `trace_gammaS` and `det_gammaS` of
  `Kernel.AnomalousDimension`.
* `completeOrthogonalIdempotents_singletProj` (with its components
  `isIdempotentElem_singletProjPlus`, `singletProjPlus_mul_singletProjMinus`,
  `singletProjPlus_add_singletProjMinus`, …), `gammaPlus_smul_add_gammaMinus_smul`,
  `gammaS_mul_singletProjPlus`, `gammaS_mul_singletProjMinus`: off that set, `P_±` are
  complementary orthogonal idempotents onto the two eigenspaces, and
  `γ^S = γ_+ P_+ + γ_- P_-`.
* `exp_smul_gammaS`: the spectral form of `exp (τ γ^S(N))` off the degenerate locus, and
  `momentEvolution_eq_of_gamma_eq_gammaS` for the evolution operator of a moment-space system
  with singlet anomalous dimension `γ^S`.
* `exp_smul_gammaS_of_discr_eq_zero`, `momentEvolution_eq_of_gamma_eq_gammaS_of_discr_eq_zero`:
  the Jordan form on the degenerate locus.
* `gammaPlus_two`, `gammaMinus_two`: `γ_+(2) = 0` and `γ_-(2) = -(4/3) C_F - (2/3) n_f T_F`.
* `gammaS_two_mulVec_asymptoticGluonFraction_eq_zero`, `singletProjPlus_two_mulVec`: the
  asymptotic partition is the zero-eigenvector of `γ^S(2)`, and `P_+(2)` sends `(Σ, g)` to
  `(Σ + g)` times it.
* `tendsto_exp_smul_gammaS_two_mulVec`: as `τ → ∞` the evolved second moments tend to that
  partition of the conserved total momentum.

## References

* W. Furmanski and R. Petronzio, *Lepton-hadron processes beyond leading order in quantum
  chromodynamics*, Z. Phys. C 11 (1982) 293, for the moment-space singlet solution.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3, for the eigenvalues of the singlet matrix and the asymptotic momentum
  fractions.
* D. J. Gross and F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9 (1974)
  980, for the asymptotic gluon momentum fraction.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Complex Filter Matrix Polynomial Topology QCD

variable (c : ColorFactors)

/-! ### The discriminant of `γ^S` -/

/-- The discriminant of `γ^S(N)` is `(γ_qq(N) - γ_gg(N))² + 4 · 2 n_f γ_qg(N) · γ_gq(N)`. -/
theorem discr_gammaS (N : ℂ) :
    (gammaS c N).discr =
      (gammaQQ c N - gammaGG c N) ^ 2 + 4 * gammaQGSinglet c N * gammaGQ c N := by
  rw [discr_fin_two, trace_gammaS, det_gammaS]
  ring

/-! ### The eigenvalues -/

/-- The eigenvalue `γ_+(N) = (tr γ^S(N) + √(disc γ^S(N))) / 2` of the singlet matrix, with the
principal branch of the complex square root. -/
noncomputable def gammaPlus (N : ℂ) : ℂ :=
  ((gammaS c N).trace + (gammaS c N).discr ^ (2⁻¹ : ℂ)) / 2

/-- The eigenvalue `γ_-(N) = (tr γ^S(N) - √(disc γ^S(N))) / 2` of the singlet matrix, with the
principal branch of the complex square root. -/
noncomputable def gammaMinus (N : ℂ) : ℂ :=
  ((gammaS c N).trace - (gammaS c N).discr ^ (2⁻¹ : ℂ)) / 2

theorem gammaPlus_def (N : ℂ) :
    gammaPlus c N = ((gammaS c N).trace + (gammaS c N).discr ^ (2⁻¹ : ℂ)) / 2 :=
  (rfl)

theorem gammaMinus_def (N : ℂ) :
    gammaMinus c N = ((gammaS c N).trace - (gammaS c N).discr ^ (2⁻¹ : ℂ)) / 2 :=
  (rfl)

/-- The eigenvalues sum to the trace, `γ_+ + γ_- = γ_qq + γ_gg`. -/
theorem gammaPlus_add_gammaMinus (N : ℂ) :
    gammaPlus c N + gammaMinus c N = gammaQQ c N + gammaGG c N := by
  rw [gammaPlus_def, gammaMinus_def, ← trace_gammaS]
  ring

/-- The eigenvalues differ by the principal square root of the discriminant. -/
theorem gammaPlus_sub_gammaMinus (N : ℂ) :
    gammaPlus c N - gammaMinus c N = (gammaS c N).discr ^ (2⁻¹ : ℂ) := by
  rw [gammaPlus_def, gammaMinus_def]
  ring

/-- The square of the eigenvalue gap is the discriminant. -/
theorem sq_gammaPlus_sub_gammaMinus (N : ℂ) :
    (gammaPlus c N - gammaMinus c N) ^ 2 = (gammaS c N).discr := by
  rw [gammaPlus_sub_gammaMinus, cpow_ofNat_inv_pow]

/-- The eigenvalues multiply to the determinant, `γ_+ γ_- = det γ^S`. -/
theorem gammaPlus_mul_gammaMinus (N : ℂ) :
    gammaPlus c N * gammaMinus c N = (gammaS c N).det :=
  trace_add_div_two_mul_trace_sub_div_two (cpow_ofNat_inv_pow _ 2)

/-- **The degenerate locus.** The two eigenvalues of `γ^S(N)` coincide exactly where its
discriminant vanishes. -/
theorem gammaPlus_eq_gammaMinus_iff (N : ℂ) :
    gammaPlus c N = gammaMinus c N ↔ (gammaS c N).discr = 0 :=
  trace_add_div_two_eq_trace_sub_div_two_iff (cpow_ofNat_inv_pow _ 2)

/-- **The eigenvalues are the roots of the characteristic polynomial**:
`charpoly γ^S(N) = (X - γ_+(N)) (X - γ_-(N))`. -/
theorem charpoly_gammaS (N : ℂ) :
    (gammaS c N).charpoly = (X - C (gammaPlus c N)) * (X - C (gammaMinus c N)) :=
  charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr (cpow_ofNat_inv_pow _ 2)

/-- `γ^S(N)` is annihilated by `(X - γ_+(N)) (X - γ_-(N))`. -/
theorem gammaS_sub_mul_gammaS_sub_eq_zero (N : ℂ) :
    (gammaS c N - scalar (Fin 2) (gammaPlus c N)) * (gammaS c N - scalar (Fin 2) (gammaMinus c N)) =
      0 :=
  sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr (cpow_ofNat_inv_pow _ 2)

/-! ### The spectral projectors -/

/-- The spectral projector `P_+(N) = (γ^S(N) - γ_-(N)) / (γ_+(N) - γ_-(N))` onto the
`γ_+`-eigenspace of the singlet matrix. -/
noncomputable def singletProjPlus (N : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (gammaPlus c N - gammaMinus c N)⁻¹ • (gammaS c N - scalar (Fin 2) (gammaMinus c N))

/-- The spectral projector `P_-(N) = (γ^S(N) - γ_+(N)) / (γ_-(N) - γ_+(N))` onto the
`γ_-`-eigenspace of the singlet matrix. -/
noncomputable def singletProjMinus (N : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (gammaMinus c N - gammaPlus c N)⁻¹ • (gammaS c N - scalar (Fin 2) (gammaPlus c N))

theorem singletProjPlus_def (N : ℂ) :
    singletProjPlus c N =
      (gammaPlus c N - gammaMinus c N)⁻¹ • (gammaS c N - scalar (Fin 2) (gammaMinus c N)) :=
  (rfl)

theorem singletProjMinus_def (N : ℂ) :
    singletProjMinus c N =
      (gammaMinus c N - gammaPlus c N)⁻¹ • (gammaS c N - scalar (Fin 2) (gammaPlus c N)) :=
  (rfl)

/-- Off the degenerate locus, `P_+(N)` and `P_-(N)` are a complete pair of orthogonal
idempotents: `P_± P_± = P_±`, `P_+ P_- = P_- P_+ = 0` and `P_+ + P_- = 1`. -/
theorem completeOrthogonalIdempotents_singletProj {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    CompleteOrthogonalIdempotents ![singletProjPlus c N, singletProjMinus c N] := by
  have h' := gammaS_sub_mul_gammaS_sub_eq_zero c N
  rw [singletProjPlus_def, singletProjMinus_def]
  simp only [← algebraMap_self_eq_scalar] at h' ⊢
  exact CompleteOrthogonalIdempotents.of_sub_mul_sub_eq_zero
    (mt (gammaPlus_eq_gammaMinus_iff c N).1 h) h'

/-- Off the degenerate locus, `P_+(N)` is idempotent. -/
theorem isIdempotentElem_singletProjPlus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    IsIdempotentElem (singletProjPlus c N) :=
  (completeOrthogonalIdempotents_singletProj c h).idem 0

/-- Off the degenerate locus, `P_-(N)` is idempotent. -/
theorem isIdempotentElem_singletProjMinus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    IsIdempotentElem (singletProjMinus c N) :=
  (completeOrthogonalIdempotents_singletProj c h).idem 1

/-- Off the degenerate locus, `P_+(N) P_-(N) = 0`. -/
theorem singletProjPlus_mul_singletProjMinus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    singletProjPlus c N * singletProjMinus c N = 0 :=
  (CompleteOrthogonalIdempotents.pair_iff'ₛ.1 (completeOrthogonalIdempotents_singletProj c h)).1

/-- Off the degenerate locus, `P_-(N) P_+(N) = 0`. -/
theorem singletProjMinus_mul_singletProjPlus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    singletProjMinus c N * singletProjPlus c N = 0 :=
  (CompleteOrthogonalIdempotents.pair_iff'ₛ.1 (completeOrthogonalIdempotents_singletProj c h)).2.1

/-- Off the degenerate locus, `P_+(N) + P_-(N) = 1`. -/
theorem singletProjPlus_add_singletProjMinus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    singletProjPlus c N + singletProjMinus c N = 1 :=
  (CompleteOrthogonalIdempotents.pair_iff'ₛ.1 (completeOrthogonalIdempotents_singletProj c h)).2.2

/-- **The spectral decomposition of `γ^S`.** Off the degenerate locus,
`γ^S(N) = γ_+(N) P_+(N) + γ_-(N) P_-(N)`. -/
theorem gammaPlus_smul_add_gammaMinus_smul {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    gammaPlus c N • singletProjPlus c N + gammaMinus c N • singletProjMinus c N = gammaS c N := by
  rw [singletProjPlus_def, singletProjMinus_def]
  simp only [← algebraMap_self_eq_scalar]
  exact smul_add_smul_eq_self_of_ne (mt (gammaPlus_eq_gammaMinus_iff c N).1 h)

/-- `P_+(N)` projects onto the `γ_+`-eigenspace: off the degenerate locus,
`γ^S(N) P_+(N) = γ_+(N) P_+(N)`. -/
theorem gammaS_mul_singletProjPlus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    gammaS c N * singletProjPlus c N = gammaPlus c N • singletProjPlus c N := by
  conv_lhs => rw [← gammaPlus_smul_add_gammaMinus_smul c h]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, (isIdempotentElem_singletProjPlus c h).eq,
    singletProjMinus_mul_singletProjPlus c h, smul_zero, add_zero]

/-- `P_-(N)` projects onto the `γ_-`-eigenspace: off the degenerate locus,
`γ^S(N) P_-(N) = γ_-(N) P_-(N)`. -/
theorem gammaS_mul_singletProjMinus {N : ℂ} (h : (gammaS c N).discr ≠ 0) :
    gammaS c N * singletProjMinus c N = gammaMinus c N • singletProjMinus c N := by
  conv_lhs => rw [← gammaPlus_smul_add_gammaMinus_smul c h]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, (isIdempotentElem_singletProjMinus c h).eq,
    singletProjPlus_mul_singletProjMinus c h, smul_zero, zero_add]

/-! ### The exponential -/

/-- **The singlet solution in moment space.** Off the degenerate locus of `γ^S(N)`,
`exp (τ γ^S(N)) = exp (τ γ_+(N)) P_+(N) + exp (τ γ_-(N)) P_-(N)`. -/
theorem exp_smul_gammaS {N : ℂ} (h : (gammaS c N).discr ≠ 0) (τ : ℂ) :
    NormedSpace.exp (τ • gammaS c N) =
      Complex.exp (τ * gammaPlus c N) • singletProjPlus c N +
        Complex.exp (τ * gammaMinus c N) • singletProjMinus c N := by
  rw [Complex.exp_eq_exp_ℂ]
  exact exp_smul_eq_of_sub_mul_sub_eq_zero (mt (gammaPlus_eq_gammaMinus_iff c N).1 h)
    (gammaS_sub_mul_gammaS_sub_eq_zero c N) τ

/-- **The singlet solution on the degenerate locus.** Where the discriminant of `γ^S(N)`
vanishes, `γ_+(N) = γ_-(N)` and `exp (τ γ^S(N))` is the exponential of a Jordan block,
`exp (τ γ_+(N)) (1 + τ (γ^S(N) - γ_+(N)))`. -/
theorem exp_smul_gammaS_of_discr_eq_zero {N : ℂ} (h : (gammaS c N).discr = 0) (τ : ℂ) :
    NormedSpace.exp (τ • gammaS c N) =
      Complex.exp (τ * gammaPlus c N) •
        (1 + τ • (gammaS c N - scalar (Fin 2) (gammaPlus c N))) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact exp_smul_eq_of_sub_sq_eq_zero
    (sub_scalar_sq_eq_zero_of_sq_eq_discr_of_discr_eq_zero (cpow_ofNat_inv_pow _ 2) h) τ

/-- **The singlet evolution operator.** For a moment-space system whose anomalous-dimension
matrix at `N` is the singlet matrix `γ^S(N)`, off the degenerate locus the evolution operator from
`τ₀` to `τ` is `exp (T γ_+(N)) P_+(N) + exp (T γ_-(N)) P_-(N)`, with
`T = ∫_{τ₀}^{τ} α_s / (2π)` the integrated coupling. -/
theorem momentEvolution_eq_of_gamma_eq_gammaS {S : DglapMomentSystem (Fin 2)} {N : ℂ}
    (hS : S.gamma N = gammaS c N) (h : (gammaS c N).discr ≠ 0) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ =
      Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * gammaPlus c N) •
          singletProjPlus c N +
        Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * gammaMinus c N) •
          singletProjMinus c N := by
  rw [momentEvolution_def, hS, exp_smul_gammaS c h]

/-- **The singlet evolution operator on the degenerate locus.** For a moment-space system whose
anomalous-dimension matrix at `N` is the singlet matrix `γ^S(N)`, where the discriminant of
`γ^S(N)` vanishes the evolution operator from `τ₀` to `τ` is the exponential of a Jordan block,
`exp (T γ_+(N)) (1 + T (γ^S(N) - γ_+(N)))`, with `T = ∫_{τ₀}^{τ} α_s / (2π)` the integrated
coupling. -/
theorem momentEvolution_eq_of_gamma_eq_gammaS_of_discr_eq_zero {S : DglapMomentSystem (Fin 2)}
    {N : ℂ} (hS : S.gamma N = gammaS c N) (h : (gammaS c N).discr = 0) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ =
      Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * gammaPlus c N) •
        (1 + (integratedCouplingLogScale S.alphaSLogScale τ₀ τ : ℂ) •
          (gammaS c N - scalar (Fin 2) (gammaPlus c N))) := by
  rw [momentEvolution_def, hS, exp_smul_gammaS_of_discr_eq_zero c h]

/-! ### The momentum index `N = 2` -/

/-- For `2 C_F + n_f T_F > 0`, the eigenvalue gap `(4/3) C_F + (2/3) n_f T_F` at `N = 2` is
positive. -/
private theorem gap_two_pos (hc : 0 < 2 * c.cF + c.nF * c.tF) :
    0 < 4 / 3 * c.cF + 2 / 3 * c.nF * c.tF := by
  linarith

/-- For `2 C_F + n_f T_F ≠ 0`, the eigenvalue gap `(4/3) C_F + (2/3) n_f T_F` at `N = 2` is
non-zero in `ℂ`. -/
private theorem gap_two_ne_zero (hc : 2 * c.cF + c.nF * c.tF ≠ 0) :
    4 / 3 * (c.cF : ℂ) + 2 / 3 * c.nF * c.tF ≠ 0 := by
  have h : ((4 / 3 * c.cF + 2 / 3 * c.nF * c.tF : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 fun h0 => hc (by linarith)
  push_cast at h
  exact h

/-- For `2 C_F + n_f T_F ≠ 0`, the denominator `4 C_F + 2 n_f T_F` of the asymptotic gluon
fraction is non-zero in `ℂ`. -/
private theorem four_mul_cF_add_two_mul_nF_mul_tF_ne_zero (hc : 2 * c.cF + c.nF * c.tF ≠ 0) :
    4 * (c.cF : ℂ) + 2 * c.nF * c.tF ≠ 0 := fun h0 =>
  gap_two_ne_zero c hc (by linear_combination h0 / 3)

/-- The discriminant of `γ^S(2)` is the square of its trace `-(4/3) C_F - (2/3) n_f T_F`, since
the momentum sum rule makes `det γ^S(2) = 0`. -/
theorem discr_gammaS_two :
    (gammaS c 2).discr = (-(4 / 3) * (c.cF : ℂ) - 2 / 3 * c.nF * c.tF) ^ 2 := by
  rw [discr_fin_two, trace_fin_two, det_fin_two, gammaS_two]
  simp
  ring

/-- The trace of `γ^S(2)` is `-(4/3) C_F - (2/3) n_f T_F`. -/
private theorem trace_gammaS_two :
    (gammaS c 2).trace = -(4 / 3) * (c.cF : ℂ) - 2 / 3 * c.nF * c.tF := by
  rw [trace_fin_two, gammaS_two]
  simp
  ring

/-- For `2 C_F + n_f T_F > 0`, the principal square root of `disc γ^S(2)` is
`(4/3) C_F + (2/3) n_f T_F`. -/
private theorem cpow_two_inv_discr_gammaS_two (hc : 0 < 2 * c.cF + c.nF * c.tF) :
    (gammaS c 2).discr ^ (2⁻¹ : ℂ) = 4 / 3 * (c.cF : ℂ) + 2 / 3 * c.nF * c.tF := by
  have h : (gammaS c 2).discr = (((4 / 3 * c.cF + 2 / 3 * c.nF * c.tF : ℝ)) : ℂ) ^ 2 := by
    rw [discr_gammaS_two]
    push_cast
    ring
  rw [h, sq_cpow_two_inv (by rw [ofReal_re]; exact gap_two_pos c hc)]
  push_cast
  ring

/-- **The vanishing eigenvalue at `N = 2`.** For `2 C_F + n_f T_F > 0`, `γ_+(2) = 0`: the
eigenvalue carried by the momentum sum rule. -/
theorem gammaPlus_two (hc : 0 < 2 * c.cF + c.nF * c.tF) : gammaPlus c 2 = 0 := by
  rw [gammaPlus_def, trace_gammaS_two, cpow_two_inv_discr_gammaS_two c hc]
  ring

/-- **The decaying eigenvalue at `N = 2`.** For `2 C_F + n_f T_F > 0`,
`γ_-(2) = -(4/3) C_F - (2/3) n_f T_F`. -/
theorem gammaMinus_two (hc : 0 < 2 * c.cF + c.nF * c.tF) :
    gammaMinus c 2 = -(4 / 3) * c.cF - 2 / 3 * c.nF * c.tF := by
  rw [gammaMinus_def, trace_gammaS_two, cpow_two_inv_discr_gammaS_two c hc]
  ring

/-- For `2 C_F + n_f T_F > 0`, `γ^S(2)` is off the degenerate locus. -/
theorem discr_gammaS_two_ne_zero (hc : 0 < 2 * c.cF + c.nF * c.tF) : (gammaS c 2).discr ≠ 0 := by
  rw [discr_gammaS_two]
  exact pow_ne_zero 2 fun h0 => gap_two_ne_zero c hc.ne' (by linear_combination -h0)

/-- For `2 C_F + n_f T_F > 0`, the eigenvalue gap at `N = 2` is
`γ_+(2) - γ_-(2) = (4/3) C_F + (2/3) n_f T_F`. -/
private theorem gammaPlus_sub_gammaMinus_two (hc : 0 < 2 * c.cF + c.nF * c.tF) :
    gammaPlus c 2 - gammaMinus c 2 = 4 / 3 * c.cF + 2 / 3 * c.nF * c.tF := by
  rw [gammaPlus_two c hc, gammaMinus_two c hc]
  ring

/-! ### The asymptotic partition of momentum -/

/-- The asymptotic gluon momentum fraction `4 C_F / (4 C_F + 2 n_f T_F)`: the share of the
total momentum carried by gluons at asymptotically large scales. With `C_F = 4/3` and
`T_F = 1/2` it is `16 / (16 + 3 n_f)`. -/
noncomputable def asymptoticGluonFraction : ℝ :=
  4 * c.cF / (4 * c.cF + 2 * c.nF * c.tF)

theorem asymptoticGluonFraction_def :
    asymptoticGluonFraction c = 4 * c.cF / (4 * c.cF + 2 * c.nF * c.tF) :=
  (rfl)

/-- **The asymptotic partition is the zero mode of `γ^S(2)`.** The momentum partition
`(1 - f_g, f_g)` with the asymptotic gluon fraction `f_g` is an eigenvector of `γ^S(2)` with
eigenvalue zero. -/
theorem gammaS_two_mulVec_asymptoticGluonFraction_eq_zero (hc : 2 * c.cF + c.nF * c.tF ≠ 0) :
    gammaS c 2 *ᵥ ![1 - (asymptoticGluonFraction c : ℂ), asymptoticGluonFraction c] = 0 := by
  have h := four_mul_cF_add_two_mul_nF_mul_tF_ne_zero c hc
  rw [gammaS_two, asymptoticGluonFraction_def]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- **The projector onto the zero mode.** For `2 C_F + n_f T_F > 0`, `P_+(2)` sends the second
moments `(Σ, g)` to the total momentum `Σ + g` times the asymptotic partition `(1 - f_g, f_g)`. -/
theorem singletProjPlus_two_mulVec (hc : 0 < 2 * c.cF + c.nF * c.tF) (v : Fin 2 → ℂ) :
    singletProjPlus c 2 *ᵥ v =
      (v 0 + v 1) • ![1 - (asymptoticGluonFraction c : ℂ), asymptoticGluonFraction c] := by
  have hs := gap_two_ne_zero c hc.ne'
  have h := four_mul_cF_add_two_mul_nF_mul_tF_ne_zero c hc.ne'
  rw [singletProjPlus_def, gammaPlus_sub_gammaMinus_two c hc, gammaMinus_two c hc, gammaS_two,
    asymptoticGluonFraction_def]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply,
      scalar_apply, diagonal_apply_eq, diagonal_apply_ne, of_apply, cons_val_zero, cons_val_one,
      Pi.smul_apply, smul_eq_mul, ofReal_div, ofReal_mul, ofReal_add, ofReal_ofNat, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true] <;>
    field_simp <;> ring

/-- **The asymptotic partition of momentum.** For `2 C_F + n_f T_F > 0`, as the integrated
coupling `τ` grows the evolved second moments `exp (τ γ^S(2)) (Σ, g)` tend to the conserved total
momentum `Σ + g` distributed in the asymptotic partition `(1 - f_g, f_g)`. -/
theorem tendsto_exp_smul_gammaS_two_mulVec (hc : 0 < 2 * c.cF + c.nF * c.tF) (v : Fin 2 → ℂ) :
    Tendsto (fun τ : ℝ => NormedSpace.exp ((τ : ℂ) • gammaS c 2) *ᵥ v) atTop
      (𝓝 ((v 0 + v 1) • ![1 - (asymptoticGluonFraction c : ℂ), asymptoticGluonFraction c])) := by
  -- the `γ_-` mode decays, because `γ_-(2)` is real and negative
  have hlim : Tendsto (fun τ : ℝ => Complex.exp (τ * gammaMinus c 2)) atTop (𝓝 0) := by
    have hs := gap_two_pos c hc
    have he (τ : ℝ) : Complex.exp (τ * gammaMinus c 2) =
        (Real.exp (-((4 / 3 * c.cF + 2 / 3 * c.nF * c.tF) * τ)) : ℂ) := by
      rw [gammaMinus_two c hc, ofReal_exp]
      push_cast
      ring_nf
    simp_rw [he]
    rw [← ofReal_zero]
    exact (continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs))
  have hcont : Continuous fun z : ℂ => (singletProjPlus c 2 + z • singletProjMinus c 2) *ᵥ v := by
    fun_prop
  have heq (τ : ℝ) : NormedSpace.exp ((τ : ℂ) • gammaS c 2) *ᵥ v =
      (singletProjPlus c 2 + Complex.exp (τ * gammaMinus c 2) • singletProjMinus c 2) *ᵥ v := by
    rw [exp_smul_gammaS c (discr_gammaS_two_ne_zero c hc), gammaPlus_two c hc, mul_zero,
      Complex.exp_zero, one_smul]
  have hlim' := (hcont.tendsto 0).comp hlim
  simp only [Function.comp_def, zero_smul, add_zero] at hlim'
  simp_rw [heq, ← singletProjPlus_two_mulVec c hc v]
  exact hlim'

end Evolution
end Factorization
end QFT
end EpsilonEridani
