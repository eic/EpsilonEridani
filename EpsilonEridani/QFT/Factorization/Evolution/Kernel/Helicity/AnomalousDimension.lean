/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.Helicity.Basic

/-!
# The leading-order helicity anomalous dimensions and the polarised singlet matrix

The Mellin moments `Δγ_ab(N) = M[ΔP_ab](N)` of the leading-order helicity splitting kernels of
`EpsilonEridani.QFT.Factorization.Evolution.Kernel.Helicity.Basic` are rational functions of `N`
and the first harmonic sum. With `S₁` continued to complex argument as `S₁(s) = ψ(s + 1) + γ`
(`EpsilonEridani.complexHarmonic`), the closed forms

* `Δγ_qq(N) = γ_qq(N) = C_F [3/2 - 2 S₁(N) + 1/(N (N+1))]`,
* `Δγ_gq(N) = C_F (N + 2) / (N (N+1))`,
* `Δγ_qg(N) = T_F (N - 1) / (N (N+1))` per flavour,
* `Δγ_gg(N) = 2 C_A [-S₁(N) + 2/(N (N+1))] + (11/6) C_A - (2/3) n_f T_F`

are meromorphic functions on the whole complex `N`-plane, normalised to `α_s / (2π)` as the
kernels are. The quark-to-quark entry is the unpolarised `gammaQQ`, since `ΔP_qq = P_qq`.

The polarised singlet anomalous-dimension matrix acts on the pair `(ΔΣ, Δg)` of the quark helicity
singlet `ΔΣ = ∑ᵢ (Δq_i + Δqbar_i)` and the gluon helicity, with the row index the daughter and the
column index the parent:

  `Δγ^S(N) = !![Δγ_qq(N), 2 n_f Δγ_qg(N); Δγ_gq(N), Δγ_gg(N)]`,

the matrix `Species.singletGluonMatrix` of the four entries at the real flavour number `n_f`, as
the unpolarised `gammaS` is.

Two features distinguish it from the unpolarised matrix. None of the helicity regular parts is
singular at `z = 0`, so the entries have no pole at `N = 1`: all four are analytic there, while
`γ_gq` and `γ_gg` have simple poles. And at `N = 1` the quark row vanishes,

  `Δγ^S(1) = !![0, 0; (3/2) C_F, β₀ / 2]`,

so `(1, 0)` is a left null vector of `Δγ^S(1)`: at leading order the first moment of the quark
helicity singlet `ΔΣ` is not fed by any channel, while the gluon helicity is fed by `ΔΣ` and grows
with the rate `β₀ / 2` of the coupling's own running.

At the supersymmetric point `C_F = C_A = 2 n_f T_F` the two columns of `Δγ^S(N)` have the same sum,
at every complex `N`, as the corresponding kernel relation of `Helicity.Basic` says on the real
half-line. So `(1, 1)` is a left eigenvector of `Δγ^S(N)` there.

## Main definitions

* `deltaGammaGQ`, `deltaGammaQG`, `deltaGammaGG`: the helicity anomalous dimensions as functions
  of complex `N`, with `deltaGammaQG` per flavour as `deltaPqg` is.
* `deltaGammaQGSinglet`: the singlet-normalised `2 n_f Δγ_qg`, the quark-from-gluon entry of
  `Δγ^S`.
* `deltaGammaS`: the polarised singlet anomalous-dimension matrix in the basis `(ΔΣ, Δg)`.

## Main statements

* `deltaGammaGQ_ofReal_eq_moment`, `deltaGammaQG_ofReal_eq_moment`,
  `deltaGammaQGSinglet_ofReal_eq_moment`: the continuations agree with the kernel moments on the
  real half-line `N > 0`, and `deltaGammaGG_natCast_eq_moment` at the natural indices `N ≥ 1`.
* `deltaGammaGQ_one`, `deltaGammaQG_one`, `deltaGammaQGSinglet_one`, `deltaGammaGG_one`: the first
  moments `(3/2) C_F`, `0`, `0` and `β₀ / 2`.
* `meromorphic_deltaGammaGQ`, `meromorphic_deltaGammaQG`, `meromorphic_deltaGammaQGSinglet`,
  `meromorphic_deltaGammaGG`: meromorphy on `ℂ`.
* `analyticAt_deltaGammaGQ`, `analyticAt_deltaGammaQG`, `analyticAt_deltaGammaQGSinglet`,
  `analyticAt_deltaGammaGG`: the regions of analyticity, all containing `N = 1`
  (`analyticAt_deltaGammaGQ_one`, …, `analyticAt_deltaGammaGG_one`).
* `deltaGammaS_zero_zero`, `deltaGammaS_zero_one`, `deltaGammaS_one_zero`, `deltaGammaS_one_one`:
  the entries of `Δγ^S(N)`, and `trace_deltaGammaS`, `det_deltaGammaS` its trace and determinant.
* `deltaGammaS_natCast_eq_moment`: `Δγ^S(N)` is the matrix of the kernel moments at natural
  `N ≥ 1`.
* `singletGluon_flavorBlindMatrix_mulVec_eq_deltaGammaS_mulVec`: when `n_f` is the number of quark
  flavours, `Δγ^S` is the matrix by which the flavour-blind matrix of the four helicity anomalous
  dimensions acts on `(ΔΣ, Δg)`.
* `deltaGammaS_one`: the explicit matrix `Δγ^S(1)`, and
  `single_one_vecMul_deltaGammaS_one_eq_zero`: its quark row vanishes.
* `gammaQQ_add_deltaGammaGQ_eq_deltaGammaQGSinglet_add_deltaGammaGG_of_isSupersymmetric`: the
  supersymmetric relation at complex `N`, and `one_vecMul_deltaGammaS_of_isSupersymmetric`: its
  matrix form, `(1, 1)` is a left eigenvector of `Δγ^S(N)`.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* M. Glück, E. Reya, M. Stratmann and W. Vogelsang, *Next-to-leading order radiative parton model
  analysis of polarized deep inelastic lepton-nucleon scattering*, Phys. Rev. D 53 (1996) 4775,
  arXiv:hep-ph/9508347, Appendix, for the moments in this normalisation.
* Yu. L. Dokshitzer, *Calculation of the structure functions for deep inelastic scattering and
  e⁺e⁻ annihilation by perturbation theory in quantum chromodynamics*, Sov. Phys. JETP 46 (1977)
  641, for the supersymmetric relation of the unpolarised
  kernels, of which the relation here is the helicity counterpart.
* I. Antoniadis and E. G. Floratos, *On the evolution equations of supersymmetric QCD*, Nucl.
  Phys. B 191 (1981) 217, for the supersymmetric point.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Complex Matrix QCD

variable (c : ColorFactors)

/-! ### The helicity anomalous dimensions -/

/-- The leading-order helicity gluon-in-quark anomalous dimension
`Δγ_gq(N) = C_F (N + 2) / (N (N + 1))`. -/
noncomputable def deltaGammaGQ (N : ℂ) : ℂ :=
  c.cF * (N + 2) / (N * (N + 1))

/-- The leading-order helicity quark-in-gluon anomalous dimension per flavour,
`Δγ_qg(N) = T_F (N - 1) / (N (N + 1))`. The singlet-normalised entry of `deltaGammaS` is `2 n_f`
times this. -/
noncomputable def deltaGammaQG (N : ℂ) : ℂ :=
  c.tF * (N - 1) / (N * (N + 1))

/-- The leading-order helicity gluon-to-gluon anomalous dimension
`Δγ_gg(N) = 2 C_A [-S₁(N) + 2/(N (N + 1))] + (11/6) C_A - (2/3) n_f T_F`, continued to complex `N`
through `complexHarmonic`. -/
noncomputable def deltaGammaGG (N : ℂ) : ℂ :=
  2 * c.cA * (-complexHarmonic N + 2 / (N * (N + 1))) + 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF

/-- The singlet-normalised leading-order helicity quark-in-gluon anomalous dimension
`2 n_f Δγ_qg(N)`, the quark-from-gluon entry of `deltaGammaS`, as `deltaPqgSinglet` is of the
kernels. -/
noncomputable def deltaGammaQGSinglet (N : ℂ) : ℂ :=
  2 * c.nF * deltaGammaQG c N

theorem deltaGammaGQ_apply (N : ℂ) : deltaGammaGQ c N = c.cF * (N + 2) / (N * (N + 1)) :=
  (rfl)

theorem deltaGammaQG_apply (N : ℂ) : deltaGammaQG c N = c.tF * (N - 1) / (N * (N + 1)) :=
  (rfl)

theorem deltaGammaGG_apply (N : ℂ) :
    deltaGammaGG c N =
      2 * c.cA * (-complexHarmonic N + 2 / (N * (N + 1))) + 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF :=
  (rfl)

theorem deltaGammaQGSinglet_apply (N : ℂ) : deltaGammaQGSinglet c N = 2 * c.nF * deltaGammaQG c N :=
  (rfl)

/-! ### Agreement with the kernel moments -/

/-- `Δγ_gq` continues the moments of `ΔP_gq` from the real half-line `N > 0`. -/
theorem deltaGammaGQ_ofReal_eq_moment {N : ℝ} (hN : 0 < N) :
    deltaGammaGQ c N = (deltaPgq c).moment N := by
  rw [moment_deltaPgq c hN, deltaGammaGQ_apply]
  push_cast
  ring

/-- `Δγ_qg` continues the moments of the per-flavour kernel `ΔP_qg` from the real half-line
`N > 0`. -/
theorem deltaGammaQG_ofReal_eq_moment {N : ℝ} (hN : 0 < N) :
    deltaGammaQG c N = (deltaPqg c).moment N := by
  rw [moment_deltaPqg c hN, deltaGammaQG_apply]
  push_cast
  ring

/-- The singlet-normalised `2 n_f Δγ_qg` continues the moments of `deltaPqgSinglet` from the real
half-line `N > 0`. -/
theorem deltaGammaQGSinglet_ofReal_eq_moment {N : ℝ} (hN : 0 < N) :
    deltaGammaQGSinglet c N = (deltaPqgSinglet c).moment N := by
  rw [deltaGammaQGSinglet_apply, deltaGammaQG_ofReal_eq_moment c hN, deltaPqgSinglet_def,
    KernelForm.moment_smul]
  push_cast
  ring

/-- `Δγ_gg` continues the moments of `ΔP_gg` from the natural indices `N ≥ 1`. -/
theorem deltaGammaGG_natCast_eq_moment {n : ℕ} (hn : n ≠ 0) :
    deltaGammaGG c n = (deltaPgg c).moment n := by
  rw [moment_deltaPgg c hn, deltaGammaGG_apply, complexHarmonic_natCast]
  push_cast
  ring

/-! ### First moments -/

/-- The first moment of the helicity gluon-in-quark anomalous dimension,
`Δγ_gq(1) = (3/2) C_F`. -/
@[simp]
theorem deltaGammaGQ_one : deltaGammaGQ c 1 = 3 / 2 * c.cF := by
  rw [deltaGammaGQ_apply]
  ring

/-- The first moment of the per-flavour helicity quark-in-gluon anomalous dimension vanishes,
`Δγ_qg(1) = 0`. -/
@[simp]
theorem deltaGammaQG_one : deltaGammaQG c 1 = 0 := by
  simp [deltaGammaQG_apply]

/-- The first moment of the singlet helicity quark-in-gluon anomalous dimension vanishes,
`2 n_f Δγ_qg(1) = 0`. -/
@[simp]
theorem deltaGammaQGSinglet_one : deltaGammaQGSinglet c 1 = 0 := by
  rw [deltaGammaQGSinglet_apply, deltaGammaQG_one, mul_zero]

/-- The first moment of the helicity gluon-to-gluon anomalous dimension is half the one-loop
beta-function coefficient, `Δγ_gg(1) = β₀ / 2`. -/
@[simp]
theorem deltaGammaGG_one : deltaGammaGG c 1 = beta0 c / 2 := by
  rw [deltaGammaGG_apply, complexHarmonic_one, beta0]
  push_cast
  ring

/-! ### Meromorphy and the regions of analyticity -/

/-- `Δγ_gq` is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_deltaGammaGQ : Meromorphic (deltaGammaGQ c) := by
  unfold deltaGammaGQ
  fun_prop

/-- `Δγ_qg` is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_deltaGammaQG : Meromorphic (deltaGammaQG c) := by
  unfold deltaGammaQG
  fun_prop

/-- `2 n_f Δγ_qg` is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_deltaGammaQGSinglet : Meromorphic (deltaGammaQGSinglet c) := by
  have h := meromorphic_deltaGammaQG c
  unfold deltaGammaQGSinglet
  fun_prop

/-- `Δγ_gg` is meromorphic on the whole complex plane. -/
@[fun_prop]
theorem meromorphic_deltaGammaGG : Meromorphic (deltaGammaGG c) := by
  have h := meromorphic_complexHarmonic
  unfold deltaGammaGG
  fun_prop

/-- `Δγ_gq` is analytic away from `N = 0, -1`; unlike `γ_gq` it has no pole at `N = 1`. -/
@[fun_prop]
theorem analyticAt_deltaGammaGQ {N : ℂ} (h0 : N ≠ 0) (h1 : N ≠ -1) :
    AnalyticAt ℂ (deltaGammaGQ c) N := by
  replace h1 : N + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  have hd : N * (N + 1) ≠ 0 := mul_ne_zero h0 h1
  unfold deltaGammaGQ
  fun_prop (disch := assumption)

/-- `Δγ_qg` is analytic away from `N = 0, -1`. -/
@[fun_prop]
theorem analyticAt_deltaGammaQG {N : ℂ} (h0 : N ≠ 0) (h1 : N ≠ -1) :
    AnalyticAt ℂ (deltaGammaQG c) N := by
  replace h1 : N + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  have hd : N * (N + 1) ≠ 0 := mul_ne_zero h0 h1
  unfold deltaGammaQG
  fun_prop (disch := assumption)

/-- `2 n_f Δγ_qg` is analytic away from `N = 0, -1`. -/
@[fun_prop]
theorem analyticAt_deltaGammaQGSinglet {N : ℂ} (h0 : N ≠ 0) (h1 : N ≠ -1) :
    AnalyticAt ℂ (deltaGammaQGSinglet c) N := by
  have h := analyticAt_deltaGammaQG c h0 h1
  unfold deltaGammaQGSinglet
  fun_prop

/-- `Δγ_gg` is analytic away from the non-positive integers; unlike `γ_gg` it has no pole at
`N = 1`. -/
@[fun_prop]
theorem analyticAt_deltaGammaGG {N : ℂ} (hN : ∀ m : ℕ, N ≠ -m) :
    AnalyticAt ℂ (deltaGammaGG c) N := by
  have h0 : N ≠ 0 := by simpa using hN 0
  have h1 : N + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hN 1
  have hd : N * (N + 1) ≠ 0 := mul_ne_zero h0 h1
  unfold deltaGammaGG
  fun_prop (disch := assumption)

/-- `Δγ_gq` is analytic at `N = 1`, where `γ_gq` has a simple pole. -/
@[fun_prop]
theorem analyticAt_deltaGammaGQ_one : AnalyticAt ℂ (deltaGammaGQ c) 1 :=
  analyticAt_deltaGammaGQ c one_ne_zero (by norm_num)

/-- `Δγ_qg` is analytic at `N = 1`. -/
@[fun_prop]
theorem analyticAt_deltaGammaQG_one : AnalyticAt ℂ (deltaGammaQG c) 1 :=
  analyticAt_deltaGammaQG c one_ne_zero (by norm_num)

/-- `2 n_f Δγ_qg`, the quark-from-gluon entry of `Δγ^S`, is analytic at `N = 1`. -/
@[fun_prop]
theorem analyticAt_deltaGammaQGSinglet_one : AnalyticAt ℂ (deltaGammaQGSinglet c) 1 :=
  analyticAt_deltaGammaQGSinglet c one_ne_zero (by norm_num)

/-- `Δγ_gg` is analytic at `N = 1`, where `γ_gg` has a simple pole. -/
@[fun_prop]
theorem analyticAt_deltaGammaGG_one : AnalyticAt ℂ (deltaGammaGG c) 1 :=
  analyticAt_deltaGammaGG c fun m h => Nat.cast_add_one_ne_zero (R := ℂ) m (by linear_combination h)

/-! ### The polarised singlet matrix -/

/-- The leading-order polarised singlet anomalous-dimension matrix in the basis `(ΔΣ, Δg)` of the
quark helicity singlet and the gluon helicity, with the row index the daughter and the column
index the parent: `Δγ^S(N) = !![γ_qq(N), 2 n_f Δγ_qg(N); Δγ_gq(N), Δγ_gg(N)]`, the matrix
`Species.singletGluonMatrix` of the four helicity anomalous dimensions at the real flavour number
`n_f`. The quark-to-quark entry is `γ_qq`, since `ΔP_qq = P_qq`. -/
noncomputable def deltaGammaS (N : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Particles.Parton.Species.singletGluonMatrix (gammaQQ c N) (deltaGammaQG c N) (deltaGammaGQ c N)
    (deltaGammaGG c N) c.nF

theorem deltaGammaS_apply (N : ℂ) :
    deltaGammaS c N = Particles.Parton.Species.singletGluonMatrix (gammaQQ c N)
      (deltaGammaQG c N) (deltaGammaGQ c N) (deltaGammaGG c N) c.nF :=
  (rfl)

/-- The quark-from-quark entry of `Δγ^S(N)` is `γ_qq(N)`. -/
@[simp]
theorem deltaGammaS_zero_zero (N : ℂ) : deltaGammaS c N 0 0 = gammaQQ c N := by
  rw [deltaGammaS_apply, Particles.Parton.Species.singletGluonMatrix_zero_zero]

/-- The quark-from-gluon entry of `Δγ^S(N)` is the singlet-normalised `2 n_f Δγ_qg(N)`. -/
@[simp]
theorem deltaGammaS_zero_one (N : ℂ) : deltaGammaS c N 0 1 = deltaGammaQGSinglet c N := by
  rw [deltaGammaS_apply, Particles.Parton.Species.singletGluonMatrix_zero_one,
    deltaGammaQGSinglet_apply]

/-- The gluon-from-quark entry of `Δγ^S(N)` is `Δγ_gq(N)`. -/
@[simp]
theorem deltaGammaS_one_zero (N : ℂ) : deltaGammaS c N 1 0 = deltaGammaGQ c N := by
  rw [deltaGammaS_apply, Particles.Parton.Species.singletGluonMatrix_one_zero]

/-- The gluon-from-gluon entry of `Δγ^S(N)` is `Δγ_gg(N)`. -/
@[simp]
theorem deltaGammaS_one_one (N : ℂ) : deltaGammaS c N 1 1 = deltaGammaGG c N := by
  rw [deltaGammaS_apply, Particles.Parton.Species.singletGluonMatrix_one_one]

/-- The trace of `Δγ^S(N)` is `γ_qq(N) + Δγ_gg(N)`. -/
@[simp]
theorem trace_deltaGammaS (N : ℂ) : (deltaGammaS c N).trace = gammaQQ c N + deltaGammaGG c N := by
  simp [trace_fin_two]

/-- The determinant of `Δγ^S(N)` is `γ_qq(N) Δγ_gg(N) - 2 n_f Δγ_qg(N) Δγ_gq(N)`. -/
@[simp]
theorem det_deltaGammaS (N : ℂ) :
    (deltaGammaS c N).det =
      gammaQQ c N * deltaGammaGG c N - deltaGammaQGSinglet c N * deltaGammaGQ c N := by
  simp [det_fin_two]

open Particles.Parton.Species in
/-- When `n_f` is the number of quark flavours, `Δγ^S(N)` is the matrix by which the flavour-blind
matrix of the four helicity anomalous dimensions acts on the pair `(ΔΣ, Δg)`. -/
theorem singletGluon_flavorBlindMatrix_mulVec_eq_deltaGammaS_mulVec {Flavor : Type}
    [Fintype Flavor] [DecidableEq Flavor] (h : (Fintype.card Flavor : ℂ) = c.nF) (N : ℂ)
    (v : Particles.Parton.Species Flavor → ℂ) :
    singletGluon
        (flavorBlindMatrix (gammaQQ c N) (deltaGammaQG c N) (deltaGammaGQ c N) (deltaGammaGG c N) *ᵥ
          v) =
      deltaGammaS c N *ᵥ singletGluon v := by
  rw [singletGluon_flavorBlindMatrix_mulVec, h, deltaGammaS_apply]

/-- At natural `N ≥ 1`, where the moment of `ΔP_gg` is known in closed form in the harmonic numbers
(`moment_deltaPgg`), `Δγ^S(N)` is the matrix of the moments of the four kernels, with
`ΔP_qq = P_qq` and the singlet-normalised `2 n_f ΔP_qg` in the quark-from-gluon entry. -/
theorem deltaGammaS_natCast_eq_moment {n : ℕ} (hn : n ≠ 0) :
    deltaGammaS c n =
      (!![(pqq c).moment n, (deltaPqgSinglet c).moment n;
        (deltaPgq c).moment n, (deltaPgg c).moment n]).map ((↑) : ℝ → ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hqg : deltaGammaQGSinglet c n = (deltaPqgSinglet c).moment n := by
    simpa only [ofReal_natCast] using deltaGammaQGSinglet_ofReal_eq_moment c hn0
  have hgq : deltaGammaGQ c n = (deltaPgq c).moment n := by
    simpa only [ofReal_natCast] using deltaGammaGQ_ofReal_eq_moment c hn0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaQQ_natCast_eq_moment c hn, hqg, hgq, deltaGammaGG_natCast_eq_moment c hn]

/-- The polarised singlet matrix at the first moment,
`Δγ^S(1) = !![0, 0; (3/2) C_F, β₀ / 2]`. -/
theorem deltaGammaS_one :
    deltaGammaS c 1 = !![0, 0; 3 / 2 * (c.cF : ℂ), beta0 c / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The quark row of `Δγ^S(1)` vanishes**: `(1, 0)` is a left null vector of the polarised
singlet matrix at the first moment, so at leading order no channel feeds the first moment of the
quark helicity singlet `ΔΣ`. -/
theorem single_one_vecMul_deltaGammaS_one_eq_zero : Pi.single 0 1 ᵥ* deltaGammaS c 1 = 0 := by
  rw [single_one_vecMul]
  ext j
  fin_cases j <;> simp

/-! ### The supersymmetric relation -/

variable {c}

/-- **The supersymmetric relation of the helicity anomalous dimensions.** At the supersymmetric
point `C_F = C_A = 2 n_f T_F`, the two columns of the polarised singlet matrix have the same sum,
`γ_qq(N) + Δγ_gq(N) = 2 n_f Δγ_qg(N) + Δγ_gg(N)`, at every complex `N`. -/
theorem gammaQQ_add_deltaGammaGQ_eq_deltaGammaQGSinglet_add_deltaGammaGG_of_isSupersymmetric
    (hc : c.IsSupersymmetric) (N : ℂ) :
    gammaQQ c N + deltaGammaGQ c N = deltaGammaQGSinglet c N + deltaGammaGG c N := by
  have hF : (c.cF : ℂ) = c.cA := by exact_mod_cast hc.cF_eq_cA
  have hT : 2 * (c.nF : ℂ) * c.tF = c.cA := by exact_mod_cast hc.two_mul_nF_mul_tF_eq_cA
  rw [gammaQQ_apply, deltaGammaGQ_apply, deltaGammaQGSinglet_apply, deltaGammaQG_apply,
    deltaGammaGG_apply, hF]
  linear_combination (1 / 3 - (N - 1) / (N * (N + 1))) * hT

/-- **The supersymmetric relation of the helicity anomalous dimensions in matrix form.** At the
supersymmetric point `C_F = C_A = 2 n_f T_F`, `(1, 1)` is a left eigenvector of `Δγ^S(N)`, with
eigenvalue the common column sum `γ_qq(N) + Δγ_gq(N)`, at every complex `N`. This is the hypothesis
of `IsMomentSolution.hasDerivAt_dotProduct_of_vecMul_eq_smul` for the combination `ΔΣ + Δg`, which
therefore evolves alone. -/
theorem one_vecMul_deltaGammaS_of_isSupersymmetric (hc : c.IsSupersymmetric) (N : ℂ) :
    1 ᵥ* deltaGammaS c N = (gammaQQ c N + deltaGammaGQ c N) • 1 := by
  rw [deltaGammaS_apply]
  apply Particles.Parton.Species.one_vecMul_singletGluonMatrix_eq_smul_one
  rw [← deltaGammaQGSinglet_apply]
  exact gammaQQ_add_deltaGammaGQ_eq_deltaGammaQGSinglet_add_deltaGammaGG_of_isSupersymmetric hc N

end Evolution
end Factorization
end QFT
end EpsilonEridani
