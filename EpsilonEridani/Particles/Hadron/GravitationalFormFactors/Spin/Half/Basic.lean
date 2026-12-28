/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Zero
public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell

/-!
# The gravitational form factors of a spin-half target

The matrix element of the part `a` (quark or gluon) of the symmetric energy-momentum tensor
between states of a spin-half target of mass `M` is written with four gravitational form factors,

  `⟨p', s'| T_a^{μν} |p, s⟩ = ū(p', s') [ A_a(Q²) γ^{(μ} P^{ν)}
                                         + B_a(Q²) P^{(μ} i σ^{ν)α} Δ_α / (2M)
                                         + C_a(Q²) (Δ^μ Δ^ν - g^{μν} Δ²) / M
                                         + Cbar_a(Q²) M g^{μν} ] u(p, s)`,

with `P = (p + p') / 2`, `Δ = p' - p`, `Δ² = t = -Q²`, and the symmetrisation
`a^{(μ} b^{ν)} = (a^μ b^ν + a^ν b^μ) / 2`.
This file states the decomposition, reduces it on the mass shell with the Gordon identity, and
shows that the on-shell matrix elements determine the form factors.

As in `EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Zero`, a rank-two tensor is
contracted with two Lorentz vectors, `X^{μν} v_μ w_ν`; so `γ^μ v_μ` is the slash `/v` and
`σ^{μν} v_μ w_ν` is `sigmaMatrix v w`. The Dirac spinors of the states are the solutions `ψ` of
`/p ψ = M ψ` and `ψ'` of `/p' ψ' = M ψ'`, and the matrix element is the Dirac bilinear `ψbar' Γ ψ`
(`diracBilinear ψ' Γ ψ`).

## One transition

* `SpinHalf.formFactorVertex K A B C Cbar v w` is the matrix in brackets at the elastic transition
  `K`, contracted with `v` and `w`. It is symmetric in `v` and `w`
  (`SpinHalf.formFactorVertex_comm`), real-bilinear in them (it is bundled as a bilinear map),
  and additive in the coefficients
  (`SpinHalf.add_formFactorVertex`, `SpinHalf.sub_formFactorVertex`): a sum over parts is the
  vertex with the summed coefficients (`SpinHalf.sum_formFactorVertex`). In the forward
  direction `Δ = 0` the `B` and `C` structures vanish
  (`SpinHalf.formFactorVertex_eq_of_Q2_eq_zero`).
* Between the mass-shell numerators `/p' + M` and `/p + M`, the Gordon identity
  (`diracMassShellNumerator_mul_I_smul_endEquivMatrix_sigmaMatrix_mul_diracMassShellNumerator`)
  removes the `σ` structure: the sandwiched vertex is the sandwich of `(A + B) γ^{(μ} P^{ν)}`
  plus that of the identity times `- B P^μ P^ν / M + C (Δ^μ Δ^ν - g^{μν} Δ²) / M + Cbar M g^{μν}`
  (`SpinHalf.formFactorSandwich_eq_gordon`, for the sandwiched vertex
  `SpinHalf.formFactorSandwich`, the case of `SpinHalf.vertexSandwich` for this vertex). Two
  vertices have the same sandwich exactly when their on-shell matrix elements agree
  (`SpinHalf.vertexSandwich_eq_iff_forall_diracBilinear_eq`).
* The sandwiched vertex is again a bilinear map, symmetric (`SpinHalf.formFactorSandwich_comm`)
  and additive in the coefficients (`SpinHalf.add_formFactorSandwich`,
  `SpinHalf.sub_formFactorSandwich`, `SpinHalf.formFactorSandwich_zero`) like the vertex.
* Contracted with `Δ` on the mass shell only the `Cbar` term survives, `M Cbar Δ^ν ψbar' ψ`
  (`SpinHalf.formFactorSandwich_apply_delta_left`,
  `SpinHalf.formFactorSandwich_apply_delta_right`, and between on-shell spinors
  `SpinHalf.diracBilinear_formFactorVertex_delta_left`), so off the forward direction the vertex
  is conserved exactly when `Cbar = 0`
  (`SpinHalf.formFactorSandwich_apply_delta_left_eq_zero_iff` and
  `SpinHalf.forall_diracBilinear_formFactorVertex_delta_left_eq_zero_iff`). In the forward
  direction the sandwiched vertex is `(A p^μ p^ν / M + Cbar M g^{μν})` times
  `(/p' + M)(/p + M)`, and between on-shell spinors the matrix element is that number times
  `ψbar' ψ` (`SpinHalf.formFactorSandwich_apply_of_p_eq_pPrime`,
  `SpinHalf.diracBilinear_formFactorVertex_of_p_eq_pPrime`), so for spinors normalised to
  `ψbar ψ = 2M` its matrix element is `2 A p^μ p^ν + 2 M² Cbar g^{μν}`.
* Uniqueness: the on-shell matrix elements of the vertex determine `A` and `Cbar` at every
  transition and, off the forward direction, `B` and `C`
  (`SpinHalf.forall_diracBilinear_formFactorVertex_eq_iff`). The four structures are therefore
  linearly independent on the mass shell when `Q² ≠ 0`
  (`SpinHalf.forall_formFactorSandwich_eq_zero_iff`);
  `SpinHalf.forall_formFactorSandwich_eq_zero_iff_of_spectator` is the same statement with an
  explicit spectator `e`, a non-null vector orthogonal to `P` and `Δ`, supplied. The trace of the
  sandwiched vertex is a spin-zero decomposition `SpinZero.formFactorTensor`
  (`SpinHalf.trace_formFactorSandwich`), whose coefficients the spin-zero uniqueness
  theorem reads off. The trace against `/e` of the vertex evaluated on `(P, e)` is
  `(A + B) P² t e²` (`SpinHalf.trace_slash_mul_formFactorSandwich_of_spectator`), so it fixes
  `A + B` only when `Q² ≠ 0`.

## The form factors as functions of `Q²`

* `SpinHalf.FormFactors ι` records `gffA`, `gffB`, `gffC`, `gffCbar`, each a function of a part
  label `a : ι` and of `Q² ≥ 0`, together with the derived combinations: the angular-momentum
  form factor `gffJ = (gffA + gffB) / 2`, the `D`-term function `dTermFF = 4 gffC` and the
  `D`-term `dTerm = dTermFF 0 = 4 gffC 0`.
* `SpinHalf.HasFormFactors Θ F` says that the target has spin one half, `T.twiceSpin = 1`, that
  the on-shell matrix elements `Θ a K v w ψ' ψ` of the part `a` at the elastic transition `K` are
  the Dirac bilinears of the decomposition with the values of `F` at `Q² = K.Q2`, and that `gffB`
  and `gffC` are continuous in `Q²`. The matrix elements of a set of parts then sum to the
  Dirac bilinear with the summed form factors (`SpinHalf.HasFormFactors.sum_eq`). The sum is
  conserved exactly when the non-conserved form factors cancel at every `Q² ≠ 0`
  (`SpinHalf.HasFormFactors.forall_sum_apply_delta_left_eq_zero_iff`), and it has the forward
  matrix element `(p^μ p^ν / M) ψbar' ψ` of the energy-momentum tensor (`2 p^μ p^ν` for spinors
  normalised to `ψbar ψ = 2M`) exactly when the momentum form factors sum to one at `Q² = 0` and
  the non-conserved ones to zero
  (`SpinHalf.HasFormFactors.forall_sum_apply_eq_of_p_eq_pPrime_iff`, and at one forward
  transition `SpinHalf.HasFormFactors.forall_sum_apply_eq_iff_of_p_eq_pPrime`). The
  decomposition and the continuity are hypotheses here. That covariance, parity, time reversal and
  hermiticity imply the decomposition, with coefficients that depend on the transition only through
  `Q²`, is `SpinHalf.exists_formFactors` in
  `EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Existence`.
* Uniqueness: `gffA` and `gffCbar` are determined at every `Q²`, `gffB` and `gffC` at every
  `Q² ≠ 0`, and by continuity everywhere (`SpinHalf.HasFormFactors.unique`). The values
  `gffB a 0` and `gffC a 0` — the part's anomalous gravitomagnetic moment and a quarter of its
  `D`-term (`dTerm a = 4 * gffC a 0`) — are seen by no forward matrix element, which is why
  `gffJ a 0` and `dTerm a` are not fixed by the forward matrix element alone.
* Scale and scheme: `FormFactors` and `HasFormFactors` carry no renormalization scale or scheme
  of their own. The form factors are those of the family `Θ` of matrix elements they are
  attached to, so when the parts are renormalized operators at a scale `μ` in a scheme, `F`,
  and with it `gffJ`, `dTermFF` and `dTerm` of each part, are at that same scale and scheme. A
  scale-dependent statement takes the scale and scheme as arguments of the family, in the form
  `HasFormFactors (Θ μ) (F μ)`; nothing here asserts that a part's form factors are
  scale-independent.

The spin-zero `gffC` of `SpinZero.FormFactors` multiplies `(Δ^μ Δ^ν - g^{μν} Δ²) / 2` instead of
`(Δ^μ Δ^ν - g^{μν} Δ²) / M`, so for the same `D`-term it is four times the spin-half `gffC`.

## References

* X. Ji, *Gauge-invariant decomposition of nucleon spin*, Phys. Rev. Lett. **78** (1997) 610
  (arXiv:hep-ph/9603249).
* M. V. Polyakov and P. Schweitzer, *Forces inside hadrons: pressure, surface tension, mechanical
  radius, and all that*, Int. J. Mod. Phys. A **33** (2018) 1830025 (arXiv:1805.06596), §2.
* C. Lorcé, H. Moutarde and A. P. Trawiński, *Revisiting the mechanical properties of the
  nucleon*, Eur. Phys. J. C **79** (2019) 89 (arXiv:1810.09837), for the non-conserved term
  `Cbar` of a part.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Hadron
namespace GravitationalFormFactors

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac Fermion.Dirac.Slash
open scoped NNReal

variable {T : Target}

namespace SpinHalf

open ElasticKinematics Particles.OnShellPair

/-! ### The decomposition at one transition -/

section Transition

variable (K : ElasticKinematics T 3)

/-- The bracket of the spin-half decomposition at the elastic transition `K`, contracted with
the vectors `v` and `w`, as a real-bilinear map of `v` and `w`:

  `A γ^{(μ} P^{ν)} + B P^{(μ} i σ^{ν)α} Δ_α / (2M) + C (Δ^μ Δ^ν - g^{μν} Δ²) / M + Cbar M g^{μν}`,

with `γ^μ v_μ = /v` and `σ^{μν} v_μ w_ν = sigmaMatrix v w`. -/
def formFactorVertex (A B C Cbar : ℝ) :
    Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.mk₂ ℝ (fun v w =>
    ((A / 2 : ℝ) : ℂ) •
        ((⟪K.avgMomentum, v⟫ₘ : ℂ) • slash w + (⟪K.avgMomentum, w⟫ₘ : ℂ) • slash v) +
      ((B / (4 * T.mass) : ℝ) : ℂ) •
        ((⟪K.avgMomentum, v⟫ₘ : ℂ) • (I • endEquivMatrix (sigmaMatrix w K.delta)) +
          (⟪K.avgMomentum, w⟫ₘ : ℂ) • (I • endEquivMatrix (sigmaMatrix v K.delta))) +
      ((C / T.mass * (⟪K.delta, v⟫ₘ * ⟪K.delta, w⟫ₘ - K.tMom * ⟪v, w⟫ₘ) +
        Cbar * T.mass * ⟪v, w⟫ₘ : ℝ) : ℂ) • 1)
    (fun v v' w => by
      simp only [map_add, _root_.add_apply, LinearMap.add_apply, slash_add]
      push_cast
      module)
    (fun c v w => by
      simp only [map_smul, _root_.smul_apply, LinearMap.smul_apply, smul_eq_mul, slash_smul,
        ← Complex.coe_smul]
      push_cast
      module)
    (fun v w w' => by
      simp only [map_add, LinearMap.add_apply, slash_add]
      push_cast
      module)
    (fun c v w => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, slash_smul,
        ← Complex.coe_smul]
      push_cast
      module)

theorem formFactorVertex_apply (A B C Cbar : ℝ) (v w : Vector 3) :
    formFactorVertex K A B C Cbar v w =
      ((A / 2 : ℝ) : ℂ) •
          ((⟪K.avgMomentum, v⟫ₘ : ℂ) • slash w + (⟪K.avgMomentum, w⟫ₘ : ℂ) • slash v) +
        ((B / (4 * T.mass) : ℝ) : ℂ) •
          ((⟪K.avgMomentum, v⟫ₘ : ℂ) • (I • endEquivMatrix (sigmaMatrix w K.delta)) +
            (⟪K.avgMomentum, w⟫ₘ : ℂ) • (I • endEquivMatrix (sigmaMatrix v K.delta))) +
        ((C / T.mass * (⟪K.delta, v⟫ₘ * ⟪K.delta, w⟫ₘ - K.tMom * ⟪v, w⟫ₘ) +
          Cbar * T.mass * ⟪v, w⟫ₘ : ℝ) : ℂ) • 1 := (rfl)

/-- The spin-half vertex is symmetric in its two vectors, as the tensor `T^{μν}` is. -/
theorem formFactorVertex_comm (A B C Cbar : ℝ) (v w : Vector 3) :
    formFactorVertex K A B C Cbar v w = formFactorVertex K A B C Cbar w v := by
  simp only [formFactorVertex_apply, minkowskiProduct_symm v w]
  push_cast
  module

/-- The vertex with all coefficients zero vanishes. -/
@[simp]
theorem formFactorVertex_zero (v w : Vector 3) : formFactorVertex K 0 0 0 0 v w = 0 := by
  simp [formFactorVertex_apply]

/-- The spin-half vertex is additive in its coefficients. -/
theorem add_formFactorVertex (A B C Cbar A' B' C' Cbar' : ℝ) (v w : Vector 3) :
    formFactorVertex K A B C Cbar v w + formFactorVertex K A' B' C' Cbar' v w =
      formFactorVertex K (A + A') (B + B') (C + C') (Cbar + Cbar') v w := by
  simp only [formFactorVertex_apply]
  push_cast
  module

/-- The difference of two spin-half vertices is the vertex of the differences of the
coefficients. -/
theorem sub_formFactorVertex (A B C Cbar A' B' C' Cbar' : ℝ) (v w : Vector 3) :
    formFactorVertex K A B C Cbar v w - formFactorVertex K A' B' C' Cbar' v w =
      formFactorVertex K (A - A') (B - B') (C - C') (Cbar - Cbar') v w := by
  simp only [formFactorVertex_apply]
  push_cast
  module

/-- Scaling all four coefficients scales the vertex by the same real scalar. -/
theorem smul_formFactorVertex (c A B C Cbar : ℝ) (v w : Vector 3) :
    c • formFactorVertex K A B C Cbar v w =
      formFactorVertex K (c * A) (c * B) (c * C) (c * Cbar) v w := by
  simp only [formFactorVertex_apply, ← Complex.coe_smul]
  push_cast
  module

/-- A sum of spin-half vertices over a set of parts is the vertex with the summed
coefficients. -/
@[simp]
theorem sum_formFactorVertex {ι : Type*} (s : Finset ι) (A B C Cbar : ι → ℝ) (v w : Vector 3) :
    ∑ a ∈ s, formFactorVertex K (A a) (B a) (C a) (Cbar a) v w =
      formFactorVertex K (∑ a ∈ s, A a) (∑ a ∈ s, B a) (∑ a ∈ s, C a) (∑ a ∈ s, Cbar a) v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, add_formFactorVertex]

/-- In the forward direction `Δ = 0` the `B` and `C` structures vanish, so the vertex does not
depend on `B` or `C`. -/
theorem formFactorVertex_eq_of_Q2_eq_zero (hK : K.Q2 = 0) (A B C Cbar B' C' : ℝ)
    (v w : Vector 3) : formFactorVertex K A B C Cbar v w = formFactorVertex K A B' C' Cbar v w := by
  have hΔ : K.delta = 0 := K.delta_eq_zero_iff.mpr (K.Q2_eq_zero_iff.mp hK)
  simp [formFactorVertex_apply, hΔ, hK]

local notation "N'" => diracMassShellNumerator K.pPrime T.mass
local notation "N" => diracMassShellNumerator K.p T.mass

/-- A vertex sandwiched between the mass-shell numerators, `(/p' + M) Γ^{μν} v_μ w_ν (/p + M)`, as a
real-bilinear map of `v` and `w` that is linear in the vertex. -/
def vertexSandwich : (Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℝ]
    Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.compRight ℝ (LinearMap.compRight ℝ (LinearMap.mulLeftRight ℝ (N', N)))

theorem vertexSandwich_apply (Γ : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)
    (v w : Vector 3) : vertexSandwich K Γ v w = N' * Γ v w * N := (rfl)

/-- Two components of sandwiched vertices are equal exactly when the corresponding components of the
vertices have the same Dirac bilinears between on-shell spinors. -/
theorem vertexSandwich_apply_eq_iff_forall_diracBilinear_eq
    {Γ Γ' : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ} {v w v' w' : Vector 3} :
    vertexSandwich K Γ v w = vertexSandwich K Γ' v' w' ↔
      ∀ ψ' ψ : Fin 4 → ℂ, slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ v w) ψ = diracBilinear ψ' (Γ' v' w') ψ := by
  rw [vertexSandwich_apply, vertexSandwich_apply]
  exact diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero

/-- Two vertices have the same sandwich between the mass-shell numerators exactly when they have the
same Dirac bilinears between on-shell spinors: the sandwich carries the on-shell matrix elements of
a vertex and nothing else. -/
theorem vertexSandwich_eq_iff_forall_diracBilinear_eq
    {Γ Γ' : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ} :
    vertexSandwich K Γ = vertexSandwich K Γ' ↔
      ∀ v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ v w) ψ = diracBilinear ψ' (Γ' v w) ψ := by
  simp only [LinearMap.ext_iff₂, vertexSandwich_apply_eq_iff_forall_diracBilinear_eq]

/-- Between the mass-shell numerators the slash of the average momentum is the mass,
`(/p' + M) /P (/p + M) = M (/p' + M)(/p + M)`. -/
theorem diracMassShellNumerator_mul_diracSlash_avgMomentum_mul_diracMassShellNumerator :
    N' * slash K.avgMomentum * N = (T.mass : ℂ) • (N' * N) := by
  have h := diracMassShellNumerator_mul_diracSlash_add_mul_diracMassShellNumerator
    K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self
  rw [avgMomentum_def, Fermion.Dirac.Slash.slash_smul, mul_smul_comm, smul_mul_assoc, h]
  module

/-- The sandwich `(/p' + M)(/p + M)` of the identity at an elastic transition is non-zero. -/
theorem diracMassShellNumerator_pPrime_mul_diracMassShellNumerator_p_ne_zero : N' * N ≠ 0 :=
  diracMassShellNumerator_mul_diracMassShellNumerator_ne_zero
    K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self (by
      rw [← K.delta_def, K.minkowskiProduct_delta_self_eq]
      exact (K.tMom_nonpos.trans_lt (pow_pos (add_pos T.mass_pos T.mass_pos) 2)).ne)

/-- The spin-half vertex sandwiched between the mass-shell numerators,
`(/p' + M) Γ^{μν} v_μ w_ν (/p + M)`, as a real-bilinear map of `v` and `w`. Between on-shell
spinors it carries exactly the Dirac bilinears of the vertex
(`SpinHalf.vertexSandwich_eq_iff_forall_diracBilinear_eq`). -/
def formFactorSandwich (A B C Cbar : ℝ) :
    Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  vertexSandwich K (formFactorVertex K A B C Cbar)

theorem formFactorSandwich_def (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar = vertexSandwich K (formFactorVertex K A B C Cbar) := (rfl)

theorem formFactorSandwich_apply (A B C Cbar : ℝ) (v w : Vector 3) :
    formFactorSandwich K A B C Cbar v w = N' * formFactorVertex K A B C Cbar v w * N := (rfl)

/-- The sandwiched vertex is symmetric in its two vectors. -/
theorem formFactorSandwich_comm (A B C Cbar : ℝ) (v w : Vector 3) :
    formFactorSandwich K A B C Cbar v w = formFactorSandwich K A B C Cbar w v := by
  rw [formFactorSandwich_apply, formFactorSandwich_apply, formFactorVertex_comm]

/-- The sandwiched vertex with all coefficients zero vanishes. -/
@[simp]
theorem formFactorSandwich_zero (v w : Vector 3) : formFactorSandwich K 0 0 0 0 v w = 0 := by
  rw [formFactorSandwich_apply, formFactorVertex_zero, mul_zero, zero_mul]

/-- The sandwiched vertex is additive in its coefficients. -/
theorem add_formFactorSandwich (A B C Cbar A' B' C' Cbar' : ℝ) (v w : Vector 3) :
    formFactorSandwich K A B C Cbar v w + formFactorSandwich K A' B' C' Cbar' v w =
      formFactorSandwich K (A + A') (B + B') (C + C') (Cbar + Cbar') v w := by
  simp only [formFactorSandwich_apply, ← add_formFactorVertex, mul_add, add_mul]

/-- Scaling all four coefficients scales the sandwiched vertex by the same real scalar. -/
theorem smul_formFactorSandwich (c A B C Cbar : ℝ) (v w : Vector 3) :
    c • formFactorSandwich K A B C Cbar v w =
      formFactorSandwich K (c * A) (c * B) (c * C) (c * Cbar) v w := by
  simp only [formFactorSandwich_apply, ← smul_formFactorVertex, mul_smul_comm, smul_mul_assoc]

/-- The difference of two sandwiched vertices is the sandwiched vertex of the differences of the
coefficients. -/
theorem sub_formFactorSandwich (A B C Cbar A' B' C' Cbar' : ℝ) (v w : Vector 3) :
    formFactorSandwich K A B C Cbar v w - formFactorSandwich K A' B' C' Cbar' v w =
      formFactorSandwich K (A - A') (B - B') (C - C') (Cbar - Cbar') v w := by
  simp only [formFactorSandwich_apply, ← sub_formFactorVertex, mul_sub, sub_mul]

/-- **The Gordon reduction.** Between the mass-shell numerators the `σ` structure of the vertex
is traded for `γ` and the identity: the sandwiched vertex is the sandwich of
`(A + B) γ^{(μ} P^{ν)}` plus `- B P^μ P^ν / M + C (Δ^μ Δ^ν - g^{μν} Δ²) / M + Cbar M g^{μν}` times
the sandwich `(/p' + M)(/p + M)` of the identity. -/
theorem formFactorSandwich_eq_gordon (A B C Cbar : ℝ) (v w : Vector 3) :
    formFactorSandwich K A B C Cbar v w =
      (((A + B) / 2 : ℝ) : ℂ) • ((⟪K.avgMomentum, v⟫ₘ : ℂ) • (N' * slash w * N) +
          (⟪K.avgMomentum, w⟫ₘ : ℂ) • (N' * slash v * N)) +
        ((-(B / T.mass) * (⟪K.avgMomentum, v⟫ₘ * ⟪K.avgMomentum, w⟫ₘ) +
          C / T.mass * (⟪K.delta, v⟫ₘ * ⟪K.delta, w⟫ₘ - K.tMom * ⟪v, w⟫ₘ) +
          Cbar * T.mass * ⟪v, w⟫ₘ : ℝ) : ℂ) • (N' * N) := by
  have hM : (T.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.mass_ne_zero
  have hG (u : Vector 3) :=
    diracMassShellNumerator_mul_I_smul_endEquivMatrix_sigmaMatrix_mul_diracMassShellNumerator
      K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self u
  simp only [← delta_def, K.minkowskiProduct_p_add_pPrime_eq, mul_smul_comm,
    smul_mul_assoc] at hG
  simp only [formFactorSandwich_apply, formFactorVertex_apply, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, hG]
  push_cast
  match_scalars <;> field_simp <;> ring

/-- **Conservation at one transition.** Contracted with the transfer `Δ` on the mass shell, the
vertex leaves only the non-conserved term: `Δ_μ ψbar' Γ^{μν} ψ = M Cbar Δ^ν ψbar' ψ`. The `A`
and `B` structures drop out because `P · Δ = 0` and `ψbar' /Δ ψ = 0`, the `C` structure because it
is transverse to `Δ`. -/
@[simp]
theorem formFactorSandwich_apply_delta_left (A B C Cbar : ℝ) (w : Vector 3) :
    formFactorSandwich K A B C Cbar K.delta w =
      ((Cbar * T.mass * ⟪K.delta, w⟫ₘ : ℝ) : ℂ) • (N' * N) := by
  have hΔ : N' * slash K.delta * N = 0 := by
    rw [delta_def, diracMassShellNumerator_mul_diracSlash_sub_mul_diracMassShellNumerator
      K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self, sub_self, zero_smul]
  rw [formFactorSandwich_eq_gordon, K.minkowskiProduct_avgMomentum_delta_eq_zero,
    K.minkowskiProduct_delta_self_eq, hΔ]
  simp

/-- With zero `Cbar`, the left contraction of the sandwich vanishes as a linear map. -/
@[simp]
theorem formFactorSandwich_apply_delta_left_zero_Cbar_eq_zero (A B C : ℝ) :
    formFactorSandwich K A B C 0 K.delta = 0 :=
  LinearMap.ext fun w => by simp

/-- Contracted with the transfer `Δ` in the second slot on the mass shell, the vertex leaves only
the non-conserved term: `ψbar' Γ^{μν} Δ_ν ψ = M Cbar Δ^μ ψbar' ψ`. -/
@[simp]
theorem formFactorSandwich_apply_delta_right (A B C Cbar : ℝ) (v : Vector 3) :
    formFactorSandwich K A B C Cbar v K.delta =
      ((Cbar * T.mass * ⟪K.delta, v⟫ₘ : ℝ) : ℂ) • (N' * N) := by
  rw [formFactorSandwich_comm, formFactorSandwich_apply_delta_left]

/-- **Conservation at one transition, between on-shell spinors.** For `/p' ψ' = M ψ'` and
`/p ψ = M ψ`, `Δ_μ ψbar' Γ^{μν} ψ = M Cbar Δ^ν ψbar' ψ`. -/
theorem diracBilinear_formFactorVertex_delta_left (A B C Cbar : ℝ) (w : Vector 3)
    {ψ' ψ : Fin 4 → ℂ} (hψ' : slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ')
    (hψ : slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ) :
    diracBilinear ψ' (formFactorVertex K A B C Cbar K.delta w) ψ =
      ((Cbar * T.mass * ⟪K.delta, w⟫ₘ : ℝ) : ℂ) * diracBilinear ψ' 1 ψ := by
  exact diracBilinear_eq_mul_of_diracMassShellNumerator_mul_eq_smul K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero
    ((formFactorSandwich_apply K A B C Cbar K.delta w).symm.trans
      (formFactorSandwich_apply_delta_left K A B C Cbar w)) hψ' hψ

/-- At nonzero transfer the left contraction of the sandwiched vertex vanishes exactly when
its `Cbar` coefficient vanishes. -/
theorem formFactorSandwich_apply_delta_left_eq_zero_iff (hQ : K.Q2 ≠ 0) (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar K.delta = 0 ↔ Cbar = 0 := by
  constructor
  · intro h
    have ht := K.tMom_ne_zero_iff_Q2_ne_zero.mpr hQ
    have hs : formFactorSandwich K A B C Cbar K.delta K.delta = 0 := by rw [h, LinearMap.zero_apply]
    rw [formFactorSandwich_apply_delta_left, K.minkowskiProduct_delta_self_eq] at hs
    have hC : Cbar * T.mass * K.tMom = 0 := by
      exact_mod_cast (smul_eq_zero.mp hs).resolve_right
        (diracMassShellNumerator_pPrime_mul_diracMassShellNumerator_p_ne_zero K)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right ht)).resolve_right T.mass_ne_zero
  · rintro rfl
    exact formFactorSandwich_apply_delta_left_zero_Cbar_eq_zero K A B C

/-- Off the forward direction the vertex is conserved between on-shell spinors,
`Δ_μ ψbar' Γ^{μν} ψ = 0`, exactly when its non-conserved coefficient vanishes. -/
theorem forall_diracBilinear_formFactorVertex_delta_left_eq_zero_iff (hK : K.p ≠ K.pPrime)
    (A B C Cbar : ℝ) :
    (∀ w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (formFactorVertex K A B C Cbar K.delta w) ψ = 0) ↔ Cbar = 0 := by
  rw [← formFactorSandwich_apply_delta_left_eq_zero_iff K
    (fun h => hK (K.Q2_eq_zero_iff.mp h)) A B C Cbar]
  calc
    _ ↔ ∀ w, vertexSandwich K (formFactorVertex K A B C Cbar) K.delta w =
        vertexSandwich K 0 K.delta w := by
      simp only [vertexSandwich_apply_eq_iff_forall_diracBilinear_eq, LinearMap.zero_apply,
        spaceTime.diracBilinear_zero]
    _ ↔ _ := by simp [formFactorSandwich_def, LinearMap.ext_iff]

/-- **The forward vertex.** In the forward direction `p = p'` the sandwiched vertex is
`A p^μ p^ν / M + Cbar M g^{μν}` times `(/p' + M)(/p + M)`; for spinors normalised to
`ψbar ψ = 2M` its matrix element is `2 A p^μ p^ν + 2 M² Cbar g^{μν}`, the spin-zero form of the
forward matrix element. -/
theorem formFactorSandwich_apply_of_p_eq_pPrime (h : K.p = K.pPrime) (A B C Cbar : ℝ)
    (v w : Vector 3) :
    formFactorSandwich K A B C Cbar v w =
      ((A / T.mass * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ) + Cbar * T.mass * ⟪v, w⟫ₘ : ℝ) : ℂ) •
        (N' * N) := by
  have hM : (T.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.mass_ne_zero
  have hP : K.avgMomentum = K.p := K.avgMomentum_eq_p_of_p_eq_pPrime h
  have hΔ : K.delta = 0 := K.delta_eq_zero_iff.mpr h
  rw [formFactorSandwich_eq_gordon]
  simp only [hP, hΔ, K.tMom_def, ← h,
    diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator_self
      K.minkowskiProduct_p_self, diracMassShellNumerator_mul_self K.minkowskiProduct_p_self,
    map_zero, _root_.zero_apply, zero_mul, sub_zero, smul_smul, ← add_smul]
  congr 1
  push_cast
  field_simp
  ring

/-- **The forward vertex, between on-shell spinors.** In the forward direction `p = p'`, for
`/p ψ' = M ψ'` and `/p ψ = M ψ`, `ψbar' Γ^{μν} ψ = (A p^μ p^ν / M + Cbar M g^{μν}) ψbar' ψ`. -/
theorem diracBilinear_formFactorVertex_of_p_eq_pPrime (h : K.p = K.pPrime) (A B C Cbar : ℝ)
    (v w : Vector 3) {ψ' ψ : Fin 4 → ℂ} (hψ' : slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ')
    (hψ : slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ) :
    diracBilinear ψ' (formFactorVertex K A B C Cbar v w) ψ =
      ((A / T.mass * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ) + Cbar * T.mass * ⟪v, w⟫ₘ : ℝ) : ℂ) *
        diracBilinear ψ' 1 ψ := by
  exact diracBilinear_eq_mul_of_diracMassShellNumerator_mul_eq_smul K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero
    ((formFactorSandwich_apply K A B C Cbar v w).symm.trans
      (formFactorSandwich_apply_of_p_eq_pPrime K h A B C Cbar v w)) hψ' hψ

/-! ### Linear independence on the mass shell -/

/-- **The trace of the sandwiched vertex is a spin-zero decomposition.** The trace of the
spin-half vertex between the mass-shell numerators is the spin-zero decomposition
`SpinZero.formFactorTensor` with coefficients `4 M A + t B / M`, `2 (8 M² - 2t) C / M` and
`(8 M² - 2t) Cbar / (2M)`, where `t = Δ²`. -/
theorem trace_formFactorSandwich (A B C Cbar : ℝ) (v w : Vector 3) :
    trace (formFactorSandwich K A B C Cbar v w) =
      (SpinZero.formFactorTensor K (4 * T.mass * A + K.tMom * B / T.mass)
        (2 * (8 * T.mass ^ 2 - 2 * K.tMom) * C / T.mass)
        ((8 * T.mass ^ 2 - 2 * K.tMom) * Cbar / (2 * T.mass)) v w : ℂ) := by
  have hM : (T.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.mass_ne_zero
  rw [formFactorSandwich_eq_gordon, SpinZero.formFactorTensor_apply]
  simp only [trace_add, trace_smul,
    trace_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator,
    trace_diracMassShellNumerator_mul_diracMassShellNumerator_of_minkowskiProduct_self_eq
      K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self, ← K.delta_def,
    K.minkowskiProduct_delta_self_eq, K.avgMomentum_def, map_smul, map_add,
    _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The trace against the slash of a spectator `e` of the vertex on `(P, e)`: only the `γ`
structure survives, `tr(/e (/p' + M) Γ(P, e) (/p + M)) = (A + B) P² t e²`. -/
theorem trace_slash_mul_formFactorSandwich_of_spectator {e : Vector 3}
    (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0) (A B C Cbar : ℝ) :
    trace (slash e * formFactorSandwich K A B C Cbar K.avgMomentum e) =
      (((A + B) * ⟪K.avgMomentum, K.avgMomentum⟫ₘ * K.tMom * ⟪e, e⟫ₘ : ℝ) : ℂ) := by
  have hpe := K.minkowskiProduct_p_eq_zero_of_spectator hPe hΔe
  have hp'e := K.minkowskiProduct_pPrime_eq_zero_of_spectator hPe hΔe
  rw [formFactorSandwich_eq_gordon]
  simp only [mul_add, mul_smul_comm, trace_add, trace_smul,
    trace_diracSlash_mul_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator,
    trace_diracSlash_mul_diracMassShellNumerator_mul_diracMassShellNumerator,
    minkowskiProduct_symm e, hpe, hp'e, hPe, hΔe, minkowskiProduct_symm K.pPrime K.p,
    K.minkowskiProduct_p_pPrime_eq, smul_eq_mul]
  push_cast
  ring

/-- At nonzero transfer the unit `A` sandwich on `(P, e)` is nonzero for a non-null
spectator `e` orthogonal to `P` and `Δ`. -/
theorem formFactorSandwich_avgMomentum_spectator_ne_zero {e : Vector 3}
    (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0)
    (he : ⟪e, e⟫ₘ ≠ 0) (hQ : K.Q2 ≠ 0) :
    formFactorSandwich K 1 0 0 0 K.avgMomentum e ≠ 0 := by
  intro h
  have htrace := trace_slash_mul_formFactorSandwich_of_spectator K hPe hΔe 1 0 0 0
  rw [h, mul_zero, trace_zero] at htrace
  exact mul_ne_zero (mul_ne_zero K.minkowskiProduct_avgMomentum_self_pos.ne'
    (K.tMom_ne_zero_iff_Q2_ne_zero.mpr hQ)) he
    (by simpa only [add_zero, one_mul, ofReal_eq_zero] using htrace.symm)

/-- The coefficients read off from the projections: a vanishing spin-zero decomposition
`4 M A + t B / M = 0`, `(8 M² - 2t) Cbar = 0`, `t ≠ 0 → C = 0`, together with
`(A + B) t = 0`, force `A = Cbar = 0`, and `B = C = 0` when `t ≠ 0`. -/
private lemma coeff_eq_zero_of_projections {M t A B C Cbar : ℝ} (hM : M ≠ 0) (ht : t ≤ 0)
    (hA : 4 * M * A + t * B / M = 0) (hCbar : (8 * M ^ 2 - 2 * t) * Cbar / (2 * M) = 0)
    (hC : t ≠ 0 → 2 * (8 * M ^ 2 - 2 * t) * C / M = 0) (hAB : (A + B) * t = 0) :
    A = 0 ∧ Cbar = 0 ∧ (t ≠ 0 → B = 0 ∧ C = 0) := by
  have hτ : 8 * M ^ 2 - 2 * t ≠ 0 := by nlinarith [sq_pos_of_ne_zero hM]
  have hCbar' : Cbar = 0 := by
    simpa [hτ, hM] using hCbar
  by_cases ht0 : t = 0
  · -- forward: `4 M A = 0`
    subst ht0
    simp only [zero_mul, zero_div, add_zero, mul_eq_zero, hM] at hA
    exact ⟨by simpa using hA, hCbar', fun h => absurd rfl h⟩
  · have hAB' : A + B = 0 := (mul_eq_zero.mp hAB).resolve_right ht0
    -- with `B = -A` the first coefficient is `A (4 M² - t) / M = 0`
    have hA' : A = 0 := by
      have h : A * (4 * M ^ 2 - t) = 0 := by
        field_simp at hA
        linear_combination hA - t * hAB'
      exact (mul_eq_zero.mp h).resolve_right (by nlinarith [sq_pos_of_ne_zero hM])
    refine ⟨hA', hCbar', fun _ => ⟨by linear_combination hAB' - hA', ?_⟩⟩
    simpa [hτ, hM] using hC ht0

/-- **Linear independence on the mass shell, given a spectator.** If the transition has a
non-null vector `e` orthogonal to `P` and `Δ`, the sandwiched vertex vanishes for all `v`, `w`
exactly when `A` and `Cbar` vanish and, off the forward direction, `B` and `C` vanish. -/
theorem forall_formFactorSandwich_eq_zero_iff_of_spectator {e : Vector 3}
    (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0) (he : ⟪e, e⟫ₘ ≠ 0)
    {A B C Cbar : ℝ} :
    (∀ v w, formFactorSandwich K A B C Cbar v w = 0) ↔
      A = 0 ∧ Cbar = 0 ∧ (K.Q2 ≠ 0 → B = 0 ∧ C = 0) := by
  constructor
  · intro h
    have hT : SpinZero.formFactorTensor K (4 * T.mass * A + K.tMom * B / T.mass)
        (2 * (8 * T.mass ^ 2 - 2 * K.tMom) * C / T.mass)
        ((8 * T.mass ^ 2 - 2 * K.tMom) * Cbar / (2 * T.mass)) =
          SpinZero.formFactorTensor K 0 0 0 := by
      ext v w
      have h1 := congrArg trace (h v w)
      rw [trace_formFactorSandwich, trace_zero, Complex.ofReal_eq_zero] at h1
      rw [h1]
      simp [SpinZero.formFactorTensor_apply]
    obtain ⟨hA, hCbar, hC⟩ :=
      (SpinZero.formFactorTensor_eq_formFactorTensor_iff_of_spectator K hPe hΔe he).mp hT
    have h4 := congrArg (fun X => trace (slash e * X)) (h K.avgMomentum e)
    simp only [trace_slash_mul_formFactorSandwich_of_spectator K hPe hΔe, mul_zero,
      trace_zero, Complex.ofReal_eq_zero] at h4
    have hAB : (A + B) * K.tMom = 0 := by
      have h4' : (A + B) * K.tMom * (⟪K.avgMomentum, K.avgMomentum⟫ₘ * ⟪e, e⟫ₘ) = 0 := by
        linear_combination h4
      exact (mul_eq_zero.mp h4').resolve_right
        (mul_ne_zero K.minkowskiProduct_avgMomentum_self_pos.ne' he)
    have hQ := coeff_eq_zero_of_projections T.mass_ne_zero K.tMom_nonpos hA hCbar
      (fun h => hC (K.tMom_ne_zero_iff_Q2_ne_zero.mp h)) hAB
    exact ⟨hQ.1, hQ.2.1, fun h => hQ.2.2 (K.tMom_ne_zero_iff_Q2_ne_zero.mpr h)⟩
  · rintro ⟨rfl, rfl, hBC⟩ v w
    rw [formFactorSandwich_apply]
    by_cases hq : K.Q2 = 0
    · rw [formFactorVertex_eq_of_Q2_eq_zero K hq 0 B C 0 0 0, formFactorVertex_zero, mul_zero,
        zero_mul]
    · obtain ⟨rfl, rfl⟩ := hBC hq
      rw [formFactorVertex_zero, mul_zero, zero_mul]

/-- **Linear independence on the mass shell.** The sandwiched vertex vanishes for all `v`, `w`
exactly when `A` and `Cbar` vanish and, off the forward direction, `B` and `C` vanish. Off the
forward direction the four structures are therefore linearly independent between on-shell
spinors; in the forward direction the `B` and `C` structures vanish. -/
theorem forall_formFactorSandwich_eq_zero_iff {A B C Cbar : ℝ} :
    (∀ v w, formFactorSandwich K A B C Cbar v w = 0) ↔
      A = 0 ∧ Cbar = 0 ∧ (K.Q2 ≠ 0 → B = 0 ∧ C = 0) := by
  obtain ⟨e, hPe, hΔe, he⟩ := K.exists_spectator (by norm_num)
  exact forall_formFactorSandwich_eq_zero_iff_of_spectator K hPe hΔe he.ne

/-- **Uniqueness of the coefficients, sandwiched form.** Two vertices agree between the mass-shell
numerators for all `v`, `w` exactly when their `A` and `Cbar` agree and, off the forward
direction, their `B` and `C` agree. -/
theorem forall_formFactorSandwich_eq_iff {A B C Cbar A' B' C' Cbar' : ℝ} :
    (∀ v w, formFactorSandwich K A B C Cbar v w = formFactorSandwich K A' B' C' Cbar' v w) ↔
      A = A' ∧ Cbar = Cbar' ∧ (K.Q2 ≠ 0 → B = B' ∧ C = C') := by
  have key := forall_formFactorSandwich_eq_zero_iff K (A := A - A') (B := B - B')
    (C := C - C') (Cbar := Cbar - Cbar')
  simp only [← sub_formFactorSandwich, sub_eq_zero] at key
  exact key

/-- **Uniqueness of the coefficients.** Two spin-half decompositions have the same matrix
elements `ψbar' Γ^{μν} ψ` between all on-shell spinors, `/p' ψ' = M ψ'` and `/p ψ = M ψ`, exactly
when their `A` and `Cbar` agree and, off the forward direction, their `B` and `C` agree. -/
theorem forall_diracBilinear_formFactorVertex_eq_iff {A B C Cbar A' B' C' Cbar' : ℝ} :
    (∀ v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (formFactorVertex K A B C Cbar v w) ψ =
          diracBilinear ψ' (formFactorVertex K A' B' C' Cbar' v w) ψ) ↔
      A = A' ∧ Cbar = Cbar' ∧ (K.Q2 ≠ 0 → B = B' ∧ C = C') := by
  simp only [← forall_formFactorSandwich_eq_iff K, formFactorSandwich_def,
    vertexSandwich_apply_eq_iff_forall_diracBilinear_eq]

end Transition

/-! ### The form factors as functions of `Q²` -/

/-- The gravitational form factors of a spin-half target, one quadruple for each part `a : ι` of
the energy-momentum tensor, each a function of `Q² ≥ 0`: `gffA a`, `gffB a`, `gffC a` and the
non-conserved term `gffCbar a`.

The structure records the values at one fixed renormalization scale and scheme, those of the
matrix elements `Θ` in `HasFormFactors Θ F`; for renormalized parts the scale and scheme enter as
arguments of the family, `HasFormFactors (Θ μ) (F μ)`. -/
@[ext]
structure FormFactors (ι : Type*) where
  /-- The momentum form factor `A_a(Q²)`. -/
  gffA : ι → ℝ≥0 → ℝ
  /-- The form factor `B_a(Q²)`; `B_a(0)` is the anomalous gravitomagnetic moment of the part. -/
  gffB : ι → ℝ≥0 → ℝ
  /-- The stress form factor `C_a(Q²)` of the structure `(Δ^μ Δ^ν - g^{μν} Δ²) / M`. -/
  gffC : ι → ℝ≥0 → ℝ
  /-- The non-conserved form factor `Cbar_a(Q²)` of the structure `M g^{μν}`. -/
  gffCbar : ι → ℝ≥0 → ℝ

namespace FormFactors

variable {ι : Type*} (F : FormFactors ι)

/-- The angular-momentum form factor `J_a(Q²) = (A_a(Q²) + B_a(Q²)) / 2`. -/
def gffJ (a : ι) (q : ℝ≥0) : ℝ :=
  (F.gffA a q + F.gffB a q) / 2

theorem gffJ_def (a : ι) (q : ℝ≥0) : F.gffJ a q = (F.gffA a q + F.gffB a q) / 2 := (rfl)

/-- The `D`-term function `D_a(Q²) = 4 C_a(Q²)`. -/
def dTermFF (a : ι) (q : ℝ≥0) : ℝ :=
  4 * F.gffC a q

theorem dTermFF_def (a : ι) (q : ℝ≥0) : F.dTermFF a q = 4 * F.gffC a q := (rfl)

/-- The `D`-term of the part `a`, the number `D_a = D_a(0) = 4 C_a(0)`. -/
def dTerm (a : ι) : ℝ :=
  F.dTermFF a 0

theorem dTerm_def (a : ι) : F.dTerm a = F.dTermFF a 0 := (rfl)

/-- The `D`-term is four times the stress form factor at `Q² = 0`. -/
theorem dTerm_eq (a : ι) : F.dTerm a = 4 * F.gffC a 0 := (rfl)

end FormFactors

variable {ι : Type*}

/-- A family `Θ a K v w ψ' ψ` of matrix elements `⟨p', ψ'| T_a^{μν} v_μ w_ν |p, ψ⟩` of the parts
`a : ι` of the energy-momentum tensor, indexed by the elastic transitions `K` and by the Dirac
spinors `ψ`, `ψ'` of the incoming and outgoing states, has the gravitational form factors `F` if
the target has spin one half, `T.twiceSpin = 1`, at every transition and for all on-shell spinors
(`/p ψ = M ψ`, `/p' ψ' = M ψ'`) the matrix element is the Dirac bilinear `ψbar' Γ^{μν} ψ` of the
spin-half decomposition with coefficients the values of `F` at `Q² = K.Q2`, and `gffB` and
`gffC` of every part are continuous functions of `Q²`.

That the coefficients depend on the transition only through `Q²`, that the four structures
exhaust the symmetric tensors allowed by covariance, parity, time reversal and hermiticity, and
the continuity, are part of this definition. The first two follow from the symmetries of the
matrix elements (`hasEnergyMomentumSymmetries_iff`), the continuity does not. The matrix elements
fix `gffA` and `gffCbar` at every `Q²` and `gffB`, `gffC` at every `Q² ≠ 0`; the continuity of
`gffB` and `gffC` is what fixes their values at `Q² = 0`, which no matrix element sees. -/
def HasFormFactors
    (Θ : ι → ElasticKinematics T 3 → Vector 3 → Vector 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (F : FormFactors ι) : Prop :=
  T.twiceSpin = 1 ∧
    (∀ a K v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
      slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
      Θ a K v w ψ' ψ = diracBilinear ψ' (formFactorVertex K (F.gffA a K.Q2) (F.gffB a K.Q2)
        (F.gffC a K.Q2) (F.gffCbar a K.Q2) v w) ψ) ∧
    ∀ a, Continuous (F.gffB a) ∧ Continuous (F.gffC a)

/-- `HasFormFactors Θ F` unfolds to the spin of the target being one half, the decomposition of
every on-shell matrix element, and the continuity of `gffB` and `gffC`. -/
theorem hasFormFactors_iff
    (Θ : ι → ElasticKinematics T 3 → Vector 3 → Vector 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (F : FormFactors ι) :
    HasFormFactors Θ F ↔ T.twiceSpin = 1 ∧
      (∀ a K v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        Θ a K v w ψ' ψ = diracBilinear ψ' (formFactorVertex K (F.gffA a K.Q2) (F.gffB a K.Q2)
          (F.gffC a K.Q2) (F.gffCbar a K.Q2) v w) ψ) ∧
      ∀ a, Continuous (F.gffB a) ∧ Continuous (F.gffC a) :=
  Iff.rfl

/-- For a spin-half target, every quadruple of functions of `Q²` whose `B` and `C` form factors
are continuous in each part is the set of form factors of the family of Dirac bilinears it
defines. -/
theorem hasFormFactors_formFactorVertex (hT : T.twiceSpin = 1) (F : FormFactors ι)
    (h : ∀ a, Continuous (F.gffB a) ∧ Continuous (F.gffC a)) :
    HasFormFactors (fun a (K : ElasticKinematics T 3) v w ψ' ψ =>
      diracBilinear ψ' (formFactorVertex K (F.gffA a K.Q2) (F.gffB a K.Q2) (F.gffC a K.Q2)
        (F.gffCbar a K.Q2) v w) ψ) F :=
  ⟨hT, fun _ _ _ _ _ _ _ _ => rfl, h⟩

namespace HasFormFactors

variable {Θ : ι → ElasticKinematics T 3 → Vector 3 → Vector 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
  {F F' : FormFactors ι}

/-- A target with spin-half gravitational form factors has spin one half. -/
theorem twiceSpin_eq_one (hF : HasFormFactors Θ F) : T.twiceSpin = 1 :=
  hF.1

/-- The matrix element of a part between on-shell spinors is the Dirac bilinear of the
decomposition with the values of the form factors at its `Q²`. -/
theorem apply_eq (hF : HasFormFactors Θ F) (a : ι) (K : ElasticKinematics T 3) (v w : Vector 3)
    {ψ' ψ : Fin 4 → ℂ} (hψ' : slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ')
    (hψ : slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ) :
    Θ a K v w ψ' ψ = diracBilinear ψ' (formFactorVertex K (F.gffA a K.Q2) (F.gffB a K.Q2)
      (F.gffC a K.Q2) (F.gffCbar a K.Q2) v w) ψ :=
  hF.2.1 a K v w ψ' ψ hψ' hψ

/-- The matrix elements of a set of parts sum to the Dirac bilinear of the decomposition with
the summed form factors. -/
theorem sum_eq (hF : HasFormFactors Θ F) (s : Finset ι) (K : ElasticKinematics T 3)
    (v w : Vector 3) {ψ' ψ : Fin 4 → ℂ} (hψ' : slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ')
    (hψ : slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ) :
    ∑ a ∈ s, Θ a K v w ψ' ψ = diracBilinear ψ' (formFactorVertex K (∑ a ∈ s, F.gffA a K.Q2)
      (∑ a ∈ s, F.gffB a K.Q2) (∑ a ∈ s, F.gffC a K.Q2) (∑ a ∈ s, F.gffCbar a K.Q2) v w) ψ := by
  rw [← sum_formFactorVertex, diracBilinear_sum]
  exact Finset.sum_congr rfl fun a _ => hF.apply_eq a K v w hψ' hψ

/-- The form factor `B` of every part is continuous in `Q²`. -/
theorem continuous_gffB (hF : HasFormFactors Θ F) (a : ι) : Continuous (F.gffB a) :=
  (hF.2.2 a).1

/-- The stress form factor of every part is continuous in `Q²`. -/
theorem continuous_gffC (hF : HasFormFactors Θ F) (a : ι) : Continuous (F.gffC a) :=
  (hF.2.2 a).2

/-- The coefficients at one transition, read off with the uniqueness theorem. -/
private theorem eq_of_hasFormFactors (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F')
    (a : ι) (K : ElasticKinematics T 3) :
    F.gffA a K.Q2 = F'.gffA a K.Q2 ∧ F.gffCbar a K.Q2 = F'.gffCbar a K.Q2 ∧
      (K.Q2 ≠ 0 → F.gffB a K.Q2 = F'.gffB a K.Q2 ∧ F.gffC a K.Q2 = F'.gffC a K.Q2) :=
  (forall_diracBilinear_formFactorVertex_eq_iff K).mp fun v w _ _ hψ' hψ =>
    (hF.apply_eq a K v w hψ' hψ).symm.trans (hF'.apply_eq a K v w hψ' hψ)

/-- **Uniqueness of `gffA`.** The momentum form factors of a family are determined by its
on-shell matrix elements at every `Q² ≥ 0`. -/
theorem gffA_eq (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') : F.gffA = F'.gffA := by
  funext a q
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by norm_num : 1 ≤ 3) q
  exact (eq_of_hasFormFactors hF hF' a K).1

/-- **Uniqueness of `gffCbar`.** The non-conserved form factors of a family are determined by
its on-shell matrix elements at every `Q² ≥ 0`. -/
theorem gffCbar_eq (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') :
    F.gffCbar = F'.gffCbar := by
  funext a q
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by norm_num : 1 ≤ 3) q
  exact (eq_of_hasFormFactors hF hF' a K).2.1

/-- **Uniqueness of `gffB` off the forward direction.** The form factors `B` of a family are
determined by its on-shell matrix elements at every `Q² ≠ 0`. -/
theorem gffB_eq_of_ne_zero (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') (a : ι)
    {q : ℝ≥0} (hq : q ≠ 0) : F.gffB a q = F'.gffB a q := by
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by norm_num : 1 ≤ 3) q
  exact ((eq_of_hasFormFactors hF hF' a K).2.2 hq).1

/-- **Uniqueness of `gffC` off the forward direction.** The stress form factors of a family are
determined by its on-shell matrix elements at every `Q² ≠ 0`. -/
theorem gffC_eq_of_ne_zero (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') (a : ι)
    {q : ℝ≥0} (hq : q ≠ 0) : F.gffC a q = F'.gffC a q := by
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by norm_num : 1 ≤ 3) q
  exact ((eq_of_hasFormFactors hF hF' a K).2.2 hq).2

/-- **Uniqueness of the form factors.** A family has at most one set of spin-half gravitational
form factors: `gffA` and `gffCbar` are determined by the on-shell matrix elements at every `Q²`,
and `gffB` and `gffC` at `Q² = 0` — the anomalous gravitomagnetic moment and a quarter of the
`D`-term (`FormFactors.dTerm_eq`) of the part, which no forward matrix element sees
(`formFactorVertex_eq_of_Q2_eq_zero`) — by the continuity that `HasFormFactors` assumes. -/
theorem unique (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') : F = F' :=
  FormFactors.ext (gffA_eq hF hF')
    (funext fun a => (hF.continuous_gffB a).ext_on (dense_compl_singleton 0)
      (hF'.continuous_gffB a) fun _ hq => gffB_eq_of_ne_zero hF hF' a hq)
    (funext fun a => (hF.continuous_gffC a).ext_on (dense_compl_singleton 0)
      (hF'.continuous_gffC a) fun _ hq => gffC_eq_of_ne_zero hF hF' a hq)
    (gffCbar_eq hF hF')

/-- **Conservation of the energy-momentum tensor.** The sum of the matrix elements over a set of
parts is conserved at every transition and between all on-shell spinors,
`Δ_μ Σ_a ⟨p', ψ'| T_a^{μν} |p, ψ⟩ = 0`, exactly when the non-conserved form factors of those parts
sum to zero at every `Q² ≠ 0`. At `Q² = 0` the contraction with `Δ` is vacuous, and
`HasFormFactors` assumes no continuity of `gffCbar` that would carry the cancellation there; the
value at `Q² = 0` is fixed instead by the forward matrix element
(`forall_sum_apply_eq_of_p_eq_pPrime_iff`). -/
theorem forall_sum_apply_delta_left_eq_zero_iff (hF : HasFormFactors Θ F) (s : Finset ι) :
    (∀ (K : ElasticKinematics T 3) w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ → ∑ a ∈ s, Θ a K K.delta w ψ' ψ = 0) ↔
      ∀ q : ℝ≥0, q ≠ 0 → ∑ a ∈ s, F.gffCbar a q = 0 := by
  refine ⟨fun h q hq => ?_, fun h K w ψ' ψ hψ' hψ => ?_⟩
  · -- read off on a transition with that `Q²`, which is off the forward direction
    obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by norm_num : 1 ≤ 3) q
    refine (forall_diracBilinear_formFactorVertex_delta_left_eq_zero_iff K
      (fun hK => hq (K.Q2_eq_zero_iff.mpr hK)) (∑ a ∈ s, F.gffA a K.Q2)
      (∑ a ∈ s, F.gffB a K.Q2) (∑ a ∈ s, F.gffC a K.Q2) _).mp fun w ψ' ψ hψ' hψ => ?_
    rw [← hF.sum_eq s K _ _ hψ' hψ]
    exact h K w ψ' ψ hψ' hψ
  · rw [hF.sum_eq s K _ _ hψ' hψ, diracBilinear_formFactorVertex_delta_left K _ _ _ _ w hψ' hψ]
    by_cases hK : K.p = K.pPrime
    · simp [K.delta_eq_zero_iff.mpr hK]
    · rw [h _ fun hq => hK (K.Q2_eq_zero_iff.mp hq)]
      simp

/-- **The momentum sum rule at one forward transition.** At a forward transition `p = p'`, the
sum of the matrix elements over a set of parts is `(p^μ p^ν / M) ψbar' ψ` between all on-shell
spinors exactly when the momentum form factors of those parts sum to one at `Q² = 0` and their
non-conserved form factors to zero. -/
theorem forall_sum_apply_eq_iff_of_p_eq_pPrime (hF : HasFormFactors Θ F) (s : Finset ι)
    (K : ElasticKinematics T 3) (hK : K.p = K.pPrime) :
    (∀ v w (ψ' ψ : Fin 4 → ℂ), slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' →
        slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ → ∑ a ∈ s, Θ a K v w ψ' ψ =
          ((⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ / T.mass : ℝ) : ℂ) * diracBilinear ψ' 1 ψ) ↔
      ∑ a ∈ s, F.gffA a 0 = 1 ∧ ∑ a ∈ s, F.gffCbar a 0 = 0 := by
  have hQ : K.Q2 = 0 := K.Q2_eq_zero_iff.mpr hK
  -- both sides are Dirac bilinears of vertices, the right one with `A = 1`
  refine (forall₄_congr fun v w ψ' ψ => forall₂_congr fun hψ' hψ => ?_).trans
    ((forall_diracBilinear_formFactorVertex_eq_iff K (A := ∑ a ∈ s, F.gffA a K.Q2)
      (B := ∑ a ∈ s, F.gffB a K.Q2) (C := ∑ a ∈ s, F.gffC a K.Q2)
      (Cbar := ∑ a ∈ s, F.gffCbar a K.Q2) (A' := 1) (B' := 0) (C' := 0) (Cbar' := 0)).trans ?_)
  · rw [hF.sum_eq s K v w hψ' hψ,
      diracBilinear_formFactorVertex_of_p_eq_pPrime K hK 1 0 0 0 v w hψ' hψ]
    congr! 3
    ring
  · rw [hQ]
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]

/-- **The momentum sum rule.** The sum of the matrix elements over a set of parts has, at every
forward transition and between all on-shell spinors, the forward matrix element
`Σ_a ⟨p, ψ'| T_a^{μν} |p, ψ⟩ = (p^μ p^ν / M) ψbar' ψ` of the energy-momentum tensor — for spinors
normalised to `ψbar ψ = 2M` this is `2 p^μ p^ν` — exactly when the momentum form factors of those
parts sum to one at `Q² = 0` and their non-conserved form factors to zero. -/
theorem forall_sum_apply_eq_of_p_eq_pPrime_iff (hF : HasFormFactors Θ F) (s : Finset ι) :
    (∀ K : ElasticKinematics T 3, K.p = K.pPrime → ∀ v w (ψ' ψ : Fin 4 → ℂ),
        slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        ∑ a ∈ s, Θ a K v w ψ' ψ =
          ((⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ / T.mass : ℝ) : ℂ) * diracBilinear ψ' 1 ψ) ↔
      ∑ a ∈ s, F.gffA a 0 = 1 ∧ ∑ a ∈ s, F.gffCbar a 0 = 0 := by
  refine ⟨fun h => ?_, fun h K hK => (hF.forall_sum_apply_eq_iff_of_p_eq_pPrime s K hK).mpr h⟩
  -- a forward transition exists: `Q² = 0` is attained, and there `p = p'`
  obtain ⟨K, hK⟩ := ElasticKinematics.Q2_surjective (T := T) (by norm_num : 1 ≤ 3) 0
  have hpp : K.p = K.pPrime := K.Q2_eq_zero_iff.mp hK
  exact (hF.forall_sum_apply_eq_iff_of_p_eq_pPrime s K hpp).mp (h K hpp)

end HasFormFactors

end SpinHalf

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani
