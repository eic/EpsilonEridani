/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Covariance
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.IdempotentCommutant
import TauCeti.Algebra.CharP.Invertible

/-!
# Existence of the gravitational form factors of a spin-half target

A family of vertices with the symmetries of the energy-momentum tensor
(`SpinHalf.HasEnergyMomentumSymmetries`: symmetry, Lorentz covariance and parity, hermiticity, and
time reversal) has between on-shell spinors the matrix elements of the decomposition
`SpinHalf.formFactorVertex`, with four real coefficients that depend on the transition only through
`Q²` (`SpinHalf.HasEnergyMomentumSymmetries.exists_forall_diracBilinear_eq_formFactorVertex`). Since
the decomposition has these symmetries, this characterises them
(`SpinHalf.hasEnergyMomentumSymmetries_iff`): the four structures exhaust the symmetric tensors that
the symmetries allow. For a family of parts the coefficients form a `SpinHalf.FormFactors`
(`SpinHalf.exists_formFactors`).

The coefficients are arbitrary functions of `Q²`. The matrix elements determine `A` and `Cbar` at
every `Q²` but `B` and `C` only at `Q² ≠ 0`
(`SpinHalf.forall_diracBilinear_formFactorVertex_eq_iff`), and that `B` and `C` extend continuously
to `Q² = 0`, as `SpinHalf.HasFormFactors` requires, does not follow from the symmetries.

## Outline of the proof

Between the mass-shell numerators the vertex at one transition becomes a matrix-valued tensor
`X^{μν}`.

* A reflection in a unit vector `e` orthogonal to `P` and `Δ` fixes the transition. Two such
  reflections in orthogonal directions have anticommuting spin matrices, which act irreducibly on
  the two spin states, so by Schur's lemma
  (`Matrix.IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two`) every component of `X` that both
  fix is a multiple of `(/p' + M)(/p + M)`. The space-time reflection makes the multiple real.
* The components of `X` along `P`, `Δ` and two transverse directions `e`, `f` reduce in this way to
  `(P, P)`, `(Δ, Δ)`, `(e, e)` and `(P, e)`, four real numbers. The components `(P, Δ)` and
  `(Δ, e)`, odd in `Δ`, are excluded by hermiticity combined with the reflection in `Δ`, which
  exchanges the two momenta. The four numbers fix `Cbar`, `C`, `A + B` and `B`.
* In the forward direction there are three transverse directions, the component `(P, e)` vanishes,
  and the two remaining numbers fix `A` and `Cbar`.
* Transitions with the same `Q²` are related by reflections
  (`ElasticKinematics.reflTransGen_reflect_iff_Q2_eq`), so covariance carries the coefficients from
  one transition to all others with its `Q²`.

## References

* X. Ji, *Gauge-invariant decomposition of nucleon spin*, Phys. Rev. Lett. **78** (1997) 610
  (arXiv:hep-ph/9603249).
* S. Cotogno, C. Lorcé, P. Lowdon and M. Morales, *Covariant multipole expansion of local currents
  for massive states of any spin*, Phys. Rev. D **101** (2020) 056016 (arXiv:1912.08749), for the
  counting of the independent structures.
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

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))
local notation "ρ" => LinearMap.BilinForm.reflection η

/-! ### The invariant sandwiched vertices at one transition -/

section Sandwich

variable (K : ElasticKinematics T 3)

local notation "N'" => diracMassShellNumerator K.pPrime T.mass
local notation "N" => diracMassShellNumerator K.p T.mass

/-- The symmetries at one transition of the sandwich `X = N' Γ N` of a vertex with the symmetries
of the energy-momentum tensor of a spin-half target: `left` and `right` express that it is a
sandwich, `mul_reflection` is covariance under the reflections that fix both momenta, `swap`
combines hermiticity with the reflection in `Δ`, which exchanges them, and `conj` is the space-time
reflection. -/
private structure IsInvariantSandwich
    (X : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  twiceSpin_eq_one : T.twiceSpin = 1
  symm : ∀ v w, X v w = X w v
  left : ∀ v w, N' * X v w = (2 * (T.mass : ℂ)) • X v w
  right : ∀ v w, X v w * N = (2 * (T.mass : ℂ)) • X v w
  mul_reflection : ∀ (e : Vector 3), ⟪e, e⟫ₘ < 0 → ⟪K.avgMomentum, e⟫ₘ = 0 → ⟪K.delta, e⟫ₘ = 0 →
    ∀ v w, X v w * diracReflection e = diracReflection e * X (ρ e v) (ρ e w)
  swap : ⟪K.delta, K.delta⟫ₘ < 0 → ∀ v w, diracReflection K.delta *
    diracBar (X (ρ K.delta v) (ρ K.delta w)) * diracReflection K.delta =
      (-(⟪K.delta, K.delta⟫ₘ : ℂ)) • X v w
  conj : ∀ v w, spaceTimeReflectionConj (X v w) = X v w

variable {K}
variable {Γ : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}

/-- Reflection covariance of the sandwiched vertex. -/
private lemma HasEnergyMomentumSymmetries.diracReflection_mul_vertexSandwich
    (hΓ : HasEnergyMomentumSymmetries Γ) {e : Vector 3} (he : ⟪e, e⟫ₘ < 0) (v w : Vector 3) :
    diracReflection e * vertexSandwich (K.reflect e he) (Γ (K.reflect e he)) (ρ e v) (ρ e w) *
      diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • vertexSandwich K (Γ K) v w := by
  have h := (diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero
    (A := diracReflection e * Γ (K.reflect e he) (ρ e v) (ρ e w) * diracReflection e)
    (B := (-(⟪e, e⟫ₘ : ℂ)) • Γ K v w)).mpr fun ψ' ψ hψ' hψ => by
      rw [diracBilinear_smul, ← hΓ.reflect K e he v w ψ' ψ hψ' hψ,
        diracBilinear_diracReflection_mulVec]
  have hN (p : Vector 3) : diracReflection e * diracMassShellNumerator (ρ e p) T.mass =
      diracMassShellNumerator p T.mass * diracReflection e := by
    rw [diracReflection_mul_diracMassShellNumerator he.ne,
      LinearMap.BilinForm.reflection_reflection_apply]
  rw [mul_smul_comm, smul_mul_assoc] at h
  rw [vertexSandwich_apply, vertexSandwich_apply, ← h, toOnShellPair_reflect, p_reflect,
    pPrime_reflect]
  simp only [← mul_assoc, hN]
  simp only [mul_assoc, diracReflection_mul_diracMassShellNumerator he.ne]

private lemma HasEnergyMomentumSymmetries.isInvariantSandwich (hΓ : HasEnergyMomentumSymmetries Γ) :
    IsInvariantSandwich K (vertexSandwich K (Γ K)) where
  twiceSpin_eq_one := hΓ.twiceSpin_eq_one
  symm v w := by
    rw [vertexSandwich_apply, vertexSandwich_apply]
    exact diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq K.minkowskiProduct_p_self
      K.minkowskiProduct_pPrime_self fun ψ' ψ hψ' hψ => hΓ.symm K v w ψ' ψ hψ' hψ
  left v w := by
    rw [vertexSandwich_apply, ← mul_assoc, ← mul_assoc,
      diracMassShellNumerator_mul_self K.minkowskiProduct_pPrime_self, smul_mul_assoc,
      smul_mul_assoc]
  right v w := by
    rw [vertexSandwich_apply, mul_assoc, diracMassShellNumerator_mul_self K.minkowskiProduct_p_self,
      mul_smul_comm]
  mul_reflection e he hP hΔ v w := by
    have h := congrArg (· * diracReflection e)
      (hΓ.diracReflection_mul_vertexSandwich (K := K) he v w)
    simp only [K.reflect_eq_self _ hP hΔ, mul_assoc _ (diracReflection e) (diracReflection e),
      diracReflection_mul_self, mul_smul_comm, mul_one, smul_mul_assoc] at h
    exact (smul_right_injective _ (by simpa using he.ne) h).symm
  swap hΔ v w := by
    rw [← hΓ.diracReflection_mul_vertexSandwich (K := K) hΔ v w, K.reflect_delta hΔ]
    congr 2
    rw [vertexSandwich_apply, vertexSandwich_apply, diracBar_mul, diracBar_mul,
      diracBar_diracMassShellNumerator, diracBar_diracMassShellNumerator, toOnShellPair_swap,
      p_swap, pPrime_swap, ← mul_assoc]
    refine diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq K.minkowskiProduct_pPrime_self
      K.minkowskiProduct_p_self fun ψ ψ' hψ hψ' => ?_
    rw [hΓ.hermitian K _ _ ψ' ψ hψ' hψ, star_diracBilinear]
  conj v w := by
    rw [vertexSandwich_apply, spaceTimeReflectionConj_mul, spaceTimeReflectionConj_mul,
      spaceTimeReflectionConj_diracMassShellNumerator,
      spaceTimeReflectionConj_diracMassShellNumerator]
    refine diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq K.minkowskiProduct_p_self
      K.minkowskiProduct_pPrime_self fun ψ' ψ hψ' hψ => ?_
    rw [← star_diracBilinear_spaceTimeReflectionSpinor,
      hΓ.spaceTimeReflection K v w ψ' ψ hψ' hψ, star_star]

private lemma IsInvariantSandwich.sub
    {X Y : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hX : IsInvariantSandwich K X) (hY : IsInvariantSandwich K Y) :
    IsInvariantSandwich K (X - Y) where
  twiceSpin_eq_one := hX.twiceSpin_eq_one
  symm v w := by simp only [LinearMap.sub_apply, hX.symm v w, hY.symm v w]
  left v w := by simp only [LinearMap.sub_apply, mul_sub, hX.left, hY.left, _root_.smul_sub]
  right v w := by simp only [LinearMap.sub_apply, sub_mul, hX.right, hY.right, _root_.smul_sub]
  mul_reflection e he hP hΔ v w := by
    simp only [LinearMap.sub_apply, sub_mul, mul_sub, hX.mul_reflection e he hP hΔ v w,
      hY.mul_reflection e he hP hΔ v w]
  swap hΔ v w := by
    simp only [LinearMap.sub_apply, diracBar_sub, sub_mul, mul_sub, hX.swap hΔ v w,
      hY.swap hΔ v w, _root_.smul_sub]
  conj v w := by simp only [LinearMap.sub_apply, map_sub, hX.conj, hY.conj]

/-- **Schur's lemma for the spin states of one transition.** The matrices from the solutions of
`/p ψ = M ψ` to those of `/p' ψ' = M ψ'` that commute with the reflections in two orthogonal unit
vectors orthogonal to `p` are the multiples of `(/p' + M) (/p + M)`: the two reflections
anticommute, so they act irreducibly on the two spin states. -/
private lemma exists_eq_smul_of_commute {e f : Vector 3} (he : ⟪e, e⟫ₘ = -1)
    (hf : ⟪f, f⟫ₘ = -1) (hef : ⟪e, f⟫ₘ = 0) (hpe : ⟪e, K.p⟫ₘ = 0) (hpf : ⟪f, K.p⟫ₘ = 0)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hl : N' * X = (2 * (T.mass : ℂ)) • X)
    (hr : X * N = (2 * (T.mass : ℂ)) • X) (hXe : Commute X (diracReflection e))
    (hXf : Commute X (diracReflection f)) : ∃ c : ℂ, X = c • (N' * N) := by
  have hM : (2 * (T.mass : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr T.mass_ne_zero)
  have hN : N * N = (2 * (T.mass : ℂ)) • N :=
    diracMassShellNumerator_mul_self K.minkowskiProduct_p_self
  have hcomm {a : Vector 3} (hap : ⟪a, K.p⟫ₘ = 0) :
      Commute N (diracReflection a) :=
    commute_diracMassShellNumerator_diracReflection hap _
  have hidem : IsIdempotentElem ((2 * (T.mass : ℂ))⁻¹ • N) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hN, smul_smul, mul_assoc, inv_mul_cancel₀ hM, mul_one]
  have htr : ((2 * (T.mass : ℂ))⁻¹ • N).trace = 2 := by
    rw [trace_smul, diracMassShellNumerator_def, trace_add, trace_diracSlash, trace_smul,
      trace_one, Fintype.card_fin, zero_add, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    norm_num
  have hsq {a : Vector 3} (ha : ⟪a, a⟫ₘ = -1) : diracReflection a * diracReflection a = 1 := by
    simp [ha]
  obtain ⟨c, hc⟩ := IsIdempotentElem.exists_mul_eq_smul_of_trace_eq_two hidem htr (hsq he) (hsq hf)
    (diracReflection_mul_diracReflection_of_orthogonal hef)
    ((hcomm hpe).smul_left _) ((hcomm hpf).smul_left _) (A := N * X)
    (by
      rw [Commute, SemiconjBy, mul_smul_comm, mul_assoc, hr, smul_mul_assoc, ← mul_assoc, hN,
        mul_smul_comm, smul_mul_assoc])
    ((hcomm hpe).mul_left hXe) ((hcomm hpf).mul_left hXf)
  rw [mul_smul_comm, mul_assoc, hr, mul_smul_comm, smul_smul, inv_mul_cancel₀ hM, one_smul] at hc
  -- `N' N N' = κ N'` with `κ = 2 p'·p + 2 M² > 0`
  have hκ := diracMassShellNumerator_mul_diracMassShellNumerator_mul_self
    K.minkowskiProduct_pPrime_self K.p T.mass
  have hκ0 : ((2 * ⟪K.pPrime, K.p⟫ₘ + 2 * T.mass * T.mass : ℝ) : ℂ) ≠ 0 := by
    have h := K.sq_mass_le_minkowskiProduct_p_pPrime
    rw [minkowskiProduct_symm] at h
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [pow_pos T.mass_pos 2])
  generalize ((2 * ⟪K.pPrime, K.p⟫ₘ + 2 * T.mass * T.mass : ℝ) : ℂ) = κ at hκ hκ0
  refine ⟨κ⁻¹ * (c * (2 * (T.mass : ℂ))⁻¹), ?_⟩
  have h2 : N' * (N * X) = κ • X := by
    have h3 := congrArg (· * X) hκ
    simp only [mul_assoc, hl, smul_mul_assoc, mul_smul_comm] at h3
    rw [smul_comm] at h3
    exact smul_right_injective _ hM h3
  rw [hc] at h2
  rw [mul_smul, mul_smul, eq_inv_smul_iff₀ hκ0, ← h2]
  simp only [mul_smul_comm]

/-- A unit space-like vector orthogonal to `P` and `Δ`, whose reflection fixes the transition. -/
private structure IsUnitSpectator (K : ElasticKinematics T 3) (e : Vector 3) : Prop where
  self : ⟪e, e⟫ₘ = -1
  avgMomentum : ⟪K.avgMomentum, e⟫ₘ = 0
  delta : ⟪K.delta, e⟫ₘ = 0

private lemma IsUnitSpectator.self_neg {e : Vector 3} (he : IsUnitSpectator K e) :
    ⟪e, e⟫ₘ < 0 := by
  rw [he.self]
  norm_num

/-- The spin matrix of the reflection in a unit spectator is an involution, so it cancels. -/
private lemma IsUnitSpectator.mul_diracReflection_cancel {e : Vector 3} (he : IsUnitSpectator K e)
    (Z : Matrix (Fin 4) (Fin 4) ℂ) : Z * diracReflection e * diracReflection e = Z := by
  rw [mul_assoc, diracReflection_mul_self, he.self]
  simp

private lemma IsUnitSpectator.p {e : Vector 3} (he : IsUnitSpectator K e) : ⟪e, K.p⟫ₘ = 0 := by
  rw [minkowskiProduct_symm]
  exact K.minkowskiProduct_p_eq_zero_of_spectator he.avgMomentum he.delta

private lemma IsUnitSpectator.pPrime {e : Vector 3} (he : IsUnitSpectator K e) :
    ⟪e, K.pPrime⟫ₘ = 0 := by
  rw [minkowskiProduct_symm]
  exact K.minkowskiProduct_pPrime_eq_zero_of_spectator he.avgMomentum he.delta

private lemma IsUnitSpectator.avgMomentum_sub {e f : Vector 3} (he : IsUnitSpectator K e)
    (hf : IsUnitSpectator K f) : ⟪K.avgMomentum, e - f⟫ₘ = 0 := by
  rw [map_sub, he.avgMomentum, hf.avgMomentum, sub_zero]

private lemma IsUnitSpectator.delta_sub {e f : Vector 3} (he : IsUnitSpectator K e)
    (hf : IsUnitSpectator K f) : ⟪K.delta, e - f⟫ₘ = 0 := by
  rw [map_sub, he.delta, hf.delta, sub_zero]

/-- Orthogonally to `P` and two further vectors there is a unit space-like vector. -/
private lemma exists_unit_orthogonal (K : ElasticKinematics T 3) (a b : Vector 3) :
    ∃ e : Vector 3, ⟪e, e⟫ₘ = -1 ∧ ⟪K.avgMomentum, e⟫ₘ = 0 ∧ ⟪a, e⟫ₘ = 0 ∧ ⟪b, e⟫ₘ = 0 := by
  obtain ⟨e, he, h⟩ := exists_ne_zero_forall_minkowskiProduct_eq_zero
    (d := 3) (ι := Fin 3) (by decide) ![K.avgMomentum, a, b]
  have hP : ⟪K.avgMomentum, e⟫ₘ = 0 := h 0
  have ha : ⟪a, e⟫ₘ = 0 := h 1
  have hb : ⟪b, e⟫ₘ = 0 := h 2
  have hneg := K.minkowskiProduct_self_neg_of_minkowskiProduct_avgMomentum_eq_zero he hP
  refine ⟨(√(-⟪e, e⟫ₘ))⁻¹ • e, ?_, by simp [hP], by simp [ha], by simp [hb]⟩
  rw [minkowskiProduct_smul_self, inv_pow, Real.sq_sqrt (neg_nonneg.mpr hneg.le)]
  field_simp [hneg.ne]

/-! ### Components of the decomposition -/

private lemma isInvariantSandwich_formFactorSandwich (hT : T.twiceSpin = 1) (A B C Cbar : ℝ) :
    IsInvariantSandwich K (formFactorSandwich K A B C Cbar) := by
  rw [formFactorSandwich_def]
  exact (hasEnergyMomentumSymmetries_formFactorVertex hT (fun _ => A) (fun _ => B) (fun _ => C)
    fun _ => Cbar).isInvariantSandwich

private lemma formFactorSandwich_avgMomentum_self (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar K.avgMomentum K.avgMomentum =
      (((A + B) * T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ
        - B / T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ ^ 2
        - C / T.mass * ⟪K.delta, K.delta⟫ₘ * ⟪K.avgMomentum, K.avgMomentum⟫ₘ
        + Cbar * T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ : ℝ) : ℂ) • (N' * N) := by
  have hP : N' * slash K.avgMomentum * N = (T.mass : ℂ) • (N' * N) := by
    have h : slash K.avgMomentum = (2⁻¹ : ℝ) • (slash K.p + slash K.pPrime) := by
      simp [avgMomentum_def]
    rw [h, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_assoc _ (slash K.p),
      diracSlash_mul_diracMassShellNumerator K.minkowskiProduct_p_self,
      diracMassShellNumerator_mul_diracSlash K.minkowskiProduct_pPrime_self, mul_smul_comm,
      smul_mul_assoc, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [formFactorSandwich_eq_gordon, hP,
    minkowskiProduct_symm K.delta, K.minkowskiProduct_avgMomentum_delta_eq_zero,
    K.minkowskiProduct_delta_self_eq]
  push_cast
  module

private lemma formFactorSandwich_spectator_self {e : Vector 3} (he : IsUnitSpectator K e)
    (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar e e =
      ((C / T.mass * ⟪K.delta, K.delta⟫ₘ - Cbar * T.mass : ℝ) : ℂ) • (N' * N) := by
  rw [formFactorSandwich_eq_gordon, he.avgMomentum, he.delta,
    he.self, K.minkowskiProduct_delta_self_eq]
  push_cast
  module

private lemma formFactorSandwich_avgMomentum_spectator {e : Vector 3} (he : IsUnitSpectator K e)
    (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar K.avgMomentum e =
      ((A + B : ℝ) : ℂ) • formFactorSandwich K 1 0 0 0 K.avgMomentum e := by
  simp only [formFactorSandwich_eq_gordon, he.avgMomentum,
    he.delta, minkowskiProduct_symm K.delta, K.minkowskiProduct_avgMomentum_delta_eq_zero]
  push_cast
  module

private lemma formFactorSandwich_avgMomentum_spectator_ne_zero {e : Vector 3}
    (he : IsUnitSpectator K e) (ht : ⟪K.delta, K.delta⟫ₘ < 0) :
    formFactorSandwich K 1 0 0 0 K.avgMomentum e ≠ 0 := by
  intro h
  have h' := trace_slash_mul_formFactorSandwich_of_spectator K he.avgMomentum he.delta 1 0 0 0
  rw [h, mul_zero, trace_zero, he.self,
    ← K.minkowskiProduct_delta_self_eq] at h'
  have h2 := Complex.ofReal_eq_zero.mp h'.symm
  have hP := K.minkowskiProduct_avgMomentum_self_pos.ne'
  simp only [add_zero, one_mul, mul_neg, mul_one, neg_eq_zero, mul_eq_zero, hP, ht.ne,
    or_self] at h2

namespace IsInvariantSandwich

variable {X Y : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ} {e f : Vector 3}

/-- Vanishing on a pair of vectors is preserved by the reflections fixing the transition. -/
private lemma map_reflection_eq_zero (hX : IsInvariantSandwich K X) {a : Vector 3}
    (ha : ⟪a, a⟫ₘ < 0) (hP : ⟪K.avgMomentum, a⟫ₘ = 0) (hΔ : ⟪K.delta, a⟫ₘ = 0) {v w : Vector 3}
    (h : X v w = 0) : X (ρ a v) (ρ a w) = 0 :=
  (diracReflection_mul_eq_zero_iff ha.ne).mp <| by
    rw [← hX.mul_reflection a ha hP hΔ v w, h, zero_mul]

private lemma commute_diracReflection (hX : IsInvariantSandwich K X) (he : IsUnitSpectator K e)
    {v w : Vector 3} (h : X (ρ e v) (ρ e w) = X v w) : Commute (X v w) (diracReflection e) := by
  have h' := hX.mul_reflection e he.self_neg he.avgMomentum he.delta v w
  rwa [h] at h'

/-- Components fixed by two reflections are real multiples of the sandwiched identity. -/
private lemma exists_eq_smul (hX : IsInvariantSandwich K X) (he : IsUnitSpectator K e)
    (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) {v w : Vector 3}
    (h1 : X (ρ e v) (ρ e w) = X v w) (h2 : X (ρ f v) (ρ f w) = X v w) :
    ∃ r : ℝ, X v w = (r : ℂ) • (N' * N) :=
  exists_eq_ofReal_smul_of_spaceTimeReflectionConj_eq
    (diracMassShellNumerator_pPrime_mul_diracMassShellNumerator_p_ne_zero K) (by simp)
    (hX.conj v w) <|
    exists_eq_smul_of_commute he.self hf.self hef he.p hf.p (hX.left v w)
      (hX.right v w) (hX.commute_diracReflection he h1) (hX.commute_diracReflection hf h2)

private lemma reflection_of_orthogonal {v : Vector 3} (h : ⟪v, e⟫ₘ = 0) : ρ e v = v :=
  reflection_eq_self_of_orthogonal (by rw [minkowskiProduct_symm, h])

/-- The mixed component with one index along `e`, times the spin matrix of the reflection in the
other transverse direction, is a multiple of the sandwiched identity. -/
private lemma exists_mul_diracReflection_eq_smul (hX : IsInvariantSandwich K X)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) {v : Vector 3}
    (hve : ⟪v, e⟫ₘ = 0) (hvf : ⟪v, f⟫ₘ = 0) :
    ∃ c : ℂ, X v e * diracReflection f = c • (N' * N) := by
  have hN : diracReflection f * N = N * diracReflection f :=
    (commute_diracMassShellNumerator_diracReflection hf.p _).eq.symm
  have h1 := hX.mul_reflection e he.self_neg he.avgMomentum he.delta v e
  rw [reflection_self he.self_neg.ne, reflection_of_orthogonal hve, map_neg, mul_neg] at h1
  have h2 := hX.commute_diracReflection hf (v := v) (w := e)
    (by rw [reflection_of_orthogonal hvf, reflection_of_orthogonal hef])
  refine exists_eq_smul_of_commute he.self hf.self hef he.p hf.p ?_ ?_ ?_ ?_
  · rw [← mul_assoc, hX.left, smul_mul_assoc]
  · rw [mul_assoc, hN, ← mul_assoc, hX.right, smul_mul_assoc]
  · rw [Commute, SemiconjBy, mul_assoc, diracReflection_mul_diracReflection_of_orthogonal
      (by rw [minkowskiProduct_symm, hef]), mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
  · exact h2.mul_left (Commute.refl _)

/-- The components `X v e` with `v` orthogonal to the spectators `e` and `f` are real multiples of
any non-zero one of any invariant sandwiched vertex. -/
private lemma exists_eq_smul_apply_spectator (hX : IsInvariantSandwich K X)
    (hY : IsInvariantSandwich K Y) (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f)
    (hef : ⟪e, f⟫ₘ = 0) {v w : Vector 3} (hve : ⟪v, e⟫ₘ = 0) (hvf : ⟪v, f⟫ₘ = 0)
    (hwe : ⟪w, e⟫ₘ = 0) (hwf : ⟪w, f⟫ₘ = 0) (hY0 : Y w e ≠ 0) :
    ∃ r : ℝ, X v e = (r : ℂ) • Y w e := by
  obtain ⟨c, hc⟩ := hX.exists_mul_diracReflection_eq_smul he hf hef hve hvf
  obtain ⟨c', hc'⟩ := hY.exists_mul_diracReflection_eq_smul he hf hef hwe hwf
  have hc0 : c' ≠ 0 := by
    rintro rfl
    apply hY0
    rw [← hf.mul_diracReflection_cancel (Y w e), hc', zero_smul, zero_mul]
  refine exists_eq_ofReal_smul_of_spaceTimeReflectionConj_eq hY0 (hY.conj w e) (hX.conj v e)
    ⟨c / c', ?_⟩
  rw [← hf.mul_diracReflection_cancel (X v e), ← hf.mul_diracReflection_cancel (Y w e), hc, hc',
    smul_mul_assoc, smul_mul_assoc, smul_smul, div_mul_cancel₀ _ hc0]

/-- Hermiticity combined with the reflection in `Δ` excludes a component that is odd in `Δ` and a
real multiple of a non-zero even one. -/
private lemma apply_eq_zero_of_odd (hX : IsInvariantSandwich K X) (hY : IsInvariantSandwich K Y)
    (hΔ : ⟪K.delta, K.delta⟫ₘ < 0) {v w v' w' : Vector 3} {r : ℝ}
    (h : X v w = (r : ℂ) • Y v' w') (hodd : X (ρ K.delta v) (ρ K.delta w) = -X v w)
    (heven : Y (ρ K.delta v') (ρ K.delta w') = Y v' w') : X v w = 0 := by
  have h1 := hX.swap hΔ v w
  have h2 := hY.swap hΔ v' w'
  rw [heven] at h2
  rw [hodd, h, ← neg_one_smul ℂ, diracBar_smul, diracBar_smul, Complex.star_def,
    Complex.conj_ofReal, map_neg, map_one, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, h2, smul_smul, smul_smul, smul_smul, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · have ht : (⟪K.delta, K.delta⟫ₘ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne
    have hr : 2 * (⟪K.delta, K.delta⟫ₘ : ℂ) * r = 0 := by linear_combination h1
    rw [h, (mul_eq_zero.mp hr).resolve_left (mul_ne_zero two_ne_zero ht), zero_smul]
  · rw [h, h1, _root_.smul_zero]

private lemma sub_self_neg (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f)
    (hef : ⟪e, f⟫ₘ = 0) : ⟪e - f, e - f⟫ₘ < 0 := by
  rw [minkowskiProduct_sub_self, he.self, hf.self, hef]
  norm_num

/-- The reflection in the difference of two orthogonal unit spectators exchanges them. -/
private lemma reflection_sub (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f)
    (hef : ⟪e, f⟫ₘ = 0) : ρ (e - f) e = f ∧ ρ (e - f) f = e :=
  have h := he.self.trans hf.self.symm
  ⟨reflection_sub_left h (sub_self_neg he hf hef).ne,
    reflection_sub_right h (sub_self_neg he hf hef).ne⟩

/-- Vanishing is preserved by the exchange of two orthogonal unit spectators. -/
private lemma map_reflection_sub_eq_zero (hX : IsInvariantSandwich K X) (he : IsUnitSpectator K e)
    (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) {v w : Vector 3} (h : X v w = 0) :
    X (ρ (e - f) v) (ρ (e - f) w) = 0 :=
  hX.map_reflection_eq_zero (sub_self_neg he hf hef) (he.avgMomentum_sub hf) (he.delta_sub hf) h

/-- If one diagonal transverse component vanishes, so does every other. -/
private lemma apply_self_eq_zero (hX : IsInvariantSandwich K X)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0)
    (h : X e e = 0) : X f f = 0 := by
  simpa only [(reflection_sub he hf hef).1] using hX.map_reflection_sub_eq_zero he hf hef h

/-- The component along two orthogonal transverse directions vanishes. -/
private lemma apply_eq_zero_of_orthogonal (hX : IsInvariantSandwich K X)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) : X e f = 0 := by
  have h1 := hX.mul_reflection e he.self_neg he.avgMomentum he.delta e f
  have h2 := hX.mul_reflection f hf.self_neg hf.avgMomentum hf.delta e f
  have h3 := hX.mul_reflection (e - f) (sub_self_neg he hf hef) (he.avgMomentum_sub hf)
    (he.delta_sub hf) e f
  rw [reflection_self he.self_neg.ne, reflection_of_orthogonal (by rw [minkowskiProduct_symm, hef]),
    map_neg, LinearMap.neg_apply, mul_neg] at h1
  rw [reflection_self hf.self_neg.ne, reflection_of_orthogonal hef, map_neg, mul_neg] at h2
  -- the reflection in `e - f` exchanges `e` and `f`, and the tensor is symmetric
  rw [(reflection_sub he hf hef).1, (reflection_sub he hf hef).2, hX.symm f e] at h3
  refine (diracReflection_mul_eq_zero_iff (sub_self_neg he hf hef).ne).mp
    (TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℂ) ?_)
  conv_lhs => rw [← h3, map_sub, mul_sub, h1, h2]
  rw [map_sub, sub_mul]
  abel

/-- **Off the forward direction** an invariant sandwiched vertex with vanishing `(P, P)`, `(Δ, Δ)`,
`(e, e)` and `(P, e)` components vanishes. -/
private lemma eq_zero_of_Q2_ne_zero (hX : IsInvariantSandwich K X) (hQ : K.Q2 ≠ 0)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0)
    (hPP : X K.avgMomentum K.avgMomentum = 0) (hΔΔ : X K.delta K.delta = 0) (hee : X e e = 0)
    (hPe : X K.avgMomentum e = 0) : X = 0 := by
  have ht := K.minkowskiProduct_delta_self_neg (mt K.Q2_eq_zero_iff.mpr hQ)
  have hRP : ρ K.delta K.avgMomentum = K.avgMomentum :=
    reflection_of_orthogonal (by simp)
  have hRΔ : ρ K.delta K.delta = -K.delta := reflection_self ht.ne
  have hRe : ρ K.delta e = e :=
    reflection_of_orthogonal (by rw [minkowskiProduct_symm, he.delta])
  -- hermiticity with the reflection in `Δ` removes the components odd in `Δ`
  have hI := isInvariantSandwich_formFactorSandwich (K := K) hX.twiceSpin_eq_one 0 0 0 1
  have hIe := formFactorSandwich_spectator_self he 0 0 0 1
  have hPΔ : X K.avgMomentum K.delta = 0 := by
    obtain ⟨r, hr⟩ := hX.exists_eq_smul he hf hef (v := K.avgMomentum) (w := K.delta)
      (by rw [reflection_of_orthogonal he.avgMomentum, reflection_of_orthogonal he.delta])
      (by rw [reflection_of_orthogonal hf.avgMomentum, reflection_of_orthogonal hf.delta])
    refine hX.apply_eq_zero_of_odd (r := -(r / T.mass)) hI ht (v' := e) (w' := e) ?_
      (by rw [hRP, hRΔ, map_neg]) (by rw [hRe])
    rw [hr, hIe, smul_smul]
    congr 1
    have hM : (T.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.mass_ne_zero
    push_cast
    field_simp
    ring
  have hΔe : X K.delta e = 0 := by
    have hA := isInvariantSandwich_formFactorSandwich (K := K) hX.twiceSpin_eq_one 1 0 0 0
    obtain ⟨r, hr⟩ := hX.exists_eq_smul_apply_spectator hA he hf hef he.delta hf.delta
      he.avgMomentum hf.avgMomentum (formFactorSandwich_avgMomentum_spectator_ne_zero he ht)
    exact hX.apply_eq_zero_of_odd hA ht hr
      (by rw [hRe, hRΔ, map_neg, LinearMap.neg_apply]) (by rw [hRP, hRe])
  have hswap {v : Vector 3} (hve : ⟪v, e⟫ₘ = 0) (hvf : ⟪v, f⟫ₘ = 0) (h : X v e = 0) :
      X v f = 0 := by
    have h' := hX.map_reflection_sub_eq_zero he hf hef h
    rwa [(reflection_sub he hf hef).1, reflection_of_orthogonal
      (by rw [map_sub, hve, hvf, sub_zero])] at h'
  have hPf := hswap he.avgMomentum hf.avgMomentum hPe
  have hΔf := hswap he.delta hf.delta hΔe
  have hff := hX.apply_self_eq_zero he hf hef hee
  have hef' := hX.apply_eq_zero_of_orthogonal he hf hef
  refine bilinMap_eq_zero_of_orthogonal hX.symm ![K.avgMomentum, K.delta, e, f] ?_ ?_ ?_
  · simpa [Fin.forall_fin_succ, he.self, hf.self] using
      And.intro K.minkowskiProduct_avgMomentum_self_pos.ne' ht.ne
  · simp [Fin.forall_fin_succ, he.avgMomentum, hf.avgMomentum, he.delta, hf.delta, hef]
  · simp [Fin.forall_fin_succ, hPP, hPΔ, hPe, hPf, hΔΔ, hΔe, hΔf, hee, hff, hef']

/-- With three orthogonal unit spectators `a`, `b`, `c`, as in the forward direction, the `(P, a)`
component vanishes: `X P a U_b` is a multiple of `N' N`, and `U_c` commutes with `X P a` and `N' N`
but anticommutes with `U_b`. -/
private lemma apply_avgMomentum_eq_zero (hX : IsInvariantSandwich K X) {a b c : Vector 3}
    (ha : IsUnitSpectator K a) (hb : IsUnitSpectator K b) (hc : IsUnitSpectator K c)
    (hab : ⟪a, b⟫ₘ = 0) (hac : ⟪a, c⟫ₘ = 0) (hbc : ⟪b, c⟫ₘ = 0) : X K.avgMomentum a = 0 := by
  obtain ⟨z, hz⟩ := hX.exists_mul_diracReflection_eq_smul ha hb hab ha.avgMomentum hb.avgMomentum
  have hXc := hX.commute_diracReflection hc (v := K.avgMomentum) (w := a)
    (by rw [reflection_of_orthogonal hc.avgMomentum, reflection_of_orthogonal hac])
  have hIc : Commute (N' * N) (diracReflection c) :=
    (commute_diracMassShellNumerator_diracReflection hc.pPrime _).mul_left
      (commute_diracMassShellNumerator_diracReflection hc.p _)
  have h1 : X K.avgMomentum a * diracReflection b * diracReflection c =
      -(diracReflection c * (X K.avgMomentum a * diracReflection b)) := by
    rw [mul_assoc, diracReflection_mul_diracReflection_of_orthogonal hbc, mul_neg, ← mul_assoc,
      hXc.eq, mul_assoc]
  rw [hz] at h1
  have h2 := (diracReflection_mul_eq_zero_iff hc.self_neg.ne).mp
    (TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℂ) ((hIc.smul_left z).eq.symm.trans h1))
  rw [← hb.mul_diracReflection_cancel (X K.avgMomentum a), hz, h2, zero_mul]

/-- **In the forward direction** an invariant sandwiched vertex with vanishing `(P, P)` and `(e, e)`
components vanishes. -/
private lemma eq_zero_of_three_spectators (hX : IsInvariantSandwich K X) {h : Vector 3}
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hh : IsUnitSpectator K h)
    (hef : ⟪e, f⟫ₘ = 0) (heh : ⟪e, h⟫ₘ = 0) (hfh : ⟪f, h⟫ₘ = 0)
    (hPP : X K.avgMomentum K.avgMomentum = 0) (hee : X e e = 0) : X = 0 := by
  have hPe := hX.apply_avgMomentum_eq_zero he hf hh hef heh hfh
  have hPf := hX.apply_avgMomentum_eq_zero hf he hh (by rw [minkowskiProduct_symm, hef]) hfh heh
  have hPh := hX.apply_avgMomentum_eq_zero hh he hf (by rw [minkowskiProduct_symm, heh])
    (by rw [minkowskiProduct_symm, hfh]) hef
  have hff := hX.apply_self_eq_zero he hf hef hee
  have hhh := hX.apply_self_eq_zero he hh heh hee
  have hef' := hX.apply_eq_zero_of_orthogonal he hf hef
  have heh' := hX.apply_eq_zero_of_orthogonal he hh heh
  have hfh' := hX.apply_eq_zero_of_orthogonal hf hh hfh
  refine bilinMap_eq_zero_of_orthogonal hX.symm ![K.avgMomentum, e, f, h] ?_ ?_ ?_
  · simpa [Fin.forall_fin_succ, he.self, hf.self, hh.self] using
      K.minkowskiProduct_avgMomentum_self_pos.ne'
  · simp [Fin.forall_fin_succ, he.avgMomentum, hf.avgMomentum, hh.avgMomentum, hef, heh, hfh]
  · simp [Fin.forall_fin_succ, hPP, hPe, hPf, hPh, hee, hff, hhh, hef', heh', hfh']

/-- In the forward direction the `(P, P)` and `(e, e)` components fix `A` and `Cbar`. -/
private lemma exists_eq_formFactorSandwich_of_Q2_eq_zero (hX : IsInvariantSandwich K X)
    (hQ : K.Q2 = 0) (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0)
    {a d : ℝ} (ha : X K.avgMomentum K.avgMomentum = (a : ℂ) • (N' * N))
    (hd : X e e = (d : ℂ) • (N' * N)) :
    ∃ A B C Cbar : ℝ, X = formFactorSandwich K A B C Cbar := by
  have hM := T.mass_ne_zero
  have hP0 := K.minkowskiProduct_avgMomentum_self_pos.ne'
  have hΔ : K.delta = 0 := K.delta_eq_zero_iff.mpr (K.Q2_eq_zero_iff.mp hQ)
  -- `Δ = 0` leaves room for a third transverse direction
  obtain ⟨h, hh1, hhP, heh, hfh⟩ := exists_unit_orthogonal K e f
  have hh : IsUnitSpectator K h := ⟨hh1, hhP, by simp [hΔ]⟩
  have hI := isInvariantSandwich_formFactorSandwich (K := K) hX.twiceSpin_eq_one
    (a / (T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ) + d / T.mass) 0 0 (-d / T.mass)
  refine ⟨_, _, _, _, sub_eq_zero.mp
    ((hX.sub hI).eq_zero_of_three_spectators he hf hh hef heh hfh ?_ ?_)⟩
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, formFactorSandwich_avgMomentum_self, ha,
      sub_eq_zero]
    congr 2
    field_simp
    ring
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, formFactorSandwich_spectator_self he, hd,
      sub_eq_zero]
    congr 2
    field_simp
    ring

/-- The linear system that fixes `B`, `C` and `Cbar` off the forward direction from the `(P, P)`,
`(Δ, Δ)` and `(e, e)` components `a`, `b`, `d` and from `r = A + B`; `q` and `t` stand for `P²` and
`Δ²`. -/
private lemma exists_coeff_eq {M q t : ℝ} (hM : M ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) (a b d r : ℝ) :
    ∃ B C Cbar : ℝ, r * M * q - B / M * q ^ 2 - C / M * t * q + Cbar * M * q = a ∧
      Cbar * M * t = b ∧ C / M * t - Cbar * M = d := by
  refine ⟨(r * M * q - d * q - a) * M / q ^ 2, M * (d + b / t) / t, b / (M * t), ?_, ?_, ?_⟩ <;>
    field_simp <;> ring

/-- Off the forward direction the `(P, P)`, `(Δ, Δ)`, `(e, e)` and `(P, e)` components fix the four
coefficients. -/
private lemma exists_eq_formFactorSandwich_of_Q2_ne_zero (hX : IsInvariantSandwich K X)
    (hQ : K.Q2 ≠ 0) (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0)
    {a d : ℝ} (ha : X K.avgMomentum K.avgMomentum = (a : ℂ) • (N' * N))
    (hd : X e e = (d : ℂ) • (N' * N)) :
    ∃ A B C Cbar : ℝ, X = formFactorSandwich K A B C Cbar := by
  have ht := K.minkowskiProduct_delta_self_neg (mt K.Q2_eq_zero_iff.mpr hQ)
  obtain ⟨b, hb⟩ := hX.exists_eq_smul he hf hef (v := K.delta) (w := K.delta)
    (by rw [reflection_of_orthogonal he.delta]) (by rw [reflection_of_orthogonal hf.delta])
  -- the `(P, e)` component is `r = A + B` times that of the vertex with `A = 1`
  obtain ⟨r, hr⟩ := hX.exists_eq_smul_apply_spectator
    (isInvariantSandwich_formFactorSandwich hX.twiceSpin_eq_one 1 0 0 0) he hf hef he.avgMomentum
    hf.avgMomentum he.avgMomentum hf.avgMomentum
    (formFactorSandwich_avgMomentum_spectator_ne_zero he ht)
  obtain ⟨B, C, Cbar, hB, hCbar, hC⟩ := exists_coeff_eq T.mass_ne_zero
    K.minkowskiProduct_avgMomentum_self_pos.ne' ht.ne a b d r
  have hI := isInvariantSandwich_formFactorSandwich (K := K) hX.twiceSpin_eq_one (r - B) B C Cbar
  refine ⟨r - B, B, C, Cbar, sub_eq_zero.mp
    ((hX.sub hI).eq_zero_of_Q2_ne_zero hQ he hf hef ?_ ?_ ?_ ?_)⟩
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, formFactorSandwich_avgMomentum_self, ha,
      sub_add_cancel, hB, sub_self]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, formFactorSandwich_apply_delta_left, hb, hCbar,
      sub_self]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, formFactorSandwich_spectator_self he, hd, hC,
      sub_self]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, formFactorSandwich_avgMomentum_spectator he, hr,
      sub_add_cancel, sub_self]

/-- An invariant sandwiched vertex is the sandwich of a decomposition with real coefficients. -/
private lemma exists_eq_formFactorSandwich (hX : IsInvariantSandwich K X) :
    ∃ A B C Cbar : ℝ, X = formFactorSandwich K A B C Cbar := by
  obtain ⟨e, he1, heP, heΔ, -⟩ := exists_unit_orthogonal K K.delta K.delta
  have he : IsUnitSpectator K e := ⟨he1, heP, heΔ⟩
  obtain ⟨f, hf1, hfP, hfΔ, hef⟩ := exists_unit_orthogonal K K.delta e
  have hf : IsUnitSpectator K f := ⟨hf1, hfP, hfΔ⟩
  obtain ⟨a, ha⟩ := hX.exists_eq_smul he hf hef (v := K.avgMomentum) (w := K.avgMomentum)
    (by rw [reflection_of_orthogonal heP]) (by rw [reflection_of_orthogonal hfP])
  obtain ⟨d, hd⟩ := hX.exists_eq_smul he hf hef (v := e) (w := e)
    (by rw [reflection_self he.self_neg.ne, map_neg, map_neg, LinearMap.neg_apply, neg_neg])
    (by rw [reflection_of_orthogonal hef])
  by_cases hQ : K.Q2 = 0
  · exact hX.exists_eq_formFactorSandwich_of_Q2_eq_zero hQ he hf hef ha hd
  · exact hX.exists_eq_formFactorSandwich_of_Q2_ne_zero hQ he hf hef ha hd

end IsInvariantSandwich

/-! ### Transport between transitions of equal `Q²` -/

/-- Two vertices with the symmetries and with the same sandwich at one transition have the same
sandwich at every transition of the same `Q²`. -/
private lemma HasEnergyMomentumSymmetries.vertexSandwich_eq_of_Q2_eq
    {Γ' : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ : HasEnergyMomentumSymmetries Γ) (hΓ' : HasEnergyMomentumSymmetries Γ')
    {K K' : ElasticKinematics T 3}
    (hQ : K.Q2 = K'.Q2) (h : vertexSandwich K (Γ K) = vertexSandwich K (Γ' K)) :
    vertexSandwich K' (Γ K') = vertexSandwich K' (Γ' K') := by
  induction reflTransGen_reflect_iff_Q2_eq.mpr hQ with
  | refl => exact h
  | @tail K₁ K₂ h₁ h₂ ih =>
    obtain ⟨e, he, rfl⟩ := h₂
    have ih := ih (reflTransGen_reflect_iff_Q2_eq.mp h₁)
    refine LinearMap.ext₂ fun v w => ?_
    have h3 := (hΓ.diracReflection_mul_vertexSandwich he (ρ e v) (ρ e w)).trans
      ((congrArg (fun Z => (-(⟪e, e⟫ₘ : ℂ)) • Z (ρ e v) (ρ e w)) ih).trans
        (hΓ'.diracReflection_mul_vertexSandwich he (ρ e v) (ρ e w)).symm)
    simp only [LinearMap.BilinForm.reflection_reflection_apply] at h3
    have h4 := congrArg (diracReflection e * · * diracReflection e) h3
    simp only [← mul_assoc, diracReflection_mul_self, smul_mul_assoc, one_mul] at h4
    simp only [mul_assoc, diracReflection_mul_self, mul_smul_comm, mul_one] at h4
    have hc : (-(⟪e, e⟫ₘ : ℂ)) ≠ 0 := by simpa using he.ne
    exact smul_right_injective _ hc (smul_right_injective _ hc h4)

end Sandwich

/-! ### Existence of the form factors -/

variable {Γ : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}

/-- **Existence of the spin-half gravitational form factors.** The on-shell matrix elements of a
vertex with the symmetries of the energy-momentum tensor are those of the spin-half decomposition
with real coefficients that depend on the transition only through `Q²`. -/
theorem HasEnergyMomentumSymmetries.exists_forall_diracBilinear_eq_formFactorVertex
    (hΓ : HasEnergyMomentumSymmetries Γ) :
    ∃ A B C Cbar : ℝ≥0 → ℝ, ∀ K v w (ψ' ψ : Fin 4 → ℂ),
      slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ K v w) ψ = diracBilinear ψ'
          (formFactorVertex K (A K.Q2) (B K.Q2) (C K.Q2) (Cbar K.Q2) v w) ψ := by
  -- choose one transition for each momentum transfer, and read the coefficients off there
  obtain ⟨κ, hκ⟩ := (Q2_surjective (T := T) (d := 3) (by norm_num)).hasRightInverse
  choose A B C Cbar h using fun q =>
    (hΓ.isInvariantSandwich (K := κ q)).exists_eq_formFactorSandwich
  refine ⟨A, B, C, Cbar, fun K v w => ?_⟩
  have hK := hΓ.vertexSandwich_eq_of_Q2_eq 
    (hasEnergyMomentumSymmetries_formFactorVertex hΓ.twiceSpin_eq_one A B C Cbar) (hκ K.Q2)
    (by rw [h, hκ, formFactorSandwich_def])
  have hvw := LinearMap.congr_fun₂ hK v w
  rw [vertexSandwich_apply, vertexSandwich_apply] at hvw
  exact (diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero).mp hvw

/-- **The four structures exhaust the symmetric tensors allowed by covariance, parity, hermiticity
and time reversal.** A vertex has the symmetries of the energy-momentum tensor exactly when its
target has spin one half and its on-shell matrix elements are those of the spin-half decomposition
with real functions of `Q²` as coefficients. -/
theorem hasEnergyMomentumSymmetries_iff :
    HasEnergyMomentumSymmetries Γ ↔ T.twiceSpin = 1 ∧
      ∃ A B C Cbar : ℝ≥0 → ℝ, ∀ K v w (ψ' ψ : Fin 4 → ℂ),
      slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ K v w) ψ = diracBilinear ψ'
          (formFactorVertex K (A K.Q2) (B K.Q2) (C K.Q2) (Cbar K.Q2) v w) ψ :=
  ⟨fun hΓ => ⟨hΓ.twiceSpin_eq_one, hΓ.exists_forall_diracBilinear_eq_formFactorVertex⟩,
    fun ⟨hT, A, B, C, Cbar, h⟩ =>
      (hasEnergyMomentumSymmetries_formFactorVertex hT A B C Cbar).congr h⟩

/-- A family of vertices with the symmetries, one for each part of the energy-momentum tensor, has
form factors `F`. For a target of spin one half, as `HasEnergyMomentumSymmetries` requires of each
part, they are the form factors of the family in the sense of `HasFormFactors` as soon as `gffB` and
`gffC` are continuous, which concerns their values at `Q² = 0` as well and does not follow from the
symmetries. -/
theorem exists_formFactors {ι : Type*}
    {Γ : ι → ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ : ∀ a, HasEnergyMomentumSymmetries (Γ a)) :
    ∃ F : FormFactors ι, ∀ a K v w (ψ' ψ : Fin 4 → ℂ),
      slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ a K v w) ψ = diracBilinear ψ' (formFactorVertex K (F.gffA a K.Q2)
          (F.gffB a K.Q2) (F.gffC a K.Q2) (F.gffCbar a K.Q2) v w) ψ := by
  choose A B C Cbar h using fun a => (hΓ a).exists_forall_diracBilinear_eq_formFactorVertex
  exact ⟨⟨A, B, C, Cbar⟩, h⟩

/-- The vertices of a family with spin-half gravitational form factors have the symmetries of the
energy-momentum tensor. -/
theorem HasFormFactors.hasEnergyMomentumSymmetries {ι : Type*}
    {Γ : ι → ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    {F : FormFactors ι}
    (hF : HasFormFactors (fun a K v w ψ' ψ => diracBilinear ψ' (Γ a K v w) ψ) F) (a : ι) :
    HasEnergyMomentumSymmetries (Γ a) :=
  hasEnergyMomentumSymmetries_iff.mpr
    ⟨hF.twiceSpin_eq_one, F.gffA a, F.gffB a, F.gffC a, F.gffCbar a,
    fun K v w _ _ hψ' hψ => hF.apply_eq a K v w hψ' hψ⟩

end SpinHalf

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani
