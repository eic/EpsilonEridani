/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Covariance
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.IdempotentCommutant
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Existence of the gravitational form factors of a spin-half target

A family of vertices with the symmetries of the energy-momentum tensor
(`SpinHalf.IsCovariantVertex`: symmetry, Lorentz covariance and parity, hermiticity, and time
reversal) has between on-shell spinors the matrix elements of the decomposition
`SpinHalf.formFactorVertex`, with four real coefficients that depend on the transition only through
`Q²` (`SpinHalf.IsCovariantVertex.exists_eq_formFactorVertex`). Since the decomposition has these
symmetries, this characterises them (`SpinHalf.isCovariantVertex_iff`): the four structures exhaust
the symmetric tensors that the symmetries allow. For a family of parts the coefficients form a
`SpinHalf.FormFactors` (`SpinHalf.exists_formFactors`).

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

/-- The symmetries at one transition of the sandwich `X = N' Γ N` of a covariant vertex: `left` and
`right` express that it is a sandwich, `mul_reflection` is covariance under the reflections that fix
both momenta, `swap` combines hermiticity with the reflection in `Δ`, which exchanges them, and
`conj` is the space-time reflection. -/
private structure IsInvariantSandwich
    (X : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  symm : ∀ v w, X v w = X w v
  left : ∀ v w, N' * X v w = (2 * (T.mass : ℂ)) • X v w
  right : ∀ v w, X v w * N = (2 * (T.mass : ℂ)) • X v w
  mul_reflection : ∀ (e : Vector 3), ⟪e, e⟫ₘ < 0 → ⟪K.avgMomentum, e⟫ₘ = 0 → ⟪K.delta, e⟫ₘ = 0 →
    ∀ v w, X v w * diracReflection e = diracReflection e * X (ρ e v) (ρ e w)
  swap : ⟪K.delta, K.delta⟫ₘ < 0 → ∀ v w, diracReflection K.delta *
    diracBar (X (ρ K.delta v) (ρ K.delta w)) * diracReflection K.delta =
      (-(⟪K.delta, K.delta⟫ₘ : ℂ)) • X v w
  conj : ∀ v w, spaceTimeReflectionConj (X v w) = X v w

/-- The sandwich of a vertex between the mass-shell numerators. -/
private def sandwich (Γ : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) :
    Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  Γ.compr₂ (LinearMap.mulLeftRight ℝ (N', N))

private lemma sandwich_apply (Γ : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)
    (v w : Vector 3) : sandwich K Γ v w = N' * Γ v w * N := rfl

variable {K}
variable {Γ : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}

/-- Reflection covariance of the sandwiched vertex. -/
private lemma IsCovariantVertex.diracReflection_mul_sandwich (hΓ : IsCovariantVertex Γ)
    {e : Vector 3} (he : ⟪e, e⟫ₘ < 0) (v w : Vector 3) :
    diracReflection e * sandwich (K.reflect e he) (Γ (K.reflect e he)) (ρ e v) (ρ e w) *
      diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • sandwich K (Γ K) v w := by
  have h := (diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero
    (A := diracReflection e * Γ (K.reflect e he) (ρ e v) (ρ e w) * diracReflection e)
    (B := (-(⟪e, e⟫ₘ : ℂ)) • Γ K v w)).mpr fun ψ' ψ hψ' hψ => by
      rw [diracBilinear_smul, ← hΓ.reflect K e he v w ψ' ψ hψ' hψ, diracBilinear_mulVec_left,
        diracBilinear_mulVec_right, diracBar_diracReflection]
  have hN (p : Vector 3) : diracReflection e * diracMassShellNumerator (ρ e p) T.mass =
      diracMassShellNumerator p T.mass * diracReflection e := by
    rw [diracReflection_mul_diracMassShellNumerator he.ne,
      LinearMap.BilinForm.reflection_reflection_apply]
  rw [mul_smul_comm, smul_mul_assoc] at h
  rw [sandwich_apply, sandwich_apply, ← h, p_reflect, pPrime_reflect]
  simp only [← mul_assoc, hN]
  simp only [mul_assoc, diracReflection_mul_diracMassShellNumerator he.ne]

private lemma IsCovariantVertex.isInvariantSandwich (hΓ : IsCovariantVertex Γ) :
    IsInvariantSandwich K (sandwich K (Γ K)) where
  symm v w := diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self fun ψ' ψ hψ' hψ => hΓ.symm K v w ψ' ψ hψ' hψ
  left v w := by
    rw [sandwich_apply, ← mul_assoc, ← mul_assoc,
      diracMassShellNumerator_mul_self K.minkowskiProduct_pPrime_self, smul_mul_assoc,
      smul_mul_assoc]
  right v w := by
    rw [sandwich_apply, mul_assoc, diracMassShellNumerator_mul_self K.minkowskiProduct_p_self,
      mul_smul_comm]
  mul_reflection e he hP hΔ v w := by
    have h := congrArg (· * diracReflection e) (hΓ.diracReflection_mul_sandwich (K := K) he v w)
    simp only [K.reflect_eq_self _ hP hΔ, mul_assoc _ (diracReflection e) (diracReflection e),
      diracReflection_mul_self, mul_smul_comm, mul_one, smul_mul_assoc] at h
    exact (smul_right_injective _ (by simpa using he.ne) h).symm
  swap hΔ v w := by
    rw [← hΓ.diracReflection_mul_sandwich (K := K) hΔ v w, K.reflect_delta hΔ]
    congr 2
    rw [sandwich_apply, sandwich_apply, diracBar_mul, diracBar_mul,
      diracBar_diracMassShellNumerator, diracBar_diracMassShellNumerator, toOnShellPair_swap,
      p_swap, pPrime_swap, ← mul_assoc]
    refine diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq K.minkowskiProduct_pPrime_self
      K.minkowskiProduct_p_self fun ψ ψ' hψ hψ' => ?_
    rw [hΓ.hermitian K _ _ ψ' ψ hψ' hψ, star_diracBilinear]
  conj v w := by
    rw [sandwich_apply, spaceTimeReflectionConj_mul, spaceTimeReflectionConj_mul,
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
  have hcomm {a : Vector 3} (ha : ⟪a, a⟫ₘ = -1) (hap : ⟪a, K.p⟫ₘ = 0) :
      Commute N (diracReflection a) :=
    commute_diracMassShellNumerator_diracReflection (by rw [ha]; norm_num) hap _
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
    ((hcomm he hpe).smul_left _) ((hcomm hf hpf).smul_left _) (A := N * X)
    (by
      rw [Commute, SemiconjBy, mul_smul_comm, mul_assoc, hr, smul_mul_assoc, ← mul_assoc, hN,
        mul_smul_comm, smul_mul_assoc])
    ((hcomm he hpe).mul_left hXe) ((hcomm hf hpf).mul_left hXf)
  rw [mul_smul_comm, mul_assoc, hr, mul_smul_comm, smul_smul, inv_mul_cancel₀ hM, one_smul] at hc
  -- `N' N N' = (2 p·p' + 2 M²) N'`, a positive multiple
  have hκ : N' * N * N' = ((2 * ⟪K.pPrime, K.p⟫ₘ + 2 * T.mass ^ 2 : ℝ) : ℂ) • N' := by
    have h1 := diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator_self
      K.minkowskiProduct_pPrime_self K.p
    rw [diracMassShellNumerator_def K.p, mul_add, add_mul, h1, mul_smul_comm, mul_one,
      smul_mul_assoc, diracMassShellNumerator_mul_self K.minkowskiProduct_pPrime_self]
    push_cast
    module
  have hκ0 : ((2 * ⟪K.pPrime, K.p⟫ₘ + 2 * T.mass ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have h := K.sq_mass_le_minkowskiProduct_p_pPrime
    rw [minkowskiProduct_symm] at h
    have := T.mass_pos
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [pow_pos this 2])
  refine ⟨((2 * ⟪K.pPrime, K.p⟫ₘ + 2 * T.mass ^ 2 : ℝ) : ℂ)⁻¹ * (c * (2 * (T.mass : ℂ))⁻¹), ?_⟩
  have h2 : N' * (N * X) = ((2 * ⟪K.pPrime, K.p⟫ₘ + 2 * T.mass ^ 2 : ℝ) : ℂ) • X := by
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

private lemma IsUnitSpectator.p {e : Vector 3} (he : IsUnitSpectator K e) : ⟪e, K.p⟫ₘ = 0 := by
  rw [minkowskiProduct_symm]
  exact K.minkowskiProduct_p_eq_zero_of_spectator he.avgMomentum he.delta

private lemma IsUnitSpectator.pPrime {e : Vector 3} (he : IsUnitSpectator K e) :
    ⟪e, K.pPrime⟫ₘ = 0 := by
  rw [minkowskiProduct_symm]
  exact K.minkowskiProduct_pPrime_eq_zero_of_spectator he.avgMomentum he.delta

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

/-- A symmetric bilinear map that vanishes on four orthogonal non-null vectors vanishes. -/
private lemma eq_zero_of_orthogonal {D : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ v w, D v w = D w v) (u : Fin 4 → Vector 3) (hu0 : ∀ i, ⟪u i, u i⟫ₘ ≠ 0)
    (hu : ∀ i j, i < j → ⟪u i, u j⟫ₘ = 0) (h : ∀ i j, i ≤ j → D (u i) (u j) = 0) : D = 0 := by
  have hli : LinearIndependent ℝ u :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := η)
      (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => hij.lt_or_gt.elim (hu i j) fun hji =>
        (minkowskiProduct_symm _ _).trans (hu j i hji)) hu0
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Vector.finrank_eq])
  have hb (i : Fin 4) : b i = u i := by simp [b]
  refine b.ext fun i => b.ext fun j => ?_
  rw [hb, hb, LinearMap.zero_apply, LinearMap.zero_apply]
  exact (le_total i j).elim (h i j) fun hji => (hD _ _).trans (h j i hji)

private lemma eq_zero_of_diracReflection_mul_eq_zero {a : Vector 3} (ha : ⟪a, a⟫ₘ ≠ 0)
    {Y : Matrix (Fin 4) (Fin 4) ℂ} (h : diracReflection a * Y = 0) : Y = 0 := by
  have h' := congrArg (diracReflection a * ·) h
  simp only [← mul_assoc, diracReflection_mul_self, smul_mul_assoc, one_mul, mul_zero] at h'
  exact (smul_eq_zero.mp h').resolve_left (by simpa using ha)

/-- A PT-invariant multiple of a non-zero PT-invariant matrix is a real multiple. -/
private lemma exists_real_smul {Y Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ0 : Z ≠ 0)
    (hZ : spaceTimeReflectionConj Z = Z) (hY : spaceTimeReflectionConj Y = Y)
    (h : ∃ c : ℂ, Y = c • Z) : ∃ r : ℝ, Y = (r : ℂ) • Z := by
  obtain ⟨c, rfl⟩ := h
  rw [map_smulₛₗ, hZ] at hY
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp (smul_left_injective ℂ hZ0 hY)
  exact ⟨r, rfl⟩

/-! ### Components of the decomposition -/

private lemma sandwich_formFactorVertex_apply (A B C Cbar : ℝ) (v w : Vector 3) :
    sandwich K (formFactorVertex K A B C Cbar) v w = formFactorSandwich K A B C Cbar v w := by
  rw [sandwich_apply, formFactorSandwich_apply]

private lemma isInvariantSandwich_formFactorVertex (A B C Cbar : ℝ) :
    IsInvariantSandwich K (sandwich K (formFactorVertex K A B C Cbar)) :=
  (isCovariantVertex_formFactorVertex (T := T) (fun _ => A) (fun _ => B) (fun _ => C)
    fun _ => Cbar).isInvariantSandwich

private lemma sandwich_formFactorVertex_avgMomentum_self (A B C Cbar : ℝ) :
    sandwich K (formFactorVertex K A B C Cbar) K.avgMomentum K.avgMomentum =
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
  rw [sandwich_formFactorVertex_apply, formFactorSandwich_eq_gordon, hP,
    minkowskiProduct_symm K.delta, K.minkowskiProduct_avgMomentum_delta_eq_zero,
    K.minkowskiProduct_delta_self_eq]
  push_cast
  module

private lemma sandwich_formFactorVertex_delta_self (A B C Cbar : ℝ) :
    sandwich K (formFactorVertex K A B C Cbar) K.delta K.delta =
      ((Cbar * T.mass * ⟪K.delta, K.delta⟫ₘ : ℝ) : ℂ) • (N' * N) := by
  rw [sandwich_formFactorVertex_apply, formFactorSandwich_apply_delta_left]

private lemma sandwich_formFactorVertex_apply_self {e : Vector 3} (he : IsUnitSpectator K e)
    (A B C Cbar : ℝ) :
    sandwich K (formFactorVertex K A B C Cbar) e e =
      ((C / T.mass * ⟪K.delta, K.delta⟫ₘ - Cbar * T.mass : ℝ) : ℂ) • (N' * N) := by
  rw [sandwich_formFactorVertex_apply, formFactorSandwich_eq_gordon, he.avgMomentum, he.delta,
    he.self, K.minkowskiProduct_delta_self_eq]
  push_cast
  module

private lemma sandwich_formFactorVertex_avgMomentum {e : Vector 3} (he : IsUnitSpectator K e)
    (A B C Cbar : ℝ) :
    sandwich K (formFactorVertex K A B C Cbar) K.avgMomentum e =
      ((A + B : ℝ) : ℂ) • sandwich K (formFactorVertex K 1 0 0 0) K.avgMomentum e := by
  simp only [sandwich_formFactorVertex_apply, formFactorSandwich_eq_gordon, he.avgMomentum,
    he.delta, minkowskiProduct_symm K.delta, K.minkowskiProduct_avgMomentum_delta_eq_zero]
  push_cast
  module

private lemma sandwich_formFactorVertex_avgMomentum_ne_zero {e : Vector 3}
    (he : IsUnitSpectator K e) (ht : ⟪K.delta, K.delta⟫ₘ < 0) :
    sandwich K (formFactorVertex K 1 0 0 0) K.avgMomentum e ≠ 0 := by
  intro h
  have h' := trace_slash_mul_formFactorSandwich_of_spectator K he.avgMomentum he.delta 1 0 0 0
  rw [← sandwich_formFactorVertex_apply, h, mul_zero, trace_zero, he.self,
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
  eq_zero_of_diracReflection_mul_eq_zero ha.ne <| by
    rw [← hX.mul_reflection a ha hP hΔ v w, h, zero_mul]

private lemma commute_diracReflection (hX : IsInvariantSandwich K X) (he : IsUnitSpectator K e)
    {v w : Vector 3} (h : X (ρ e v) (ρ e w) = X v w) : Commute (X v w) (diracReflection e) := by
  have h' := hX.mul_reflection e (by rw [he.self]; norm_num) he.avgMomentum he.delta v w
  rwa [h] at h'

private lemma sandwich_one_ne_zero : N' * N ≠ 0 :=
  diracMassShellNumerator_mul_diracMassShellNumerator_ne_zero
    K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self (by
      rw [← K.delta_def, K.minkowskiProduct_delta_self_eq]
      exact (K.tMom_nonpos.trans_lt (pow_pos (add_pos T.mass_pos T.mass_pos) 2)).ne)

/-- Components fixed by two reflections are real multiples of the sandwiched identity. -/
private lemma exists_eq_smul (hX : IsInvariantSandwich K X) (he : IsUnitSpectator K e)
    (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) {v w : Vector 3}
    (h1 : X (ρ e v) (ρ e w) = X v w) (h2 : X (ρ f v) (ρ f w) = X v w) :
    ∃ r : ℝ, X v w = (r : ℂ) • (N' * N) :=
  exists_real_smul sandwich_one_ne_zero (by simp) (hX.conj v w) <|
    exists_eq_smul_of_commute he.self hf.self hef he.p hf.p (hX.left v w)
      (hX.right v w) (hX.commute_diracReflection he h1) (hX.commute_diracReflection hf h2)

private lemma reflection_self (he : IsUnitSpectator K e) : ρ e e = -e :=
  LinearMap.BilinForm.reflection_apply_self η e (by
    rw [ContinuousLinearMap.toBilinForm_apply, he.self]; norm_num)

private lemma reflection_of_orthogonal {v : Vector 3} (h : ⟪v, e⟫ₘ = 0) : ρ e v = v :=
  LinearMap.BilinForm.reflection_apply_of_orthogonal η e v (by
    rw [ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_symm, h])

/-- The mixed component with one index along `e`, times the spin matrix of the reflection in the
other transverse direction, is a multiple of the sandwiched identity. -/
private lemma exists_mul_diracReflection_eq_smul (hX : IsInvariantSandwich K X)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) {v : Vector 3}
    (hve : ⟪v, e⟫ₘ = 0) (hvf : ⟪v, f⟫ₘ = 0) :
    ∃ c : ℂ, X v e * diracReflection f = c • (N' * N) := by
  have hN : diracReflection f * N = N * diracReflection f :=
    (commute_diracMassShellNumerator_diracReflection (by rw [hf.self]; norm_num) hf.p _).eq.symm
  have h1 := hX.mul_reflection e (by rw [he.self]; norm_num) he.avgMomentum he.delta v e
  rw [reflection_self he, reflection_of_orthogonal hve, map_neg, mul_neg] at h1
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
  have hcancel (Z : Matrix (Fin 4) (Fin 4) ℂ) :
      Z * diracReflection f * diracReflection f = Z := by
    rw [mul_assoc, diracReflection_mul_self, hf.self]
    simp
  have hc0 : c' ≠ 0 := by
    rintro rfl
    apply hY0
    rw [← hcancel (Y w e), hc', zero_smul, zero_mul]
  refine exists_real_smul hY0 (hY.conj w e) (hX.conj v e) ⟨c / c', ?_⟩
  rw [← hcancel (X v e), ← hcancel (Y w e), hc, hc', smul_mul_assoc, smul_mul_assoc, smul_smul,
    div_mul_cancel₀ _ hc0]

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
  have h : η e e = η f f := he.self.trans hf.self.symm
  have hne : η (e - f) (e - f) ≠ 0 := (sub_self_neg he hf hef).ne
  ⟨LinearMap.BilinForm.reflection_sub_apply_left η isSymm_toBilinForm_minkowskiProduct h hne,
    LinearMap.BilinForm.reflection_sub_apply_right η isSymm_toBilinForm_minkowskiProduct h hne⟩

/-- Vanishing is preserved by the exchange of two orthogonal unit spectators. -/
private lemma map_reflection_sub_eq_zero (hX : IsInvariantSandwich K X) (he : IsUnitSpectator K e)
    (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) {v w : Vector 3} (h : X v w = 0) :
    X (ρ (e - f) v) (ρ (e - f) w) = 0 :=
  hX.map_reflection_eq_zero (sub_self_neg he hf hef)
    (by rw [map_sub, he.avgMomentum, hf.avgMomentum, sub_zero])
    (by rw [map_sub, he.delta, hf.delta, sub_zero]) h

/-- If one diagonal transverse component vanishes, so does every other. -/
private lemma apply_self_eq_zero (hX : IsInvariantSandwich K X)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0)
    (h : X e e = 0) : X f f = 0 := by
  simpa only [(reflection_sub he hf hef).1] using hX.map_reflection_sub_eq_zero he hf hef h

/-- The component along two orthogonal transverse directions vanishes. -/
private lemma apply_eq_zero_of_orthogonal (hX : IsInvariantSandwich K X)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0) : X e f = 0 := by
  have h1 := hX.mul_reflection e (by rw [he.self]; norm_num) he.avgMomentum he.delta e f
  have h2 := hX.mul_reflection f (by rw [hf.self]; norm_num) hf.avgMomentum hf.delta e f
  have h3 := hX.mul_reflection (e - f) (sub_self_neg he hf hef)
    (by rw [map_sub, he.avgMomentum, hf.avgMomentum, sub_zero])
    (by rw [map_sub, he.delta, hf.delta, sub_zero]) e f
  rw [reflection_self he, reflection_of_orthogonal (by rw [minkowskiProduct_symm, hef]),
    map_neg, LinearMap.neg_apply, mul_neg] at h1
  rw [reflection_self hf, reflection_of_orthogonal hef, map_neg, mul_neg] at h2
  -- the reflection in `e - f` exchanges `e` and `f`, and the tensor is symmetric
  rw [(reflection_sub he hf hef).1, (reflection_sub he hf hef).2, hX.symm f e,
    diracReflection_sub, mul_sub, h1, h2] at h3
  refine eq_zero_of_diracReflection_mul_eq_zero (a := e - f) (sub_self_neg he hf hef).ne ?_
  rw [diracReflection_sub]
  have h4 : (2 : ℂ) • ((diracReflection e - diracReflection f) * X e f) = 0 := by
    rw [two_smul]
    nth_rw 1 [← h3]
    rw [sub_mul]
    abel
  exact (smul_eq_zero.mp h4).resolve_left two_ne_zero

/-- **Off the forward direction** an invariant sandwiched vertex with vanishing `(P, P)`, `(Δ, Δ)`,
`(e, e)` and `(P, e)` components vanishes. -/
private lemma eq_zero_of_Q2_ne_zero (hX : IsInvariantSandwich K X) (hQ : K.Q2 ≠ 0)
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hef : ⟪e, f⟫ₘ = 0)
    (hPP : X K.avgMomentum K.avgMomentum = 0) (hΔΔ : X K.delta K.delta = 0) (hee : X e e = 0)
    (hPe : X K.avgMomentum e = 0) : X = 0 := by
  have ht : ⟪K.delta, K.delta⟫ₘ < 0 := by
    rw [K.minkowskiProduct_delta_self_eq]
    exact lt_of_le_of_ne K.tMom_nonpos fun h => hQ (K.Q2_eq_zero_iff.mpr (K.tMom_eq_zero_iff.mp h))
  have hRP : ρ K.delta K.avgMomentum = K.avgMomentum :=
    reflection_of_orthogonal (by simp)
  have hRΔ : ρ K.delta K.delta = -K.delta :=
    LinearMap.BilinForm.reflection_apply_self η _ ht.ne
  have hRe : ρ K.delta e = e :=
    reflection_of_orthogonal (by rw [minkowskiProduct_symm, he.delta])
  -- hermiticity with the reflection in `Δ` removes the components odd in `Δ`
  have hI := isInvariantSandwich_formFactorVertex (K := K) 0 0 0 1
  have hIe := sandwich_formFactorVertex_apply_self he 0 0 0 1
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
    have hA := isInvariantSandwich_formFactorVertex (K := K) 1 0 0 0
    obtain ⟨r, hr⟩ := hX.exists_eq_smul_apply_spectator hA he hf hef he.delta hf.delta
      he.avgMomentum hf.avgMomentum (sandwich_formFactorVertex_avgMomentum_ne_zero he ht)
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
  refine eq_zero_of_orthogonal hX.symm ![K.avgMomentum, K.delta, e, f] ?_ ?_ ?_
  · simpa [Fin.forall_fin_succ, he.self, hf.self] using
      And.intro K.minkowskiProduct_avgMomentum_self_pos.ne' ht.ne
  · simp [Fin.forall_fin_succ, he.avgMomentum, hf.avgMomentum, he.delta, hf.delta, hef]
  · simp [Fin.forall_fin_succ, hPP, hPΔ, hPe, hPf, hΔΔ, hΔe, hΔf, hee, hff, hef']

/-- **In the forward direction** an invariant sandwiched vertex with vanishing `(P, P)` and `(e, e)`
components vanishes. -/
private lemma eq_zero_of_three_spectators (hX : IsInvariantSandwich K X) {h : Vector 3}
    (he : IsUnitSpectator K e) (hf : IsUnitSpectator K f) (hh : IsUnitSpectator K h)
    (hef : ⟪e, f⟫ₘ = 0) (heh : ⟪e, h⟫ₘ = 0) (hfh : ⟪f, h⟫ₘ = 0)
    (hPP : X K.avgMomentum K.avgMomentum = 0) (hee : X e e = 0) : X = 0 := by
  have hPv {a b c : Vector 3} (ha : IsUnitSpectator K a) (hb : IsUnitSpectator K b)
      (hc : IsUnitSpectator K c) (hab : ⟪a, b⟫ₘ = 0) (hac : ⟪a, c⟫ₘ = 0) (hbc : ⟪b, c⟫ₘ = 0) :
      X K.avgMomentum a = 0 := by
    -- `X P a U_b` is a multiple of `N' N`; `U_c` commutes with `X P a` and `N' N` but
    -- anticommutes with `U_b`
    obtain ⟨z, hz⟩ := hX.exists_mul_diracReflection_eq_smul ha hb hab ha.avgMomentum hb.avgMomentum
    have hXc := hX.commute_diracReflection hc (v := K.avgMomentum) (w := a)
      (by rw [reflection_of_orthogonal hc.avgMomentum, reflection_of_orthogonal hac])
    have hIc : Commute (N' * N) (diracReflection c) :=
      (commute_diracMassShellNumerator_diracReflection (by rw [hc.self]; norm_num)
        hc.pPrime _).mul_left
        (commute_diracMassShellNumerator_diracReflection (by rw [hc.self]; norm_num) hc.p _)
    have h1 : X K.avgMomentum a * diracReflection b * diracReflection c =
        -(diracReflection c * (X K.avgMomentum a * diracReflection b)) := by
      rw [mul_assoc, diracReflection_mul_diracReflection_of_orthogonal hbc, mul_neg, ← mul_assoc,
        hXc.eq, mul_assoc]
    rw [hz, smul_mul_assoc, mul_smul_comm, hIc.eq, ← mul_smul_comm] at h1
    have h2 : diracReflection c * (z • (N' * N)) = 0 := by
      have h4 : (2 : ℂ) • (diracReflection c * (z • (N' * N))) = 0 := by
        rw [two_smul]
        nth_rw 1 [h1]
        rw [mul_smul_comm, neg_add_cancel]
      exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
    have h3 := eq_zero_of_diracReflection_mul_eq_zero (by rw [hc.self]; norm_num) h2
    rw [← hz] at h3
    have h5 := congrArg (· * diracReflection b) h3
    simpa [mul_assoc, hb.self] using h5
  have hPe := hPv he hf hh hef heh hfh
  have hPf := hPv hf he hh (by rw [minkowskiProduct_symm, hef]) hfh heh
  have hPh := hPv hh he hf (by rw [minkowskiProduct_symm, heh])
    (by rw [minkowskiProduct_symm, hfh]) hef
  have hff := hX.apply_self_eq_zero he hf hef hee
  have hhh := hX.apply_self_eq_zero he hh heh hee
  have hef' := hX.apply_eq_zero_of_orthogonal he hf hef
  have heh' := hX.apply_eq_zero_of_orthogonal he hh heh
  have hfh' := hX.apply_eq_zero_of_orthogonal hf hh hfh
  refine eq_zero_of_orthogonal hX.symm ![K.avgMomentum, e, f, h] ?_ ?_ ?_
  · simpa [Fin.forall_fin_succ, he.self, hf.self, hh.self] using
      K.minkowskiProduct_avgMomentum_self_pos.ne'
  · simp [Fin.forall_fin_succ, he.avgMomentum, hf.avgMomentum, hh.avgMomentum, hef, heh, hfh]
  · simp [Fin.forall_fin_succ, hPP, hPe, hPf, hPh, hee, hff, hhh, hef', heh', hfh']

/-- An invariant sandwiched vertex is the sandwich of a decomposition with real coefficients. -/
private lemma exists_eq_formFactorVertex (hX : IsInvariantSandwich K X) :
    ∃ A B C Cbar : ℝ, X = sandwich K (formFactorVertex K A B C Cbar) := by
  have hM := T.mass_ne_zero
  have hP0 := K.minkowskiProduct_avgMomentum_self_pos.ne'
  obtain ⟨e, he1, heP, heΔ, -⟩ := exists_unit_orthogonal K K.delta K.delta
  have he : IsUnitSpectator K e := ⟨he1, heP, heΔ⟩
  obtain ⟨f, hf1, hfP, hfΔ, hef⟩ := exists_unit_orthogonal K K.delta e
  have hf : IsUnitSpectator K f := ⟨hf1, hfP, hfΔ⟩
  obtain ⟨a, ha⟩ := hX.exists_eq_smul he hf hef (v := K.avgMomentum) (w := K.avgMomentum)
    (by rw [reflection_of_orthogonal heP]) (by rw [reflection_of_orthogonal hfP])
  obtain ⟨d, hd⟩ := hX.exists_eq_smul he hf hef (v := e) (w := e)
    (by rw [reflection_self he, map_neg, map_neg, LinearMap.neg_apply, neg_neg])
    (by rw [reflection_of_orthogonal hef])
  by_cases hQ : K.Q2 = 0
  · have hΔ : K.delta = 0 := K.delta_eq_zero_iff.mpr (K.Q2_eq_zero_iff.mp hQ)
    obtain ⟨h, hh1, hhP, heh, hfh⟩ := exists_unit_orthogonal K e f
    have hh : IsUnitSpectator K h := ⟨hh1, hhP, by simp [hΔ]⟩
    refine ⟨a / (T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ) + d / T.mass, 0, 0, -d / T.mass,
      sub_eq_zero.mp
        ((hX.sub (isInvariantSandwich_formFactorVertex _ _ _ _)).eq_zero_of_three_spectators
          he hf hh hef heh hfh ?_ ?_)⟩
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, sandwich_formFactorVertex_avgMomentum_self, ha,
        ← sub_smul, ← Complex.ofReal_sub]
      convert zero_smul ℂ (N' * N)
      rw [Complex.ofReal_eq_zero]
      field_simp
      ring
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, sandwich_formFactorVertex_apply_self he, hd,
        ← sub_smul, ← Complex.ofReal_sub]
      convert zero_smul ℂ (N' * N)
      rw [Complex.ofReal_eq_zero]
      field_simp
      ring
  · have ht : ⟪K.delta, K.delta⟫ₘ < 0 := by
      rw [K.minkowskiProduct_delta_self_eq]
      exact lt_of_le_of_ne K.tMom_nonpos
        fun h => hQ (K.Q2_eq_zero_iff.mpr (K.tMom_eq_zero_iff.mp h))
    have ht0 := ht.ne
    obtain ⟨b, hb⟩ := hX.exists_eq_smul he hf hef (v := K.delta) (w := K.delta)
      (by rw [reflection_of_orthogonal heΔ]) (by rw [reflection_of_orthogonal hfΔ])
    obtain ⟨r, hr⟩ := hX.exists_eq_smul_apply_spectator
      (isInvariantSandwich_formFactorVertex 1 0 0 0) he hf hef heP hfP heP hfP
      (sandwich_formFactorVertex_avgMomentum_ne_zero he ht)
    obtain ⟨Cbar, hCbar⟩ : ∃ Cbar, Cbar * T.mass * ⟪K.delta, K.delta⟫ₘ = b :=
      ⟨b / (T.mass * ⟪K.delta, K.delta⟫ₘ), by field_simp⟩
    obtain ⟨C, hC⟩ : ∃ C, C / T.mass * ⟪K.delta, K.delta⟫ₘ - Cbar * T.mass = d :=
      ⟨T.mass * (d + Cbar * T.mass) / ⟪K.delta, K.delta⟫ₘ, by field_simp; ring⟩
    obtain ⟨B, hB⟩ : ∃ B, r * T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ
        - B / T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ ^ 2
        - C / T.mass * ⟪K.delta, K.delta⟫ₘ * ⟪K.avgMomentum, K.avgMomentum⟫ₘ
        + Cbar * T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ = a :=
      ⟨(r * T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ
        - C / T.mass * ⟪K.delta, K.delta⟫ₘ * ⟪K.avgMomentum, K.avgMomentum⟫ₘ
        + Cbar * T.mass * ⟪K.avgMomentum, K.avgMomentum⟫ₘ - a) * T.mass /
          ⟪K.avgMomentum, K.avgMomentum⟫ₘ ^ 2, by
        rw [div_div, div_mul_eq_mul_div, mul_comm (⟪K.avgMomentum, K.avgMomentum⟫ₘ ^ 2),
          mul_div_mul_right _ _ (pow_ne_zero 2 hP0), mul_div_cancel_right₀ _ hM]
        ring⟩
    refine ⟨r - B, B, C, Cbar, sub_eq_zero.mp
      ((hX.sub (isInvariantSandwich_formFactorVertex _ _ _ _)).eq_zero_of_Q2_ne_zero
        hQ he hf hef ?_ ?_ ?_ ?_)⟩
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, sandwich_formFactorVertex_avgMomentum_self, ha,
        sub_add_cancel, hB, sub_self]
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, sandwich_formFactorVertex_delta_self, hb, hCbar,
        sub_self]
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, sandwich_formFactorVertex_apply_self he, hd, hC,
        sub_self]
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, sandwich_formFactorVertex_avgMomentum he, hr,
        sub_add_cancel, sub_self]

end IsInvariantSandwich

/-! ### Transport between transitions of equal `Q²` -/

/-- Two covariant vertices with the same sandwich at one transition have the same sandwich at every
transition of the same `Q²`. -/
private lemma IsCovariantVertex.sandwich_eq_of_Q2_eq
    {Γ' : ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ : IsCovariantVertex Γ) (hΓ' : IsCovariantVertex Γ') {K K' : ElasticKinematics T 3}
    (hQ : K.Q2 = K'.Q2) (h : sandwich K (Γ K) = sandwich K (Γ' K)) :
    sandwich K' (Γ K') = sandwich K' (Γ' K') := by
  induction reflTransGen_reflect_iff_Q2_eq.mpr hQ with
  | refl => exact h
  | @tail K₁ K₂ h₁ h₂ ih =>
    obtain ⟨e, he, rfl⟩ := h₂
    have ih := ih (reflTransGen_reflect_iff_Q2_eq.mp h₁)
    refine LinearMap.ext₂ fun v w => ?_
    have h3 := (hΓ.diracReflection_mul_sandwich he (ρ e v) (ρ e w)).trans
      ((congrArg (fun Z => (-(⟪e, e⟫ₘ : ℂ)) • Z (ρ e v) (ρ e w)) ih).trans
        (hΓ'.diracReflection_mul_sandwich he (ρ e v) (ρ e w)).symm)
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
theorem IsCovariantVertex.exists_eq_formFactorVertex (hΓ : IsCovariantVertex Γ) :
    ∃ A B C Cbar : ℝ≥0 → ℝ, ∀ K v w (ψ' ψ : Fin 4 → ℂ),
      slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ K v w) ψ = diracBilinear ψ'
          (formFactorVertex K (A K.Q2) (B K.Q2) (C K.Q2) (Cbar K.Q2) v w) ψ := by
  -- choose one transition for each momentum transfer, and read the coefficients off there
  obtain ⟨κ, hκ⟩ := (Q2_surjective (T := T) (d := 3) (by norm_num)).hasRightInverse
  choose A B C Cbar h using fun q =>
    (hΓ.isInvariantSandwich (K := κ q)).exists_eq_formFactorVertex
  refine ⟨A, B, C, Cbar, fun K v w => ?_⟩
  have hK := hΓ.sandwich_eq_of_Q2_eq (isCovariantVertex_formFactorVertex A B C Cbar) (hκ K.Q2)
    (by rw [h, hκ])
  exact (diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self T.mass_ne_zero).mp (LinearMap.congr_fun₂ hK v w)

/-- **The four structures exhaust the symmetric tensors allowed by covariance, parity, hermiticity
and time reversal.** A vertex has the symmetries of the energy-momentum tensor exactly when its
on-shell matrix elements are those of the spin-half decomposition with real functions of `Q²` as
coefficients. -/
theorem isCovariantVertex_iff :
    IsCovariantVertex Γ ↔ ∃ A B C Cbar : ℝ≥0 → ℝ, ∀ K v w (ψ' ψ : Fin 4 → ℂ),
      slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ K v w) ψ = diracBilinear ψ'
          (formFactorVertex K (A K.Q2) (B K.Q2) (C K.Q2) (Cbar K.Q2) v w) ψ :=
  ⟨fun hΓ => hΓ.exists_eq_formFactorVertex, fun ⟨A, B, C, Cbar, h⟩ =>
    (isCovariantVertex_formFactorVertex A B C Cbar).congr h⟩

/-- A family of covariant vertices, one for each part of the energy-momentum tensor, has form
factors `F`. They are the form factors of the family in the sense of `HasFormFactors` as soon as
`gffB` and `gffC` are continuous, which concerns their values at `Q² = 0` as well and does not
follow from the symmetries. -/
theorem exists_formFactors {ι : Type*}
    {Γ : ι → ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ : ∀ a, IsCovariantVertex (Γ a)) :
    ∃ F : FormFactors ι, ∀ a K v w (ψ' ψ : Fin 4 → ℂ),
      slash K.pPrime *ᵥ ψ' = (T.mass : ℂ) • ψ' → slash K.p *ᵥ ψ = (T.mass : ℂ) • ψ →
        diracBilinear ψ' (Γ a K v w) ψ = diracBilinear ψ' (formFactorVertex K (F.gffA a K.Q2)
          (F.gffB a K.Q2) (F.gffC a K.Q2) (F.gffCbar a K.Q2) v w) ψ := by
  choose A B C Cbar h using fun a => (hΓ a).exists_eq_formFactorVertex
  exact ⟨⟨A, B, C, Cbar⟩, h⟩

/-- The vertices of a family with spin-half gravitational form factors are covariant. -/
theorem HasFormFactors.isCovariantVertex {ι : Type*}
    {Γ : ι → ElasticKinematics T 3 → Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    {F : FormFactors ι}
    (hF : HasFormFactors (fun a K v w ψ' ψ => diracBilinear ψ' (Γ a K v w) ψ) F) (a : ι) :
    IsCovariantVertex (Γ a) :=
  isCovariantVertex_iff.mpr ⟨F.gffA a, F.gffB a, F.gffC a, F.gffCbar a,
    fun K v w _ _ hψ' hψ => hF.apply_eq a K v w hψ' hψ⟩

end SpinHalf

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani
