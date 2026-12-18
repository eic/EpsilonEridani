/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The leading-twist Dirac structures

A quark bilinear `\bar{ψ} Γ ψ` of a light-cone correlator splits under the good/bad decomposition
`ψ = ψ₊ + ψ₋` of `EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors` into four terms,
and only `\bar{ψ}₊ Γ ψ₊` is built from good components alone. Good components have twist one and bad
components twist two, so `\bar{ψ}₊ Γ ψ₊` is the twist-two part of the bilinear; every other term
contains a bad component, has twist at least three, and is power-suppressed in the hard scale.
Since the Dirac conjugate of the good projector is the bad projector, `\bar{ψ}₊ = \bar{ψ} P₋`,
the twist-two part of `\bar{ψ} Γ ψ` is `\bar{ψ} (P₋ Γ P₊) ψ`
(`LightConeBasis.chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul`). This module calls
`P₋ Γ P₊` the *leading-twist part* of the Dirac structure `Γ`.

The leading-twist part is a projection on the sixteen-dimensional space of Dirac structures, and
its image, the space of leading-twist structures, is the space of `Γ` with `γ⁺ Γ = Γ γ⁺ = 0`
(`LightConeBasis.leadingTwistPart_eq_self_iff`). It is four-dimensional
(`LightConeBasis.finrank_range_leadingTwistPart`): a leading-twist structure is a map from the
two good components to the two bad ones. The three leading-twist projections of parton physics,

  `γ⁺`,  `γ⁺ γ⁵`,  `i σ^{j+} γ⁵`  (`j` transverse),

exhaust it. For an orthogonal pair of nonzero transverse vectors `t₁, t₂` the four structures
`γ⁺, γ⁺γ⁵, iσ^{t₁+}γ⁵, iσ^{t₂+}γ⁵` are linearly independent
(`LightConeBasis.linearIndependent_leadingTwist`) and span the leading-twist structures
(`LightConeBasis.span_leadingTwist_eq_range`): the leading-twist part of every Dirac structure is
a unique combination of them. These are the vector, axial and transversity projections of the
unpolarised, helicity and transversity distributions, and the count four is the count of the
leading-twist quark correlator projections. Structures commuting with the good projector, among
them `1`, `γ⁵` and Clifford multiplication by a transverse vector, and `γ⁻` have no leading-twist
part.

## Main definitions

* `LinearMap.BilinForm.LightConeBasis.leadingTwistPart`: the projection `Γ ↦ P₋ Γ P₊`.

## Main statements

* `LightConeBasis.chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul`: `P₊† γ⁰ Γ P₊ = γ⁰ P₋ Γ P₊`,
  the operator form of `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ`.
* `LightConeBasis.leadingTwistPart_eq_self_iff`: `Γ` is a leading-twist structure iff
  `γ⁺ Γ = Γ γ⁺ = 0`.
* `LightConeBasis.finrank_range_leadingTwistPart`: the leading-twist structures form a
  four-dimensional space.
* `LightConeBasis.leadingTwistPart_gammaMatrix_nMinus`,
  `LightConeBasis.leadingTwistPart_gammaMatrix_nMinus_mul_gamma5`,
  `LightConeBasis.leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5`: `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵`
  for transverse `t` are leading-twist structures; the last is `γ⁺ /t γ⁵`
  (`LightConeBasis.I_smul_sigmaMatrix_mul_gamma5_of_mem_transverse`).
* `LightConeBasis.linearIndependent_goodProjector_mul`: on the good spinors `1`, `γ⁵`, `/t₁ γ⁵`
  and `/t₂ γ⁵` are linearly independent, for an orthogonal pair of nonzero transverse `t₁, t₂`.
* `LightConeBasis.linearIndependent_leadingTwist`, `LightConeBasis.span_leadingTwist_eq_range`:
  `γ⁺`, `γ⁺γ⁵` and `iσ^{j+}γ⁵` for the two directions of an orthogonal transverse frame form a
  basis of the leading-twist structures.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell–Yan processes*,
  Nucl. Phys. B 375 (1992) 527.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323, §2.
-/

public section

noncomputable section

namespace LinearMap.BilinForm.LightConeBasis

open Fermion Fermion.Dirac Module LinearMap Complex
open EpsilonEridani (chiralAdjoint)
open Lorentz.Vector (minkowskiProduct)
open scoped Lorentz.Vector

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

/-! ### The leading-twist part of a Dirac structure -/

/-- The leading-twist part `P₋ Γ P₊` of a Dirac structure `Γ`: the part of the bilinear
`\bar{ψ} Γ ψ` seen by the good components, `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ`. -/
def leadingTwistPart : Module.End ℂ Dirac →ₗ[ℂ] Module.End ℂ Dirac :=
  LinearMap.mulLeft ℂ L.badProjector ∘ₗ LinearMap.mulRight ℂ L.goodProjector

theorem leadingTwistPart_apply (Γ : Module.End ℂ Dirac) :
    L.leadingTwistPart Γ = L.badProjector * Γ * L.goodProjector := by
  simp [leadingTwistPart, mul_assoc]

/-- The Dirac conjugate of the good projector is the bad projector, `γ⁰ P₊† γ⁰ = P₋`. -/
theorem chiralAdjoint_goodProjector :
    chiralAdjoint L.goodProjector =
      gamma (Sum.inl 0) * L.badProjector * gamma (Sum.inl 0) := by
  simp only [goodProjector_def, badProjector_def, EpsilonEridani.chiralAdjoint_smul,
    Module.End.chiralAdjoint_mul, EpsilonEridani.chiralAdjoint_gammaMatrix, mul_smul_comm,
    smul_mul_assoc, star_inv₀, star_ofNat, mul_assoc]
  simp only [← mul_assoc, gamma_inl_zero_mul_self, one_mul]

/-- **The leading-twist part is what the good components see.** In operator form,
`P₊† γ⁰ Γ P₊ = γ⁰ (P₋ Γ P₊)`, which is `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ` for
`\bar{ψ} = ψ† γ⁰`. -/
theorem chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul (Γ : Module.End ℂ Dirac) :
    chiralAdjoint L.goodProjector * gamma (Sum.inl 0) * Γ * L.goodProjector =
      gamma (Sum.inl 0) * L.leadingTwistPart Γ := by
  rw [chiralAdjoint_goodProjector, leadingTwistPart_apply]
  simp only [mul_assoc]
  rw [← mul_assoc (gamma _) (gamma _), gamma_inl_zero_mul_self, one_mul]

/-- The leading-twist part is a projection. -/
theorem isIdempotentElem_leadingTwistPart : IsIdempotentElem L.leadingTwistPart := by
  ext Γ : 1
  simp only [mul_apply_eq_comp, leadingTwistPart_apply]
  simp only [mul_assoc, goodProjector_mul_self]
  simp only [← mul_assoc, badProjector_mul_self]

@[simp]
theorem leadingTwistPart_leadingTwistPart (Γ : Module.End ℂ Dirac) :
    L.leadingTwistPart (L.leadingTwistPart Γ) = L.leadingTwistPart Γ :=
  LinearMap.congr_fun L.isIdempotentElem_leadingTwistPart Γ

/-- The leading-twist structures are the fixed points of the leading-twist part. -/
theorem mem_range_leadingTwistPart_iff {Γ : Module.End ℂ Dirac} :
    Γ ∈ range L.leadingTwistPart ↔ L.leadingTwistPart Γ = Γ :=
  L.isIdempotentElem_leadingTwistPart.mem_range_iff

/-- **The leading-twist structures** are the Dirac structures annihilated by `γ⁺` on both
sides. -/
theorem leadingTwistPart_eq_self_iff {Γ : Module.End ℂ Dirac} :
    L.leadingTwistPart Γ = Γ ↔
      gammaMatrix L.nMinus * Γ = 0 ∧ Γ * gammaMatrix L.nMinus = 0 := by
  rw [leadingTwistPart_apply]
  constructor
  · rintro h
    rw [← h]
    refine ⟨?_, ?_⟩
    · simp only [← mul_assoc, gammaMatrix_nMinus_mul_badProjector_eq_zero, zero_mul]
    · simp only [mul_assoc, goodProjector_mul_gammaMatrix_nMinus_eq_zero, mul_zero]
  · rintro ⟨h₁, h₂⟩
    have hP : L.goodProjector * Γ = 0 := by
      rw [goodProjector_def, smul_mul_assoc, mul_assoc, h₁, mul_zero, smul_zero]
    have hP' : Γ * L.badProjector = 0 := by
      rw [badProjector_def, mul_smul_comm, ← mul_assoc, h₂, zero_mul, smul_zero]
    rw [badProjector_eq_one_sub, sub_mul, one_mul, hP, sub_zero, goodProjector_eq_one_sub,
      mul_sub, mul_one, hP', sub_zero]

/-- A Dirac structure commuting with the good projector has no leading-twist part. -/
theorem leadingTwistPart_eq_zero_of_commute {Γ : Module.End ℂ Dirac}
    (h : Commute L.goodProjector Γ) : L.leadingTwistPart Γ = 0 := by
  rw [leadingTwistPart_apply, mul_assoc, ← h.eq, ← mul_assoc,
    badProjector_mul_goodProjector_eq_zero, zero_mul]

/-- The scalar structure `1` has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_one : L.leadingTwistPart 1 = 0 :=
  L.leadingTwistPart_eq_zero_of_commute (Commute.one_right _)

/-- The pseudoscalar structure `γ⁵` has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_gamma5 : L.leadingTwistPart gamma5 = 0 :=
  L.leadingTwistPart_eq_zero_of_commute L.commute_goodProjector_gamma5

/-- Clifford multiplication by a transverse vector has no leading-twist part. -/
theorem leadingTwistPart_gammaMatrix_of_mem_transverse {t : Lorentz.Vector}
    (ht : t ∈ L.transverse) : L.leadingTwistPart (gammaMatrix t) = 0 :=
  L.leadingTwistPart_eq_zero_of_commute (L.commute_goodProjector_gammaMatrix_of_mem_transverse ht)

/-- `γ⁻` has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_nPlus : L.leadingTwistPart (gammaMatrix L.nPlus) = 0 := by
  simp [leadingTwistPart_apply]

/-! ### The three leading-twist projections -/

/-- The vector projection `γ⁺` is a leading-twist structure. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_nMinus :
    L.leadingTwistPart (gammaMatrix L.nMinus) = gammaMatrix L.nMinus := by
  simp [leadingTwistPart_apply]

/-- The axial projection `γ⁺ γ⁵` is a leading-twist structure. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_nMinus_mul_gamma5 :
    L.leadingTwistPart (gammaMatrix L.nMinus * gamma5) = gammaMatrix L.nMinus * gamma5 := by
  rw [leadingTwistPart_eq_self_iff]
  refine ⟨by simp [← mul_assoc], ?_⟩
  rw [mul_assoc, gamma5_mul_gammaMatrix, mul_neg, ← mul_assoc, gammaMatrix_nMinus_mul_self_eq_zero,
    zero_mul, neg_zero]

/-- For a transverse `t`, the tensor structure is `i σ^{t+} γ⁵ = γ⁺ /t γ⁵`. -/
theorem I_smul_sigmaMatrix_mul_gamma5_of_mem_transverse {t : Lorentz.Vector}
    (ht : t ∈ L.transverse) :
    I • sigmaMatrix t L.nMinus * gamma5 = gammaMatrix L.nMinus * gammaMatrix t * gamma5 := by
  have hplus : ⟪t, L.nMinus⟫ₘ = 0 := by
    rw [Lorentz.Vector.minkowskiProduct_symm, minkowskiProduct_nMinus_eq_plus,
      (L.mem_transverse_iff.1 ht).1]
  rw [sigmaMatrix_of_minkowskiProduct_eq_zero hplus, smul_smul, I_mul_I, neg_one_smul,
    ← L.gammaMatrix_nMinus_mul_gammaMatrix_eq_neg_mul_of_plus_eq_zero (L.mem_transverse_iff.1 ht).1]

/-- The transversity projection `i σ^{t+} γ⁵` is a leading-twist structure for every transverse
`t`. -/
theorem leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 {t : Lorentz.Vector}
    (ht : t ∈ L.transverse) :
    L.leadingTwistPart (I • sigmaMatrix t L.nMinus * gamma5) =
      I • sigmaMatrix t L.nMinus * gamma5 := by
  rw [L.I_smul_sigmaMatrix_mul_gamma5_of_mem_transverse ht, leadingTwistPart_eq_self_iff]
  refine ⟨by simp [← mul_assoc], ?_⟩
  have h := L.gammaMatrix_nMinus_mul_gammaMatrix_eq_neg_mul_of_plus_eq_zero
    (L.mem_transverse_iff.1 ht).1
  calc gammaMatrix L.nMinus * gammaMatrix t * gamma5 * gammaMatrix L.nMinus
      = -(gammaMatrix L.nMinus * (gammaMatrix t * gammaMatrix L.nMinus) * gamma5) := by
        rw [mul_assoc _ gamma5, gamma5_mul_gammaMatrix]; noncomm_ring
    _ = gammaMatrix L.nMinus * gammaMatrix L.nMinus * gammaMatrix t * gamma5 := by
        rw [← neg_neg (gammaMatrix t * gammaMatrix L.nMinus), ← h]; noncomm_ring
    _ = 0 := by rw [gammaMatrix_nMinus_mul_self_eq_zero, zero_mul, zero_mul]

/-! ### The dimension count -/

/-- **The leading-twist structures form a four-dimensional space**: a leading-twist structure is
a map from the two good components to the two bad ones, extended by zero on the bad components. -/
theorem finrank_range_leadingTwistPart : finrank ℂ (range L.leadingTwistPart) = 4 := by
  -- extension by zero of a map from the good to the bad spinors
  let E : (range L.goodProjector →ₗ[ℂ] range L.badProjector) →ₗ[ℂ] Module.End ℂ Dirac :=
    { toFun f := (range L.badProjector).subtype ∘ₗ f ∘ₗ L.goodProjector.rangeRestrict
      map_add' f g := by ext; simp
      map_smul' c f := by ext; simp }
  have hE : ∀ f ψ, E f ψ = f (L.goodProjector.rangeRestrict ψ) := fun _ _ => rfl
  have hinj : Function.Injective E := by
    intro f g h
    ext ⟨x, ψ, rfl⟩ : 1
    exact Subtype.ext ((hE f ψ).symm.trans ((LinearMap.congr_fun h ψ).trans (hE g ψ)))
  -- its image is exactly the space of leading-twist structures
  have hrange : range E = range L.leadingTwistPart := by
    ext Γ
    rw [L.mem_range_leadingTwistPart_iff]
    constructor
    · rintro ⟨f, rfl⟩
      refine LinearMap.ext fun ψ => ?_
      have hrr : L.goodProjector.rangeRestrict (L.goodProjector ψ) =
          L.goodProjector.rangeRestrict ψ :=
        Subtype.ext (L.goodProjector_goodProjector_apply ψ)
      rw [leadingTwistPart_apply, mul_apply_eq_comp, mul_apply_eq_comp, hE, hE, hrr]
      exact L.badProjector_apply_eq_self_iff.2 (f _).2
    · intro h
      refine ⟨(L.badProjector * Γ).codRestrict (range L.badProjector)
        (fun ψ => mem_range_self _ _) ∘ₗ (range L.goodProjector).subtype, ?_⟩
      rw [← h]
      refine LinearMap.ext fun ψ => ?_
      simp [hE, leadingTwistPart_apply]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap,
    finrank_range_goodProjector_eq_two, finrank_range_badProjector_eq_two]

/-! ### Exhaustion -/

/-- **The parity split.** If `e * e = s • 1` with `s ≠ 0`, then conjugating by `e` negates
exactly the part anticommuting with `e`: when `P` commutes with `e`, a vanishing
`P * (y + x) = 0` with `y` commuting with `e` and `x` anticommuting with it splits into
`P * y = 0` and `P * x = 0` separately. -/
private theorem parity_split {A : Type*} [Ring A] [Algebra ℂ A] {P e x y : A} {s : ℂ}
    (hs : s ≠ 0) (he : e * e = s • 1) (hP : Commute P e) (hy : Commute y e)
    (hx : x * e = -(e * x)) (h : P * (y + x) = 0) : P * y = 0 ∧ P * x = 0 := by
  have hyx : e * (y + x) * e = s • (y - x) := by
    rw [mul_add, add_mul, mul_assoc e y, hy.eq, mul_assoc e x, hx, ← mul_assoc, he, mul_neg,
      ← mul_assoc, he, smul_one_mul, smul_one_mul, smul_sub, sub_eq_add_neg]
  have hconj : P * (e * (y + x) * e) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hP.eq, mul_assoc e P, h, mul_zero, zero_mul]
  rw [hyx, mul_smul_comm, smul_eq_zero, or_iff_right hs, mul_sub] at hconj
  have hy' : (2 : ℂ) • (P * y) = 0 := by
    rw [mul_add] at h
    rw [two_smul]; linear_combination (norm := module) h + hconj
  have hy'' := (smul_eq_zero.1 hy').resolve_left two_ne_zero
  exact ⟨hy'', by rwa [mul_add, hy'', zero_add] at h⟩

/-- A vanishing multiple `P * (c • e) = 0` of an element `e` with `e * e = s • 1` and `s ≠ 0`
has `c = 0`, provided `P ≠ 0`. -/
private theorem eq_zero_of_mul_smul_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] {P e : A}
    {s c : ℂ} (hP : P ≠ 0) (hs : s ≠ 0) (he : e * e = s • 1) (h : P * (c • e) = 0) : c = 0 := by
  have h' := congrArg (· * e) h
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, he, mul_one, smul_smul, zero_mul] at h'
  simpa [hP, hs] using h'

/-- **On the good spinors, `1`, `γ⁵`, `/t₁ γ⁵` and `/t₂ γ⁵` are linearly independent.** For an
orthogonal pair of nonzero transverse vectors, the three structures `γ⁵`, `/t₁ γ⁵` and `/t₂ γ⁵`
commute with `P₊`, pairwise anticommute and square to nonzero scalars, so on the two good
components they act as three Pauli matrices. -/
theorem linearIndependent_goodProjector_mul {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht₁₀ : t₁ ≠ 0) (ht₂₀ : t₂ ≠ 0) (h₁₂ : ⟪t₁, t₂⟫ₘ = 0) :
    LinearIndependent ℂ ![L.goodProjector, L.goodProjector * gamma5,
      L.goodProjector * (gammaMatrix t₁ * gamma5),
      L.goodProjector * (gammaMatrix t₂ * gamma5)] := by
  -- Structure: write the relation as `P₊ (c₀ + c₁ γ⁵ + c₂ /t₁γ⁵ + c₃ /t₂γ⁵) = 0`, separate the
  -- four terms by parity splitting under conjugation by `γ⁵` and then by `/t₁ γ⁵`, and cancel
  -- each `eᵢ` using `eᵢ² ≠ 0` and `P₊ ≠ 0`.
  rw [Fintype.linearIndependent_iff]
  intro c h
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  set P := L.goodProjector
  replace h : P * (c 0 • 1 + c 1 • gamma5 + c 2 • (gammaMatrix t₁ * gamma5) +
      c 3 • (gammaMatrix t₂ * gamma5)) = 0 := by
    rw [← h]; simp only [mul_add, mul_smul_comm, mul_one]
  -- the good projector itself is nonzero
  have hP : P ≠ 0 := fun h => by simpa [P, h] using L.trace_goodProjector_eq_two
  -- `γ⁵`, `/t₁ γ⁵` and `/t₂ γ⁵` commute with `P`, pairwise anticommute and square to scalars
  have hs : ∀ {u : Lorentz.Vector}, u ∈ L.transverse → u ≠ 0 → (-(⟪u, u⟫ₘ : ℂ)) ≠ 0 :=
    fun hu hu₀ => neg_ne_zero.2 (Complex.ofReal_ne_zero.2
      (L.minkowskiProduct_self_neg_of_mem_transverse hu hu₀).ne)
  have hsq : ∀ u : Lorentz.Vector, gammaMatrix u * gamma5 * (gammaMatrix u * gamma5) =
      (-(⟪u, u⟫ₘ : ℂ)) • 1 := fun u => by
    rw [gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5, gammaMatrix_mul_self, neg_smul,
      Complex.coe_smul]
  have h5 : gamma5 * gamma5 = (1 : ℂ) • 1 := by rw [gamma5_mul_self, one_smul]
  have hanti : ∀ u : Lorentz.Vector,
      gammaMatrix u * gamma5 * gamma5 = -(gamma5 * (gammaMatrix u * gamma5)) := fun u => by
    rw [← mul_assoc, gamma5_mul_gammaMatrix, neg_mul, neg_neg]
  have h₂₃ : gammaMatrix t₂ * gamma5 * (gammaMatrix t₁ * gamma5) =
      -(gammaMatrix t₁ * gamma5 * (gammaMatrix t₂ * gamma5)) := by
    rw [gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
      gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
      gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero
        (by rwa [Lorentz.Vector.minkowskiProduct_symm])]
  have hP₂ : Commute P (gammaMatrix t₁ * gamma5) :=
    (L.commute_goodProjector_gammaMatrix_of_mem_transverse ht₁).mul_right
      L.commute_goodProjector_gamma5
  -- split off the transverse part with `γ⁵`, then each pair with `/t₁ γ⁵`
  obtain ⟨hL, hT⟩ := parity_split (y := c 0 • 1 + c 1 • gamma5)
    (x := c 2 • (gammaMatrix t₁ * gamma5) + c 3 • (gammaMatrix t₂ * gamma5))
    one_ne_zero h5 L.commute_goodProjector_gamma5
    (((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _))
    (by rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hanti,
      hanti, smul_neg, smul_neg, neg_add])
    (by rw [← add_assoc]; exact h)
  obtain ⟨h0, h1⟩ := parity_split (y := c 0 • 1) (x := c 1 • gamma5) (hs ht₁ ht₁₀) (hsq t₁) hP₂
    ((Commute.one_left _).smul_left _)
    (by rw [smul_mul_assoc, mul_smul_comm, hanti t₁, smul_neg, neg_neg]) hL
  obtain ⟨h2, h3⟩ := parity_split (y := c 2 • (gammaMatrix t₁ * gamma5))
    (x := c 3 • (gammaMatrix t₂ * gamma5)) (hs ht₁ ht₁₀) (hsq t₁) hP₂
    ((Commute.refl _).smul_left _)
    (by rw [smul_mul_assoc, mul_smul_comm, h₂₃, smul_neg]) hT
  intro i
  fin_cases i
  exacts [eq_zero_of_mul_smul_eq_zero hP one_ne_zero (by rw [mul_one, one_smul]) h0,
    eq_zero_of_mul_smul_eq_zero hP one_ne_zero h5 h1,
    eq_zero_of_mul_smul_eq_zero hP (hs ht₁ ht₁₀) (hsq t₁) h2,
    eq_zero_of_mul_smul_eq_zero hP (hs ht₂ ht₂₀) (hsq t₂) h3]

/-- **The leading-twist projections are linearly independent.** For an orthogonal pair of nonzero
transverse vectors, `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵` are linearly independent. -/
theorem linearIndependent_leadingTwist {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht₁₀ : t₁ ≠ 0) (ht₂₀ : t₂ ≠ 0) (h₁₂ : ⟪t₁, t₂⟫ₘ = 0) :
    LinearIndependent ℂ ![gammaMatrix L.nMinus, gammaMatrix L.nMinus * gamma5,
      I • sigmaMatrix t₁ L.nMinus * gamma5, I • sigmaMatrix t₂ L.nMinus * gamma5] := by
  have hgood := Fintype.linearIndependent_iff.1
    (L.linearIndependent_goodProjector_mul ht₁ ht₂ ht₁₀ ht₂₀ h₁₂)
  rw [L.I_smul_sigmaMatrix_mul_gamma5_of_mem_transverse ht₁,
    L.I_smul_sigmaMatrix_mul_gamma5_of_mem_transverse ht₂, Fintype.linearIndependent_iff]
  intro c hc
  refine hgood c ?_
  -- strip `γ⁺` by multiplying with `γ⁻`, using `γ⁻ γ⁺ = 2 P₊`
  have key := congrArg (gammaMatrix L.nPlus * ·) hc
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_add, mul_smul_comm,
    ← mul_assoc, gammaMatrix_nPlus_mul_gammaMatrix_nMinus_eq_two_smul_goodProjector,
    smul_mul_assoc, mul_zero] at key ⊢
  have h2 : (2 : ℂ) • (c 0 • L.goodProjector + c 1 • (L.goodProjector * gamma5) +
      c 2 • (L.goodProjector * gammaMatrix t₁ * gamma5) +
      c 3 • (L.goodProjector * gammaMatrix t₂ * gamma5)) = 0 := by
    rw [← key]; module
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero


/-- **The leading-twist projections exhaust the twist-two content.** For an orthogonal pair of
nonzero transverse vectors, the leading-twist part of every Dirac structure is a combination of
`γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵`. -/
theorem span_leadingTwist_eq_range {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht₁₀ : t₁ ≠ 0) (ht₂₀ : t₂ ≠ 0) (h₁₂ : ⟪t₁, t₂⟫ₘ = 0) :
    Submodule.span ℂ (Set.range ![gammaMatrix L.nMinus, gammaMatrix L.nMinus * gamma5,
      I • sigmaMatrix t₁ L.nMinus * gamma5, I • sigmaMatrix t₂ L.nMinus * gamma5]) =
      range L.leadingTwistPart := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [SetLike.mem_coe, L.mem_range_leadingTwistPart_iff]
    fin_cases i
    exacts [L.leadingTwistPart_gammaMatrix_nMinus, L.leadingTwistPart_gammaMatrix_nMinus_mul_gamma5,
      L.leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 ht₁,
      L.leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 ht₂]
  · rw [finrank_span_eq_card (L.linearIndependent_leadingTwist ht₁ ht₂ ht₁₀ ht₂₀ h₁₂),
      finrank_range_leadingTwistPart, Fintype.card_fin]

end LinearMap.BilinForm.LightConeBasis
