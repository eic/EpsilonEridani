/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.Ring.Commute
public import EpsilonEridani.Mathematics.LinearAlgebra.FreeModule.Finite.MatrixExtensions
public import EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors

/-!
# The leading-twist Dirac structures

A quark bilinear `\bar{ψ} Γ ψ` of a light-cone correlator splits under the good/bad decomposition
`ψ = ψ₊ + ψ₋` of `EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors` into four terms,
and only `\bar{ψ}₊ Γ ψ₊` is built from good components alone. Good components have twist one and bad
components twist two, so `\bar{ψ}₊ Γ ψ₊` is the twist-two part of the bilinear; every other term
contains a bad component, has twist at least three, and is power-suppressed in the hard scale.
Since the Dirac conjugate of the good projector is the bad projector, `\bar{ψ}₊ = \bar{ψ} P₋`,
the twist-two part of `\bar{ψ} Γ ψ` is `\bar{ψ} (P₋ Γ P₊) ψ`
(`chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul`, from
`LightConeBasis.chiralAdjoint_goodProjector`). This module calls `P₋ Γ P₊` the *leading-twist
part* of the Dirac structure `Γ`.

The leading-twist part is a projection on the sixteen-dimensional space of Dirac structures, and
its image, the space of leading-twist structures, is the space of `Γ` with `γ⁺ Γ = Γ γ⁺ = 0`
(`leadingTwistPart_eq_self_iff`). It is four-dimensional
(`finrank_range_leadingTwistPart_eq_four`, from the general block count
`LinearMap.finrank_range_mulLeftRight_of_isIdempotentElem`): a leading-twist structure is a map
from the two good components to the two bad ones. The three leading-twist projections of parton
physics,

  `γ⁺`,  `γ⁺ γ⁵`,  `i σ^{j+} γ⁵`  (`j` transverse),

exhaust it. For a linearly independent pair of transverse vectors `t₁, t₂` the four structures
`γ⁺, γ⁺γ⁵, iσ^{t₁+}γ⁵, iσ^{t₂+}γ⁵` are linearly independent
(`linearIndependent_leadingTwistProjections`) and span the leading-twist
structures (`span_leadingTwistProjections_eq_range_leadingTwistPart`): the
leading-twist part of every Dirac structure is a unique combination of them
(`leadingTwistBasis`). These are the
vector, axial and transversity projections of the unpolarised, helicity and transversity
distributions, and the count four is the count of the leading-twist quark correlator projections.
Structures commuting with the good projector, among them `1`, `γ⁵` and Clifford multiplication
by a transverse vector, and `γ⁻` have no leading-twist part.

## Main definitions

* `EpsilonEridani.Particles.Parton.leadingTwistPart`: the projection `Γ ↦ P₋ Γ P₊`.
* `EpsilonEridani.Particles.Parton.leadingTwistProjections`: the family `γ⁺`, `γ⁺γ⁵`,
  `iσ^{t₁+}γ⁵`, `iσ^{t₂+}γ⁵`.
* `EpsilonEridani.Particles.Parton.leadingTwistBasis`: that family as a basis of the
  leading-twist structures.

## Main statements

* `chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul`: `P₊† γ⁰ Γ P₊ = γ⁰ P₋ Γ P₊`, the operator
  form of `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ`.
* `leadingTwistPart_eq_self_iff`: `Γ` is a leading-twist structure iff `γ⁺ Γ = Γ γ⁺ = 0`; for
  `Γ = γ⁺ Γ'` this reduces to `γ⁺ Γ' γ⁺ = 0`
  (`leadingTwistPart_gammaMatrix_nMinus_mul_eq_self_iff`).
* `finrank_range_leadingTwistPart_eq_four`: the leading-twist structures form a
  four-dimensional space.
* `leadingTwistPart_gammaMatrix_nMinus`, `leadingTwistPart_gammaMatrix_nMinus_mul_gamma5`,
  `leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5`: `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵` for `t⁺ = 0`
  (in particular transverse `t`) are leading-twist structures; `iσ^{t+} = γ⁺ /t`
  (`I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero`).
* `linearIndependent_goodProjector_mul`: on the good spinors `1`, `γ⁵`, `/t₁ γ⁵` and `/t₂ γ⁵`
  are linearly independent, for a linearly independent pair of transverse `t₁, t₂`.
* `linearIndependent_leadingTwistProjections`,
  `span_leadingTwistProjections_eq_range_leadingTwistPart`: `γ⁺`, `γ⁺γ⁵` and `iσ^{j+}γ⁵` for
  the two directions of a transverse basis form a basis of the leading-twist structures.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell–Yan processes*,
  Nucl. Phys. B 375 (1992) 527.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton

open Fermion Fermion.Dirac Module LinearMap LinearMap.BilinForm LinearMap.BilinForm.LightConeBasis
  Complex
open Lorentz.Vector (minkowskiProduct)
open scoped Lorentz.Vector

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

/-! ### The leading-twist part of a Dirac structure -/

/-- The leading-twist part `P₋ Γ P₊` of a Dirac structure `Γ`: the part of the bilinear
`\bar{ψ} Γ ψ` seen by the good components, `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ`. -/
def leadingTwistPart : Module.End ℂ Dirac →ₗ[ℂ] Module.End ℂ Dirac :=
  LinearMap.mulLeftRight ℂ (L.badProjector, L.goodProjector)

theorem leadingTwistPart_apply (Γ : Module.End ℂ Dirac) :
    leadingTwistPart L Γ = L.badProjector * Γ * L.goodProjector :=
  LinearMap.mulLeftRight_apply _ _ _

/-- **The leading-twist part is what the good components see.** In operator form,
`P₊† γ⁰ Γ P₊ = γ⁰ (P₋ Γ P₊)`, which is `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ` for
`\bar{ψ} = ψ† γ⁰`. -/
theorem chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul (Γ : Module.End ℂ Dirac) :
    chiralAdjoint L.goodProjector * gamma (Sum.inl 0) * Γ * L.goodProjector =
      gamma (Sum.inl 0) * leadingTwistPart L Γ := by
  rw [L.chiralAdjoint_goodProjector, leadingTwistPart_apply]
  simp only [mul_assoc]
  rw [← mul_assoc (gamma _) (gamma _), gamma_inl_zero_mul_self, one_mul]

/-- The leading-twist part is a projection. -/
theorem isIdempotentElem_leadingTwistPart : IsIdempotentElem (leadingTwistPart L) := by
  ext Γ : 1
  simp only [mul_apply_eq_comp, leadingTwistPart_apply]
  simp only [mul_assoc, goodProjector_mul_self]
  simp only [← mul_assoc, badProjector_mul_self]

@[simp]
theorem leadingTwistPart_leadingTwistPart (Γ : Module.End ℂ Dirac) :
    leadingTwistPart L (leadingTwistPart L Γ) = leadingTwistPart L Γ :=
  LinearMap.congr_fun (isIdempotentElem_leadingTwistPart L) Γ

/-- The leading-twist structures are the fixed points of the leading-twist part. -/
@[simp high]
theorem mem_range_leadingTwistPart_iff {Γ : Module.End ℂ Dirac} :
    Γ ∈ range (leadingTwistPart L) ↔ leadingTwistPart L Γ = Γ :=
  (isIdempotentElem_leadingTwistPart L).mem_range_iff

/-- **The leading-twist structures** are the Dirac structures annihilated by `γ⁺` on both
sides. -/
@[simp]
theorem leadingTwistPart_eq_self_iff {Γ : Module.End ℂ Dirac} :
    leadingTwistPart L Γ = Γ ↔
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

/-- A structure `γ⁺ Γ` is a leading-twist structure exactly when `γ⁺ Γ γ⁺ = 0`. -/
theorem leadingTwistPart_gammaMatrix_nMinus_mul_eq_self_iff {Γ : Module.End ℂ Dirac} :
    leadingTwistPart L (gammaMatrix L.nMinus * Γ) = gammaMatrix L.nMinus * Γ ↔
      gammaMatrix L.nMinus * Γ * gammaMatrix L.nMinus = 0 := by
  rw [leadingTwistPart_eq_self_iff, ← mul_assoc, gammaMatrix_nMinus_mul_self_eq_zero, zero_mul]
  exact and_iff_right rfl

/-- A Dirac structure commuting with the good projector has no leading-twist part. -/
theorem leadingTwistPart_eq_zero_of_commute {Γ : Module.End ℂ Dirac}
    (h : Commute L.goodProjector Γ) : leadingTwistPart L Γ = 0 := by
  rw [leadingTwistPart_apply, mul_assoc, ← h.eq, ← mul_assoc,
    badProjector_mul_goodProjector_eq_zero, zero_mul]

/-- The scalar structure `1` has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_one : leadingTwistPart L 1 = 0 :=
  leadingTwistPart_eq_zero_of_commute L (Commute.one_right _)

/-- The pseudoscalar structure `γ⁵` has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_gamma5 : leadingTwistPart L gamma5 = 0 :=
  leadingTwistPart_eq_zero_of_commute L L.commute_goodProjector_gamma5

/-- Clifford multiplication by a transverse vector has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_of_mem_transverse {t : Lorentz.Vector}
    (ht : t ∈ L.transverse) : leadingTwistPart L (gammaMatrix t) = 0 :=
  leadingTwistPart_eq_zero_of_commute L (L.commute_goodProjector_gammaMatrix_of_mem_transverse ht)

/-- `γ⁻` has no leading-twist part. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_nPlus : leadingTwistPart L (gammaMatrix L.nPlus) = 0 := by
  simp [leadingTwistPart_apply]

/-! ### The three leading-twist projections -/

/-- The vector projection `γ⁺` is a leading-twist structure. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_nMinus :
    leadingTwistPart L (gammaMatrix L.nMinus) = gammaMatrix L.nMinus := by
  have h := (leadingTwistPart_gammaMatrix_nMinus_mul_eq_self_iff L (Γ := 1)).2
    (by rw [mul_one, gammaMatrix_nMinus_mul_self_eq_zero])
  rwa [mul_one] at h

/-- The axial projection `γ⁺ γ⁵` is a leading-twist structure. -/
@[simp]
theorem leadingTwistPart_gammaMatrix_nMinus_mul_gamma5 :
    leadingTwistPart L (gammaMatrix L.nMinus * gamma5) = gammaMatrix L.nMinus * gamma5 :=
  (leadingTwistPart_gammaMatrix_nMinus_mul_eq_self_iff L).2 (by
    rw [mul_assoc, gamma5_mul_gammaMatrix, mul_neg, ← mul_assoc,
      gammaMatrix_nMinus_mul_self_eq_zero, zero_mul, neg_zero])

/-- For `t` with `t⁺ = 0`, in particular for transverse `t`, the spin tensor is
`i σ^{t+} = γ⁺ /t`. -/
theorem I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero
    {t : Lorentz.Vector} (ht : L.plus t = 0) :
    I • sigmaMatrix t L.nMinus = gammaMatrix L.nMinus * gammaMatrix t := by
  have hplus : ⟪t, L.nMinus⟫ₘ = 0 := by
    rw [Lorentz.Vector.minkowskiProduct_symm, L.minkowskiProduct_nMinus_eq_plus, ht]
  rw [sigmaMatrix_eq_I_smul_gammaMatrix_mul_of_minkowskiProduct_eq_zero hplus, smul_smul, I_mul_I,
    neg_one_smul, ← L.gammaMatrix_nMinus_mul_gammaMatrix_eq_neg_mul_of_plus_eq_zero ht]

/-- The transversity projection `i σ^{t+} γ⁵` is a leading-twist structure for every `t` with
`t⁺ = 0`, in particular for every transverse `t`. -/
theorem leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 {t : Lorentz.Vector}
    (ht : L.plus t = 0) :
    leadingTwistPart L (I • sigmaMatrix t L.nMinus * gamma5) =
      I • sigmaMatrix t L.nMinus * gamma5 := by
  rw [I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero L ht, mul_assoc,
    leadingTwistPart_gammaMatrix_nMinus_mul_eq_self_iff]
  have h := L.gammaMatrix_nMinus_mul_gammaMatrix_eq_neg_mul_of_plus_eq_zero ht
  calc gammaMatrix L.nMinus * (gammaMatrix t * gamma5) * gammaMatrix L.nMinus
      = -(gammaMatrix L.nMinus * (gammaMatrix t * gammaMatrix L.nMinus) * gamma5) := by
        rw [mul_assoc _ _ (gammaMatrix L.nMinus), mul_assoc (gammaMatrix t),
          gamma5_mul_gammaMatrix]
        noncomm_ring
    _ = gammaMatrix L.nMinus * gammaMatrix L.nMinus * gammaMatrix t * gamma5 := by
        rw [← neg_neg (gammaMatrix t * gammaMatrix L.nMinus), ← h]; noncomm_ring
    _ = 0 := by rw [gammaMatrix_nMinus_mul_self_eq_zero, zero_mul, zero_mul]

/-! ### The dimension count -/

/-- **The leading-twist structures form a four-dimensional space**: a leading-twist structure is
a map from the two good components to the two bad ones, extended by zero on the bad components. -/
theorem finrank_range_leadingTwistPart_eq_four : finrank ℂ (range (leadingTwistPart L)) = 4 := by
  rw [leadingTwistPart, finrank_range_mulLeftRight_of_isIdempotentElem
    L.isIdempotentElem_goodProjector L.isIdempotentElem_badProjector,
    finrank_range_goodProjector_eq_two, finrank_range_badProjector_eq_two]

/-! ### Exhaustion -/

/-- The four leading-twist projections `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵` of a quark
bilinear, for two transverse directions `t₁` and `t₂`. -/
def leadingTwistProjections (t₁ t₂ : Lorentz.Vector) : Fin 4 → Module.End ℂ Dirac :=
  ![gammaMatrix L.nMinus, gammaMatrix L.nMinus * gamma5, I • sigmaMatrix t₁ L.nMinus * gamma5,
    I • sigmaMatrix t₂ L.nMinus * gamma5]

theorem leadingTwistProjections_def (t₁ t₂ : Lorentz.Vector) :
    leadingTwistProjections L t₁ t₂ =
      ![gammaMatrix L.nMinus, gammaMatrix L.nMinus * gamma5, I • sigmaMatrix t₁ L.nMinus * gamma5,
        I • sigmaMatrix t₂ L.nMinus * gamma5] :=
  (rfl)

/-- **On the good spinors, `1`, `γ⁵`, `/t₁ γ⁵` and `/t₂ γ⁵` are linearly independent** for a
linearly independent pair of transverse vectors. -/
theorem linearIndependent_goodProjector_mul {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) :
    LinearIndependent ℂ ![L.goodProjector, L.goodProjector * gamma5,
      L.goodProjector * (gammaMatrix t₁ * gamma5),
      L.goodProjector * (gammaMatrix t₂ * gamma5)] := by
  -- Structure: replace `t₂` by `u = t₂ - k t₁` orthogonal to `t₁`, and write the relation as
  -- `P₊ (c₀ + c₁ γ⁵ + (c₂ + k c₃) /t₁γ⁵ + c₃ /uγ⁵) = 0`. The units `γ⁵`, `/t₁ γ⁵` and `/u γ⁵`
  -- commute with `P₊`, pairwise anticommute and square to nonzero scalars (on the good spinors
  -- they are multiples of three Pauli matrices). Separate the four terms by parity splitting
  -- under `γ⁵` and then under `/t₁ γ⁵`, and cancel each unit against `P₊ ≠ 0`.
  have ht₁₀ : t₁ ≠ 0 := by simpa using ht.ne_zero 0
  have hn : ⟪t₁, t₁⟫ₘ ≠ 0 := (L.minkowskiProduct_self_neg_of_mem_transverse ht₁ ht₁₀).ne
  set k : ℝ := ⟪t₁, t₂⟫ₘ / ⟪t₁, t₁⟫ₘ
  set u := t₂ - k • t₁ with hu_def
  have hu : u ∈ L.transverse := sub_mem ht₂ (Submodule.smul_mem _ _ ht₁)
  have hu₀ : u ≠ 0 := fun h0 => one_ne_zero
    (LinearIndependent.pair_iff.1 ht (-k) 1 (by rw [← h0, hu_def]; module)).2
  have h₁u : ⟪t₁, u⟫ₘ = 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul, k]
    field_simp
    ring
  have hγ : gammaMatrix t₂ = gammaMatrix u + (k : ℂ) • gammaMatrix t₁ := by
    rw [Complex.coe_smul, ← map_smul, ← map_add, hu_def, sub_add_cancel]
  rw [Fintype.linearIndependent_iff]
  intro c h
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  set P := L.goodProjector
  replace h : P * (c 0 • 1 + c 1 • gamma5 + (c 2 + c 3 * k) • (gammaMatrix t₁ * gamma5) +
      c 3 • (gammaMatrix u * gamma5)) = 0 := by
    rw [← h, hγ]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]; module
  -- the good projector itself is nonzero
  have hP : P ≠ 0 := fun h => by simpa [P, h] using L.trace_goodProjector_eq_two
  -- `γ⁵`, `/t₁ γ⁵` and `/u γ⁵` commute with `P`, pairwise anticommute and are units
  have hsq : ∀ v : Lorentz.Vector, gammaMatrix v * gamma5 * (gammaMatrix v * gamma5) =
      (-(⟪v, v⟫ₘ : ℂ)) • 1 := fun v => by
    rw [gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5, gammaMatrix_mul_self, neg_smul,
      Complex.coe_smul]
  have hunit : ∀ {v : Lorentz.Vector}, v ∈ L.transverse → v ≠ 0 →
      IsUnit (gammaMatrix v * gamma5) := fun {v} hv hv₀ => by
    have hs : (-(⟪v, v⟫ₘ : ℂ)) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2
      (L.minkowskiProduct_self_neg_of_mem_transverse hv hv₀).ne)
    refine ⟨⟨_, (-(⟪v, v⟫ₘ : ℂ))⁻¹ • (gammaMatrix v * gamma5), ?_, ?_⟩, rfl⟩ <;>
      simp only [mul_smul_comm, smul_mul_assoc, hsq, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h5 : IsUnit (gamma5 : Module.End ℂ Dirac) :=
    ⟨⟨gamma5, gamma5, gamma5_mul_self, gamma5_mul_self⟩, rfl⟩
  have hanti : ∀ v : Lorentz.Vector,
      gammaMatrix v * gamma5 * gamma5 = -(gamma5 * (gammaMatrix v * gamma5)) := fun v => by
    rw [← mul_assoc, gamma5_mul_gammaMatrix, neg_mul, neg_neg]
  have hu₁ : gammaMatrix u * gamma5 * (gammaMatrix t₁ * gamma5) =
      -(gammaMatrix t₁ * gamma5 * (gammaMatrix u * gamma5)) := by
    rw [gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
      gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
      gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero
        (by rwa [Lorentz.Vector.minkowskiProduct_symm])]
  have hP₂ : Commute P (gammaMatrix t₁ * gamma5) :=
    (L.commute_goodProjector_gammaMatrix_of_mem_transverse ht₁).mul_right
      L.commute_goodProjector_gamma5
  -- split off the transverse part with `γ⁵`, then each pair with `/t₁ γ⁵`
  have : HasUniqueDiv (Module.End ℂ Dirac) := .of_isTorsionFree ℂ _
  obtain ⟨hL, hT⟩ := (h5.isRegular.left.mul_add_eq_zero_iff_of_commute
    (y := c 0 • 1 + c 1 • gamma5)
    (x := (c 2 + c 3 * k) • (gammaMatrix t₁ * gamma5) + c 3 • (gammaMatrix u * gamma5))
    L.commute_goodProjector_gamma5
    (((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _))
    (by rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hanti,
      hanti, smul_neg, smul_neg, neg_add])).1 (by rw [← add_assoc]; exact h)
  obtain ⟨h0, h1⟩ := ((hunit ht₁ ht₁₀).isRegular.left.mul_add_eq_zero_iff_of_commute
    (y := c 0 • 1) (x := c 1 • gamma5) hP₂ ((Commute.one_left _).smul_left _)
    (by rw [smul_mul_assoc, mul_smul_comm, hanti t₁, smul_neg, neg_neg])).1 hL
  obtain ⟨h2, h3⟩ := ((hunit ht₁ ht₁₀).isRegular.left.mul_add_eq_zero_iff_of_commute
    (y := (c 2 + c 3 * k) • (gammaMatrix t₁ * gamma5)) (x := c 3 • (gammaMatrix u * gamma5)) hP₂
    ((Commute.refl _).smul_left _) (by rw [smul_mul_assoc, mul_smul_comm, hu₁, smul_neg])).1 hT
  -- cancel each unit against the nonzero `P`
  have hc : ∀ {e : Module.End ℂ Dirac} {a : ℂ}, IsUnit e → P * (a • e) = 0 → a = 0 :=
    fun he ha => (smul_eq_zero.1 (by rwa [mul_smul_comm] at ha)).resolve_right
      (he.mul_left_eq_zero.not.2 hP)
  have c3 := hc (hunit hu hu₀) h3
  intro i
  fin_cases i
  exacts [hc isUnit_one h0, hc h5 h1, by simpa [c3] using hc (hunit ht₁ ht₁₀) h2, c3]

/-- **The leading-twist projections are linearly independent.** For a linearly independent pair
of transverse vectors, `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵` are linearly independent. -/
theorem linearIndependent_leadingTwistProjections {t₁ t₂ : Lorentz.Vector}
    (ht₁ : t₁ ∈ L.transverse) (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) :
    LinearIndependent ℂ (leadingTwistProjections L t₁ t₂) := by
  have hgood := Fintype.linearIndependent_iff.1 (linearIndependent_goodProjector_mul L ht₁ ht₂ ht)
  rw [leadingTwistProjections_def,
    I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero L
      (L.mem_transverse_iff.1 ht₁).1,
    I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero L
      (L.mem_transverse_iff.1 ht₂).1,
    Fintype.linearIndependent_iff]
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

/-- **The leading-twist projections exhaust the twist-two content.** For a linearly independent
pair of transverse vectors, the leading-twist part of every Dirac structure is a combination of
`γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵`. -/
theorem span_leadingTwistProjections_eq_range_leadingTwistPart {t₁ t₂ : Lorentz.Vector}
    (ht₁ : t₁ ∈ L.transverse) (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) :
    Submodule.span ℂ (Set.range (leadingTwistProjections L t₁ t₂)) =
      range (leadingTwistPart L) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [SetLike.mem_coe, mem_range_leadingTwistPart_iff, leadingTwistProjections_def]
    fin_cases i
    exacts [leadingTwistPart_gammaMatrix_nMinus L, leadingTwistPart_gammaMatrix_nMinus_mul_gamma5 L,
      leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 L (L.mem_transverse_iff.1 ht₁).1,
      leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 L (L.mem_transverse_iff.1 ht₂).1]
  · rw [finrank_span_eq_card (linearIndependent_leadingTwistProjections L ht₁ ht₂ ht),
      finrank_range_leadingTwistPart_eq_four, Fintype.card_fin]

/-- The leading-twist projections for a linearly independent pair of transverse vectors, as a
basis of the leading-twist structures: the leading-twist part of a Dirac structure has unique
coordinates along `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵`. -/
def leadingTwistBasis {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) :
    Basis (Fin 4) ℂ (range (leadingTwistPart L)) :=
  (Basis.span (linearIndependent_leadingTwistProjections L ht₁ ht₂ ht)).map
    (LinearEquiv.ofEq _ _ (span_leadingTwistProjections_eq_range_leadingTwistPart L ht₁ ht₂ ht))

@[simp]
theorem coe_leadingTwistBasis {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) (i : Fin 4) :
    (leadingTwistBasis L ht₁ ht₂ ht i : Module.End ℂ Dirac) =
      leadingTwistProjections L t₁ t₂ i := by
  simp [leadingTwistBasis, Basis.span_apply]

end EpsilonEridani.Particles.Parton
