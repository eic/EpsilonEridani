/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.FreeModule.Finite.MatrixExtensions
public import EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors
public import EpsilonEridani.Relativity.Fermions.Dirac.SpaceTimeReflection

/-!
# The leading-twist Dirac structures

A quark bilinear `\bar{ψ} Γ ψ` of a light-cone correlator splits under the good/bad decomposition
`ψ = ψ₊ + ψ₋` of `EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors` into four terms,
and only `\bar{ψ}₊ Γ ψ₊` is built from good components alone. Good components have twist one and bad
components twist two, so `\bar{ψ}₊ Γ ψ₊` is the twist-two part of the bilinear; every other term
contains a bad component, has twist at least three, and is power-suppressed in the hard scale.
Since the Dirac conjugate of the good projector is the bad projector, `\bar{ψ}₊ = \bar{ψ} P₋`,
the twist-two part of `\bar{ψ} Γ ψ` is `\bar{ψ} (P₋ Γ P₊) ψ`
(`chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul_mul_goodProjector`, from
`LightConeBasis.chiralAdjoint_goodProjector`). This module calls `P₋ Γ P₊` the *leading-twist
part* of the Dirac structure `Γ`.

The leading-twist part is a projection on the sixteen-dimensional space of Dirac structures, and
its image, the space of leading-twist structures, is the space of `Γ` with `γ⁺ Γ = Γ γ⁺ = 0`
(`leadingTwistPart_eq_self_iff`). It is four-dimensional
(`finrank_range_leadingTwistPart_eq_four`, from the general block count
`LinearMap.finrank_range_mulLeftRight`): a leading-twist structure is a map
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

* `EpsilonEridani.Particles.Parton.GTMD.leadingTwistPart`: the projection `Γ ↦ P₋ Γ P₊`.
* `EpsilonEridani.Particles.Parton.GTMD.leadingTwistProjections`: the family `γ⁺`, `γ⁺γ⁵`,
  `iσ^{t₁+}γ⁵`, `iσ^{t₂+}γ⁵`.
* `EpsilonEridani.Particles.Parton.GTMD.leadingTwistBasis`: that family as a basis of the
  leading-twist structures.

## Main statements

* `chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul_mul_goodProjector`:
  `P₊† γ⁰ Γ P₊ = γ⁰ P₋ Γ P₊`, the operator form of `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ`.
* `leadingTwistPart_eq_self_iff`: `Γ` is a leading-twist structure iff `γ⁺ Γ = Γ γ⁺ = 0`; for
  `Γ = γ⁺ Γ'` this reduces to `γ⁺ Γ' γ⁺ = 0`
  (`leadingTwistPart_gammaMatrix_nMinus_mul_eq_self_iff`).
* `finrank_range_leadingTwistPart_eq_four`: the leading-twist structures form a
  four-dimensional space.
* `leadingTwistPart_gammaMatrix_nMinus`, `leadingTwistPart_gammaMatrix_nMinus_mul_gamma5`,
  `leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5`: `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵` for `t⁺ = 0`
  (in particular transverse `t`) are leading-twist structures, using `iσ^{t+} = γ⁺ /t`
  (`LightConeBasis.I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero`);
  `leadingTwistPart_sigmaMatrix_mul_gamma5` is the `simp`-normal form of the last one.
* `linearIndependent_leadingTwistProjections`,
  `span_leadingTwistProjections_eq_range_leadingTwistPart`: `γ⁺`, `γ⁺γ⁵` and `iσ^{j+}γ⁵` for
  the two directions of a transverse basis form a basis of the leading-twist structures. The
  independence rests on that of `1`, `γ⁵`, `/t₁ γ⁵` and `/t₂ γ⁵` on the good spinors
  (`LightConeBasis.linearIndependent_goodProjector_mul_one_gamma5_gammaMatrix_mul_gamma5_pair`).
* `exists_leadingTwistPart_minkowskiAxis_two_eq`: the expansion of the leading-twist part of a Dirac
  structure in these structures, in light-front components along the `z`-axis.
* `spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`: under the space-time
  reflection `Γ ↦ S Γ* S` (`EpsilonEridani.spaceTimeReflectionSpin`), `γ⁺` is fixed and `γ⁺γ⁵`,
  `iσ^{t₁+}γ⁵`, `iσ^{t₂+}γ⁵` change sign.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell–Yan processes*,
  Nucl. Phys. B 375 (1992) 527.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323, §2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open Fermion Fermion.Dirac Module LinearMap LinearMap.BilinForm LinearMap.BilinForm.LightConeBasis
  Complex
open Lorentz.Vector (minkowskiProduct)
open EpsilonEridani.LightFront (ofLightFront ofLightFront_inl ofLightFront_inr_two)
open scoped Lorentz.Vector

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

/-! ### The leading-twist part of a Dirac structure -/

/-- The leading-twist part `P₋ Γ P₊` of a Dirac structure `Γ`: the part of the bilinear
`\bar{ψ} Γ ψ` seen by the good components, `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ`. -/
def leadingTwistPart : Module.End ℂ Dirac →ₗ[ℂ] Module.End ℂ Dirac :=
  LinearMap.mulLeftRight ℂ (L.badProjector, L.goodProjector)

theorem leadingTwistPart_def :
    leadingTwistPart L = LinearMap.mulLeftRight ℂ (L.badProjector, L.goodProjector) :=
  (rfl)

theorem leadingTwistPart_apply (Γ : Module.End ℂ Dirac) :
    leadingTwistPart L Γ = L.badProjector * Γ * L.goodProjector :=
  LinearMap.mulLeftRight_apply _ _ _

/-- **The leading-twist part is what the good components see.** In operator form,
`P₊† γ⁰ Γ P₊ = γ⁰ (P₋ Γ P₊)`, which is `\bar{ψ}₊ Γ ψ₊ = \bar{ψ} (P₋ Γ P₊) ψ` for
`\bar{ψ} = ψ† γ⁰`. -/
theorem chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul_mul_goodProjector
    (Γ : Module.End ℂ Dirac) :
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
    -- `P₋ = 1 - P₊` and `P₊ = 1 - P₋`, with `P₊ Γ = 0` and `Γ P₋ = 0`
    simp only [badProjector_eq_one_sub, sub_mul, one_mul, L.goodProjector_mul_eq_zero_iff.2 h₁,
      sub_zero]
    simp only [goodProjector_eq_one_sub, mul_sub, mul_one, L.mul_badProjector_eq_zero_iff.2 h₂,
      sub_zero]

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

/-- The transversity projection `i σ^{t+} γ⁵` is a leading-twist structure for every `t` with
`t⁺ = 0`, in particular for every transverse `t`. -/
theorem leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 {t : Lorentz.Vector}
    (ht : L.plus t = 0) :
    leadingTwistPart L (I • sigmaMatrix t L.nMinus * gamma5) =
      I • sigmaMatrix t L.nMinus * gamma5 := by
  rw [L.I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero ht, mul_assoc,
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

/-- The transversity structure `σ^{t+} γ⁵` is a leading-twist structure for every `t` with
`t⁺ = 0`: the scalar `i` of `iσ^{t+}γ⁵` cancels from
`leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5`. This is the `simp`-normal form of that
theorem, the form `simp` reaches after `map_smul` and `smul_mul_assoc` pull the scalar `i`
through the projection. -/
@[simp]
theorem leadingTwistPart_sigmaMatrix_mul_gamma5 {t : Lorentz.Vector} (ht : L.plus t = 0) :
    leadingTwistPart L (sigmaMatrix t L.nMinus * gamma5) = sigmaMatrix t L.nMinus * gamma5 := by
  have h := leadingTwistPart_I_smul_sigmaMatrix_mul_gamma5 L ht
  rw [Algebra.smul_mul_assoc, map_smul] at h
  exact ((isUnit_iff_ne_zero.2 Complex.I_ne_zero).smul_left_cancel).1 h

/-! ### The dimension count -/

/-- **The leading-twist structures form a four-dimensional space**: a leading-twist structure is
a map from the two good components to the two bad ones, extended by zero on the bad components. -/
theorem finrank_range_leadingTwistPart_eq_four : finrank ℂ (range (leadingTwistPart L)) = 4 := by
  rw [leadingTwistPart_def, finrank_range_mulLeftRight,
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

@[simp]
theorem leadingTwistProjections_zero (t₁ t₂ : Lorentz.Vector) :
    leadingTwistProjections L t₁ t₂ 0 = gammaMatrix L.nMinus :=
  (rfl)

@[simp]
theorem leadingTwistProjections_one (t₁ t₂ : Lorentz.Vector) :
    leadingTwistProjections L t₁ t₂ 1 = gammaMatrix L.nMinus * gamma5 :=
  (rfl)

@[simp]
theorem leadingTwistProjections_two (t₁ t₂ : Lorentz.Vector) :
    leadingTwistProjections L t₁ t₂ 2 = I • sigmaMatrix t₁ L.nMinus * gamma5 :=
  (rfl)

@[simp]
theorem leadingTwistProjections_three (t₁ t₂ : Lorentz.Vector) :
    leadingTwistProjections L t₁ t₂ 3 = I • sigmaMatrix t₂ L.nMinus * gamma5 :=
  (rfl)

/-- **The leading-twist projections are linearly independent.** For a linearly independent pair
of transverse vectors, `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵` are linearly independent. -/
theorem linearIndependent_leadingTwistProjections {t₁ t₂ : Lorentz.Vector}
    (ht₁ : t₁ ∈ L.transverse) (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) :
    LinearIndependent ℂ (leadingTwistProjections L t₁ t₂) := by
  have hgood := Fintype.linearIndependent_iff.1
    (L.linearIndependent_goodProjector_mul_one_gamma5_gammaMatrix_mul_gamma5_pair ht₁ ht₂ ht)
  rw [leadingTwistProjections_def,
    L.I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero
      (L.mem_transverse_iff.1 ht₁).1,
    L.I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero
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

/-- **Exhaustion along the `z`-axis.** In light-front components, with `n̂ = (0, 1, 0)` and `e_t`
the transverse axes, the leading-twist part of every Dirac structure is a combination of `γ⁺`,
`γ⁺γ⁵` and `iσ^{t+}γ⁵`. -/
theorem exists_leadingTwistPart_minkowskiAxis_two_eq (Γ : Module.End ℂ Dirac) :
    ∃ (v a : ℂ) (τ : Fin 2 → ℂ), leadingTwistPart (minkowskiAxis 2) Γ =
      v • gammaMatrix (ofLightFront 0 1 0) + a • (gammaMatrix (ofLightFront 0 1 0) * gamma5) +
        ∑ t, τ t • (I • sigmaMatrix (ofLightFront 0 0 (EuclideanSpace.single t 1))
          (ofLightFront 0 1 0) * gamma5) := by
  let e (t : Fin 2) : Lorentz.Vector := ofLightFront 0 0 (EuclideanSpace.single t 1)
  have he (t : Fin 2) : e t ∈ (minkowskiAxis (2 : Fin 3)).transverse := by
    rw [mem_transverse_minkowskiAxis_iff]
    simp [e, ofLightFront_inl, ofLightFront_inr_two]
  have hli : LinearIndependent ℝ ![e 0, e 1] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have hT := congrArg Lorentz.Vector.transversePart hxy
    exact ⟨by simpa [e] using congrArg (· 0) hT, by simpa [e] using congrArg (· 1) hT⟩
  have hΓ : leadingTwistPart (minkowskiAxis 2) Γ ∈
      Submodule.span ℂ (Set.range (leadingTwistProjections (minkowskiAxis 2) (e 0) (e 1))) := by
    rw [span_leadingTwistProjections_eq_range_leadingTwistPart _ (he 0) (he 1) hli]
    exact LinearMap.mem_range_self _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hΓ
  refine ⟨c 0, c 1, ![c 2, c 3], ?_⟩
  rw [← hc]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, minkowskiAxis_two_nMinus_eq_ofLightFront, e,
    add_assoc]

/-- The leading-twist projections for a linearly independent pair of transverse vectors, as a
basis of the leading-twist structures: the leading-twist part of a Dirac structure has unique
coordinates along `γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵`. -/
def leadingTwistBasis {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) :
    Basis (Fin 4) ℂ (range (leadingTwistPart L)) :=
  (Basis.span (linearIndependent_leadingTwistProjections L ht₁ ht₂ ht)).map
    (LinearEquiv.ofEq _ _ (span_leadingTwistProjections_eq_range_leadingTwistPart L ht₁ ht₂ ht))

@[simp]
theorem leadingTwistBasis_apply {t₁ t₂ : Lorentz.Vector} (ht₁ : t₁ ∈ L.transverse)
    (ht₂ : t₂ ∈ L.transverse) (ht : LinearIndependent ℝ ![t₁, t₂]) (i : Fin 4) :
    (leadingTwistBasis L ht₁ ht₂ ht i : Module.End ℂ Dirac) =
      leadingTwistProjections L t₁ t₂ i := by
  simp [leadingTwistBasis, Basis.span_apply]

/-- **The leading-twist projections under space-time reflection.** Conjugation by the spin matrix
`S` of the space-time reflection after complex conjugation fixes `γ⁺` and reverses the sign of
`γ⁺γ⁵`, `iσ^{t₁+}γ⁵` and `iσ^{t₂+}γ⁵`, for all real Lorentz vectors `t₁`, `t₂`. These signs enter
the space-time reflection law of the quark correlator
(`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_leadingTwistProjections`), which relates
the two staples between space-time-reflected hadron states. -/
theorem spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul
    (t₁ t₂ : Lorentz.Vector) (i : Fin 4) :
    spaceTimeReflectionSpin * chiralConj (leadingTwistProjections L t₁ t₂ i) *
        spaceTimeReflectionSpin =
      (![1, -1, -1, -1] i : ℂ) • leadingTwistProjections L t₁ t₂ i := by
  fin_cases i
  · simp
  · simpa using spaceTimeReflectionSpin_mul_chiralConj_gammaMatrix_mul_gamma5_mul L.nMinus
  · simpa using spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul_gamma5_mul t₁ L.nMinus
  · simpa using spaceTimeReflectionSpin_mul_chiralConj_I_smul_sigmaMatrix_mul_gamma5_mul t₂ L.nMinus

end EpsilonEridani.Particles.Parton.GTMD
