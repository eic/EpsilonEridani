/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# Chiral-even and chiral-odd spin insertions

A quark bilinear `ψbar Γ ψ = ψ† A ψ` is recorded by its spin insertion `A = γ⁰ Γ`, an
endomorphism of the Dirac spinors. Physlib's chiral projectors `P_L = (1 - γ⁵)/2` and
`P_R = (1 + γ⁵)/2` resolve the identity, so `A` splits into the four blocks `P_χ A P_χ'`, and the
bilinear into the terms `(P_χ ψ)† A (P_χ' ψ)`. The *chiral-even part* `P_L A P_L + P_R A P_R`
connects each chirality with itself; the *chiral-odd part* `P_L A P_R + P_R A P_L` connects
opposite chiralities. Equivalently they are the parts of `A` that commute and anticommute with
`γ⁵`, `(A ± γ⁵ A γ⁵)/2`, and `A` is chiral-even (chiral-odd) exactly when it commutes
(anticommutes) with `γ⁵`.

Since `γ⁰` anticommutes with `γ⁵`, the insertion `γ⁰ Γ` commutes with `γ⁵` exactly when `Γ`
anticommutes with it. So the vector and axial structures `γ^μ`, `γ^μ γ⁵` are chiral-even, and the
scalar, pseudoscalar and tensor structures `1`, `γ⁵`, `σ^{μν}` are chiral-odd. This is the
distinction between the chiral-even quark distributions (`f₁`, `g₁`, `g_T`) and the chiral-odd ones
(`h₁`, `h_L`, `e`). The splitting commutes with the chiral adjoint and with chiral conjugation, so
hermiticity and antiunitary symmetries act within each family.

## Main definitions

* `EpsilonEridani.chiralEvenPart`, `EpsilonEridani.chiralOddPart`: the chiral-even and
  chiral-odd parts of a Dirac endomorphism, as complex-linear projections: the idempotents
  `TauCeti.halfOneAdd` of `±` conjugation `A ↦ γ⁵ A γ⁵` by `γ⁵`, which squares to the identity
  (`EpsilonEridani.mulLeftRight_gamma5_mul_self`).

## Main statements

* `EpsilonEridani.chiralEvenPart_add_chiralOddPart`: the two parts add up to the endomorphism.
* `EpsilonEridani.chiralEvenPart_eq_smul`, `EpsilonEridani.chiralOddPart_eq_smul`: the parts are
  `(A ± γ⁵ A γ⁵)/2`.
* `EpsilonEridani.isIdempotentElem_chiralEvenPart`, `EpsilonEridani.isIdempotentElem_chiralOddPart`,
  `EpsilonEridani.chiralEvenPart_mul_chiralOddPart`: the parts are complementary orthogonal
  idempotents.
* `EpsilonEridani.chiralEvenPart_eq_self_iff`, `EpsilonEridani.chiralOddPart_eq_self_iff`,
  `EpsilonEridani.mem_range_chiralEvenPart_iff`, `EpsilonEridani.mem_range_chiralOddPart_iff`: an
  endomorphism is its own chiral-even (chiral-odd) part, or lies in its range, exactly when it
  commutes (anticommutes) with `γ⁵`.
* `EpsilonEridani.leftChiralProjector_mul_mul_leftChiralProjector_eq_zero`,
  `EpsilonEridani.rightChiralProjector_mul_mul_rightChiralProjector_eq_zero`: an endomorphism
  anticommuting with `γ⁵` connects no chirality with itself.
* `EpsilonEridani.commute_gamma5_gamma_inl_zero_mul_iff`: `γ⁰ Γ` commutes with `γ⁵` exactly when
  `Γ` anticommutes with it.
* `EpsilonEridani.commute_gamma5_vectorSpinInsertion`,
  `EpsilonEridani.commute_gamma5_vectorSpinInsertion_mul_gamma5`,
  `EpsilonEridani.gamma5_mul_gamma_inl_zero_mul_sigmaMatrix`: the vector and axial insertions are
  chiral-even and the tensor insertion is chiral-odd.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell-Yan processes*, Nucl. Phys.
  B **375** (1992) 527: the chiral-even and chiral-odd quark distributions.
-/

public section

namespace EpsilonEridani

open Fermion Fermion.Dirac

/-! ### The chiral projectors under the chiral adjoint and conjugation -/

/-- The left chiral projector is self-adjoint. -/
@[simp]
theorem chiralAdjoint_leftChiralProjector :
    chiralAdjoint leftChiralProjector = leftChiralProjector := by
  simp [leftChiralProjector]

/-- The right chiral projector is self-adjoint. -/
@[simp]
theorem chiralAdjoint_rightChiralProjector :
    chiralAdjoint rightChiralProjector = rightChiralProjector := by
  simp [rightChiralProjector]

/-- The left chiral projector is real in the chiral basis. -/
@[simp]
theorem chiralConj_leftChiralProjector : chiralConj leftChiralProjector = leftChiralProjector := by
  simp [leftChiralProjector]

/-- The right chiral projector is real in the chiral basis. -/
@[simp]
theorem chiralConj_rightChiralProjector :
    chiralConj rightChiralProjector = rightChiralProjector := by
  simp [rightChiralProjector]

/-! ### Conjugation by `γ⁵` -/

/-- Conjugation `A ↦ γ⁵ A γ⁵` of the Dirac endomorphisms squares to the identity, as `γ⁵` does. -/
theorem mulLeftRight_gamma5_mul_self :
    LinearMap.mulLeftRight ℂ (gamma5, gamma5) * LinearMap.mulLeftRight ℂ (gamma5, gamma5) = 1 := by
  ext A : 1
  simp only [mul_apply_eq_comp, LinearMap.mulLeftRight_apply, one_apply_eq_self, ← mul_assoc,
    gamma5_mul_self, one_mul]
  rw [mul_assoc, gamma5_mul_self, mul_one]

/-- An endomorphism is fixed by conjugation with `γ⁵` exactly when it commutes with `γ⁵`. -/
theorem gamma5_mul_mul_gamma5_eq_self_iff {A : Module.End ℂ Dirac} :
    gamma5 * A * gamma5 = A ↔ Commute gamma5 A := by
  refine ⟨fun h => ?_, fun h => by rw [h.eq, mul_assoc, gamma5_mul_self, mul_one]⟩
  rw [Commute, SemiconjBy]
  conv_lhs => rw [← h]
  rw [← mul_assoc, ← mul_assoc, gamma5_mul_self, one_mul]

/-- An endomorphism is negated by conjugation with `γ⁵` exactly when it anticommutes with `γ⁵`. -/
theorem gamma5_mul_mul_gamma5_eq_neg_iff {A : Module.End ℂ Dirac} :
    gamma5 * A * gamma5 = -A ↔ gamma5 * A = -(A * gamma5) := by
  refine ⟨fun h => ?_, fun h => by rw [h, neg_mul, mul_assoc, gamma5_mul_self, mul_one]⟩
  have h' := congrArg (· * gamma5) h
  simp only [mul_assoc, gamma5_mul_self, mul_one, neg_mul] at h'
  exact h'

/-! ### The chiral-even and chiral-odd parts -/

/-- The chiral-even part `(A + γ⁵ A γ⁵)/2 = P_L A P_L + P_R A P_R` of a Dirac endomorphism `A`
(`chiralEvenPart_apply`): the part of the spin insertion `A = γ⁰ Γ` of a quark bilinear that
connects each chirality with itself. It is the idempotent `TauCeti.halfOneAdd` of conjugation by
`γ⁵`. -/
noncomputable def chiralEvenPart : Module.End ℂ (Module.End ℂ Dirac) :=
  TauCeti.halfOneAdd ℂ (LinearMap.mulLeftRight ℂ (gamma5, gamma5))

/-- The chiral-odd part `(A - γ⁵ A γ⁵)/2 = P_L A P_R + P_R A P_L` of a Dirac endomorphism `A`
(`chiralOddPart_apply`): the part of the spin insertion `A = γ⁰ Γ` of a quark bilinear that
connects opposite chiralities. It is the idempotent `TauCeti.halfOneAdd` of minus conjugation by
`γ⁵`. -/
noncomputable def chiralOddPart : Module.End ℂ (Module.End ℂ Dirac) :=
  TauCeti.halfOneAdd ℂ (-LinearMap.mulLeftRight ℂ (gamma5, gamma5))

/-- The chiral-even part is the idempotent `TauCeti.halfOneAdd` of conjugation by `γ⁵`. -/
theorem chiralEvenPart_def :
    chiralEvenPart = TauCeti.halfOneAdd ℂ (LinearMap.mulLeftRight ℂ (gamma5, gamma5)) := (rfl)

/-- The chiral-odd part is the idempotent `TauCeti.halfOneAdd` of minus conjugation by `γ⁵`. -/
theorem chiralOddPart_def :
    chiralOddPart = TauCeti.halfOneAdd ℂ (-LinearMap.mulLeftRight ℂ (gamma5, gamma5)) := (rfl)

/-- The chiral-even part is `(A + γ⁵ A γ⁵)/2`. -/
theorem chiralEvenPart_eq_smul (A : Module.End ℂ Dirac) :
    chiralEvenPart A = (2 : ℂ)⁻¹ • (A + gamma5 * A * gamma5) := by
  simp [chiralEvenPart_def, TauCeti.halfOneAdd_def, invOf_eq_inv]

/-- The chiral-odd part is `(A - γ⁵ A γ⁵)/2`. -/
theorem chiralOddPart_eq_smul (A : Module.End ℂ Dirac) :
    chiralOddPart A = (2 : ℂ)⁻¹ • (A - gamma5 * A * gamma5) := by
  simp [chiralOddPart_def, TauCeti.halfOneAdd_def, invOf_eq_inv, sub_eq_add_neg]

/-- The chiral-even part is `P_L A P_L + P_R A P_R`. -/
theorem chiralEvenPart_apply (A : Module.End ℂ Dirac) :
    chiralEvenPart A =
      leftChiralProjector * A * leftChiralProjector +
        rightChiralProjector * A * rightChiralProjector := by
  simp only [chiralEvenPart_eq_smul, leftChiralProjector, rightChiralProjector, smul_mul_assoc,
    mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
  module

/-- The chiral-odd part is `P_L A P_R + P_R A P_L`. -/
theorem chiralOddPart_apply (A : Module.End ℂ Dirac) :
    chiralOddPart A =
      leftChiralProjector * A * rightChiralProjector +
        rightChiralProjector * A * leftChiralProjector := by
  simp only [chiralOddPart_eq_smul, leftChiralProjector, rightChiralProjector, smul_mul_assoc,
    mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
  module

/-- The chiral-even and chiral-odd parts add up to the identity. -/
@[simp]
theorem chiralEvenPart_add_chiralOddPart_eq_one : chiralEvenPart + chiralOddPart = 1 :=
  TauCeti.halfOneAdd_add_halfOneAdd_neg ℂ _

/-- Every Dirac endomorphism is the sum of its chiral-even and chiral-odd parts. -/
@[simp]
theorem chiralEvenPart_add_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralEvenPart A + chiralOddPart A = A := by
  rw [← LinearMap.add_apply, chiralEvenPart_add_chiralOddPart_eq_one, one_apply_eq_self]

/-- The chiral-even part is idempotent. -/
theorem isIdempotentElem_chiralEvenPart : IsIdempotentElem chiralEvenPart :=
  TauCeti.isIdempotentElem_halfOneAdd ℂ mulLeftRight_gamma5_mul_self

/-- The chiral-odd part is idempotent. -/
theorem isIdempotentElem_chiralOddPart : IsIdempotentElem chiralOddPart :=
  TauCeti.isIdempotentElem_halfOneAdd_neg ℂ mulLeftRight_gamma5_mul_self

/-- The chiral-even part is idempotent, as a product of endomorphisms. -/
@[simp]
theorem chiralEvenPart_mul_self : chiralEvenPart * chiralEvenPart = chiralEvenPart :=
  isIdempotentElem_chiralEvenPart.eq

/-- The chiral-odd part is idempotent, as a product of endomorphisms. -/
@[simp]
theorem chiralOddPart_mul_self : chiralOddPart * chiralOddPart = chiralOddPart :=
  isIdempotentElem_chiralOddPart.eq

/-- The chiral-even part annihilates the chiral-odd part. -/
@[simp]
theorem chiralEvenPart_mul_chiralOddPart : chiralEvenPart * chiralOddPart = 0 :=
  TauCeti.halfOneAdd_mul_halfOneAdd_neg ℂ mulLeftRight_gamma5_mul_self

/-- The chiral-odd part annihilates the chiral-even part. -/
@[simp]
theorem chiralOddPart_mul_chiralEvenPart : chiralOddPart * chiralEvenPart = 0 :=
  TauCeti.halfOneAdd_neg_mul_halfOneAdd ℂ mulLeftRight_gamma5_mul_self

/-- Conjugation by `γ⁵` acts on a Dirac endomorphism as `A ↦ γ⁵ A γ⁵`. -/
theorem mulLeftRight_gamma5_smul (A : Module.End ℂ Dirac) :
    LinearMap.mulLeftRight ℂ (gamma5, gamma5) • A = gamma5 * A * gamma5 := by
  rw [Module.End.smul_def, LinearMap.mulLeftRight_apply]

/-- The chiral-even part acts as the idempotent `TauCeti.halfOneAdd` of conjugation by `γ⁵`. -/
theorem chiralEvenPart_apply_eq_halfOneAdd_smul (A : Module.End ℂ Dirac) :
    chiralEvenPart A = TauCeti.halfOneAdd ℂ (LinearMap.mulLeftRight ℂ (gamma5, gamma5)) • A := by
  rw [chiralEvenPart_def, Module.End.smul_def]

/-- The chiral-odd part acts as the idempotent `TauCeti.halfOneAdd` of minus conjugation by
`γ⁵`. -/
theorem chiralOddPart_apply_eq_halfOneAdd_smul (A : Module.End ℂ Dirac) :
    chiralOddPart A = TauCeti.halfOneAdd ℂ (-LinearMap.mulLeftRight ℂ (gamma5, gamma5)) • A := by
  rw [chiralOddPart_def, Module.End.smul_def]

/-- An endomorphism is its own chiral-even part exactly when it commutes with `γ⁵`. -/
@[simp]
theorem chiralEvenPart_eq_self_iff {A : Module.End ℂ Dirac} :
    chiralEvenPart A = A ↔ Commute gamma5 A := by
  rw [chiralEvenPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_self_iff,
    mulLeftRight_gamma5_smul, gamma5_mul_mul_gamma5_eq_self_iff]

/-- An endomorphism is its own chiral-odd part exactly when it anticommutes with `γ⁵`. -/
@[simp]
theorem chiralOddPart_eq_self_iff {A : Module.End ℂ Dirac} :
    chiralOddPart A = A ↔ gamma5 * A = -(A * gamma5) := by
  rw [chiralOddPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_self_iff, neg_smul,
    mulLeftRight_gamma5_smul, neg_eq_iff_eq_neg, gamma5_mul_mul_gamma5_eq_neg_iff]

/-- The chiral-odd part vanishes exactly when the endomorphism commutes with `γ⁵`. -/
@[simp]
theorem chiralOddPart_eq_zero_iff {A : Module.End ℂ Dirac} :
    chiralOddPart A = 0 ↔ Commute gamma5 A := by
  rw [chiralOddPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_zero_iff, neg_smul,
    mulLeftRight_gamma5_smul, neg_inj, gamma5_mul_mul_gamma5_eq_self_iff]

/-- The chiral-even part vanishes exactly when the endomorphism anticommutes with `γ⁵`. -/
@[simp]
theorem chiralEvenPart_eq_zero_iff {A : Module.End ℂ Dirac} :
    chiralEvenPart A = 0 ↔ gamma5 * A = -(A * gamma5) := by
  rw [chiralEvenPart_apply_eq_halfOneAdd_smul, TauCeti.halfOneAdd_smul_eq_zero_iff,
    mulLeftRight_gamma5_smul, gamma5_mul_mul_gamma5_eq_neg_iff]

/-- The chiral-even endomorphisms, the range of the chiral-even part, are those commuting with
`γ⁵`. -/
-- `simp↓`: the simp lemma `LinearMap.mem_range'` would otherwise first rewrite the membership
-- into an existential, which no simp lemma closes.
@[simp↓]
theorem mem_range_chiralEvenPart_iff {A : Module.End ℂ Dirac} :
    A ∈ LinearMap.range chiralEvenPart ↔ Commute gamma5 A := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff isIdempotentElem_chiralEvenPart,
    chiralEvenPart_eq_self_iff]

/-- The chiral-odd endomorphisms, the range of the chiral-odd part, are those anticommuting with
`γ⁵`. -/
-- `simp↓`: the simp lemma `LinearMap.mem_range'` would otherwise first rewrite the membership
-- into an existential, which no simp lemma closes.
@[simp↓]
theorem mem_range_chiralOddPart_iff {A : Module.End ℂ Dirac} :
    A ∈ LinearMap.range chiralOddPart ↔ gamma5 * A = -(A * gamma5) := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff isIdempotentElem_chiralOddPart,
    chiralOddPart_eq_self_iff]

/-- The chiral-even part is idempotent: a chiral-even endomorphism is its own chiral-even part. -/
@[simp]
theorem chiralEvenPart_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralEvenPart (chiralEvenPart A) = chiralEvenPart A :=
  congrArg (· A) isIdempotentElem_chiralEvenPart.eq

/-- The chiral-odd part is idempotent: a chiral-odd endomorphism is its own chiral-odd part. -/
@[simp]
theorem chiralOddPart_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralOddPart (chiralOddPart A) = chiralOddPart A :=
  congrArg (· A) isIdempotentElem_chiralOddPart.eq

/-- The chiral-odd part annihilates the chiral-even part: a chiral-even endomorphism has no
chiral-odd part. -/
@[simp]
theorem chiralOddPart_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralOddPart (chiralEvenPart A) = 0 :=
  congrArg (· A) chiralOddPart_mul_chiralEvenPart

/-- The chiral-even part annihilates the chiral-odd part: a chiral-odd endomorphism has no
chiral-even part. -/
@[simp]
theorem chiralEvenPart_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralEvenPart (chiralOddPart A) = 0 :=
  congrArg (· A) chiralEvenPart_mul_chiralOddPart

/-- The chiral-even part commutes with `γ⁵`. -/
theorem commute_gamma5_chiralEvenPart (A : Module.End ℂ Dirac) :
    Commute gamma5 (chiralEvenPart A) :=
  chiralEvenPart_eq_self_iff.1 (chiralEvenPart_chiralEvenPart A)

/-- The chiral-odd part anticommutes with `γ⁵`. -/
theorem gamma5_mul_chiralOddPart (A : Module.End ℂ Dirac) :
    gamma5 * chiralOddPart A = -(chiralOddPart A * gamma5) :=
  chiralOddPart_eq_self_iff.1 (chiralOddPart_chiralOddPart A)

/-- Taking the chiral adjoint commutes with taking the chiral-even part. -/
@[simp]
theorem chiralAdjoint_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralEvenPart A) = chiralEvenPart (chiralAdjoint A) := by
  simp [chiralEvenPart_apply, mul_assoc]

/-- Taking the chiral adjoint commutes with taking the chiral-odd part. -/
@[simp]
theorem chiralAdjoint_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralOddPart A) = chiralOddPart (chiralAdjoint A) := by
  simp [chiralOddPart_apply, mul_assoc, add_comm]

/-- Chiral conjugation commutes with taking the chiral-even part. -/
@[simp]
theorem chiralConj_chiralEvenPart (A : Module.End ℂ Dirac) :
    chiralConj (chiralEvenPart A) = chiralEvenPart (chiralConj A) := by
  simp [chiralEvenPart_apply]

/-- Chiral conjugation commutes with taking the chiral-odd part. -/
@[simp]
theorem chiralConj_chiralOddPart (A : Module.End ℂ Dirac) :
    chiralConj (chiralOddPart A) = chiralOddPart (chiralConj A) := by
  simp [chiralOddPart_apply]

/-- The left chiral projector is the idempotent `TauCeti.halfOneAdd` of `-γ⁵`. -/
theorem leftChiralProjector_eq_halfOneAdd :
    leftChiralProjector = TauCeti.halfOneAdd ℂ (-gamma5) := by
  rw [leftChiralProjector, TauCeti.halfOneAdd_def, invOf_eq_inv, sub_eq_add_neg]

/-- The right chiral projector is the idempotent `TauCeti.halfOneAdd` of `γ⁵`. -/
theorem rightChiralProjector_eq_halfOneAdd :
    rightChiralProjector = TauCeti.halfOneAdd ℂ gamma5 := by
  rw [rightChiralProjector, TauCeti.halfOneAdd_def, invOf_eq_inv]

/-- The left chiral projector moves past an endomorphism anticommuting with `γ⁵` by switching
chirality, `P_L A = A P_R`. -/
theorem leftChiralProjector_mul_eq_mul_rightChiralProjector {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    leftChiralProjector * A = A * rightChiralProjector := by
  rw [leftChiralProjector_eq_halfOneAdd, rightChiralProjector_eq_halfOneAdd]
  exact (TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul ℂ hA).symm

/-- The right chiral projector moves past an endomorphism anticommuting with `γ⁵` by switching
chirality, `P_R A = A P_L`. -/
theorem rightChiralProjector_mul_eq_mul_leftChiralProjector {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    rightChiralProjector * A = A * leftChiralProjector := by
  have h := TauCeti.mul_halfOneAdd_eq_halfOneAdd_neg_mul ℂ (ω := -gamma5) (x := A)
    (by rw [neg_mul, mul_neg, hA])
  rw [neg_neg] at h
  rw [leftChiralProjector_eq_halfOneAdd, rightChiralProjector_eq_halfOneAdd]
  exact h.symm

/-- An endomorphism anticommuting with `γ⁵` does not connect the left chirality with itself,
`P_L A P_L = 0`. -/
theorem leftChiralProjector_mul_mul_leftChiralProjector_eq_zero {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    leftChiralProjector * (A * leftChiralProjector) = 0 := by
  rw [← mul_assoc, leftChiralProjector_mul_eq_mul_rightChiralProjector hA, mul_assoc,
    rightChiralProjector_mul_leftChiralProjector, mul_zero]

/-- An endomorphism anticommuting with `γ⁵` does not connect the right chirality with itself,
`P_R A P_R = 0`. -/
theorem rightChiralProjector_mul_mul_rightChiralProjector_eq_zero {A : Module.End ℂ Dirac}
    (hA : gamma5 * A = -(A * gamma5)) :
    rightChiralProjector * (A * rightChiralProjector) = 0 := by
  rw [← mul_assoc, rightChiralProjector_mul_eq_mul_leftChiralProjector hA, mul_assoc,
    leftChiralProjector_mul_rightChiralProjector, mul_zero]

/-! ### The standard Dirac structures -/

/-- The insertion `γ⁰ Γ` commutes with `γ⁵` exactly when `Γ` anticommutes with it: a Dirac
structure `Γ` anticommuting with `γ⁵` gives a chiral-even bilinear `ψbar Γ ψ`. -/
theorem commute_gamma5_gamma_inl_zero_mul_iff {Γ : Module.End ℂ Dirac} :
    Commute gamma5 (gamma (Sum.inl 0) * Γ) ↔ gamma5 * Γ = -(Γ * gamma5) := by
  rw [Commute, SemiconjBy, ← mul_assoc, gamma5_mul_gamma, neg_mul, mul_assoc, mul_assoc, ← mul_neg,
    (isUnit_gamma (Sum.inl 0)).mul_right_inj, neg_eq_iff_eq_neg]

/-- The insertion `γ⁰ Γ` anticommutes with `γ⁵` exactly when `Γ` commutes with it: a Dirac
structure `Γ` commuting with `γ⁵` gives a chiral-odd bilinear `ψbar Γ ψ`. -/
theorem gamma5_mul_gamma_inl_zero_mul_eq_neg_iff {Γ : Module.End ℂ Dirac} :
    gamma5 * (gamma (Sum.inl 0) * Γ) = -(gamma (Sum.inl 0) * Γ * gamma5) ↔
      Commute gamma5 Γ := by
  rw [← mul_assoc, gamma5_mul_gamma, neg_mul, neg_inj, mul_assoc, mul_assoc,
    (isUnit_gamma (Sum.inl 0)).mul_right_inj, Commute, SemiconjBy]

/-- The vector insertion `γ⁰ /v` is chiral-even. -/
theorem commute_gamma5_vectorSpinInsertion (v : Lorentz.Vector) :
    Commute gamma5 (vectorSpinInsertion v) := by
  rw [vectorSpinInsertion_apply, commute_gamma5_gamma_inl_zero_mul_iff]
  exact gamma5_mul_gammaMatrix v

/-- The axial insertion `γ⁰ /v γ⁵` is chiral-even. -/
theorem commute_gamma5_vectorSpinInsertion_mul_gamma5 (v : Lorentz.Vector) :
    Commute gamma5 (vectorSpinInsertion v * gamma5) :=
  (commute_gamma5_vectorSpinInsertion v).mul_right (Commute.refl gamma5)

/-- The tensor insertion `γ⁰ σ^{vw}` is chiral-odd. -/
theorem gamma5_mul_gamma_inl_zero_mul_sigmaMatrix (v w : Lorentz.Vector) :
    gamma5 * (gamma (Sum.inl 0) * sigmaMatrix v w) =
      -(gamma (Sum.inl 0) * sigmaMatrix v w * gamma5) :=
  gamma5_mul_gamma_inl_zero_mul_eq_neg_iff.2 (commute_gamma5_sigmaMatrix v w)

end EpsilonEridani
