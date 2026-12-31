/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Bilinear
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.Tactic.Module

/-!
# Graded field redefinitions of one-body NRQCD operators

A leading kinetic operator has velocity order two. After factoring out that order, a dual
number represents the operator through velocity order four. Its square-zero parameter tags
two additional powers of velocity. The change of field `1 + ε X` pulls the bilinear back by
congruence, using the formal adjoint on the left. For differential operators this adjoint is
relative to the integrated pairing, with boundary conditions that allow integration by parts.
The inverse mass factors and the Wilson coefficients at the chosen coupling order remain in
the operator coefficients.

For the leading operator `T + K`, with temporal part `T` and spatial kinetic part `K`, all
Hermitian quadratic corrections in these two operators reduce to a multiple of `K²`. An
independent correction can be carried along. In the quark bilinear, `K²` is the relativistic
kinetic operator times twice the mass. This reduction accounts for the noncommutativity of
the temporal and spatial operators, including their skew combination multiplied by an
imaginary coefficient.

The one-body basis convention is that of Bodwin, Braaten and Lepage, *Phys. Rev. D* 51 (1995)
1125, §II.A ([hep-ph/9407339](https://arxiv.org/abs/hep-ph/9407339)), where field redefinitions
eliminate extra time derivatives. The truncation uses Mathlib's `DualNumber` and
`TauCeti.dualNumberUnit`.
-/

public section

namespace EpsilonEridani.QFT.Quarkonium

variable {A : Type*} [Ring A]

section

variable [StarRing A]

/-- Two subleading operators are equivalent at leading operator `L` if a change of fields
that starts two velocity degrees above the identity pulls the first bilinear back to the
second through velocity order four. -/
def FieldRedefinitionEquiv (L P Q : A) : Prop :=
  ∃ X : A, P + (star X * L + L * X) = Q

namespace FieldRedefinitionEquiv

/-- The subleading coefficient changes by the two cross terms with the leading operator. -/
theorem iff_exists {L P Q : A} :
    FieldRedefinitionEquiv L P Q ↔ ∃ X : A, P + (star X * L + L * X) = Q := Iff.rfl

/-- The identity change of fields preserves the bilinear. -/
@[refl]
theorem refl (L P : A) : FieldRedefinitionEquiv L P P :=
  ⟨0, by simp⟩

/-- The inverse change of fields negates the subleading generator. -/
@[symm]
theorem symm {L P Q : A} (h : FieldRedefinitionEquiv L P Q) :
    FieldRedefinitionEquiv L Q P := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨-X, by simp [add_assoc]⟩

/-- Successive changes of fields add their subleading generators. -/
@[trans]
theorem trans {L P Q R : A} (hPQ : FieldRedefinitionEquiv L P Q)
    (hQR : FieldRedefinitionEquiv L Q R) : FieldRedefinitionEquiv L P R := by
  obtain ⟨X, rfl⟩ := hPQ
  obtain ⟨Y, rfl⟩ := hQR
  refine ⟨X + Y, ?_⟩
  simp only [star_add, add_mul, mul_add]
  abel

open TrivSqZeroExt in
/-- The coefficient relation is equivalent to congruence by an invertible field change
whose leading coefficient is the identity. -/
theorem iff_exists_dualNumber_unit {L P Q : A} :
    FieldRedefinitionEquiv L P Q ↔
      ∃ U : (DualNumber A)ˣ, (U : DualNumber A).fst = 1 ∧
        (1 + inr (star (U : DualNumber A).snd)) * (inl L + inr P) * (U : DualNumber A) =
          inl L + inr Q := by
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨TauCeti.dualNumberUnit X, by simp, ?_⟩
    rw [TauCeti.coe_dualNumberUnit]
    apply TrivSqZeroExt.ext
    · simp
    · simp only [DualNumber.snd_mul, fst_mul, fst_add, fst_one, fst_inr, add_zero, snd_add,
        snd_one, snd_inr, zero_add, fst_inl, snd_inl, one_mul, mul_one]
      abel
  · rintro ⟨U, hU, h⟩
    refine ⟨(U : DualNumber A).snd, ?_⟩
    have hs := congrArg (snd (R := A) (M := A)) h
    simp only [DualNumber.snd_mul, fst_mul, fst_add, fst_one, fst_inr, add_zero, snd_add,
      snd_one, snd_inr, zero_add, fst_inl, snd_inl, one_mul, hU, mul_one] at hs
    rw [← hs]
    abel

/-- The change of field leaves the subleading matrix element unchanged between factors
annihilated by the leading equation of motion on the respective sides. -/
theorem mul_eq_mul_of_onShell {L P Q x y : A} (h : FieldRedefinitionEquiv L P Q)
    (hx : x * L = 0) (hy : L * y = 0) :
    x * P * y = x * Q * y := by
  obtain ⟨X, rfl⟩ := h
  simp [mul_add, add_mul, mul_assoc, hy, ← mul_assoc x L, hx]

variable [Algebra ℂ A]

/-- The Hermitian quadratic correction in `T` and `K` reduces to a spatial kinetic square.
The temporal square and the two ordered mixed products transfer their coefficients to the
spatial square, while the independent correction `R` is unaffected. -/
theorem quadratic_kinetic [StarModule ℂ A] {T K : A} (hT : IsSelfAdjoint T) (hK : IsSelfAdjoint K)
    (a c : ℝ) (z : ℂ) (R : A) :
    FieldRedefinitionEquiv (T + K)
      (R + (a : ℂ) • T ^ 2 + z • (T * K) + star z • (K * T) + (c : ℂ) • K ^ 2)
      (R + ((c : ℂ) + a - (z + star z)) • K ^ 2) := by
  refine ⟨(-(a : ℂ) / 2) • T + ((a : ℂ) / 2 - z) • K, ?_⟩
  simp only [star_add, star_smul, star_div₀, star_neg, Complex.star_def,
    Complex.conj_ofReal, map_ofNat, map_sub, map_div₀, hT.star_eq, hK.star_eq,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pow_two]
  module

/-- A nonzero on-shell matrix element of the kinetic square fixes its coefficient
uniquely under graded field redefinition. -/
theorem kinetic_sq_coeff_eq {L K R x y : A} {a b : ℂ}
    (h : FieldRedefinitionEquiv L (R + a • K ^ 2) (R + b • K ^ 2))
    (hx : x * L = 0) (hy : L * y = 0) (hK : x * K ^ 2 * y ≠ 0) : a = b := by
  apply smul_left_injective ℂ hK
  simpa only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, add_right_inj]
    using h.mul_eq_mul_of_onShell hx hy

end FieldRedefinitionEquiv

end

namespace BilinearTerm

/-- At velocity order four, the quark bilinear correction quadratic in the leading
temporal and spatial kinetic terms can be absorbed into the relativistic kinetic term.
Its coefficient shifts by `2m (c + a - z - conj z)`, with the kinetic normalization of
`operator`. -/
theorem fieldRedefinitionEquiv_relativisticKinetic [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A)
    (hT : IsSelfAdjoint (operator m Dt D timeDeriv))
    (hK : IsSelfAdjoint (operator m Dt D kinetic))
    (a c : ℝ) (z : ℂ) (R : Matrix (Fin 2) (Fin 2) A) :
    let T := operator m Dt D timeDeriv
    let K := operator m Dt D kinetic
    FieldRedefinitionEquiv (T + K)
      (R + (a : ℂ) • T ^ 2 + z • (T * K) + star z • (K * T) + (c : ℂ) • K ^ 2)
      (R + (((c : ℂ) + a - (z + star z)) * (2 * (m.val : ℂ))) •
        operator m Dt D relativisticKinetic) := by
  intro T K
  have hKsq : K ^ 2 = (2 * (m.val : ℂ)) • operator m Dt D relativisticKinetic := by
    unfold K
    simp only [operator_kinetic, operator_relativisticKinetic, smul_pow, smul_smul]
    have hpow : (Matrix.scalar (Fin 2) (∑ j, D j ^ 2)) ^ 2 =
        Matrix.scalar (Fin 2) ((∑ j, D j ^ 2) ^ 2) := by
      simpa only [Matrix.scalarAlgHom_apply] using
        (map_pow (Matrix.scalarAlgHom (Fin 2) ℂ) (∑ j, D j ^ 2) 2).symm
    rw [hpow]
    congr 1
    have hm : (m.val : ℂ) ≠ 0 := by exact_mod_cast m.property.ne'
    field_simp
    ring
  rw [← smul_smul, ← hKsq]
  exact FieldRedefinitionEquiv.quadratic_kinetic hT hK a c z R

end BilinearTerm

end EpsilonEridani.QFT.Quarkonium
