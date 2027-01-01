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

Between on-shell states, a matrix element vanishes on products with the leading operator
at either end. Every such matrix element is invariant under the field redefinition, and
a nonzero value on the kinetic square determines its coefficient. A free Fourier mode
of nonzero spatial momentum supplies such a matrix element.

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

/-- The change of field preserves a matrix element whose bra and ket obey the
leading equation of motion, expressed by vanishing with `L` at either end. -/
theorem matrixElement_eq [Module ℂ A] {L P Q : A} (h : FieldRedefinitionEquiv L P Q)
    (φ : A →ₗ[ℂ] ℂ) (hbra : ∀ X, φ (L * X) = 0) (hket : ∀ X, φ (X * L) = 0) :
    φ P = φ Q := by
  obtain ⟨X, rfl⟩ := h
  simp [hbra, hket]

/-- The Hermitian quadratic correction in `T` and `K` reduces to a spatial kinetic square.
The temporal square and the two ordered mixed products transfer their coefficients to the
spatial square, while the independent correction `R` is unaffected. -/
theorem quadratic_kinetic [Algebra ℂ A] [StarModule ℂ A] {T K : A}
    (hT : IsSelfAdjoint T) (hK : IsSelfAdjoint K) (a c : ℝ) (z : ℂ) (R : A) :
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
theorem kinetic_sq_coeff_eq [Module ℂ A] {L K R : A} {a b : ℂ}
    (h : FieldRedefinitionEquiv L (R + a • K ^ 2) (R + b • K ^ 2))
    (φ : A →ₗ[ℂ] ℂ) (hbra : ∀ X, φ (L * X) = 0) (hket : ∀ X, φ (X * L) = 0)
    (hK : φ (K ^ 2) ≠ 0) : a = b := by
  apply smul_left_injective ℂ hK
  simpa only [map_add, map_smul, add_right_inj] using h.matrixElement_eq φ hbra hket

end FieldRedefinitionEquiv

end

namespace BilinearTerm

-- Free constant-coefficient differential operators act by multiplication on each Fourier mode.
-- The derivatives have symbols `-iE` and `ipⱼ`. The spin-up matrix element at one mode is
-- the first diagonal entry of the symbol at that mode.
example (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := operator m Dt D timeDeriv
    let K := operator m Dt D kinetic
    ∃ φ : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₗ[ℂ] ℂ,
      (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  intro Dt D T K
  let E : ℝ := (∑ j, p j ^ 2) / (2 * m.val)
  let ev : ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ _ (E, p)
  let F : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ := ev.mapMatrix
  let φ := Matrix.entryLinearMap ℂ ℂ 0 0 ∘ₗ F.toLinearMap
  have hT : F T = (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (T.map ev) = _
    rw [show T = operator m Dt D timeDeriv from rfl, operator_map]
    simp [ev, Dt, Matrix.scalar, Matrix.smul_one_eq_diagonal, ← mul_assoc, Complex.I_mul_I]
  have hK : F K = -(E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (K.map ev) = _
    rw [show K = operator m Dt D kinetic from rfl, operator_map]
    rw [Matrix.smul_one_eq_diagonal, operator_kinetic, Matrix.scalar_apply,
      ← Matrix.diagonal_smul]
    congr 1
    funext j
    simp [ev, D, E, mul_pow, Complex.I_sq, Finset.sum_neg_distrib,
      div_eq_mul_inv, mul_comm]
  have hL : F (T + K) = 0 := by simp [hT, hK]
  have hE : E ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero two_ne_zero m.property.ne')
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by simpa [funext_iff] using hp
    exact ne_of_gt (Finset.sum_pos' (fun i _ => sq_nonneg (p i))
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro X
    change (F ((T + K) * X)) 0 0 = 0
    simp [hL]
  · intro X
    change (F (X * (T + K))) 0 0 = 0
    simp [hL]
  · change (F (K ^ 2)) 0 0 ≠ 0
    have hEc : (E : ℂ) ≠ 0 := by exact_mod_cast hE
    simp [hK, smul_pow, hEc]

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
