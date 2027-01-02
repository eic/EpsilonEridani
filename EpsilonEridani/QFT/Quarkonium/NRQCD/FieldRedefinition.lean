/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Bilinear
public import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.DualNumber.Basic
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
kinetic operator times twice the mass. In the antiquark bilinear, it is the relativistic
kinetic operator times minus twice the mass. This reduction accounts for the noncommutativity of
the temporal and spatial operators, including their skew combination multiplied by an
imaginary coefficient.

The one-body basis convention is that of Bodwin, Braaten and Lepage, *Phys. Rev. D* 51 (1995)
1125, §II.A ([hep-ph/9407339](https://arxiv.org/abs/hep-ph/9407339)), where field redefinitions
eliminate extra time derivatives. The truncation uses Mathlib's `DualNumber` and
`TauCeti.dualNumberUnit`.
-/

public section

namespace EpsilonEridani.QFT.Quarkonium

variable {A : Type*}

/-- Two subleading operators are equivalent at leading operator `L` if a change of fields
that starts two velocity degrees above the identity pulls the first bilinear back to the
second through velocity order four. -/
def FieldRedefinitionEquivalent [NonUnitalRing A] [StarRing A] (L P Q : A) : Prop :=
  ∃ X : A, P + (star X * L + L * X) = Q

namespace FieldRedefinitionEquivalent

section

variable [NonUnitalRing A] [StarRing A]

/-- The subleading coefficient changes by the two cross terms with the leading operator. -/
theorem iff_exists {L P Q : A} :
    FieldRedefinitionEquivalent L P Q ↔ ∃ X : A, P + (star X * L + L * X) = Q := Iff.rfl

/-- With zero leading operator, equivalent corrections are equal. -/
@[simp]
theorem zero_leading_iff {P Q : A} :
    FieldRedefinitionEquivalent 0 P Q ↔ P = Q := by
  simp [iff_exists]

/-- The identity change of fields preserves the bilinear. -/
@[refl, simp]
theorem refl (L P : A) : FieldRedefinitionEquivalent L P P :=
  ⟨0, by simp⟩

/-- The inverse change of fields negates the subleading generator. -/
@[symm]
theorem symm {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) :
    FieldRedefinitionEquivalent L Q P := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨-X, by simp [add_assoc]⟩

/-- Successive changes of fields add their subleading generators. -/
@[trans]
theorem trans {L P Q R : A} (hPQ : FieldRedefinitionEquivalent L P Q)
    (hQR : FieldRedefinitionEquivalent L Q R) : FieldRedefinitionEquivalent L P R := by
  obtain ⟨X, rfl⟩ := hPQ
  obtain ⟨Y, rfl⟩ := hQR
  refine ⟨X + Y, ?_⟩
  simp only [star_add, add_mul, mul_add]
  abel

/-- Equivalent corrections can be added at the same leading operator. -/
theorem add {L P Q P' Q' : A} (h : FieldRedefinitionEquivalent L P Q)
    (h' : FieldRedefinitionEquivalent L P' Q') :
    FieldRedefinitionEquivalent L (P + P') (Q + Q') := by
  obtain ⟨X, rfl⟩ := h
  obtain ⟨Y, rfl⟩ := h'
  refine ⟨X + Y, ?_⟩
  simp only [star_add, add_mul, mul_add]
  abel

/-- Adding the same correction on the left preserves equivalence. -/
theorem add_left {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) (R : A) :
    FieldRedefinitionEquivalent L (R + P) (R + Q) :=
  (refl L R).add h

/-- Adding the same correction on the right preserves equivalence. -/
theorem add_right {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) (R : A) :
    FieldRedefinitionEquivalent L (P + R) (Q + R) :=
  h.add (refl L R)

/-- Negating both corrections preserves equivalence. -/
theorem neg {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) :
    FieldRedefinitionEquivalent L (-P) (-Q) := by
  obtain ⟨X, rfl⟩ := h
  refine ⟨-X, ?_⟩
  simp only [star_neg, neg_mul, mul_neg]
  abel

/-- A common summand on the left can be cancelled from equivalent corrections. -/
@[simp]
theorem add_left_iff {L P Q R : A} :
    FieldRedefinitionEquivalent L (R + P) (R + Q) ↔ FieldRedefinitionEquivalent L P Q :=
  ⟨fun h => by simpa only [← add_assoc, neg_add_cancel, zero_add] using h.add_left (-R),
    fun h => h.add_left R⟩

/-- A common summand on the right can be cancelled from equivalent corrections. -/
@[simp]
theorem add_right_iff {L P Q R : A} :
    FieldRedefinitionEquivalent L (P + R) (Q + R) ↔ FieldRedefinitionEquivalent L P Q :=
  ⟨fun h => by simpa only [add_assoc, add_neg_cancel, add_zero] using h.add_right (-R),
    fun h => h.add_right R⟩

/-- Simultaneous negation can be cancelled from equivalent corrections. -/
@[simp]
theorem neg_iff {L P Q : A} :
    FieldRedefinitionEquivalent L (-P) (-Q) ↔ FieldRedefinitionEquivalent L P Q :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, neg⟩

/-- At a self-adjoint leading operator, equivalent corrections have the same self-adjointness. -/
theorem isSelfAdjoint_iff {L P Q : A} (h : FieldRedefinitionEquivalent L P Q)
    (hL : IsSelfAdjoint L) : IsSelfAdjoint P ↔ IsSelfAdjoint Q := by
  obtain ⟨X, rfl⟩ := h
  have hΔ : IsSelfAdjoint (star X * L + L * X) := by
    simp only [IsSelfAdjoint, star_add, star_mul, star_star, hL.star_eq, add_comm]
  exact ⟨fun hP => hP.add hΔ, fun hQ => by simpa only [add_sub_cancel_right] using hQ.sub hΔ⟩

/-- The change of field preserves a matrix element whose bra and ket obey the
leading equation of motion, expressed by vanishing with `L` at either end. -/
theorem map_eq {B F : Type*} [AddMonoid B] [FunLike F A B] [AddMonoidHomClass F A B]
    {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) (φ : F)
    (hbra : ∀ X, φ (L * X) = 0) (hket : ∀ X, φ (X * L) = 0) :
    φ P = φ Q := by
  obtain ⟨X, rfl⟩ := h
  simp [hbra, hket]

/-- A nonzero on-shell matrix element of an operator fixes its coefficient
uniquely under graded field redefinition with a common background correction. -/
theorem smul_coeff_eq {𝕜 B : Type*} [Ring 𝕜] [IsCancelMulZero 𝕜] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [Module.IsTorsionFree 𝕜 B] {L O R : A} {a b : 𝕜}
    (h : FieldRedefinitionEquivalent L (R + a • O) (R + b • O))
    (φ : A →ₗ[𝕜] B) (hbra : ∀ X, φ (L * X) = 0) (hket : ∀ X, φ (X * L) = 0)
    (hO : φ O ≠ 0) : a = b := by
  apply smul_left_injective 𝕜 hO
  simpa only [map_add, map_smul, add_right_inj] using h.map_eq φ hbra hket

/-- A star-preserving homomorphism transports graded field redefinitions. -/
theorem map {B F : Type*} [NonUnitalRing B] [StarRing B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] [StarHomClass F A B] {L P Q : A}
    (h : FieldRedefinitionEquivalent L P Q) (f : F) :
    FieldRedefinitionEquivalent (f L) (f P) (f Q) := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨f X, by simp only [map_add, map_mul, map_star]⟩

/-- Scaling by a star-fixed scalar preserves equivalence. -/
theorem smul {𝕜 : Type*} [Star 𝕜] [DistribSMul 𝕜 A] [StarModule 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) (r : 𝕜) (hr : IsSelfAdjoint r) :
    FieldRedefinitionEquivalent L (r • P) (r • Q) := by
  obtain ⟨X, rfl⟩ := h
  refine ⟨r • X, ?_⟩
  simp only [star_smul, hr.star_eq, smul_mul_assoc, mul_smul_comm, smul_add]

end

variable [Ring A] [StarRing A]

open TrivSqZeroExt in
/-- The coefficient relation is equivalent to congruence by an invertible field change
whose leading coefficient is the identity. -/
theorem iff_exists_dualNumber_unit_congruence {L P Q : A} :
    FieldRedefinitionEquivalent L P Q ↔
      ∃ U : (DualNumber A)ˣ, (U : DualNumber A).fst = 1 ∧
        (1 + inr (star (U : DualNumber A).snd)) * (inl L + inr P) * (U : DualNumber A) =
          inl L + inr Q := by
  have hcongr (U : DualNumber A) (hU : U.fst = 1) :
      (1 + inr (star U.snd)) * (inl L + inr P) * U =
        inl L + inr (P + (star U.snd * L + L * U.snd)) := by
    apply TrivSqZeroExt.ext
    · simp [hU]
    · simp [hU]
      abel
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨TauCeti.dualNumberUnit X, by simp, ?_⟩
    simpa [TauCeti.coe_dualNumberUnit] using hcongr (TauCeti.dualNumberUnit X) (by simp)
  · rintro ⟨U, hU, h⟩
    rw [hcongr _ hU] at h
    exact ⟨(U : DualNumber A).snd, by
      simpa using congrArg (snd (R := A) (M := A)) h⟩

/-- A quadratic correction in `T` and `K` reduces to a spatial kinetic square.
The temporal square and the two adjoint mixed terms transfer their coefficients to the
spatial square. -/
theorem quadratic_correction_equiv_smul_kinetic_sq [Algebra ℂ A] [StarModule ℂ A] {T K : A}
    (hT : IsSelfAdjoint T) (hK : IsSelfAdjoint K) (a : ℝ) (c z : ℂ) :
    FieldRedefinitionEquivalent (T + K)
      ((a : ℂ) • T ^ 2 + z • (T * K) + star z • (K * T) + c • K ^ 2)
      ((c + a - (z + star z)) • K ^ 2) := by
  refine ⟨(-(a : ℂ) / 2) • T + ((a : ℂ) / 2 - z) • K, ?_⟩
  have ha : star (a : ℂ) = a := Complex.conj_ofReal a
  simp [star_add, star_smul, star_div₀, star_neg, ha, hT.star_eq, hK.star_eq,
    add_mul, mul_add, pow_two]
  module

end FieldRedefinitionEquivalent

variable [Ring A]

namespace BilinearTerm

/-- The spin-up matrix element at one free Fourier mode. Constant-coefficient
operators act on that mode by their symbols at energy `E` and spatial momentum `p`. -/
def freeFourierModeMatrixElement (E : ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ 0 0 ∘ₗ ((Pi.evalAlgHom ℂ _ (E, p)).mapMatrix).toLinearMap

/-- The spin-up matrix element is the first diagonal entry evaluated at the mode. -/
@[simp]
theorem freeFourierModeMatrixElement_apply (E : ℝ) (p : Fin 3 → ℝ)
    (X : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ)) :
    freeFourierModeMatrixElement E p X = X 0 0 (E, p) := by
  simp [freeFourierModeMatrixElement, AlgHom.mapMatrix_apply]

-- The temporal and spatial derivatives have symbols `-iE` and `ipⱼ`.
private theorem free_onShell_matrixElement_smul
    (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := operator m Dt D timeDeriv
    let K := (s : ℂ) • operator m Dt D kinetic
    let E : ℝ := (∑ j, p j ^ 2) / (2 * m.val)
    let φ := freeFourierModeMatrixElement (s * E) p
    (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  intro Dt D T K E φ
  let ev : ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ _ (s * E, p)
  let F : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ := ev.mapMatrix
  have hT : F T = ((s * E : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [F, T, AlgHom.mapMatrix_apply, operator_map]
    simp [ev, Dt, Matrix.scalar, Matrix.smul_one_eq_diagonal, ← mul_assoc, Complex.I_mul_I]
  have hK₀ : F (operator m Dt D kinetic) = -(E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [F, AlgHom.mapMatrix_apply, operator_map]
    rw [Matrix.smul_one_eq_diagonal, operator_kinetic, Matrix.scalar_apply,
      ← Matrix.diagonal_smul]
    congr 1
    funext j
    simp [ev, D, E, mul_pow, Complex.I_sq, Finset.sum_neg_distrib,
      div_eq_mul_inv, mul_comm]
  have hK : F K = -((s * E : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [K, map_smul, hK₀, smul_smul, Complex.ofReal_mul, mul_neg]
  have hL : F (T + K) = 0 := by simp [hT, hK]
  have hE : E ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero two_ne_zero m.property.ne')
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by simpa [funext_iff] using hp
    exact ne_of_gt (Finset.sum_pos' (fun i _ => sq_nonneg (p i))
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩)
  have hφ (X : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ)) :
      φ X = F X 0 0 := by simp [φ, F, ev, AlgHom.mapMatrix_apply]
  exact ⟨fun X => by simp [hφ, hL], fun X => by simp [hφ, hL],
    by simp [hφ, hK, smul_pow, hs, hE]⟩

/-- A free quark mode of nonzero spatial momentum gives an on-shell matrix element
that is nonzero on the spatial kinetic square. -/
theorem free_quark_onShell_matrixElement
    (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := operator m Dt D timeDeriv
    let K := operator m Dt D kinetic
    let φ := freeFourierModeMatrixElement ((∑ j, p j ^ 2) / (2 * m.val)) p
    (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  simpa only [Complex.ofReal_one, one_smul, one_mul] using
    free_onShell_matrixElement_smul m p hp 1 one_ne_zero

/-- A free antiquark mode of nonzero spatial momentum gives an on-shell matrix element
that is nonzero on the spatial kinetic square. -/
theorem free_antiquark_onShell_matrixElement
    (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := antiquarkOperator m Dt D timeDeriv
    let K := antiquarkOperator m Dt D kinetic
    let φ := freeFourierModeMatrixElement (-((∑ j, p j ^ 2) / (2 * m.val))) p
    (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_mul,
    antiquarkOperator_timeDeriv, antiquarkOperator_kinetic] using
    free_onShell_matrixElement_smul m p hp (-1) (neg_ne_zero.mpr one_ne_zero)

/-- At velocity order four, the quark bilinear correction quadratic in the leading
temporal and spatial kinetic terms can be absorbed into the relativistic kinetic term.
The quadratic contributes `2m (c + a - z - conj z)` to its coefficient. -/
theorem fieldRedefinitionEquivalent_add_smul_operator_relativisticKinetic
    [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A)
    (hDt : star Dt = -Dt) (hD : ∀ j, star (D j) = -D j)
    (a : ℝ) (c z : ℂ) (R : Matrix (Fin 2) (Fin 2) A) :
    let T := operator m Dt D timeDeriv
    let K := operator m Dt D kinetic
    FieldRedefinitionEquivalent (T + K)
      (R + ((a : ℂ) • T ^ 2 + z • (T * K) + star z • (K * T) + c • K ^ 2))
      (R + ((c + a - (z + star z)) * (2 * (m.val : ℂ))) •
        operator m Dt D relativisticKinetic) := by
  intro T K
  rw [← smul_smul, ← operator_kinetic_sq]
  exact (FieldRedefinitionEquivalent.quadratic_correction_equiv_smul_kinetic_sq
    (isSelfAdjoint_operator_timeDeriv m Dt D hDt)
    (isSelfAdjoint_operator_kinetic m Dt D hD) a c z).add_left R

/-- At velocity order four, the antiquark bilinear correction quadratic in the leading
temporal and spatial kinetic terms contributes `-2m (c + a - z - conj z)` to the
relativistic kinetic coefficient. -/
theorem fieldRedefinitionEquivalent_add_smul_antiquarkOperator_relativisticKinetic
    [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A)
    (hDt : star Dt = -Dt) (hD : ∀ j, star (D j) = -D j)
    (a : ℝ) (c z : ℂ) (R : Matrix (Fin 2) (Fin 2) A) :
    let T := antiquarkOperator m Dt D timeDeriv
    let K := antiquarkOperator m Dt D kinetic
    FieldRedefinitionEquivalent (T + K)
      (R + ((a : ℂ) • T ^ 2 + z • (T * K) + star z • (K * T) + c • K ^ 2))
      (R + ((c + a - (z + star z)) * -(2 * (m.val : ℂ))) •
        antiquarkOperator m Dt D relativisticKinetic) := by
  intro T K
  rw [← smul_smul, ← antiquarkOperator_kinetic_sq]
  simpa only [T, K, antiquarkOperator_timeDeriv, antiquarkOperator_kinetic] using
    (FieldRedefinitionEquivalent.quadratic_correction_equiv_smul_kinetic_sq
      (isSelfAdjoint_operator_timeDeriv m Dt D hDt)
      ((isSelfAdjoint_operator_kinetic m Dt D hD).neg) a c z).add_left R

end BilinearTerm

end EpsilonEridani.QFT.Quarkonium
