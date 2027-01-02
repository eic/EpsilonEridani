/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Bilinear
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.SModEq.Basic
import TauCeti.Algebra.DualNumber.Basic
import Mathlib.Tactic.Module

/-!
# Graded field redefinitions of one-body NRQCD operators

A leading kinetic operator has velocity order two. After factoring out that order, a dual
number represents the operator through velocity order four. Its square-zero parameter tags
two additional powers of velocity. The change of field `1 + ε X` pulls the bilinear back by
congruence, using the formal adjoint on the left. For differential operators this adjoint is
relative to the integrated pairing, with boundary conditions that allow integration by parts.
The resulting coefficient relation is Mathlib's `SModEq` for the range of
`X ↦ star X * L + L * X` at leading operator `L`.
The inverse mass factors and the Wilson coefficients at the chosen coupling order remain in
the operator coefficients.

Between on-shell states, a matrix element vanishes on products with the leading operator
at either end. Every such matrix element is invariant under the field redefinition, and
a nonzero value on the kinetic square determines its coefficient when the background correction
is fixed. In the free Fourier-symbol model, a mode with nonzero spatial momentum supplies such
a matrix element. With `Dₜ ↦ -iE`, the signed on-shell Fourier frequency is `E = |p|²/(2m)`
for the quark annihilation field and `E = -|p|²/(2m)` for the antiquark creation field.

For the leading operator `T + K`, with self-adjoint temporal part `T` and self-adjoint spatial
kinetic part `K`, Hermitian quadratic corrections in these two operators reduce to a multiple
of `K²`. An independent correction can be carried along. In the quark bilinear, `K²` is the
relativistic kinetic operator times twice the mass. In the antiquark bilinear, it is the
relativistic kinetic operator times minus twice the mass. The reduction accounts for the
noncommutativity of the temporal and spatial operators, including their skew combination
multiplied by an imaginary coefficient.

The one-body basis convention is that of Bodwin, Braaten and Lepage, *Phys. Rev. D* 51 (1995)
1125, §II.A ([hep-ph/9407339](https://arxiv.org/abs/hep-ph/9407339)), where field redefinitions
eliminate extra time derivatives. The truncation uses Mathlib's `DualNumber` and
`TauCeti.dualNumberUnit`.
-/

public section

namespace EpsilonEridani.QFT.Quarkonium

variable {A : Type*}

section

variable [NonUnitalRing A] [StarRing A]

/-- The submodule of changes to the subleading coefficient induced by field redefinition
at leading operator `L`. -/
def fieldRedefinitionSubmodule (L : A) : Submodule ℤ A :=
  LinearMap.range (((AddMonoidHom.mulRight L).comp starAddEquiv.toAddMonoidHom +
    AddMonoidHom.mulLeft L).toIntLinearMap)

/-- A subleading change is in the submodule exactly when it is the sum of the two cross terms
with the leading operator for some field-change generator. -/
theorem mem_fieldRedefinitionSubmodule_iff {L Y : A} :
    Y ∈ fieldRedefinitionSubmodule L ↔ ∃ X : A, star X * L + L * X = Y :=
  LinearMap.mem_range

/-- A zero leading operator induces only the zero subleading change. -/
@[simp]
theorem fieldRedefinitionSubmodule_zero : fieldRedefinitionSubmodule (0 : A) = ⊥ := by
  ext Y
  simp [mem_fieldRedefinitionSubmodule_iff, eq_comm]

/-- Two subleading operators are equivalent at leading operator `L` if a change of fields
that starts two velocity degrees above the identity pulls the first bilinear back to the
second through velocity order four. -/
def FieldRedefinitionEquivalent (L P Q : A) : Prop :=
  P ≡ Q [SMOD fieldRedefinitionSubmodule L]

end

namespace FieldRedefinitionEquivalent

section

variable [NonUnitalRing A] [StarRing A]

/-- Graded field redefinition is congruence modulo the submodule of induced changes. -/
theorem iff_smodEq {L P Q : A} :
    FieldRedefinitionEquivalent L P Q ↔ P ≡ Q [SMOD fieldRedefinitionSubmodule L] := Iff.rfl

/-- The subleading coefficient changes by the two cross terms with the leading operator. -/
theorem iff_exists {L P Q : A} :
    FieldRedefinitionEquivalent L P Q ↔ ∃ X : A, P + (star X * L + L * X) = Q := by
  rw [iff_smodEq, SModEq.comm, SModEq.sub_mem, mem_fieldRedefinitionSubmodule_iff]
  simp only [eq_sub_iff_add_eq, add_comm]

/-- At a self-adjoint leading operator, equivalent corrections have the same self-adjointness. -/
theorem isSelfAdjoint_iff {L P Q : A} (h : FieldRedefinitionEquivalent L P Q)
    (hL : IsSelfAdjoint L) : IsSelfAdjoint P ↔ IsSelfAdjoint Q := by
  obtain ⟨X, rfl⟩ := iff_exists.mp h
  have hΔ : IsSelfAdjoint (star X * L + L * X) := by
    simpa only [star_mul, hL.star_eq] using IsSelfAdjoint.star_add_self (L * X)
  simpa only [selfAdjoint.mem_iff, _root_.isSelfAdjoint_iff] using
    ((selfAdjoint A).add_mem_cancel_right (y := P) (selfAdjoint.mem_iff.mpr hΔ.star_eq)).symm

/-- The change of field preserves a matrix element whose bra and ket obey the
leading equation of motion, expressed by vanishing with `L` at either end. -/
theorem map_eq {B F : Type*} [AddMonoid B] [FunLike F A B] [AddMonoidHomClass F A B]
    {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) (φ : F)
    (hbra : ∀ X, φ (L * X) = 0) (hket : ∀ X, φ (X * L) = 0) :
    φ P = φ Q := by
  obtain ⟨X, rfl⟩ := iff_exists.mp h
  simp [hbra, hket]

/-- A nonzero on-shell matrix element of an operator fixes its coefficient
uniquely under graded field redefinition with a common background correction and a
torsion-free target module. -/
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
  obtain ⟨X, rfl⟩ := iff_exists.mp h
  exact iff_exists.mpr ⟨f X, by simp only [map_add, map_mul, map_star]⟩

/-- Scaling by a star-fixed scalar preserves equivalence. -/
theorem smul {𝕜 : Type*} [Star 𝕜] [DistribSMul 𝕜 A] [StarModule 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {L P Q : A} (h : FieldRedefinitionEquivalent L P Q) (r : 𝕜) (hr : IsSelfAdjoint r) :
    FieldRedefinitionEquivalent L (r • P) (r • Q) := by
  obtain ⟨X, rfl⟩ := iff_exists.mp h
  refine iff_exists.mpr ⟨r • X, ?_⟩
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
  rw [iff_exists]
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨TauCeti.dualNumberUnit X, by simp, ?_⟩
    simpa [TauCeti.coe_dualNumberUnit] using hcongr (TauCeti.dualNumberUnit X) (by simp)
  · rintro ⟨U, hU, h⟩
    rw [hcongr _ hU] at h
    exact ⟨(U : DualNumber A).snd, by
      simpa using congrArg (snd (R := A) (M := A)) h⟩

/-- For self-adjoint `T` and `K`, a quadratic correction with real `T²` coefficient `a`,
mixed coefficients `z` and `star z`, and `K²` coefficient `c` is equivalent at leading
operator `T + K` to `K²` with coefficient `c + a - (z + star z)`. The `T²` term adds
its coefficient and the mixed terms subtract theirs. -/
theorem quadratic_smul_sq [Algebra ℂ A] [StarModule ℂ A] {T K : A}
    (hT : IsSelfAdjoint T) (hK : IsSelfAdjoint K) (a : ℝ) (c z : ℂ) :
    FieldRedefinitionEquivalent (T + K)
      ((a : ℂ) • T ^ 2 + z • (T * K) + star z • (K * T) + c • K ^ 2)
      ((c + a - (z + star z)) • K ^ 2) := by
  refine iff_exists.mpr ⟨(-(a : ℂ) / 2) • T + ((a : ℂ) / 2 - z) • K, ?_⟩
  have ha : star (a : ℂ) = a := Complex.conj_ofReal a
  simp [star_add, star_smul, star_div₀, star_neg, ha, hT.star_eq, hK.star_eq,
    add_mul, mul_add, pow_two]
  module

end FieldRedefinitionEquivalent

variable [Ring A]

namespace BilinearTerm

/-- The spin-up matrix element at one free Fourier mode. Constant-coefficient
operators act on that mode by their symbols at energy `E` and spatial momentum `p`. -/
def freeFourierModeSpinUpMatrixElement (E : ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ 0 0 ∘ₗ ((Pi.evalAlgHom ℂ _ (E, p)).mapMatrix).toLinearMap

/-- The spin-up matrix element is the first diagonal entry evaluated at the mode. -/
@[simp]
theorem freeFourierModeSpinUpMatrixElement_apply (E : ℝ) (p : Fin 3 → ℝ)
    (X : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ)) :
    freeFourierModeSpinUpMatrixElement E p X = X 0 0 (E, p) := by
  simp [freeFourierModeSpinUpMatrixElement, AlgHom.mapMatrix_apply]

-- The temporal and spatial derivatives have symbols `-iE` and `ipⱼ`.
private theorem freeFourierModeSpinUpMatrixElement_operator_smul_onShell_and_kinetic_sq_ne_zero
    (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := operator m Dt D timeDeriv
    let K := (s : ℂ) • operator m Dt D kinetic
    let E : ℝ := (∑ j, p j ^ 2) / (2 * m.val)
    let φ := freeFourierModeSpinUpMatrixElement (s * E) p
    (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  intro Dt D T K E φ
  let ev : ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ _ (s * E, p)
  let F : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ := ev.mapMatrix
  have hT : F T = ((s * E : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [F, T, AlgHom.mapMatrix_apply, operator_map]
    rw [← map_one (Matrix.scalarAlgHom (Fin 2) ℂ : ℂ →ₐ[ℂ] _), ← map_smul,
      Matrix.scalarAlgHom_apply]
    simp [ev, Dt, ← mul_assoc, Complex.I_mul_I]
  have hK₀ : F (operator m Dt D kinetic) = -(E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [F, AlgHom.mapMatrix_apply, operator_map]
    rw [operator_kinetic, ← map_one (Matrix.scalarAlgHom (Fin 2) ℂ : ℂ →ₐ[ℂ] _)]
    simp only [← Matrix.scalarAlgHom_apply (n := Fin 2) (R := ℂ), ← map_smul]
    congr 1
    simp [ev, D, E, mul_pow, Complex.I_sq, Finset.sum_neg_distrib, div_eq_mul_inv, mul_comm]
  have hK : F K = -((s * E : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [K, map_smul, hK₀, smul_smul, Complex.ofReal_mul, mul_neg]
  have hL : F (T + K) = 0 := by simp [hT, hK]
  have hE : E ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero two_ne_zero m.property.ne')
    intro hsum
    have hp₀ := (Finset.sum_sq_eq_zero_iff Finset.univ p).mp hsum
    exact hp (funext fun j => hp₀ j (Finset.mem_univ j))
  have hφ (X : Matrix (Fin 2) (Fin 2) ((ℝ × (Fin 3 → ℝ)) → ℂ)) :
      φ X = F X 0 0 := by simp [φ, F, ev, AlgHom.mapMatrix_apply]
  exact ⟨fun X => by simp [hφ, hL], fun X => by simp [hφ, hL],
    by simp [hφ, hK, smul_pow, hs, hE]⟩

/-- At nonzero spatial momentum `p` and signed on-shell Fourier frequency `|p|²/(2m)`
for the free quark annihilation field, the spin-up matrix element vanishes on left and right
multiples of the leading operator and is nonzero on the spatial kinetic square. -/
theorem freeFourierModeSpinUpMatrixElement_operator_onShell_and_kinetic_sq_ne_zero
    (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := operator m Dt D timeDeriv
    let K := operator m Dt D kinetic
    let φ := freeFourierModeSpinUpMatrixElement ((∑ j, p j ^ 2) / (2 * m.val)) p
    (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  simpa only [Complex.ofReal_one, one_smul, one_mul] using
    freeFourierModeSpinUpMatrixElement_operator_smul_onShell_and_kinetic_sq_ne_zero m p hp 1
      one_ne_zero

/-- At nonzero spatial momentum `p` and signed on-shell Fourier frequency `-|p|²/(2m)`
for the free antiquark creation field with `Dₜ ↦ -iE`, the spin-up matrix element vanishes on
left and right multiples of the leading operator and is nonzero on the spatial kinetic square. -/
theorem freeFourierModeSpinUpMatrixElement_antiquarkOperator_onShell_and_kinetic_sq_ne_zero
    (m : {x : ℝ // 0 < x}) (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let Dt : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => -Complex.I * q.1
    let D (j : Fin 3) : (ℝ × (Fin 3 → ℝ)) → ℂ := fun q => Complex.I * q.2 j
    let T := antiquarkOperator m Dt D timeDeriv
    let K := antiquarkOperator m Dt D kinetic
    let φ := freeFourierModeSpinUpMatrixElement (-((∑ j, p j ^ 2) / (2 * m.val))) p
    (∀ X, φ ((T + K) * X) = 0) ∧ (∀ X, φ (X * (T + K)) = 0) ∧ φ (K ^ 2) ≠ 0 := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_mul,
    antiquarkOperator_timeDeriv, antiquarkOperator_kinetic] using
    freeFourierModeSpinUpMatrixElement_operator_smul_onShell_and_kinetic_sq_ne_zero m p hp (-1)
      (neg_ne_zero.mpr one_ne_zero)

/-- For skew-adjoint derivatives, a velocity-order-four quark bilinear correction quadratic
in the leading temporal and spatial kinetic terms can be absorbed into the relativistic
kinetic term. With real temporal-square coefficient `a`, conjugate mixed coefficients `z`
and `conj z`, and spatial-square coefficient `c`, the contribution is
`2m (c + a - z - conj z)`. -/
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
  rw [FieldRedefinitionEquivalent.iff_smodEq]
  exact SModEq.rfl.add (FieldRedefinitionEquivalent.iff_smodEq.mp
    (FieldRedefinitionEquivalent.quadratic_smul_sq
      (isSelfAdjoint_operator_timeDeriv m Dt D hDt)
      (isSelfAdjoint_operator_kinetic m Dt D hD) a c z))

/-- For skew-adjoint derivatives, a velocity-order-four antiquark bilinear correction quadratic
in the leading temporal and spatial kinetic terms contributes `-2m (c + a - z - conj z)` to the
relativistic kinetic coefficient. Here `a` is the real temporal-square coefficient, `z` and
`conj z` are the conjugate mixed coefficients, and `c` is the spatial-square coefficient. -/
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
  rw [← smul_smul, antiquarkOperator_relativisticKinetic, neg_smul_neg, ← operator_kinetic_sq,
    FieldRedefinitionEquivalent.iff_smodEq]
  simpa only [T, K, antiquarkOperator_timeDeriv, antiquarkOperator_kinetic, neg_sq] using
    SModEq.rfl.add (FieldRedefinitionEquivalent.iff_smodEq.mp
      (FieldRedefinitionEquivalent.quadratic_smul_sq
        (isSelfAdjoint_operator_timeDeriv m Dt D hDt)
        ((isSelfAdjoint_operator_kinetic m Dt D hD).neg) a c z))

end BilinearTerm

end EpsilonEridani.QFT.Quarkonium
